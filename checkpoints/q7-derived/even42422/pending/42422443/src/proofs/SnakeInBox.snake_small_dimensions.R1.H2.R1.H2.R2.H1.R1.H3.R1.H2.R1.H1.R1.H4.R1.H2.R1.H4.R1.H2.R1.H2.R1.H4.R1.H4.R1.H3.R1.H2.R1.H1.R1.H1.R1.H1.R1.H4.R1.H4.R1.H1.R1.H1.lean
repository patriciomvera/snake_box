import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983004) (lf 12348883000) (lf 57349)) (node (lf 8486322021408760414342) (lf 136354475212828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12396716465226540220488) (lf 990882084351082532) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 112434676557187077582389332) (lf 108861583835156) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 40134926016521) (lf 79168729743376) (lf 134155183489116) (lf 40134926016521)) (node (lf 130853629116558) (lf 7896026214343152943150) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798001593970114710) (lf 6125057697579801018376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 107763145932836) (lf 2105591) (lf 2105591))) (node (node (lf 26939175837705) (lf 1008923973939544080) (lf 26939175837705) (lf 26939175837705)) (node (lf 516151) (lf 1080987068085960758) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 9002677717688710758412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 115459861659686) (lf 3162411) (lf 3162411))) (node (node (lf 3959660571) (lf 1117009263874179096) (lf 3959660571) (lf 3959660571)) (node (lf 110514207752328) (lf 981902372551442508) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930667) (lf 1098955282677825548) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309923) (lf 1098989367538040880) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1204363) (lf 123157517459510) (lf 107759119499332) (lf 1204363)) (node (lf 31338833158153) (lf 7822239234749645635624) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410819158163) (lf 129749620613168) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 129752305074196) (lf 16712130791) (lf 16712130791))) (node (node (lf 7379454313395251101828) (lf 1008898685171728400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1089971177395601554) (lf 1008916279371300910) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 747672311913824264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105569) (lf 990882084149657636) (lf 2105569) (lf 2105569))) (node (node (lf 87970662154376) (lf 15032614936) (lf 87970662154376) (lf 87970662154376)) (node (lf 97926681115943860034904130) (lf 136347495530554) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 8707610877302113878028) (lf 16443547813) (lf 16443547813)) (node (lf 3506487) (lf 107763548586026) (lf 3506487) (lf 3506487))) (node (node (lf 778273) (lf 123156576927772) (lf 778273) (lf 778273)) (node (lf 981897982089117834) (lf 1117015866715603022) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 7231871355800711905300) (lf 16175194347) (lf 16175194347)) (node (lf 3506545) (lf 134148204068912) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630814725) (lf 131952334995532) (lf 1062958370958999622) (lf 4630814725)) (node (lf 32438747488267) (lf 7822320299542938452008) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158293) (lf 14966931530) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 6567806592340562624548) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624369291) (lf 7822239221555506102288) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 1008926174976098350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 828737103596027912) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 765703203097755686) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 900815587817930776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630151028807) (lf 963880277192048712) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 8707664920497642422284) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227975) (lf 9003074050948594499626) (lf 3227975) (lf 3227975))) (node (node (lf 2214830105) (lf 100060658843676) (lf 2214830105) (lf 2214830105)) (node (lf 44535388872717) (lf 123159933059162) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225898279995991999184976) (lf 828743699055116308) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3441021) (lf 11946229810) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2617434119) (lf 79166716444688) (lf 1062960569982451786) (lf 2617434119)) (node (lf 1941645) (lf 1008922876038512680) (lf 1941645) (lf 1941645)) (node (lf 990909030104334484) (lf 6051162634893771505672) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658419804) (lf 1062939679261065252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301985295) (lf 8043681215233716191248) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 8855337975369133785142) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 129751499767816) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 7453367402570055188518) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 8321974296) (lf 5838675991) (lf 5838675991)) (node (lf 8486466154191170060422) (lf 1117015866312949832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 909804095912099852) (lf 8255283307) (lf 8255283307)) (node (lf 3195219) (lf 107757508788272) (lf 3195219) (lf 3195219))) (node (node (lf 10773348921001831055364) (lf 116553870311452) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 1062926485121916940) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147)) (node (lf 927831143100301328) (lf 891813888269008952) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 155655) (lf 1080956277062172707) (lf 1062950674377801784) (lf 155655)) (node (lf 31338833174565) (lf 136347764326428) (lf 31338833174565) (lf 31338833174565)) (node (lf 12396716465226540187664) (lf 990883183862710310) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136355885498596) (lf 111060607123476) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 79791760605869319544422404) (lf 954842291477118992) (lf 1062970465587101788) (lf 79791760605869319544422404)) (node (lf 62125695688721) (lf 819750798014988334) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439179) (lf 7231862342004387381256) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 9002893903664964468772) (lf 2056431) (lf 2056431))) (node (node (lf 26940249612297) (lf 1080987065535823888) (lf 26940249612297) (lf 26940249612297)) (node (lf 17181376672) (lf 1080963974449463350) (lf 17181376672) (lf 17181376672)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 134151559610406) (lf 3457327) (lf 3457327))) (node (node (lf 14698111123) (lf 1080983764853276696) (lf 14698111123) (lf 14698111123)) (node (lf 13490487432) (lf 1080983764853276748) (lf 13490487432) (lf 13490487432)) (node (lf 13429788193594314408036) (lf 6567779561946705330196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309929) (lf 129749620490288) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597587) (lf 954873085252239432) (lf 13154189380) (lf 1597587)) (node (lf 57728186064937) (lf 819747499480105000) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605092909203) (lf 12348809272) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 1062930883168501780) (lf 16577880247) (lf 16577880247))) (node (node (lf 1138699) (lf 6715398548333900709904) (lf 1138699) (lf 1138699)) (node (lf 3825623061) (lf 927837185985052718) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605901) (lf 882780298319101960) (lf 68725718605901) (lf 68725718605901)) (node (lf 3219847) (lf 115459727441956) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 783718697226534936) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115943859833552900) (lf 1080980466318344250) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 801717702841729036) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 909820590197129258) (lf 3473723) (lf 3473723))) (node (node (lf 778263) (lf 819750793317302300) (lf 778263) (lf 778263)) (node (lf 44535388921925) (lf 1080987070099226708) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 747678908983590932) (lf 16040943823) (lf 16040943823)) (node (lf 3375481) (lf 8707691962986127622194) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 963886881576763476) (lf 129755660517446) (lf 13221568645)) (node (lf 11745452171) (lf 8855337967672552390696) (lf 11745452171) (lf 11745452171)) (node (lf 64327135043605) (lf 1826896) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 93469494558756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944059559941) (lf 9150404794865009737744) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669491) (lf 123156980269102) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 882780299124572168) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 11140464678) (lf 3408145) (lf 3408145))) (node (node (lf 1677893637) (lf 95665833492504) (lf 1677893637) (lf 1677893637)) (node (lf 98531217785703672605851654) (lf 1117002666804346952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 101164465455116) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162443) (lf 11945787440) (lf 3162443) (lf 3162443))) (node (node (lf 15100813457) (lf 100063880069148) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468997) (lf 1117024657305698416) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279994892218925104) (lf 81369229557780) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3359103) (lf 1062947375842918450) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208302727) (lf 79168729710608) (lf 15838576720) (lf 11208302727)) (node (lf 26941189349391) (lf 1008923975550156840) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824900700) (lf 7453286336677250744356) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13892722831) (lf 900799098633388048) (lf 13892722831) (lf 13892722831)) (node (lf 66524279021593) (lf 981884780365316150) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 1098953083654569992) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 882796793409601574) (lf 3440927) (lf 3440927))) (node (node (lf 12282159239) (lf 1080973869248479256) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 1117002667073142856) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 8707773006888699510796) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 1062957271447273520) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 136347495530524) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 882786897200971796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243)) (node (lf 89619862355984) (lf 8117477220718175928376) (lf 89619862355984) (lf 89619862355984))))) (node (node (node (node (lf 1138821) (lf 963865988708352046) (lf 891820485338775620) (lf 1138821)) (node (lf 26940786663433) (lf 7822203205952626606120) (lf 26940786663433) (lf 26940786663433)) (node (lf 102158438020456222141603906) (lf 990885382885965866) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885383892) (lf 9932767252) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 110510650499207) (lf 1116971880478375952) (lf 110510650499207) (lf 110510650499207)) (node (lf 11216124826914795094032) (lf 963865983540740142) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407855819) (lf 8117306057544056471560) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067577) (lf 9002902910864219226148) (lf 8658067577) (lf 8658067577))) (node (node (lf 82209907429036952849072140) (lf 1080943083728535568) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 614467) (lf 123158724673594) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 90169349013516) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 801734195516145706) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 15033401368) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 15033401420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314358860) (lf 738671708118220820) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3244397) (lf 1098993765584617520) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1409359877) (lf 1080973869248479267) (lf 1062957271447568452) (lf 1409359877)) (node (lf 92919941079177) (lf 963862685005856808) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929206032956583854226) (lf 13154115652) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9150697582724241866934) (lf 6567788577942053109796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033517067) (lf 7895990169053459496976) (lf 5033517067) (lf 5033517067)) (node (lf 7852154901) (lf 1080959575597350958) (lf 7852154901) (lf 7852154901)) (node (lf 51132995575837) (lf 74773770403848) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293443) (lf 129753378816036) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 92364077334552) (lf 10403094675) (lf 10403094675)) (node (lf 125908377182341) (lf 131956428636218) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 76971183046668) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 93465468338218) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 954858784151683100) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 1080980467123880020) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 6567806583544469602324) (lf 16040714415) (lf 16040714415)) (node (lf 3473785) (lf 9002893911361545863218) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221666949) (lf 116561319788628) (lf 13556645962) (lf 13221666949)) (node (lf 11476967565) (lf 954855485617045544) (lf 11476967565) (lf 11476967565)) (node (lf 134704470319301) (lf 14967079004) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615731) (lf 828752495148138532) (lf 8389615731) (lf 8389615731))) (node (node (lf 9887797112474035109892) (lf 954842291477364752) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107986675685277862) (lf 900819985864540214) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140752589668572) (lf 108860778528776) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408153) (lf 7231925408891845099558) (lf 3408153) (lf 3408153))) (node (node (lf 10000416900) (lf 1080963973643681816) (lf 10000416900) (lf 10000416900)) (node (lf 113812943986823) (lf 9150539933640156676168) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 9002839847275296391180) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 882806686598234160) (lf 3408207) (lf 3408207))) (node (node (lf 319523) (lf 15032860700) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 666609717040283660) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 81370840170516) (lf 140753663541484) (lf 140753663541484)) (node (lf 3506559) (lf 7453367412465659838520) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11208417415) (lf 963849490866044944) (lf 129749620686928) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 1117015864165466152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248573974) (lf 666607514862911496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056863) (lf 8707664933691781955620) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 1080943082922934288) (lf 13892706439) (lf 13892706439)) (node (lf 16711622825) (lf 100063880249398) (lf 16711622825) (lf 16711622825)) (node (lf 1990887) (lf 6567707499954620760076) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 891803991053746214) (lf 3195173) (lf 3195173))) (node (node (lf 31337759285257) (lf 116553870311448) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259986953) (lf 123159127375948) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1062926485121794060) (lf 15906726059) (lf 15906726059)) (node (lf 3195229) (lf 108858631045168) (lf 3195229) (lf 3195229))) (node (node (lf 100617059377319) (lf 123159530078236) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523155985) (lf 14966489108) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 882786896194338836) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 116561319460888) (lf 12348686392) (lf 116561319460888) (lf 116561319460888))))) (node (node (node (node (lf 1138823) (lf 1080959579020197934) (lf 909834883848290372) (lf 1138823)) (node (lf 57727112241161) (lf 9150368779262130241576) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 516144) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 1098959680724140052) (lf 8121147479) (lf 8121147479))) (node (node (lf 110512261111941) (lf 756683907336044560) (lf 110512261111941) (lf 110512261111941)) (node (lf 3959840787) (lf 1116988373153038382) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029675210) (lf 6567788562548890320904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018081) (lf 909817291662245924) (lf 17249018081) (lf 17249018081))) (node (node (lf 720655664502898824) (lf 100059182235672) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1663171) (lf 116553870311482) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 7231871351402665394188) (lf 16443613413) (lf 16443613413)) (node (lf 3506485) (lf 9002812842170206535722) (lf 3506485) (lf 3506485))) (node (node (lf 10478164980977407000588) (lf 900812289282998300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129207314800843) (lf 1008922878588649550) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 8707601874500905631764) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 16375513136) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483134469) (lf 117658683621452) (lf 111063962566726) (lf 2483134469)) (node (lf 92919873962120) (lf 1116985074618155048) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045651) (lf 909835982755938374) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 91270471270436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624254603) (lf 9150368766067990708240) (lf 13624254603) (lf 13624254603)) (node (lf 7852040213) (lf 1008922876441165870) (lf 7852040213) (lf 7852040213)) (node (lf 123709890978005) (lf 801715507442368520) (lf 123709890978005) (lf 123709890978005)) (node (lf 3211529) (lf 1062939679261524004) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 1116985074618007576) (lf 14161207443) (lf 14161207443)) (node (lf 8412670170696942895236) (lf 131949717749818) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 1062926485121531916) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293509) (lf 129753781469226) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 1080959575597105180) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 123159664623702) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722695761) (lf 765693307493105684) (lf 62129722695761) (lf 62129722695761)) (node (lf 3219847) (lf 990889780731052082) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 123159933640794) (lf 120959835799626) (lf 1543577607)) (node (lf 15906201741) (lf 1116985074618302504) (lf 15906201741) (lf 15906201741)) (node (lf 121510330671253) (lf 16375513183) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 90165322580004) (lf 16846315739) (lf 16846315739))) (node (node (lf 1171471) (lf 1116971880478621712) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 900819986133090358) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 74773770665992) (lf 843877) (lf 843877)) (node (lf 3244315) (lf 101166210285606) (lf 3244315) (lf 3244315))) (node (node (lf 116558232961156) (lf 5100748824) (lf 116558232961156) (lf 116558232961156)) (node (lf 118211393151111) (lf 963880279742267464) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 8117450174931155845132) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244369) (lf 101162049536048) (lf 3244369) (lf 3244369))) (node (node (lf 1368227) (lf 123158724673564) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 945832893937762316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 7231925398996240449556) (lf 7852679251) (lf 7852679251)) (node (lf 756694357259911184) (lf 882806689014251576) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 13745036271623) (lf 79173158895632) (lf 134154512400466) (lf 13745036271623)) (node (lf 131403384938639) (lf 1116985074887098408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 81372987424776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974959) (lf 828752498369429540) (lf 974959) (lf 974959))) (node (node (lf 9346855575561) (lf 1008922874427899920) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532957909034) (lf 1008923976489680950) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1925315) (lf 666609716033650700) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 11140726822) (lf 3326245) (lf 3326245))) (node (node (lf 10330428896601853558792) (lf 8322121752) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57729796874249) (lf 123159530078284) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 129751768203276) (lf 16846250155) (lf 16846250155)) (node (lf 3514795) (lf 13556596784) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 123159664312348) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418185) (lf 891802892548751396) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727597867093) (lf 8707745989688981749780) (lf 68727597867093) (lf 68727597867093)) (node (lf 116561319460892) (lf 1098979471933440056) (lf 116561319460892) (lf 116561319460892)))))) (node (node (node (node (node (lf 90117) (lf 783718705078321192) (lf 129754720993336) (lf 90117)) (node (lf 8486322024707295297670) (lf 15033401372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396576851988690042896) (lf 90166933577764) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905641320661) (lf 891794097059708948) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 40134926082057) (lf 900799095143366672) (lf 15838576744) (lf 40134926082057)) (node (lf 1071952929991475342) (lf 8043600166933097791534) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1794139) (lf 738665108900970504) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 8117450188125295378468) (lf 2105583) (lf 2105583))) (node (node (lf 44531361882121) (lf 8855401004873196158992) (lf 44531361882121) (lf 44531361882121)) (node (lf 516143) (lf 1117015865104990262) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 9002956955159259398182) (lf 3195179) (lf 3195179))) (node (node (lf 6107144219) (lf 116556554731544) (lf 6107144219) (lf 6107144219)) (node (lf 110514207752328) (lf 123159664312396) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722712141) (lf 9003074034455920082956) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178857) (lf 655408) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335435) (lf 15033720890) (lf 1062957271447371844) (lf 1335435)) (node (lf 57728185999397) (lf 1008906383363850280) (lf 57728185999397) (lf 57728185999397)) (node (lf 133604958691475) (lf 828760194346844210) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 134150351650836) (lf 16712130775) (lf 16712130775))) (node (node (lf 900812293645844612) (lf 8855193839290336739344) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133052920774802) (lf 8855337970971087274030) (lf 133052920774802) (lf 133052920774802)) (node (lf 1810525) (lf 8707610875103090622472) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 90166933454884) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 131948911755288) (lf 1204243) (lf 1204243)) (node (lf 97926090784102505085681668) (lf 8322121786) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 7231889365801174908940) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 882798992432857130) (lf 3359035) (lf 3359035))) (node (node (lf 221207) (lf 1080956277062172700) (lf 221207) (lf 221207)) (node (lf 1053955576127045770) (lf 123159127752782) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 7453232284685629177876) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 1099008059235991600) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9463472261) (lf 8322121795) (lf 1098987168514834502) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 7896107275837910876200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327672045637) (lf 111057654505546) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 7231889378995314442276) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624500363) (lf 8043600150440423374864) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 8855419035764380090414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 101164197019656) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 801731996492890150) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 123156979630104) (lf 1220629) (lf 1220629)) (node (lf 47834057990151) (lf 981894675969966152) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500754985) (lf 7231952416195958210572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 828760191729549360) (lf 3260743) (lf 3260743))) (node (node (lf 2214830097) (lf 954863182198259740) (lf 2214830097) (lf 2214830097)) (node (lf 59929625501773) (lf 1117024664016584816) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225344864161882050265136) (lf 882786895388868628) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3473789) (lf 129754318340146) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4765048839) (lf 756683904919994384) (lf 14093533264) (lf 4765048839)) (node (lf 129753781928076) (lf 8855392010868080934952) (lf 129753781928076) (lf 129753781928076)) (node (lf 1098999269653364884) (lf 6789032397843495747592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025499227619436) (lf 1098968476816900132) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731956875) (lf 1008916277358034960) (lf 9731956875) (lf 9731956875)) (node (lf 3825541145) (lf 9150485880549023481910) (lf 3825541145) (lf 3825541145)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 882796791798988838) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 109956263641112) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489704943750) (lf 123158725099592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 111060070252556) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 13153894448) (lf 3227987) (lf 3227987))) (node (node (lf 11342749829) (lf 117653516156956) (lf 11342749829) (lf 11342749829)) (node (lf 131405532684431) (lf 738671709124853780) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 801722104512135188) (lf 16443662547) (lf 16443662547)) (node (lf 963859940119330832) (lf 9002902921859335503928) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 155659) (lf 1080956277062393896) (lf 1098979471933636664) (lf 155659)) (node (lf 22542605918217) (lf 783718698031890472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 93464864096298) (lf 1728595) (lf 1728595)) (node (lf 136355885498580) (lf 8117477200926966628372) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 79791760605869320014209030) (lf 963849490866077712) (lf 1098999263142936668) (lf 79791760605869320014209030)) (node (lf 62125695639569) (lf 900815587818029102) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003542139083) (lf 7453223270889304653832) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 891802891542118436) (lf 2023663) (lf 2023663))) (node (node (lf 44533509398537) (lf 1117015862554853392) (lf 44533509398537) (lf 44533509398537)) (node (lf 1597507) (lf 109956263641146) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 7231862344203410636812) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 1062940778773151782) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 119855089664024) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 1117012562409111628) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 7231862348601457147924) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342697) (lf 134148203872304) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7158066364012550996100) (lf 981894680869027912) (lf 129755526299716) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 900812289283145768) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361344659) (lf 14966784056) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 1098959680724336660) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885787659) (lf 783705503892357136) (lf 2885787659) (lf 2885787659)) (node (lf 7852204083) (lf 954858784151928878) (lf 7852204083) (lf 7852204083)) (node (lf 51133398229021) (lf 74772159791112) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227907) (lf 9002956954059747770404) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 819747494782369816) (lf 5570207763) (lf 5570207763)) (node (lf 125908377215173) (lf 123159664312378) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 828739301008605196) (lf 7986798631) (lf 7986798631)) (node (lf 3506491) (lf 8707773023381373927466) (lf 3506491) (lf 3506491))) (node (node (lf 778255) (lf 95661404307484) (lf 778255) (lf 778255)) (node (lf 51132727140427) (lf 1117015867118256212) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943791) (lf 8707610881700160389140) (lf 16040943791) (lf 16040943791)) (node (lf 3408249) (lf 107764085456946) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 981901280086278228) (lf 134153707094086) (lf 10000375941)) (node (lf 15772016811) (lf 9150485872852442087464) (lf 15772016811) (lf 15772016811)) (node (lf 121510330785989) (lf 14093639762) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437688) (lf 765702103586127908) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 42333143965709) (lf 819734305340571664) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 107761266884616) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 990883183661023270) (lf 3457297) (lf 3457297))) (node (node (lf 5704458261) (lf 900819985864507416) (lf 5704458261) (lf 5704458261)) (node (lf 98531217821732469624815622) (lf 109959484899400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 8117396131735627300876) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195211) (lf 97863514603568) (lf 3195211) (lf 3195211))) (node (node (lf 1843361) (lf 109955995090972) (lf 1843361) (lf 1843361)) (node (lf 51132458639373) (lf 738665112055087112) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663541484) (lf 945837291111579668) (lf 140753663541484) (lf 140753663541484)) (node (lf 3383707) (lf 1098976173398753330) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 900799095143333904) (lf 16375513168) (lf 13355786375)) (node (lf 61026184060971) (lf 963862687556223016) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426781003847) (lf 8117197971152999383048) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056891) (lf 801730898994544676) (lf 1056891) (lf 1056891))) (node (node (lf 11745222795) (lf 954842291477512208) (lf 11745222795) (lf 11745222795)) (node (lf 12416639145) (lf 123157516746806) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 9003074032256896827400) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 8707745999584586399782) (lf 3473695) (lf 3473695))) (node (node (lf 14429642887) (lf 1117002666804314136) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 954876376337989708) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 9395896332) (lf 16040960235) (lf 16040960235)) (node (lf 3539287) (lf 1098986069003108400) (lf 3539287) (lf 3539287))) (node (node (lf 30239724216359) (lf 8322121756) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 909808494965243924) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 8707691946493453205524) (lf 16846315731) (lf 16846315731)) (node (lf 95668450738200) (lf 909828286778523704) (lf 95668450738200) (lf 95668450738200))))) (node (node (node (node (lf 1204357) (lf 963865983540813870) (lf 909834882237677636) (lf 1204357)) (node (lf 57727649128487) (lf 7895990182247599030312) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438002440724053245970) (lf 107758515421232) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 990873288056635412) (lf 2023543) (lf 2023543))) (node (node (lf 110512261111943) (lf 79173158928400) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369155862660448272) (lf 981880382318657582) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 120410684874907) (lf 738665112659066888) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 909817290051633188) (lf 8658067569) (lf 8658067569))) (node (node (lf 82209907429036952849072136) (lf 1116971880747565072) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 680003) (lf 1080973869248479290) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 738667311682322444) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 11408900138) (lf 3375413) (lf 3375413))) (node (node (lf 10477894764999764770828) (lf 1117024657037197336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 1117024657037197388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 7748371182666264117268) (lf 16175177963) (lf 16175177963)) (node (lf 3260781) (lf 14764703792) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2483101701) (lf 109959484866595) (lf 1098986069003403332) (lf 2483101701)) (node (lf 101716168335497) (lf 981877083783774248) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056095482002) (lf 990899676537126980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 6789149506826970382372) (lf 2039929) (lf 2039929))) (node (node (lf 9597722763) (lf 8043564121643404345360) (lf 9597722763) (lf 9597722763)) (node (lf 3825508373) (lf 1116988373153185838) (lf 3825508373) (lf 3825508373)) (node (lf 68725718556701) (lf 1062924286098276360) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 134151425392676) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 927833887449874456) (lf 12013707411) (lf 12013707411)) (node (lf 1026937276696404162) (lf 136354475212858) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 9395634188) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 1062942977796210730) (lf 3195205) (lf 3195205))) (node (node (lf 1319055) (lf 963865983540641820) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 1008926177660452950) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 7231889370199221420052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506553) (lf 8707755013380910923826) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 123159664943190) (lf 990902974870585418) (lf 13221798021)) (node (lf 15906201765) (lf 981877083783921704) (lf 15906201765) (lf 15906201765)) (node (lf 117112149942421) (lf 852063) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 882795691481890852) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940491) (lf 963849490866323472) (lf 9731940491) (lf 9731940491)) (node (lf 1107986675685277846) (lf 100060658876470) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709958095008) (lf 891787499989942280) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424537) (lf 7305712385186817523750) (lf 3424537) (lf 3424537))) (node (node (lf 116558232961156) (lf 1116992771199516696) (lf 116558232961156) (lf 116558232961156)) (node (lf 127008023060679) (lf 954873080487510088) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 7453367388276404027404) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490127) (lf 891813885987192880) (lf 3490127) (lf 3490127))) (node (node (lf 352291) (lf 131948912001052) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 738667311078342668) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843694) (lf 1062930883168043028) (lf 17181843694) (lf 17181843694)) (node (lf 15033720899) (lf 882806687403638840) (lf 15033720899) (lf 15033720899)))) (node (node (node (lf 13355901063) (lf 123154966183952) (lf 134148204068944) (lf 13355901063)) (node (lf 96218744414351) (lf 123156577615912) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 6567707497755597504520) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007735) (lf 7231952429390097743908) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 1116971880478769168) (lf 13892968591) (lf 13892968591)) (node (lf 136351858475176) (lf 1008919578443104310) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 8707755006783841157158) (lf 3227941) (lf 3227941))) (node (node (lf 84626873552489231146975240) (lf 15033008152) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729796874309) (lf 1080977167783411788) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 115458116829196) (lf 16040943819) (lf 16040943819)) (node (lf 3244381) (lf 1062958370958917680) (lf 3244381) (lf 3244381))) (node (node (lf 96218610196615) (lf 1080980466318344220) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434569) (lf 1062930883168428052) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157)) (node (lf 15033720856) (lf 990893079265935416) (lf 15033720856) (lf 15033720856))))) (node (node (node (node (lf 1204359) (lf 1116988376039227438) (lf 8707773037675025088580) (lf 1204359)) (node (lf 31339370061861) (lf 783718702461075496) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605092925651) (lf 778288) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 115458653700116) (lf 8121147447) (lf 8121147447))) (node (node (lf 110512261177481) (lf 7600815242275805528080) (lf 110512261177481) (lf 110512261177481)) (node (lf 133602945163411) (lf 95665833590830) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 6789149491433807593480) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105593) (lf 8707773020082839044132) (lf 2105593) (lf 2105593))) (node (node (lf 720655664502898824) (lf 3892543512) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1728707) (lf 119852807847994) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 747674509326467084) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 101166478721066) (lf 3359031) (lf 3359031))) (node (node (lf 10478164982626875768844) (lf 92364077334556) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129206509461643) (lf 1008923978100293710) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 9002749779680795328532) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 120953259130928) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 119857706909772) (lf 8707773038774536716358) (lf 4630618117)) (node (lf 101166412513416) (lf 92367298707496) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 13288333382) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 747687705076613156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11476787339) (lf 783705508321542160) (lf 11476787339) (lf 11476787339)) (node (lf 1387139474911428628) (lf 8855401021365870575662) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 15034196186) (lf 8707664918298619166728) (lf 15034196186) (lf 15034196186)) (node (lf 3227913) (lf 1098968476817358884) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 92367298560024) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276495052932) (lf 136347764326458) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 1098955282677366796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 134151828045866) (lf 3342661) (lf 3342661))) (node (node (lf 1826959) (lf 1116988373152940060) (lf 1826959) (lf 1826959)) (node (lf 59928551710733) (lf 9150666042126304673878) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722695729) (lf 8707628896098669903892) (lf 62129722695729) (lf 62129722695729)) (node (lf 3375485) (lf 97863514849330) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2617319431) (lf 131956429054064) (lf 13556842570) (lf 2617319431)) (node (lf 1351821) (lf 92367298854952) (lf 1351821) (lf 1351821)) (node (lf 134705007206549) (lf 1062970465587028060) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 11006246948) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973575) (lf 79173159174160) (lf 1140973575) (lf 1140973575)) (node (lf 3825655849) (lf 7822320307239519846454) (lf 3825655849) (lf 3825655849)) (node (lf 876645) (lf 1062924286098538504) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 828753597881057318) (lf 3375389) (lf 3375389))) (node (node (lf 14228299908) (lf 119852807700504) (lf 14228299908) (lf 14228299908)) (node (lf 8486466157489772093634) (lf 1008926176720928840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751488355205487591464) (lf 882782499758440460) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260753) (lf 1062950674377408560) (lf 3260753) (lf 3260753))) (node (node (lf 1400995) (lf 1080973869248479260) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 9396019212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 7305712375291212873748) (lf 7852679219) (lf 7852679219)) (node (lf 819744752043212816) (lf 8707746009480191049784) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 40133315338247) (lf 756683904920027152) (lf 1062964968028962898) (lf 40133315338247)) (node (lf 96218677297294) (lf 819750793585803310) (lf 96218677297294) (lf 96218677297294)) (node (lf 999917328870719638) (lf 666607518621007880) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974943) (lf 8707691955289546227748) (lf 974943) (lf 974943))) (node (node (lf 26939175854093) (lf 8855391997673941401616) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957909018) (lf 8855401025763917086774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 81373255860236) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 990883183661285414) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450345598984) (lf 123159127375896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12101532530700077023240) (lf 1080980466318344268) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15772246187) (lf 134149814779916) (lf 15772246187) (lf 15772246187)) (node (lf 3162467) (lf 990902974870536240) (lf 3162467) (lf 3162467))) (node (node (lf 6715398561535624495238) (lf 1080981565829988380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388905489) (lf 909817291058266148) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389599349) (lf 9002893894868871446548) (lf 8389599349) (lf 8389599349)) (node (lf 15032672284) (lf 115461069619256) (lf 15032672284) (lf 15032672284)))))) (node (node (node (node (node (lf 286725) (lf 954870334661230632) (lf 134152767569976) (lf 286725)) (node (lf 1384489) (lf 1117024657037197340) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 1062939679261450276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136905641205973) (lf 8707754996888236507156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79790579942186610048679940) (lf 79169937702928) (lf 16375513192) (lf 79790579942186610048679940)) (node (lf 26941189333009) (lf 1008906383766503470) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398278219) (lf 6567779555349635563528) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 882795693897973796) (lf 2105567) (lf 2105567))) (node (node (lf 44532435656717) (lf 1008926172962832400) (lf 44532435656717) (lf 44532435656717)) (node (lf 1515681) (lf 123157517140022) (lf 1515681) (lf 1515681)) (node (lf 7315726437) (lf 738667307924226060) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 11140923430) (lf 3359023) (lf 3359023))) (node (node (lf 6107389979) (lf 123159664312344) (lf 6107389979) (lf 6107389979)) (node (lf 110514207752328) (lf 1080981565829988428) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930637) (lf 6272631656766815633428) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211625) (lf 120952453726256) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597579) (lf 131948912074810) (lf 115461874925636) (lf 1597579)) (node (lf 57727112224777) (lf 8855256902879259574312) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361377491) (lf 11946156082) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 8707854076080038838292) (lf 16712130743) (lf 16712130743))) (node (node (lf 900812294115631238) (lf 9150341744470226436112) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1089971177395601554) (lf 9150485876150976970798) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605909) (lf 801715503818473480) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 1062939679261327396) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 136347495137304) (lf 1543675923) (lf 1543675923)) (node (lf 97926681079912863791333380) (lf 123159127375930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 93467883945996) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391803) (lf 7453376411968333201450) (lf 3391803) (lf 3391803))) (node (node (lf 778267) (lf 1116985074618007580) (lf 778267) (lf 778267)) (node (lf 1053962173196812426) (lf 1008923978502946900) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 7748380189865518874644) (lf 16175194319) (lf 16175194319)) (node (lf 3277173) (lf 828760193340211250) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10000343173) (lf 123159128072270) (lf 120959567364166) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 8043681228427855724584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 1062960569982378058) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283577) (lf 7453250307880231714852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7453250302387237781643) (lf 1008906381753237520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 1080987067549089838) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 828737105206640648) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 828753594659766310) (lf 3326221) (lf 3326221))) (node (node (lf 1946361877) (lf 1080959575597105176) (lf 1946361877) (lf 1946361877)) (node (lf 98531217821735768226848834) (lf 123158724706376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 7453313345080875483148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 882803388063301680) (lf 3293511) (lf 3293511))) (node (node (lf 2214797329) (lf 123157516566556) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140365) (lf 131956428734576) (lf 51132727140365) (lf 51132727140365)) (node (lf 111225898279995991998988336) (lf 891794094777827348) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3506557) (lf 134152364916786) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597689991) (lf 783705503086870544) (lf 14764703824) (lf 9597689991)) (node (lf 1433647) (lf 9150539916047970631720) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 7231754255613330292744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020102025499227619420) (lf 7231925407792333471780) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731956871) (lf 8855337954478412857360) (lf 9731956871) (lf 9731956871)) (node (lf 8120639529) (lf 900819989354315830) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 990866691792273416) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 7748515307749944885286) (lf 3359007) (lf 3359007))) (node (node (lf 12282159251) (lf 927851479636181016) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 8117477196528920117260) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 990899676335603760) (lf 3277139) (lf 3277139))) (node (node (lf 15369314469) (lf 15033008156) (lf 15369314469) (lf 15369314469)) (node (lf 1071978770998051014) (lf 81370236190740) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 8707664924895688933396) (lf 16443662515) (lf 16443662515)) (node (lf 123156242235408) (lf 909828285167910968) (lf 123156242235408) (lf 123156242235408))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 891820483728162884) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 7379481348182792060968) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026200147) (lf 882798991828877354) (lf 63228026200147) (lf 63228026200147)) (node (lf 1117027414004498644) (lf 8707773011286746021908) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79791760605869320014209028) (lf 123154966216720) (lf 1099008059235991656) (lf 79791760605869320014209028)) (node (lf 1369121227842846736) (lf 95662612365358) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510733373595) (lf 738665111048454152) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 108862657576996) (lf 1958111) (lf 1958111))) (node (node (lf 44533509529617) (lf 123154967003152) (lf 44533509529617) (lf 44533509529617)) (node (lf 565315) (lf 954873077803057210) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 7453223273088327909388) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 1098969576328986662) (lf 3178801) (lf 3178801))) (node (node (lf 119857170497674) (lf 131956428636184) (lf 119857170497674) (lf 119857170497674)) (node (lf 50033081294923) (lf 131956428636236) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 7305649324896429572116) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178861) (lf 14093533232) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1089541) (lf 123158725419080) (lf 134153572876356) (lf 1089541)) (node (lf 57728185999369) (lf 92364077482024) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056162730178) (lf 891820484734795844) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781943) (lf 9003074038853966594068) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033271307) (lf 7379481334988652527632) (lf 5033271307) (lf 5033271307)) (node (lf 3422855189) (lf 963865983540887598) (lf 3422855189) (lf 3422855189)) (node (lf 68725718605853) (lf 9127198728) (lf 68725718605853) (lf 68725718605853)) (node (lf 3252619) (lf 120957285662756) (lf 3252619) (lf 3252619))) (node (node (lf 5570453523) (lf 92362869375000) (lf 5570453523) (lf 5570453523)) (node (lf 117111478853765) (lf 123159932780602) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 882782497342357516) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 11409162282) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 900815587817930780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928820162635) (lf 123159530405972) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911055) (lf 9002758786880050085908) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 882803390479368242) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 123159530725460) (lf 1062958370959196230) (lf 13221601413)) (node (lf 1053937981793255562) (lf 900812292772921384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206611) (lf 1062964968028889170) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477880) (lf 9002776810074652622884) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9887580933094851559428) (lf 900799095143612432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 1080959576402952238) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 882780300735184904) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 91266444820518) (lf 3522833) (lf 3522833))) (node (node (lf 1946329093) (lf 100060658843672) (lf 1946329093) (lf 1946329093)) (node (lf 118211393167559) (lf 1008919579651063880) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 828739304229896204) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 1062947375842476080) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 5100748828) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 9127583752) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663541484) (lf 9932505108) (lf 140753663541484) (lf 140753663541484)) (node (lf 3408255) (lf 9003074055346641010738) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208351879) (lf 79169937670160) (lf 1062970465587003472) (lf 11208351879)) (node (lf 61026049810471) (lf 1008926174573445160) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 630578721601978376) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056887) (lf 97867541135396) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 981863889644388368) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 1080963973643862070) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 6051198665889813790732) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 9002893904764476096550) (lf 3490079) (lf 3490079))) (node (node (lf 14429905047) (lf 109959484866584) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874311) (lf 963883575726948428) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 990868890010124300) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 909835981346619440) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 123159127375900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523156041) (lf 945837291984273428) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 7305793440084505690132) (lf 16846315699) (lf 16846315699)) (node (lf 10939367448) (lf 8707773031077955321912) (lf 10939367448) (lf 10939367448))))) (node (node (node (node (lf 1335429) (lf 123156980588590) (lf 111063828348996) (lf 1335429)) (node (lf 31338833174537) (lf 1008901985317273640) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020455122562727954) (lf 111057050353712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 81370840432660) (lf 8121147507) (lf 8121147507))) (node (node (lf 92918464454789) (lf 756683906128085008) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466419) (lf 123156979728430) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 8707601867903835865096) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 111061680865316) (lf 8658034801) (lf 8658034801))) (node (node (lf 79724190736521) (lf 92361661317144) (lf 79724190736521) (lf 79724190736521)) (node (lf 1614019) (lf 1117002666804314170) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 93465468076074) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875818004) (lf 131949717749784) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233316286277107722) (lf 131949717749836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175177957) (lf 90169885884436) (lf 16175177957) (lf 16175177957)) (node (lf 3342701) (lf 852016) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630585349) (lf 109959484866627) (lf 9003074065242245660740) (lf 4630585349)) (node (lf 101716168319113) (lf 123156577075240) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 107759119622212) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 7231871364596804927524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 1008901983706660880) (lf 10403029131) (lf 10403029131)) (node (lf 7852204069) (lf 95665833738286) (lf 7852204069) (lf 7852204069)) (node (lf 68725718491165) (lf 1098953083654111240) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 990882084955062308) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 123156576927768) (lf 14161191059) (lf 14161191059)) (node (lf 954873085387358340) (lf 15033401402) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 990868890009862156) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 945849387216158762) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 981880382318559260) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 1080987070233444438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7453250299084138692628) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 9002902918560800620594) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7231862348606289805445) (lf 123159665205334) (lf 111057654382666) (lf 7231862348606289805445)) (node (lf 1400973) (lf 123156577222696) (lf 1400973) (lf 1400973)) (node (lf 134704470319253) (lf 15838576735) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 891802890870849572) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940485) (lf 123154966462480) (lf 9731940485) (lf 9731940485)) (node (lf 1107986675685179542) (lf 123157516599350) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1153045214564941984) (lf 9127460872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 7231952430489609371686) (lf 3490073) (lf 3490073))) (node (node (lf 14228299922) (lf 100063880069144) (lf 14228299922) (lf 14228299922)) (node (lf 118210990497927) (lf 1008923977697640520) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820840) (lf 882782498147827724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178833) (lf 101160438923312) (lf 3178833) (lf 3178833))) (node (node (lf 417827) (lf 8321974300) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 882782499154460684) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181843692) (lf 1098959680723877908) (lf 17181843692) (lf 17181843692)) (node (lf 89619861536784) (lf 107764488110136) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 13356032135) (lf 1080943082922508304) (lf 1099008059235991632) (lf 13356032135)) (node (lf 131403384971431) (lf 9150666016837537234984) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 7231790284410349322248) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007727) (lf 828752496758816804) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 79173159321616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924883483) (lf 1008922876978036790) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892515) (lf 7305577262904345001996) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 909818389563260966) (lf 3260709) (lf 3260709))) (node (node (lf 10330320810210796666888) (lf 131948912148504) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 44535120437257) (lf 963886874261880908) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 120955675049996) (lf 16040943787) (lf 16040943787)) (node (lf 3277149) (lf 1098987168514752560) (lf 3277149) (lf 3277149))) (node (node (lf 127005338443943) (lf 1117009263874179100) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523123217) (lf 90164181729316) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867123) (lf 8117450179329202356244) (lf 68727597867123) (lf 68727597867123)) (node (lf 95668450738204) (lf 101162049732664) (lf 95668450738204) (lf 95668450738204))))) (node (node (node (node (lf 1335431) (lf 95668451377198) (lf 13153992772) (lf 1335431)) (node (lf 26940786647049) (lf 7379517376979811090472) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211795902611) (lf 120952655151152) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 120956211920916) (lf 7986667575) (lf 7986667575))) (node (node (lf 756683911430455428) (lf 7822176171160722800656) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100067571941522) (lf 900815588086579246) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675162) (lf 747672310303211528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952545) (lf 9002920925262728740900) (lf 17248952545) (lf 17248952545))) (node (node (lf 87970662170764) (lf 109955994845208) (lf 87970662170764) (lf 87970662170764)) (node (lf 1613893) (lf 15033008186) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901)) (node (lf 3408183) (lf 9002839863767970807850) (lf 3408183) (lf 3408183))) (node (node (lf 270363) (lf 954855485616750620) (lf 270363) (lf 270363)) (node (lf 129207314768011) (lf 1008926177123582030) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 747678905225494548) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 1062970465587003440) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 15033720908) (lf 13288210502) (lf 2483200005)) (node (lf 101166412497032) (lf 900812289551695912) (lf 101166412497032) (lf 101166412497032)) (node (lf 64327135158341) (lf 1062958370959122502) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 8707610890496253411364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624270987) (lf 7379517363785671557136) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460663029780) (lf 9150548926545760272430) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14832845012) (lf 9002812823478508863496) (lf 14832845012) (lf 14832845012)) (node (lf 3293449) (lf 9003074047650059616292) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 819750793317302296) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 927851479636213832) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 97865930522636) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162439) (lf 1062942977796407338) (lf 3162439) (lf 3162439))) (node (node (lf 999887088542466190) (lf 95665833492508) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132727140421) (lf 1080987070501879898) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722499121) (lf 9002776801278559600660) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391869) (lf 1062947375842721842) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4764803079) (lf 136354475565176) (lf 129755928952906) (lf 4764803079)) (node (lf 1941669) (lf 1008919577503580200) (lf 1941669) (lf 1941669)) (node (lf 134704470204565) (lf 129749620686943) (lf 134704470204565) (lf 134704470204565)) (node (lf 138004951548122) (lf 990882084149395492) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 3154255887) (lf 900799095412162576) (lf 3154255887) (lf 3154255887)) (node (lf 3825655833) (lf 8043681236124437119030) (lf 3825655833) (lf 3825655833)) (node (lf 876647) (lf 120955406614536) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 8707691956389057855526) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 15032860696) (lf 1237015) (lf 1237015)) (node (lf 7896134315035445444742) (lf 8855419050058031251528) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 8707745985290935238668) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293521) (lf 1098979471933243440) (lf 3293521) (lf 3293521))) (node (node (lf 1466531) (lf 1117002666804314140) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 14966423564) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7453286327881157722132) (lf 7718199347) (lf 7718199347)) (node (lf 89619861815312) (lf 891813886658396216) (lf 89619861815312) (lf 89619861815312)))) (node (node (node (lf 22541666230281) (lf 783705503086903312) (lf 14764802140) (lf 22541666230281)) (node (lf 130853629149350) (lf 819750794793762862) (lf 130853629149350) (lf 130853629149350)) (node (lf 1108007568553951382) (lf 8707529810309797806088) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138689183988937637950) (lf 7453367401470543560740) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 26939175854089) (lf 9150539902853831098384) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751532957843482) (lf 1008926175512969270) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 666609717644263436) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 91266445082662) (lf 3211559) (lf 3211559))) (node (node (lf 10330428900450345582600) (lf 1080977167783411736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 110514274869385) (lf 1117009263874179148) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 8707854071681992327180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195235) (lf 111057654333488) (lf 3195235) (lf 3195235))) (node (node (lf 8486322024707362447522) (lf 123159932780572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843418129) (lf 945846088077295652) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131093) (lf 7453376399873705295892) (lf 8121131093) (lf 8121131093)) (node (lf 15033720860) (lf 945857083797553208) (lf 15033720860) (lf 15033720860)))))) (node (node (node (node (node (lf 90119) (lf 123156577935400) (lf 8707854095871248138296) (lf 90119)) (node (lf 26940786663461) (lf 131949717749788) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540220432) (lf 882796792805621798) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1117027414004498644) (lf 9002902902068126203924) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79791760605864921497911300) (lf 927820693310242832) (lf 134156257230956) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 9150404811357684154414) (lf 62125695688745) (lf 62125695688745)) (node (lf 104576584825608357357895706) (lf 6789140484234552836104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 8707745998485074772004) (lf 2056439) (lf 2056439))) (node (node (lf 44533509398541) (lf 8855419019271705673744) (lf 44533509398541) (lf 44533509398541)) (node (lf 2105529) (lf 9150666024534118629430) (lf 2105529) (lf 2105529)) (node (lf 7852597349) (lf 6567779557548658819084) (lf 7852597349) (lf 7852597349)) (node (lf 3440943) (lf 129753513033766) (lf 3440943) (lf 3440943))) (node (node (lf 85232590957988797898440714) (lf 123159932780568) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 13490503816) (lf 123159932780620) (lf 13490503816) (lf 13490503816)) (node (lf 110016824881924623630630988) (lf 738671705970737172) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3228009) (lf 6979977264) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1335443) (lf 109962102145096) (lf 120959433146436) (lf 1335443)) (node (lf 31339370061833) (lf 9150404808059149271080) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410953375891) (lf 990889780932476978) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 9003001981259928535060) (lf 16577880279) (lf 16577880279))) (node (node (lf 900812294115631236) (lf 756683910557270032) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825623077) (lf 900815591307804718) (lf 3825623077) (lf 3825623077)) (node (lf 51133398294557) (lf 828737101985349640) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195139) (lf 1098968476817162276) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 8321728536) (lf 1812111379) (lf 1812111379)) (node (lf 97926681115941660810297348) (lf 123159530078266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 765688909446594572) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 909820588586516522) (lf 3440955) (lf 3440955))) (node (node (lf 188431) (lf 92367298560028) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 1008926177526235220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 91269397528596) (lf 16175194287) (lf 16175194287)) (node (lf 3252619) (lf 101167015591986) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 123159128334414) (lf 13288407110) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 1008916278968647720) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 778320) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477940) (lf 765702101975515172) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1155085) (lf 8855256889685120040976) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 1117015864568119342) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 7305793433487435923464) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 91264834207782) (lf 3375377) (lf 3375377))) (node (node (lf 46731190542357) (lf 1116988373152940056) (lf 46731190542357) (lf 46731190542357)) (node (lf 98530627489893313900199942) (lf 1080973869248512072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 828739302619283468) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490121) (lf 97861903990832) (lf 3490121) (lf 3490121))) (node (node (lf 1319057) (lf 1080963973643681820) (lf 1319057) (lf 1319057)) (node (lf 59928820162573) (lf 136354475245688) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279995991730552880) (lf 909808493555744788) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3539325) (lf 990889781536456754) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134560903) (lf 819734300642705424) (lf 852048) (lf 10134560903)) (node (lf 26941189349415) (lf 954855488301465640) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269653250196) (lf 7453115184498247565320) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020102025499227553884) (lf 7305712384087305895972) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 11745239183) (lf 9150485859658302554128) (lf 11745239183) (lf 11745239183)) (node (lf 8120639513) (lf 954863182198439990) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 1062924286098735112) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 107763280150566) (lf 3408159) (lf 3408159))) (node (node (lf 14429642899) (lf 123158724673560) (lf 14429642899) (lf 14429642899)) (node (lf 44535120453701) (lf 1080973870054113352) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 909804097522712588) (lf 7449960491) (lf 7449960491)) (node (lf 3342675) (lf 107759119401008) (lf 3342675) (lf 3342675))) (node (node (lf 1026913085091496068) (lf 131948912148508) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 999912930287337614) (lf 828743701672427540) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 828743700665794580) (lf 16577880275) (lf 16577880275)) (node (lf 1116982327450206224) (lf 111063023042616) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 1106053) (lf 95668450836526) (lf 108864805060676) (lf 1106053)) (node (lf 31339370061863) (lf 783718699239850024) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033483997203) (lf 11409285162) (lf 50033483997203) (lf 50033483997203)) (node (lf 134706416615636) (lf 9002920916466635718676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 92918464454791) (lf 1080943082922541072) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369155862660497448) (lf 954858784151781422) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 138003542139035) (lf 90169080578056) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058960071049438) (lf 8707755005684329529380) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 82208726765350394861289480) (lf 9150666003643397701648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 581699) (lf 981894675969933370) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 738667310071709708) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 9003074048749571244070) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 136354475212824) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385855918146) (lf 136354475212876) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788191944845590604) (lf 7453223277486374420500) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195245) (lf 990907372917112880) (lf 3195245) (lf 3195245)))) (node (node (node (lf 872488965) (lf 123158725681224) (lf 8707854102468317904964) (lf 872488965)) (node (lf 101716168335525) (lf 954855485616898088) (lf 101716168335525) (lf 101716168335525)) (node (lf 8929188018558074372242) (lf 909834883244310596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 747687701318516772) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033385995) (lf 783705505100316688) (lf 5033385995) (lf 5033385995)) (node (lf 7852154917) (lf 123156979875886) (lf 7852154917) (lf 7852154917)) (node (lf 68725718556749) (lf 990866690986606600) (lf 68725718556749) (lf 68725718556749)) (node (lf 3285391) (lf 11006705700) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 900812289282998296) (lf 10134659219) (lf 10134659219)) (node (lf 125907571875973) (lf 1080983764853276730) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 909804095509233676) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 990885382684540970) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 95662612267036) (lf 1319067) (lf 1319067)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 765693303735009300) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 8707746006181656166450) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 123159530987604) (lf 1098987168515031110) (lf 11074183301)) (node (lf 1400997) (lf 927833887450169384) (lf 1400997) (lf 1400997)) (node (lf 121510330785941) (lf 14764728412) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461496) (lf 801730896981262372) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 9887797105876965343236) (lf 79169937948688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828762948696850582) (lf 1116988373421981742) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827023) (lf 891787498379329544) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 1062940778772693030) (lf 3375385) (lf 3375385))) (node (node (lf 5704491029) (lf 123157516566552) (lf 5704491029) (lf 5704491029)) (node (lf 127007486189767) (lf 1008922878185996360) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 8707691942095406694412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 1098976173398310960) (lf 3359055) (lf 3359055))) (node (node (lf 303139) (lf 116553870163996) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 1062924286098661384) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175186156) (lf 990873288056373268) (lf 16175186156) (lf 16175186156)) (node (lf 3441023) (lf 7305793459875714990136) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 954842291477086224) (lf 1098999263142838352) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1080987067146436648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12617996332616565440534) (lf 6051198663690790535176) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1056879) (lf 801730900605157412) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 123154966609936) (lf 11745222791) (lf 11745222791)) (node (lf 136901614297257) (lf 1116992771199696950) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 666609713886167052) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 7453376409769309945894) (lf 3178789) (lf 3178789))) (node (node (lf 963870385950048390) (lf 113254932774936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453641) (lf 981897974504865868) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 76972793921548) (lf 15906726091) (lf 15906726091)) (node (lf 3178845) (lf 13288128560) (lf 3178845) (lf 3178845))) (node (node (lf 88859811120682653817520134) (lf 1080977167783411740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434573) (lf 9932890132) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 7453367392674450538516) (lf 16309182643) (lf 16309182643)) (node (lf 13086851096) (lf 945857082321141816) (lf 13086851096) (lf 13086851096))))) (node (node (node (node (lf 1597573) (lf 1080959575597105187) (lf 8117477227315245695044) (lf 1597573)) (node (lf 57728185999399) (lf 8855220874082240544808) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222074355730) (lf 115455096930352) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 1062930883168305172) (lf 8121147495) (lf 8121147495))) (node (node (lf 110510650499205) (lf 7379454313390888255504) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959873587) (lf 1080959575597203502) (lf 3959873587) (lf 3959873587)) (node (lf 138003407790235) (lf 9002749773083725561864) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018097) (lf 8117477209723059650596) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520417976457) (lf 95660598853656) (lf 88520417976457) (lf 88520417976457)) (node (lf 1630403) (lf 109959484866618) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 6789149493632830849036) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 1062942977795948586) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 783718697226534940) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291233317385788735498) (lf 136347764326476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957302051044) (lf 738671709728833556) (lf 131957302051044) (lf 131957302051044)) (node (lf 3285391) (lf 15838576688) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 116561319460940) (lf 909835981749305414) (lf 1409392645)) (node (lf 101166412513444) (lf 1080956277062320168) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995625029) (lf 1062957271447494724) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 747687703466000420) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11476770955) (lf 8855220860888101011472) (lf 11476770955) (lf 11476770955)) (node (lf 7852204053) (lf 1008919577906233390) (lf 7852204053) (lf 7852204053)) (node (lf 12839492372788973043788) (lf 97865662087176) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3383707) (lf 8707854084876131860516) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 1080956277062172696) (lf 12013723795) (lf 12013723795)) (node (lf 1026930679425286276) (lf 1117024657037197370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 76972793659404) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 11409358890) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 123156979630108) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 1117015867252473942) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946281) (lf 93468420816916) (lf 62129856946281) (lf 62129856946281)) (node (lf 3187075) (lf 11946033202) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 123159933378650) (lf 1062960569982255178) (lf 1105927)) (node (lf 1941675) (lf 1080956277062467624) (lf 1941675) (lf 1941675)) (node (lf 134705007206597) (lf 15839518828) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 909817289648767012) (lf 8255135803) (lf 8255135803))) (node (node (lf 79174300680324) (lf 1080943082922786832) (lf 79174300680324) (lf 79174300680324)) (node (lf 1107986125593821334) (lf 1080963973643714614) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668512) (lf 990866690986868744) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522841) (lf 828753596270444582) (lf 3522841) (lf 3522841))) (node (node (lf 116558232961156) (lf 109955995090968) (lf 116558232961156) (lf 116558232961156)) (node (lf 127008023109831) (lf 8855401035659521736776) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 107761535320076) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211601) (lf 12348489776) (lf 3211601) (lf 3211601))) (node (node (lf 1351843) (lf 109956263641116) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 909804096918732812) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 6789203541226405904404) (lf 1990771) (lf 1990771)) (node (lf 89619861569552) (lf 8117450199120411656248) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 1122313) (lf 1116971880478343184) (lf 14093713490) (lf 1122313)) (node (lf 131403384971407) (lf 1080956277868068904) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 7305577260705321746440) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007711) (lf 101166076067876) (lf 1007711) (lf 1007711))) (node (node (lf 1187857) (lf 1008919575892967440) (lf 1187857) (lf 1187857)) (node (lf 11584834533905444192282) (lf 8855392018564662329398) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990891) (lf 7453151215494289850380) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8707773021182350671910) (lf 3309861) (lf 3309861))) (node (node (lf 10330428900450345598996) (lf 136347495530520) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 57729259970569) (lf 981901273039798348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 9396092940) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 111056043720752) (lf 3318163) (lf 3318163))) (node (node (lf 100616656707719) (lf 116556554731548) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 90166329212964) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131123) (lf 882786897804951572) (lf 8121131123) (lf 8121131123)) (node (lf 13086851100) (lf 1062950674377605176) (lf 13086851100) (lf 13086851100))))) (node (node (node (node (lf 1597575) (lf 954870335600754742) (lf 990899676335702084) (lf 1597575)) (node (lf 57727649128485) (lf 819747496258879528) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361361107) (lf 6979838000) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 9932963860) (lf 16712130803) (lf 16712130803))) (node (node (lf 900799099506311300) (lf 7895963147455695224848) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133053122240674) (lf 8043681231726390607918) (lf 133053122240674) (lf 133053122240674)) (node (lf 9224371956933029609626) (lf 91268592222216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 11006509092) (lf 2105585) (lf 2105585))) (node (node (lf 87970662170760) (lf 5100503064) (lf 87970662170760) (lf 87970662170760)) (node (lf 46734412161093) (lf 131948912148538) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 747674510937079820) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 7453367404769078444074) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 963862685005709340) (lf 270359) (lf 270359)) (node (lf 1053962173398212802) (lf 1080987069696573518) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 6567788569145960087572) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 129749620686896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 15033983052) (lf 990900775847329862) (lf 4630683653)) (node (lf 1400875) (lf 7600959370658021179432) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 13556768842) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 765702099828031524) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476885643) (lf 819734302119346192) (lf 11476885643) (lf 11476885643)) (node (lf 93694038668630720082395158) (lf 963865986091106350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034196180) (lf 7231952413996934955016) (lf 15034196180) (lf 15034196180)) (node (lf 3178765) (lf 93469628776486) (lf 3178765) (lf 3178765))) (node (node (lf 14161436819) (lf 95661404307480) (lf 14161436819) (lf 14161436819)) (node (lf 47834058006599) (lf 954873077803089992) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243881) (lf 801717706465624076) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211591) (lf 1098971775352242218) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 900819985864507420) (lf 1318945) (lf 1318945)) (node (lf 59928820162629) (lf 1117015867520909402) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454063665) (lf 801722100888240148) (lf 62129454063665) (lf 62129454063665)) (node (lf 3416479) (lf 1098976173398556722) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 15033720956) (lf 8707854105766852788298) (lf 2617368583)) (node (lf 15906152589) (lf 8855364989270316662824) (lf 15906152589) (lf 15906152589)) (node (lf 1098999269653364932) (lf 5460866824533992112136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329366109) (lf 90166933192740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5301739535) (lf 7822320286348798918672) (lf 5301739535) (lf 5301739535)) (node (lf 8120639543) (lf 1008916279908171830) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 9127657480) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 9002839861568947552294) (lf 3440925) (lf 3440925))) (node (node (lf 3691192343) (lf 131948912001048) (lf 3691192343) (lf 3691192343)) (node (lf 8486430125394151096454) (lf 1080987069293920328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 108861046964236) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 909834881834975280) (lf 3162451) (lf 3162451))) (node (node (lf 1351717) (lf 109959484866588) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 76972794044428) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 801722102901522452) (lf 16577896691) (lf 16577896691)) (node (lf 89619861962768) (lf 108863999754296) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 40133852274697) (lf 819734300642738192) (lf 129757136912476) (lf 40133852274697)) (node (lf 130853629149326) (lf 7822239238048180518958) (lf 130853629149326) (lf 130853629149326)) (node (lf 1108007568553853078) (lf 9002677715489687502856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105595) (lf 882795692287361060) (lf 2105595) (lf 2105595))) (node (node (lf 18143082815497) (lf 954842294161932304) (lf 18143082815497) (lf 18143082815497)) (node (lf 516155) (lf 8855419040162426601526) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8707529812508821061644) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 1062940778772955174) (lf 3227943) (lf 3227943))) (node (node (lf 1946378259) (lf 123159530078232) (lf 1946378259) (lf 1946378259)) (node (lf 13490503876) (lf 116556554731596) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 1062926485121990668) (lf 1941613) (lf 1941613)) (node (lf 3228003) (lf 1062960569982206000) (lf 3228003) (lf 3228003))) (node (node (lf 8486285992611741450374) (lf 131956428636188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843385361) (lf 11006631972) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389566549) (lf 891794095449096212) (lf 8389566549) (lf 8389566549)) (node (lf 15032934428) (lf 120958627840056) (lf 15032934428) (lf 15032934428)))))))
set_option maxRecDepth 524288 in
private def p29413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139c27283a31fe20e241de8b3f08be119c20584930832050c5a086a500ae017438046a5863a078488490050d66330c1bb86fb0e621a9439e838907a21ccc35486b909d6139485c8fdf0d6e0d840b080750112086476c46b783c2330c27584e5185630a47ef846f06c20f7c3b4807300ea1adc0de8ed90d9e06fc10c8177011104ae884900521d61acc0f08cc306ee1bec39986a90d721cc4352875f063a441c241848902563fec6f485d9082a00247f88389221a0f041df8d492006012c06b851d01ee39dc1128086a21b2cfc25c8b44a20f1acc27584e7074943ce08185b9080943ae2248443087a37a47ff8ffb026a43ca37dc50309d6139c1938443087a441c1d246b383c2330c88490050a06008405c8d49005e44447ea830d06ee1acc87583270df643cc7ff46b383c2330c05c8d49005e140c39c86b30dee4434801851d1cee4486112909ca21b1cd435686c103c2330c05c8d4901524432888c1e1198602e46a4802f0152140c291851b1cee400c112909d0de61ab4360910da1fa3fc2885c65f079e163a87ec02f078e040c06750f58d5a1e442c5474984c2400a37dc3cb0762442a0f0c74920061bec28d8fd503c243d47f380b921f735241e08ff0a1eb1d2480186fb0a363f541d48ff0a1e713ac2748435087a43f237dc7492006146c7ea851d1cee1bec0f09109200a140c87d911121d543c610f909c8e93078428190f51cee148c7ea910d0e923f9c06180b91e36352401d90f0a1d70c34190843521d51d262b181e121ea39dc2918fd5221a442480285031fe20dcc2dc858b061a02a4010850309d613a43c687910d4a1ab43a48735072a0c842418435087a43ca88ec4e322371e343db877aa20b44141578fa6a1eb07842bf910903be43d429241e1a21240140f0911b223a39da88fc5630b15447627684eb05720abc6f48fa7008a04cc015511b83c2442480284ed09d614740239003005643bc2918fd50a3a400c28190b5079a00ec88d87350d5a1e442c58565049e3c6a88dc30d21ce0ca46f4843d026a3fea889c5650b151c061b08fde83c3078438085231faa00ec85ac25b1a911c060f08e770072352438082551e351c060f08e7700d23b6410686fb200607440358fdf0a4e015c7ab8267216a1d9237dc51d0a3639dc0208fd483c31bec0f08e770e023c6c88982511a91444e37d80691db2444c7ea81e11cee1474801806b1fbe0da4293830f00ae006c28183cd064a1cc4352873d06920f4428e9003079a0744884900509d6139c88d856307463f9a88dc503064a1cc4352877b09c6176c87f8fa68e031bec0348ed922263f540f08e770a3a400c0358fdf06d2074418785030aca096c3805119864a163c88bc735222b1e9c3c847019a920f3405583250e621a943809115048907860348ed903a2140c0f0511383a2140c2918e7703c308340f046fb80d63f7c02b801b22263f5437d910f8a4639da37dc05700d63f7c37786a50df601a476c81d10a4e08340f6910f1e3644561338f56a2271bdc35987390dde1a9439e8527061e4424802850309d613a41b4834b064e11a421a843d085e3fea887c4e709da01ac7ef852700d23b6437786a50df6015c0e8820d03da099412651098a32400c88485211cee147c7ea80410a06443a87bd0f70e01444639c86b30dee443e84e821f1ead44361d983cd22173f9c05c8d48a2131bdc35987390a4239dc28f8fd500820c34281910b22120c92885c51f21f63f52884c3bf1fe1441e7ff84891ff5441627684e9057237a409982a2a2070abc80251018c5e05b416950ff89da13a415150fd9ff6122421850fb9fe20dcc80050f98e9243de3db8730a1e340042918fd521e20dcc7f850f18a3a400c2b285231faa0c3480083250e6a1ab43c890f0a1eb13a401180210a3e148c8028e77055e0a8c7d350f388623fea878c58b21df16ec7ab50ed8032004404f50eb861a439c6f490e9804200440a950e78a2600fc2248328a1cb17b415150e38c5e05b423e412b890612247fd83130bb204ac20a50e18e921edc35f50df809a0cda86ec1610c3205ec31f90db8daa1de43d950d98b4a174286bc1b303620a0434582d4a1ab169c140415b8602057c30d82c30c7e055638d87cb0f51029e0ad801302a90296053800f0149434e26484d68b230c64869458d8b22136c2c645d5a19a05422e7c5cf0d061752869c57b01860e8a868c5010b66178434750cf89ba155a866c131025e06f285fd0bf0df5432e2d883e8a193133c1f447458eee1d12863c7b70e914316352873ca187075c0f34005800a000429481eca1831cf485fc7b70f0542ce18a90b29c8b15942b18e44a17b1edc38050bb8e7e1d2a3b2c0050006159412246af8d5e1d9285cc527069142de35487848e7f1aa439f50b5a16207b237ec7b90df942ce28f845d067542c637e87b90e0542be3db86fa8d971e7c36550ad82ce05ac01550ab82d2059401550a9899603a4072802b0842127424d85770745429e03a8200a14b1c8c3e587baa14704cc15050a1811e02540154611849209fa305c61109d2182a84fc5bf0b7a402284ec1cf03c1426684c9095168a426e1f98b70a1332e345af909787f60fb447b509587f20fbc5a6509380da01c40de5091809a0cea847c04b02b1317e8478c5f005e00cc6764c5fa11e31bc01c8c5ea11f00c401b803d18c1) (ReplayFast.packedGroup 6 0x1c6e3e5871a8f031e5c3d247758f2e1dd20c3c7a7030d1dce3d387728eb31e9c3ac474d8f4e1d32388c7a70e211b063d386c08eaf1ee43ab470f8f721c3a375c7b70dd51a8e3db86a28ebf1edc3af467d8f9a19f23bfc7d10cf91df63e7867c8ef71f2433e44e38efe138a376c77d09c51bae3bd84e28dd31e0427141ad8dda06b2372c6eb03591b6637481ac8d631b940d641878db2061a006c6b100191aae355800c8d4f1a9c00646a38d4600328d3c05108b2468217bc2ff05ed0bee17f82fa85fb0bfc17e446f898a11ba238c4c508e10f6e26383daa1370fe484d439186220e421cac31107290e3e188838e882b0c4c20a5187862a461a8bcc31522f1135e26484d6a34b072c8aa516783b2459a848c315212145be18a916ea2e3076c8b8516d863645b2893c537224d44e60e39138a2230c6488844338bde10ca875c31921d5439e18690e6a1cb0774872484385fe210a884c31922111ae618786b88f230c543c850df862a437a8d1c31921210ce618a8338866f0c5419b44998996126219ac3150669468618a833a86670c5419943a786320e9a1d0c31907410e7e18c839ea147077485143e7899e0f9a1f2c4cf07c90fae26783ea885b0c6c216420183b208020fec1d903f9080e0ec8202853b077414e41fb83b207ea1b0c31706c11206266848088ff133423f447d899a11f2152c1dd05490a7e0ee829e85470774151424d83b609321b1c31706c50d7e18b835e86b70c5c1ad435d862e0d721d1c31907450e9618c83a488630c6c2184479899a11e223dc4cd08f5128626584a0893b132c24e449b8996126a24fc4cb093d134e26484d289a3132426844d5899213528c1c3172305467e290912ea293075c8a450e3899a438a150c1dd054142ce02890b2a33b01148b48150a337169c2e95199838e0c22369c7af0da5465e0fd82010a6209fa8cad0a70709464e09a8158a323169c13f518f84f603bc073809c8dcf1b9c0d6518d807e0c9a8c5c4f10c111c7e3d7871e9ddb01b40de41e783f607f400784e503cd36966d28eeca31314d432451878a360cea8c2c06900ea0e128c1c0750a6e0d8a8c0c0ef01d600aa193c30d064d45fe8bf8441087a37ca8bfce1b08924092217c31b085d3b9677384491b4d36968bf8da508923b928bfc441087a368286ac0e721a945f60c08194a2f7038c0de46e38e5e1b8a8bcc049067145de2d185a10a011eb63d787aca2eb01a4781c045013910be2f7842e9ddb36b4781843f1dd93e467b58dd5087e3e42217c13f085d45ce50084b1171d45c618c857b0a0145be029833aa2db04d4218516b802e007c04e5169803602728b3c0690401459629a85310d1d458e18d842ea2c31e2435ec7770d79457e06e8270a2bb1a442fd8664a2b709f42d7c5af0b561402191c30d0645091e0e980ab048d135e34e84d6a2b30ddc1b59046a2af35240b88cfaa2ab1a841844d659aca45546ac83b31af945566b29155076235728aac3b71acb35a46b283c91aa5454e8a98ca7020634aa8a9c1070216318a8a8c04f02a1453e343867f0c9945361dc83b5205d452e01d850f06511ce63bb8738a293148c02981e6a28f148430451458a3218228a1c4ef09e219728a0c4e709d21972853c537214d44fe0a78194a27b1674181828901ba09ba89dc7bd0f7e1e6a89cc0e7023944de18683bf0a1e0c9289ac0ab21f944ce18b84cf099a0d8a886c1c9221944b6350912ca26302c4122512f83ae013c0f3512d8992072c26b5035a25a14542889034a25b3a1c2868e88886704fc21942c186020b02356c6ad0e6544ae01a8324a2530c5c03780f306c5449e16290a6a24b40741e49064a24700ac855829b05a5446e80e83cd1ad5444605c83a08e0b1f2c38246dd8f7e1b72887c1c7221b039c08f41ff83b207fa884c0b90745429e0ec90a6a20f3e241d98f76a20b1a6c1768308a1e7441481190f32025441688283b5076635c2882d057079a3582090c1c7024143ce1dd83b31aa943be2ce82870b8d432e26780f3219543ae05c83a487d30c5c14083e900ea0d8a802d00520460f2c6b8500587920f3c6aa4ffb9ada41b41e6901e9857071c08f4c29860207ac2ce8271034e0b0a421c657030a0bea3c8c051066d0a862f7813f05411e160738767838e046239ec4e32236163a35cc52d00c60d2a35bd09d0d6b021c359c6f10d5b1ee435c46a98b4e1742095c12b2001193e09981e08c97072435090d2825704ac73b9109220a40120f0c04b02a104ae0f08cc30d6e04aa26fc64f0d02192a095c51d2006442480281e11986148c7ea837709be04ac7f383b30ac60c4428183250e661aa43c287350d5a1e4487785030aba17ec2c344df806a00cc8878fd482571acc884900509d6139c095830d06263f547fd851b20060e942448fff1fe2197c1e1884282571acc0f08cc30a0613ac273812b1faa148c28d8e77200608941d1873d1a92013484e86f90d6a1d9c7f885b903c2330c1bc84eb09ce1acc1d284832212401428184ed0de21bcc35486ad0f0a1e442ab855d09ba137c29385291fbe3b6403a802b0246162c1e18fff09123fec20a85f90b111cf61e88225213a1bc435487571fe21c061bc83c721e51bee88a86f282571acc27584e702560e9235bc22b1ead1a963b487cb0d9d04ae0958fff2212401487586b303c2330c1bb831d09d6)) (q (ReplayFast.packedGroup 6 0x80a969c57b01860932968c3ad0b154b3e8f58556a59b1594375512f845e44ba3a1c6af0e851ace359909ca597425c5a683f111c54b2629b807504054b1e2b790eaa2f30df48bc52c5813e4b0e00c80d6868b149c1a252c1891243aa95fc06b06c14af6058856907294ae628f92b8a5771c8436a8176a573115c84852b78ade165a95ac049066d4ace88a8588a56314142dd858aa55f179414f52ad81560342955c45b014d4aa636086f2a54f43241b152a58bc6183a1a5c3710a4e01741a552a38a3e45e2950c5dd025a104a94fc04923414a76023929b8a42430a94cc06903f54a5e17f86550ef547768ee909c9b67010401e8db2a52b076c0ec827c8b9b1a5c2e651ed8bda47b2949c6550ccd4a466f38ff9057239d2308c02b230218420cbc0cb0386065a947c51f21bd4a3613f8281049607d428046378c3218da945d0d303664322944c5710b2d4a1e0da84a0a3df03848f751c5a1920fac1cc91c4a50b1a0434585cca50718640b08470a503011c015527f81c60394015527d8302195417d527b8396134a93cc69921a549de0e3926985e249a23e3c4b50f8d49d6392867ca4e712d452a52718b0a24c2937cf9f19ce087475c526d8442397a935c517064d49a634d8308977711fc5dd5267a4ce49a473c821d1eb149a611582251ca1499e6538cc5043e321a161c2e102be186c1615265889a1282931c54b14f1417e0b68480a02f186431d413d9aca1e9c80b83cd20bd04e609e81390379498651b8a7705fa268a92fc41908f149765e1890b07ee2e82079c5b101e60faa30ec37d0471058e0b1861ca4b70df411e5211a4220c9292cc09b023d495e5e19095171d47e64858bc307fa2e3a36dc1c30d26032c8fc41f981de07e414046cb8d96044207ec41908f903ee0c082ff038603f40c980fb02021b64369817281fb1b7c36d86d30d6203f40b952318b6248c2921c07f02f549069209243112223cc46c84b50b0a1a4c32a81810cce1f143708877028a07040ca52558ca6199a929c17b24a31b5439051c9a392066a927c145249b0a5c925c65503020bec9128194a487490c9205249855e32d2921d12d2485491e2c287c6a487490c922ca01096a2e3a921c69314022ccc5c781c30b0a032c3e35241a25a2f0a91fc045013d48f60b282ce90870a5c421523b82660a7291cc16d08fd48de8c08280a46b1a1c24e523386360c6424d523181e60a0230ec61d058148be00d81509c4f17fc0a78e26a35346a40c9522d831206f2915c67f0d06127c914c1b72191486e17583090d021a0c90d52278dc6065a912c6e10e551f1e0c086550f8e065a911c6d30db148863718664a43f0bfc39186b105f6057414a82d2a43b06dc24f521983e209f413d868b24310dee19e837aa43707c4140921983720b5290bc41921c54536079914ca42b033c909c6c50e7548462ac920fa16e1cca906c04d230d482e88c809ca41306dc08f520780920cd2902c53306c1480e36e8196a40304cc0ab5107a20e3d828ffc4f70c1947f685582f2a3f70d341bf4c9d99b232341068c9ca3f316142e251f78366434a8fac5a523c51b9603b817a8d971b2c37251f38d8a1e528f8c6270d1d47be2cf83d8a3db17a4347426f8b3e09ba8f5d0b70de147a601d80d0a3cf15e412645c581ba16742e251e58bbe183217ec1810caa0bf28f1c69f0ba5044e03f8112a3c342dc3c751df809a0cd28eec6f90e75476e04a80d50241476685582d4a3af026c09051d584c204828e9c5950a01474606a80d30055473e85582cea39b096c8e5c2350241472636f86d302ed1f1e33386e38dc61f1a243c0e9023d06160c28486a38f093413151c5869e14028e1c06903fd470628d8332a37f05840bd51bd8a6e0d8208dc1b7023546ee1a683e68cdf051c0ca45c98d1611fa2e1c5c90cde170a8dcc0e9023946de073827ea36b011c86151b381ce46428d8c79d0b8d46be0c08196a35b3d941e08d34a3570efc69651a98dba1b428cbc0cb0335457e0e490d2a29b16c413f42718b3e09c27c8d17f1f21442e089910b0b8d452e3578736a263166c2e0512b876a39fa88cc06500ce06f2006c00d0dd11dfe0d6877e8b8b04442e2910b8d9a1e8a878c019013942e61a6847ea15316942e950058b4e09f27fdc13f185317bc15147d1801e006c0ac47cf818e04823e6c0e321511f2e28c85968f930c3488c47bf83b2465a3dec28718511ee68bf902c8f6f1434885415b85c2056a3d7d0051ff51e9e1dd914c8f4b0f348a5433b86320cea3cfc30322bd1de6186912a8eef15a489845d18d3e17423b6c30f21711cbe28590f084df0c0c137424583a609121cbc311072d0d16187834486970c3c1a542c386020b0a0f7c1d103dd07b60e881ec84e30c0c138439386220e4a15fc301057d0be617f82f88487074c1214325861a0c92190c30d06410ca6186832888270c4c2094347861e0d1a1a4c30f069110461898410882f0c4c20b44878986121a1ecc4c707b11b5e39786d68d9b1cbc36641ad8ef206b2370c7790dc11d4e3bc87528e8f1de43b6472d8ef21d1a36ac7790da91be639686f88d8b1cb4362400d8eee00323aec7770eb91b0e3bb86c28f3b1e7c3ce47098f3e1c2238bc7af0e2d1e5e3df87bc8e4b1efc39247158f7e1c523bdc7cb0ef51ac63e586b08ed31f2c3b4474f8f961d3a391c7cb0e45) (ReplayFast.packedGroup 6 0x99c77e5361835e06dc08e4ef18a4e14a4778535f86da3a329aec82d108a0fb441e535ba4ce086c1148c92a6b302ac9abc56504894d5624483a4a4db13fc27e90ad00560d5423f52398c5e48e28acc61b0581425e05b80b304fd4046297835e87eb425c47783f516e13f2e7e5890907f223ba7e5c3ff07f62e327dac1f705a9334e113822d24d933266648ccf999e040c0858d32999f31a40838cac99933e0c66a81011ad5331e6638cc922b20dc46694cc9998e333c664836d1999331e7da8cc69f7f08d40524fb5a2b23ed46694cc7999e331a7dad15906f24032669ccd3204138ae29481ec9c0f381c15682b91f7d381e70c82af1bbd376e6ed82af055a381a6edcddb05723ed26f1ce2b1f960ae46f14e2b855e0ab47154cd386f20dbc8084ccf99a633641b48cce99a70dcc1b38cd2a6a747b41515351899e03a40de47738ee61d8a9a7c4c5176d27d6492814b13e94d3614b82bca697384c75082b920dd4d262d48500a68f1a24864522d899648b29a2c3ad07a62dca8c6c36923194d0e2f29306a6831794304533f8ed21ea299ec4e900260ce299dc23501454ce61f78a5c8e8b1d1437b533784624a7299ac22f2291459e1199166a6671334267835c8bbb10dc1d885dca663146c86f52e98a16087c97452cda5ea454239ec1d30a0a4b32360c2052291180632f860089c70f3401d830d0aca074c27186eb0e7a1b0439892ad09661e92997c30d08861edc88b87a4976317f45d8532d84ce4bf2995c02102a14ca639d86c525ad4c9e15e87170e4d4b3e967909ca64b04cc0a8472f80721cba8b7c52322dd4c8e26484cb09754c861e990dca63f01148b48156a63b14a402d821903d944862859120a637142c84e52fb8bca116c97d5319a4260c9298bc6cf02f54c362848377044a1562985c06901454c160289186a5a3179493ac1330545483e11a91b4a1bb018c29683488eff0ba486e446d8a36469a235c3b506510f5e2f282a287ab11b423583d707aa1dfa8dec04123ba0ca287fc9910bf6263a87ec921130e12b44c8426f81c209ba32bc65724ea210a7c5c26703d9383e099915088670c6c2194e098a3a46d2700c4cb099e341e2b7839e86bb01ac1ae4cf783b2075c11b4cf580ea46f2642c6970c9931ce9078556823706bc08d4b7780c607b259fc5b50b2d1db639282fa8e031c0415782b118dd1c0663982b9190917762428b768b0713c4100453d8ade0e8a197c4ef03fd03362bd83a4810b1414976807ba3d64272004c04d0092014c028802d0022003c28f851b065e0cc403d80090882338c0078011005a00242208d7b001e0044016800908823acc0078011005a00242209085044a140c84e86f70d7a1b0c220853d0296053c0428007019914f608081031f150c4e05683bb019d002670f8c7909ce140c2728cfb0626002429e8d9b1c1e08941d1909d07a21bdc3ae87011c3114f6273850309ca365470483a50746089484e86ef218a0f4498b84830ebe176429e841708d20d84700453d8016089484e86f70d8643f470840099c5a366470685d9044a44841d283a30dde1bdc24183d1218a1d7c35e93171c0a0d842348e17082e0de40818009010d0c4e1898e20894b0abc6f243139b2a0eec2b180ad044a427437786f70de6431c3619115072a43f42c78483094a12f470941d58ac616e4968407b89d2139c28184e5005a004c008800f0626102c9828d0721fe01ec67f8ced1a02073c2ec81d50dde43143af853d19ee158c375852719ea0d8415785dd19e114f61d283a309060f44208931708d20d8467a41d5844a140c84e407b9c4213a4273850309ca01ec6ca930b1c32089484e86f1216e1bcc88a86ef039e0c4c2ec81d50a7a160c3b6453d8ac60eec375858b0a7a2cfa3b6c40b1bfa0d842eed0e3054907562ec8225213a1bbc3af90c5074a0e8c24183d1082a1044004846906c21db4700407b8a0601ec37791212616364203dc4e709ca0c4c3af807b1b3636242ec81d5025a1774209848308d20e941b08d8f1b1a02b402e86a280f7140c273807a8b07149c1b886eb167e160c2ab5309815a158c984407b844a427437b86c3039e37843af8313025a177403d8483074a382287fcc6f18fe13a415782a318e5341e009930d1a0e0ae46474d0789d2341c87f82b91d620ac49858e6aa62f149c1b8805d0691091e2b28246a62b0dc48244d078546341a989c2c50401341e15882b91a0d4c369868d7aa623149c1b88558a61f0de42dc8556a61b4c3484346a78dfa1a9a986c4e900264c3464b82ad054632f2986d30b20d501ee05683bb0d46033c03d8b3ea6170f1c1bc8b3ea6130eec1c95307858a0a923b6c3710ed94c1670f908505723aba981c3cd0649417e317905ea6030d6c1b1806b07114bfe01c803318c94bf60f682910dff1c4437f516d891245b22eec12d0bba105297dc5190c1d1e4e28c92a48f031e043c952f9a15e07b297bc04325894bd6009802101ad4bce010829ca5e3099c14752ef89ee0a7a3dbc5650f6d1bee37d858aa5db149c2dc92eca5d7149c97552ed86da155a975c36d25d316fc2ab52e78a4e155a85dd0bb07251ba63a286e8a1ef43dc19246d98e3e1b62972c4ef0b2d155685b8554a5c7058480b92e1a1b605da96fc5190c0d4b762cb92db89ee182296cc29f053a13c400d8202a5af02ac06752d589de))) (q (q (ReplayFast.packedGroup 6 0x13e42d94177828a0a5c0bb925122b151de0a392e0a80b50140bb547583b2077416854739ff6438aa38d2970caa1eec33246b580661ad4890546f85d64662a36c34d28994d262d69348a8d71a442fc863aa8d30b648d25467839649a2a32c5bb205544366ad91092031340604d910c8ed3053c0658d00867f1da419f5463a0063f541e68d48a8c3052c2fe92e0a8bf106c0b5c47d08f205ac1af545d86360c5c23c545b82da0b5c871945983ba0c6c2f78500a43706c42e450d785d6486c0f890d69bb7376c0ce54578086028aa2ac2b11cd9514e800821f1ced1da630c87690f5218faa28c1db03b24df29cbd397043e081c78254298bc61832320d429210918f6320866d0c79513e30c863ea89b106c23c544b8a02512620d90e2a6b74d6c1139266a88f17e433254458bfa17ec53354438f764572a20c67322b910c623f843108f12d4e5b485fd16a550fe2fe8b96a87b4944160543ba0ce40741b4903ca87312840da8480a86f052c4ce54358cca50ce37181948cd312bc2ff8668a81b17eca0654318e3e0b02a17c21f040e3282a15c63520cd3f767fa8fdd06d23f4aa13d427285550b610e8eaea8573a8c1038efca853087c7595427843e084c71b54258456084410e8e3a8dfb331c37e8238a5c34b8431d46578986195aa11caaf07e22adaa10ca85052e2a52a0fc691252d0be638d8723057e099c17c541d8396135aa0dc041213950660b682d68e0317ec3805417a25a2282a0ac145029627ca32bc3010cad504e1768648a82307144505407a716087c9cb4ddb845608746ed4e07992e16fc6f1cde31bb7376ca038eba992f381c7538d91056239aa0cec19d192d503e2fd86910da21b543cb87b3281b198c339863aa35306048d4540b828a271aa04c06b07cd501e15882b91cdd4f569ea8726a80b1b543d98e969973324c1578cb8a80705144fa5401835e12729ffc161067e4ff6352817a8863059c218433f82c20cfa9fdce85043a33329fad3f50456087c64653f982be45629fbc49f093206248b153f59d46087466c51a9828a46a219fc33f0c3211c29f9c7970f554fc60af81769bb7378c6cb4d8d9bb636328d4c1c1235205da9f7c04106514fb61578fb2a7d7186c170863ea7d31ea480b5223a44605da9f3d0ab05a64f9609d81bca1b7436c0bd53e38de64f863888292a62b338498a9082a7bf4e1484e53dd806644841b8805d0d694f6e0bd90db0c754f669e9909ca4a7057c92953d782da0b529eac6d302f14f4e3798711051d4be697c86eea7a3006c04f52b38c36057c05747658aca1d942c54cbd808232f23c6d2b30de51d963c68795217a1be43b2909ca70b4e143774b778a5a2dda954ce1f055a3f0265ed1dd26c931fe01c92d725524272380c69102f9067e0a28172833b077c3808c7f055a32f20cdc19f18f506669e58199033a066a9e5c5fb0d261b7c37087ad0f8a4574334867327954f3e01e909ca79b128c93d419f855a32e20bec6410f661b540bcc17d033e05e26a0c2af1a814f2e2dd863894c729dc4d18e2714c54f268c1912904f54f1e1af80ef04f54f169d780750b6240429e1c229041e38ea9e0d3c105ce0b7c43353c191920b7443b53bf926e0b9c53a53bda77a0b9c16f8950a77b2c1c16e8992a6bf01c41004e919d2233141098c9a9d2308ac1088eda9c830ac47204e679d3e4d7c7574d8d9d2236341588e66a77712e493d53b99ff60b5a9dbc049013d4ed67438d15076a3a6a9d9c92f028a26629d8d3771d0e0f0468a4eb781d230aa741ce831d363a1c1d88eb6a75f01d40ff53ad9902084c649538d80e24e329d5c7150e394e260759388a75314a498e93a7a17e155a64bc701192d49062fe8bb18296388a0c3c5fb202d05262fd8bb0824f49045e440af8bf61a4406f84c7038a18ec3d987a90daa1d4c0d692970ef605dc0bd83d9024e02bc3298145029201e40c386aaa74727fc5d48e27178941d6369871f0f5a4e8a839d0730b7641d29d1d15902ee0ac431d53a1a7464e829d2d0670b7641a29d1c5bf0b7a38a29d0ce170b7638529cfc6830d1619329cec6910bf618ea9cdc1071a214e66008801901454e5e75782131c71019e034806705ad4e56687810119194e4e1588e70a7230ecc3e4538fa16207b237fc6ff05194e3616582008dfb01d41af46ed9d6216ec7574031806232222b0c6fd0ac21bb29c5d0851c3e0ac47e05389816e09ea9c3c1770346064a9c2d0bd0eed4dee34685d48f634dec3d84119837204628b0d161010d4e0e31a9086a70305148e4c1c123914dfe341868b0c8d3a5e30d863e9d073a5c74183b71cf93a5e1d983c91d2d1ab601a80870d5a1de29bec0e704f54dee3ce85c0a6f34de473e83bb1a154de61e683b31a194dde1df83c71a154dd673f83cd1a1d4dce26e92b0a6e301ac1af536f8a520dcc2ab87830f1242bc39c800506494db66398324a6d71ea431d43e9a2520fa23e6c1b70f99184694a8610a51b16bc94645c585121712891c4fd22451f2628787c8a4db189c936408580720212300c50d0c01138e28784e2a61f141498746db87fa1b6a713c4b31c4d4da601c909c88d700ec235518d8a124632976c50525d9075628281d483cf075c0f353658a2e4d929b3c69f06113ed60b48fb4a24300cc89052ff80824bfa3d2c30d0f491dde0e98776a6cb010419253639e62) (ReplayFast.packedGroup 6 0xb9c97a81e1018e0664a7c415b82be056c74b81e90f661b9411c54fd8b7e16f48465441a8824e72a7dc289157153e64ff8bc5028a527458082eb1bd1066614489b71592066455754f78c16388a0ccc145096a0662a79c4f3248e44b4a7954f58382493aa79c0c728e22424446890d028a0b9c0cc94f1896a23baa15cff1285641aa923c6b3018e53c40e294bd024e0a2493d84a3248d53c64488913121607040a291a505d6232446c829724f6128c92554c987664152776c68d29923bb410154ef84c2173aa76c289150d53ae97a81e08dcb1b5437254e78086027aa67c5fb0bfa23fa31bc691098a18da9c3c1c1028a4e1aa5ecac705122f0a923c9bb15322b3c9238ab2a97717eca6752478d26491aa50cf3b04ce3c22a46c951051224f2359c993128e0a2443b40898d660222a38c943131a0a24439546d90d625a41448940a8731a2ca369348a7ff407483483b320a14f5609a845ea6f7005401180d69a4b34741338d24a6bb0c240d882d4931733544c58ff0a5873a7c87fce11057241aa57ec00f25851bf64828bbd05122b02279d12d09e518ee344868b287113ce341946f09e517262ca85ce89e713cc2e4898f0b4a1664490894f12f625cc87f899112ba186c263869128e1172637e809b011e13cc2d29011012a01dc3418afd0b2a4ad40e3919904c2047416c936101c614f49ea94bd27aa038c2d28689287652ec9ae85c924fe4e4c335863b038252749bd53d5940207040a28b03178e53849268b32a6f72e8c9ff8bb895fb173c279466b938a2c149c08afc8c77280c2fd861b26f618ec9ce866b1592280c59a814529194dee3d987a90daa1c6c0bc93f9028a0a5c4e845c9a15a1722279c4f326f61a0ca3793d5131a1bf404d93d529ce53a404794a909e6095c4c794a1128553a64b383f312f55286a509362a9cf03a427981c729c7098408e53d5a7aa13cc9bdc26126f616cc9f2c56b0b2d4f569ea868327ca4664a3782d927454f965e193d58d06466416c84f30afe1bf404d80770d064f54a3793e4a99f051432a948ca7cb1a549f2854b297b2d8c4ec949d15bd4f969f28179028a26dc4e289d11406057c14b8e9705f3195417c87a8a7cb1b54a0787b31d2e2c129ead46f14022c0c5998bc7028a0a5c9ea927ca2f71a3409b93e489e71bf434184f3038e466411a826328fa45eaa50c54b12cd4e8e4ff8bc5293a2c029c0c1c1294118de30c85fb252e1ea431b517b8d1a533c05f917aa6f707248dc51cd846a08c416a4d8d85a608cc16b40bf817e533a279d1cd0dfa034c2798d8d022a025408b937b0136023c850912d27014e2e2de9088a703062425d868d0272538ca4585b30c1253549c04d8d9b1a473689694d510b5363637e81150d1a045c0de815d012a1a0c9bd919905b2473427980d3013603dc10290a1027204dc89694d505261c3c3788d8d09764e0494784610c154e0623193a29b1b2f0c0638689272612742b9910909460f749c08e671b1a4a3c9c5909d0a8e52f29c5c041007a37ca6c6cc9727160db46c654e583ba04ec85054e38b5216b40da868d0d1604e40c494e289e70c5c27954e3a1d60f9c23e8360a4db1a2ca2e847d22ee10a493654e1a48a2f1a37ed1d50df951c625a9470a9b714bc1b15393a9b6128266dd3931b31336666c85bf0b76336a66cccd90b7a339aa6fc3a9197913ce18c84f313eb03a41f34981930227d2a6ec3ef13d9536e24f8421097d1bf637e94db0d0601d4a3794a8a9b708e4a6cc25b02411bf61c386fc9f831bb49d082ad1f81535e02e86b780661adaa64c07129511bf6341915f0b9e535ca6a8b5f0242096c345812123b651fca6c852f062e08e437e81d900ea33d48e8847d0852107430594c8a9b30c5c19b833509da079411c807519ea474420e847ca9af1a0c8af85cf29aa2d7c668d4d729b20de41b68cd0a9b3337c1b79046a9af335481e837120cd53569d285bf0b7a420a954d2a91d5d4e064b3938113b1534e81682af1f5553460e393509f870b648cc4fc19f8216ec7e154cf8aea0932a66c3bf1979532e66a901d06ee419a4c5c1711c212586297835a823306c408c45b389ca16ca421c95512c2210c4c54981a806053c4c049838bfa17ec4c154c9847214940ec9348a98f3a3464783711d5d448e1d98cbc9f6b3ed4891547f836251faa62c1c12987051492554a38bca528aa60c1e50a4952fe0ed81d704c552f628890828b67139c2d954bb907e211c1f6882ea97312d42568b86a4a3143c35644f389e64942a54c6890d1a1a0ca5454b78ae60e8aa5ac5e5228d52ce05a80b3037952c60288453234152be007801101e952b609d829ca95701bc1af4163852e058aa54d1650405529e0a78920a41306bc90454a5823e08e40728202a947516423254a1828a5222a4fc635210151f60d8947ca93b05140e086910bf65212a4dca8929122a0aa4cc0e924b1522632984ad03065222a4bc2e728c1525614b8de0a9271a440e081470bf2521283ac15f0c3641d2a48d30106fd05560aa8e96a91f10942f8548d82be4d3414b82f90e25522e27884f70b6552260ca86e38dc64572a43c15f01f536b61338daca90b057c30d92e0a90706c423e548185a60b440b481fea8ff06e408f547d837204720b9c07702e551ee20d847ca86b12cca1a547985ce37a23d8c6950bf616143d88638a4a3)) (q (ReplayFast.packedGroup 6 0x86475c4b298a164232110c2211652324c6408217190d2ca6594822304123282594d0fd19890886594822d042a088471d53278a1e142475c52b38a16144428b9030a5270ea477b521f8a6207fa8cbcea507663a4a8accfa30892374a89fc3b31cad43f61068c9a9d5710fc75550db8b7232ca84acf99089237326e5ccb10446320a2eecdc71b9e370c2ee8dca9f9f32b4764820b1cb535967b78f6306d632b264ecf6f195a0dc47ca4c7f995a3e5410c8ec8976f3dc41e98f7c966b2cd46558f8706ee3d8259acb3506e60de46544b3599620dd47b34b2f947a29241f78a3e965b32b472d82251f292ca673b820b1db11da63b48b44964b20b441e83f910b52bfe7fa8ed70432330255bcab719392bde1f98a4e95ab15442a78b92956f2adc10c82251c6d2ade751820b1df92a3e01e8c74950b145463f4a7f8a1e40d24dacf971ede3e547c18f790b724d124d8cf6f1ec60da47ca48c98b722d1a461c3ad077e3d7a3ffcfdd06e60db47e747fb85c252123d3c54b0b8d1db6345852f02d625823b4d09516bd1d4e28b8cbc8ea33d5c7ca86351f311c66a4f907c87030c5c18a83808e27092406982628dfb195433ec1812866199a335c15108c1166609a85f089e703f425d43db83124e4a1c5c41f097d0be628c9340857b1c5c9a640bf8d1a15d412680bf017606f20d1d15903460bea09ecd65027a1e9c1e783cb2035049e89681268333351c0808cc0824f049c2d284f30332263c439892112f6250c55b81c3098e0c0c4c889210d121a0c2cc868b12ba060432a82bd129e0bac184921f035e06c43dd82d322ba3fec251849d21f90af632a86910c360a5c33e872524f9066609385a505f22adc3b4876d057a0b9c0cc89ed07e227920ccc127057a172417c81070ed206642d28ab70eda1a440e286fd07e205142fd92e317060e2c1758d51268244021c5cb1d0cae2baa15ec12705f2169455b87690eda1a0c2cc868b057a27b44db87ff0ff60c0c1c589c505d60c240d882d31ff602bc87189f8815f0b9c30c8161015d0e2e17385a513da1fec3ff859925650af609382f90b4a2adc3b4876d05ce049c17c87690b4a2adc3b68691038a1a0c2cc868b0dfa05142fd92e307160bac18481b105a60a547fd82bd0e321c4c3a9872307b649f419e905f16550e2e09382f90ed2169455b876d0d22071437e81450bf64b8c263868b071619ac57c8ad501f6057423e8419014e182c9208af4871707140a294890d2217ec97186890d16524c32b88c3164e2cac59681b5083212741c584a30ea22c7436e9196918707140a294890d2217ec97194930cae2c9c59580fd16591bf634881c50d061a240a285fb25c652245cd8b9d11862bcc1758309220206bc14a8ffb0dfa2c92461c65716491db60e285a514022e84461876d07e22e3a461c1450d121a0c34582d905ba0c2458181af03622ccc16982951ff6492c25184ad093a2efa3b6c5a51742131c3418145038a1a2c3b682eb061206c459982d30302195407d82951ff60bec0b0924b0e562edc256875307162efa3b6c5a51742131c0a28b0302be03ec59947698b4a2f1c5018ba305ce131c3b4814505ce2c140af80fb16691da65d184c714061a0c0a2868b05d60c240d88b3505a603ec7fd816121c62ee217cc4f312162434446869105ce05142fd81c129124b8c48289010ed20be4462476983820514341868905d60c2488081af052a3fec46a86fda496128c24e46b3a0be0f667fd9100871716641ed83d9067a0e2c31d466f80c607ba0dfc07f02f106560b090db202d049e27986890d061a2c09382eb061246940df81af03620b4c14a8ffb032a51c433789b7051227fa337d4bd0cde05145988bc524965224251849d0df919be14482e7028a2b2454a85fb264e49f20cad471111a242c0a2819509461274486948912090656486924b11a905de259866e824f0664279859902ee049c0ca948d0602186c16f86b31246257c4ca82970caa1a4446146b38512245c49f894928e20a5c32a927d24f61c8c2519442832b07140ca86b3138e2c240a285fb29122c0457f93bb014e182c57b876915d91ace0e28289135229ec544814505ce0604a4d8a85277629fc25993cb227d06562cc830105c2186c0ca86b3140e274c34882970caa4fe438e871f0e4a1df40d282fa8d670b840e281450cae2ce4a49948916522cc49dd8b2e8caf05140af82e10d6506560af861b05c207142cc8695051206544d59461136226dc9dd86571369065614482e1038a1db4a4981450bf65224464927b09464f2c0ca8181151e12e454948c985c22a54a10934d27564fe23b6c15f05c22a6c0a286b3852e060407d93f90cee1db438e41278d66049ca768b06824f232414481269193057c16e8a9913762b3c14b814524fa03ec393867b286105de2cc93c1119205dc43a886710c221a443c86950602186c14b8655118749f439387250e3e19f40d4915882ef23240bb887f119607040a288c52912230c9dd80a70c16490446048d98b0a4a4a17cc90d11aa2234a5d88b482ef057c464861b278205dc43e889311024e7414b82f882ef52740e0815f02ee236a464c6b31192224446c89130382051414b924b094649ec48554f39b4e099c6db4ab781be037455b52478086035a0ccd4ef03313a5e12d82388dcb0fc45cf419989e6491ca79912d28e2) (ReplayFast.packedGroup 6 0xf0c21c4587844a16e426384010eae1d743c787890aba155c2fd84dd0b0d162626383ad2a4e10043ab874a896f015c62c8c530a06148c25b8bcf183616e40268bff043e2f8c3ab875d0f1e1e242ae92e90bf613742c44be3898e100420483ad01ee30fc5ecc0b901ad2f5e035837d01452f3e28d8c54896f12dc2918bfe8e6f131ca9144b7896e2f6a2a9cb4108322d0a25bc51b0a0612dc61084c70b720f1c20087570eba1e3c3c4858b0b1a13742fd8552896f131c2df872f020e547a02bc05718610e3e26384c30b7e10043aa875d218e1e241c784dd25d1015e62c95390a06314c02b84b7189e0ef4221873706412f2e3af84108e7f0ef462d47378e661d5c62a86af898e0efc2dc8400896f12dc1de8c4e8ccf4d941908443180112dea9c851d17fe54440d5c5bf1835043e0838c1a80af314ca9c8503098e043c02b83c100760c943998757080216e43338c5480af043c6298c592a7213b427584e70a0613045ed81ab087a452c208802d006a00fc3b086af0e7e1cdc1a28321077e0ea45e5851d17e630f45e78c4500ae12da5e5c4ed09d6139c2608bcb17c62fe45fd806b096f02e4884802b025e12da0d5c10f0356199e28e8bfe83573164a9c8c5317b6128c27381ab077e0ea462641ab898e06ac33390e68357140c26381ab0642199e39987570ccd06ae26381ab0ccf10042dc8c54835713a42738503098e130c3aa8757218e1ccc1928003072206aa087cc5318b254e4274850303be0104292914b17b2043c1d482b904c22f5a0d5d16d17d5043e25195092a2216fc2818041064a1cec37c857f0cee06840d586712242043c36487970cce44b45c84bd98a0654e4020914b09d20f0419295090e62041c86386f5182a0ae460b953117c91bd626384c30de92f5e5ec8bd717a12fae5f592c117d92f5ea988bd6aa7701ac1bf516d886a110c6278c4b22da30faa98c44f22d90d1e261953080af131c262805700d60d1c61e514b887a0c9c8a58410989b316c5f08c4525823132208c4c3098a17642085539986254de1b98c528ee7045c9a844b7808643ac1ef80b9091a06f408b80d68873130c26285d9087212dc3b98410896f130c32f8439096d54d605c802aaa6702dc01555318cbe12daa97c3bf18a954b6263840901ee035aa95c523066d54a605980b92191549e26384c30ac60e3a1a2c4c7098a0d1237ac0ad0721028626386f50eb64274203820501ee02823b7d0c70edd0d2e862834aaa4b131c26184c5170e2dbc5c0879109a60d340d8847aaa472d1c59e8b452a431a7486c4b3f898e1d843ab8b3f0801542626393652a12100aa8fc4090eb21bcaa88c4c72a210e562b18394a5bb146496e52cba5962d12a4cc1c729315476312868ea3a7164c8e9477f838a01f43bf40cd81860332a8bc0752a2d546e34183eaaa3306cc1f55093a126080a732ce6505720abc6ec55178a6e0d7aa17d397285d4896315847e9ccb362c1588e6496a747b414f419783020bf4912819696a32d4c2ff85fb16a138964cc807d123917ae7128df907623832077c0ef0401179e2f585e70d1d2df65bf85fb16f9545628d833681d703ac13f5513889647029e9c72f043e4f4aa88d3652a121002a87c1c1038621b2a86c0a71c45542e348865505fa429433255098eb21cd2a83c5e10bbe1a3a138c5210c1d038607082708c7f19e431f55058c42187c280521983e248641298236a77318bc9dc515583924552984c6230c8d43861a690b903720faa189c31321c24c22a81c5a50d3a174aa80c34d070d490e34d91989d8b0714921442b80460e92046c42b0941022e04680010115082676282090446085c71754ff8ade0e9a1adc35b12c25116299868e94cb511453254f98d321352532ca650bfe29e276dc20704363b6a3d3c6950f4d4fce9f986629f1f3e3c1f25095a12a3d8aa76c4f129553b167ac8ec51ca13e3e1b0806f2191373e7b28f8f087e373aa5ec051066951cea399100a77305b491c90e3275e4ee2a5dc67f0d0e191aa30c6970ba5412e842837120953f8618b94609fbb2ef45e284ad13fd170e2a785c28fff3f743ff8fd906ce3f8236dc2890db54c9e28b932694ff15fc53f547b8c4e51ea9fcc2e127f15136313944ca93f14449b4549b8d32457a9ebc62f27ad4ebe29b93ae87ab131c1ea42099d9a082472f53c58a624f12762c20d1d8951862978500a1e743cc6b4cd69077e0f1c1d68d52a0b316c418c9461296d3f461d68fd09aeb409c6ba83b520b14ca69948324a9270f2c1de8d46a91b004c00d80a2a90b0ef41d58f5ea03715cc1cf4d699ad20ebc1e0901a9ad335741d48d68a8c3008c2d74ec7a84e3b1aa21c015003a028aa19c06b202150c66b59051076a4072a17ce5b1f2a083476454259cb63e6415c8dcca137426c5c6909b07da2e7aa10c51b25694eb629783dd26e1487e034921e9d571a2434584811b3706d424e4d0d9a1e0ea46864d939b263aac6cd4d93887a11246c953ab878a0f2c7b0533994de4ce452a4ec79cb23e1c1068ec6a7271a5497153458a6207f27e7cf57200208ac6614c87990e3f3a653cca71eb208647624cb39966089473050fd878e0eb46b14ca387de2e82640cc811e163ae41058ce69903320464a820d194532061128c809c773fc4661837920013286041817a801b018c0064c87a84a50bc9d64c819c7a)))) (q (q (q (ReplayFast.packedGroup 6 0xccc39f850718aa541c280917103b20a0c18f8c0d180e1d2c40a826718251d2e26884890b124b7a18fc31f225a20b2283c38f07d60d34333873f077e141a39fc3eb06ae432418c84c1107644b441e47378632178c244850109a220f2283c3eb069a10d428346678006147c61880030a3231541df95370e6e16e4629438f80061694333874b0a3e14641c7848907ba13443ac837f16be2d145b6873f186d2db61df87df8b7230d23a5c0030cce178c345945d0b5216b43ef8500871f000c28f852116d60e3c61886afaa6e1abca938c4317f616e4a8846afa18e1cc43a587570d5e4d94601438f96d6000c28c85210a3e311461b8c5d180a0dcc1c78c2096d7000c28c851f1072209e62283a9186d199e34586670c751f7e2d2868b086a00543ef91a1104e457c869937b03624f9423f83dd21e5209e2d291fb16491f7e3ef81b121a620f23efc5a50d1642e441e8841104e457c1ff87de967f109423e483b86a21a3c86486270732140241cc3ad077e30ba3c7c6830d02438227ac4f109ea0d5c3ad477580a246823b8c18900551dbe008932a8ec31064a26925f08f61a1c31581b5215a14041ce84a086df1d6495a8c3b06de2f323add34907ca0fac1cc81b9244a14023accc3106ce30ea3aacc3106ea2f323a0c1b503724d1c25046678d120f74943847c8cb354bc618464f836e0f7c250463b88f611e40dc868b07d5162693c8623290510ae21585008b0f16245ae8587168516262c4890707f223b22c4c3fb07fe2e222c3c3fd11c1154e95a81208a0f0ccc61840038006314a220c0e9120a10e61fd8b8688230f941f3868b081306e4240440787ca0f9c344921c8807126424d86892451100641687e507f620f21c8c63b07c90d4632c865b0a010d162d290c886773044604826718390cc607483ea8357014419c410f970e0fe45de405781820e92004c68b07ba1202001cc5900060d442dc8009098e015c087858907220cc4627833b068a1d043ac8401078e06ac618433b985a30e4225833b066601241c34331821e16e426383c308021d54862833118750e4602b810f18b2000c1a88c3108060e44627410f86da30ea02bcc5900060d440878c3100ae313c201c3c30872312a02bc10f00120e441b2837900ad0e4600185b9001231642638589189630fc8d38bef088210443b08757080210241e380f717b60d1e0268bd8821f31640018351001230c408783c3078e313c0d5c34717b5043e1c88c5900060d446188009021e2f6c0d58c4f068f112c84841ab98b2000c1a88c31009a16e400484c708061dc43ab840106ca0cda087c39118b2000c1a88c310b72002426381ab179a45e421a844b189e0d1c3b88757021e101a0d5cc5900060d4461885b90a0e00241bc8587035616245ff875b187e014c3ba8403189e112c19d44038f1e0d1a1c8cc5900060d44618800929610d462dc850706e60efc35795110b121d543ab90c50e660cc48738321226e1de421e802d00762f6c61f831901722ffc61d8bef179a312c0eb813500d600aa198c36d068906ae26383790721000e198800318aa100c0d5920d17b506ae62c80090356469c5ed8bef0572097c5ff41ab80120d4402492b506fa2f6c61d83450e821d643a68259181e0e5c61f80b9035654b2210c69909a10d4618a800918b213146278bdb009a437c1c3864f08a6154c1d58c3f258e02e429e842108320d44015885309a6072406b464f88c6097c5ff82af0c9e3092201c331000631540048c59098e199c5ba805322de0cdc21a83870ede313c5e683c516d6040c229840318962f2c3aa476fa2de10d462c844b189610443b087570ede306a333c3150012316402492b523420df421a8b3f1072313c2258c3b0cce312a41cc009098e130c26284a3078a118c41c883b16de2e045c394392a32134a41cc4c7098a107c20c883917062db426993492a312cfe0048049234210d462c91a7167d2dd6198800318aa002462c8b75234e4c1421a8b3f88a6313c1e2952517c62cfc2088c4a97c715b42b7849896eb31645f18bfe96d70c540048c59098e131425183c50aa647043c78b752a022daa3c7c44717dd154e26384c3098a118c2a9878f10722e0c5b68b8109a20d3c20f922b179f15bc280478f898e130c1a6841916dd154e26184c50aa51d0e3ac87408ccf0d143a184108723040c2014003866230c462a8003078209845ed400398b2000c61f856f0722010401d866704be2f6a333c507098e2fdc5e985bf08021d5c39983210cce10f49608bfc8723316428384c7064a1ccc3ab81ab0801000e28384c707521e3c12f825900060c943988733218e1d5c1cb84010b7e302a001c3a9098e130c001804107222fdc3a585bf0eae10023c7c50707522f6c01d86f521f20c923b7c4c70b7e041c2044397898e130c0588569072d12de13292c8866300241b2837306f2015c61840a1808e4cea02bd2b51799002662c80570a3612dc62a8c5306ca148c1bc80a100122f946258435089630fc62783ad2a4e1dbc1a340a18b720de41b683650a46140c5e7878f17fe2f941988bcd1876312c03584350896313c5ed83c3068e00e43ba80a097cb481c5e6478f8a4600260048365066a1e3c5ff4bcf86f20db41b2852323be2ffc5e7878f8f1e11645f1c2b917dd2f3e27284e721d6477c6258419179a4afc61d478f989e) (ReplayFast.packedGroup 6 0x131419d8bb3021e1e3c5ad410f86760024261869f021d0cee350800885070024350828286730b9ca4e42838672130c00486810d06000c2f184c517660a0c1a68b5b09ee2e1c1fd890501d24324875868128fa11f219cc0030bc60024341867f072e0ce424e81af036a0cec37a8391001219fc00185e3067212740da8681098a11f45c14391801219fc00185e3067212740d784d28677134c00185e50d021314a3d8bb9170627e459584b5184e0a5c57c830705a50ce6004800309ee0ce425c845b08ae0cec4f28973028a2fba19dc65900061a7c3e543398012000c19c833b07221a5c305439787ca193c8644391898a2ed45dc84e909ee2e0c2cb847e8677002400186990c150ce600480030bc61a0c3408283069a1a84001842b09ee182c34b87cb2a722d7c5b1847f16890a0e20483ea8013000c141912d082e002419c85e30bbe0cec208834d07221d0423e43918006130c5d38b5b08ae54e219dc0030672178c20b84c12a0e0f7431d4339882e44b4001833b0a3e0d6419c8b6b23f62d1219cc003067614641ac83390012105c8968283091218ec1a68b4f168a116c21c835793b205144b3433b882e0ce41ab912d0506130419d884d083218ec1a690a916490d5e18d8319062e0e4219dd34909ea1d6c1a8850107324324248868e8673002420b912d0506000c2618ba7089a115c31d834d2a722d6a004c417225a000c26184c10012215c19c833b069a0d5c1ee8b5b2a0e0c7c39f43598006147ca9c433b882e000c19d85e30c750cee261912d0012216442b841705062e9c19d934907d606e419c80030c764894228831f072e2e1a19dc0030986147c3ac837f16b50ce689684c30012215c42c841700060cec19c841107ca178c9a44339a25a00242618283174e105c00185f30cf606840d48671069a2d6c19c8603177e261c17393db06f2314a19cd12d00120cec261885710b24d2419c433b89862dac5c34339801244b42618417069a43242208b5a8013105c89682830006002420184070636178c20c8473069a0d5c5a783390902432219cc0030b520ce4a9c4009882e44b41418003098200240db83e107be541c24086870c56127420c884d0e962de2004c399082e44b4001835900121a1c34485e107d60d3421881db03b220f4592840110be46cc40a87fd096a0cea218c3190006140418f851f0a0e20b2004c41706b20c648968283000613040048827069a0fac7558419092621345bc84311055209e2608003082e00241ac8399063244b414189851076140428f8827072e2de241dd12d05060054276883a930b1304001841700120d6489682830a320c7c00a883b909a0cdc41340098bc612740da80092a0d209e20b912d0006130420c849d036a0024a8383eb069a209c28c8397105b54e45a24827882e0fac1a6835907320c6489685012a7220b220bd12d098a2ee489684c521522ed44138283174a130c5d9800317060ff448080e91076100c2288416907744b42628827215220ec5da8b831072214c42a84c31766000c260839907ba1f2c1cb851f2a0e140241dc4c5176a2e0c1fe89010b0a130c5d9800313ea0e643e58c5b096a27e241cc4c50b5a2e0c1fc83fd16aa24041a7833090570d442808399093d209e854912d098a0a0c5d284c317662e0c5dc800308ae128c42988550be619dc3388bb50b0a0fe41fe866116aa24043e080e90f5a105c1cc949914d2209c9a786030c0a54149a492b70a0d209e33d86710a9a3f0c31c47df869a18ea3b1c14708711abe1e383c1186d199e5b68c5488ff161462a443980062fcc1e383bf17a24ae45f44283a25a0a0c2628985050644b4262800313f213142f98677034a0684338817717710a0e14181b3037203a423f866721a6130c4828bbf0d5e10e45ad46af8c4642e2333c47f050606e421a8003098618cc33386af16b60d343ef91e521711cde1bf929f070d1abe23f82830cce130c2204667a3ee0a0a23fc2830366434c14184c1000611fca8380e9090212441f283190d5e1004333875a8d5f0a0c23f84810d5e12441f28489073218ac31184c10006541c3b187370fbf147c1bf4763886a000c3a584ed0c191d2e18c800308621d6a37ac003189e0ef41e28c3117b6147c8d146af88fe0a0c24084910c75172e5a288e307fa2d7a248c68708e6193a240c0e9037213043478481062e0d5c1ef834d000610041a8851916d6172c7e58b448903120424883e488ff0a0c0dc868b07c611fa218c31f0a3e0e5e1cb84308b0f22841fe8a6e8a0f13041cb868f091610c661983bf18b5105e864883916d616949f2882682ef12cc9108176872f0ef41e18c36871f0efca8843398a3e0ce400a850086b316b41ab83ea8507000c26184c505060e3c34585a506b2175c2f285e30c7611f41a683dd0362434c5ad8bbd07f230fc6258c25025a105c3b1874d072e1bd4607825517b50d66345945d0b5210d40018431069a0d641ee85070a3e0ce400a8fe08a0f169400184c30a0e4d24290851916d63154a9c86af0fbe2d721c7c2830006130486483eb2a0e0d341ab838f0afe130c3a5915f21b2161a3a5c57f09862d6c39fcb8707f243645de45078986005441588570eaa457c04f442b8a3e0cca1c7c3190006315428c856f08550c7e18c8519179d0a0e21a800309820e3c86483eb06320e641a683570cce)) (q (ReplayFast.packedGroup 6 0x10d477291931e0130062248e1e97ef00ec192921317ed2ffe1028e09285d1096a3e936108492ff634b811897f712fc25d8bf9891211921edc3db09752fde01d8bf3820e4b5a5f7cbef1c6a084c7424bef843e081c774490589ee24125f6c2131a252fae18b835328952fa61f88a5c97cb0f04083889897c300fc1924bdf9fe20efc8014bdb81d2038c1d14425862e0d4c1a685010c4e10a423e927f0056109468380c497b33b641338f1a88530c5c1a9816708512f567fa83a91fd510a623e84290a012f4e7fa83c11a992f4668483c11ce92f3e2348412979b00ec5e5c5090a524db25dfcbb91c66084c73c4bb9843e3b6a5bed00904263b725bacb7d16e92ece2d38126974f419c24a8ef8974344b45374b9d8e661cd45cdd0b7222a4dcc2ab4b8184ca4eba5bec3a9076a35aa5bad0510782358a3a5c1071aed177e340868b0ba50e6e18b82cf05a206e4855868b0a66177c3a585010736432223fc03b08fe033a5b7d3af214e4534880918296db08a410d8eae96d7352480093d31ced2d560b093fd25052d3626b869d036204642e9947b16571694a6d4af9813e011c11b4af38c4611f24fcc6972335261e3179418930b3d3c1568dd48b1f163c74449058496456a262c4c523051236246818c9203004404e48d9842616ec41687030e1e4bc2197c3a510b20cba245c57709160e9242cc0cd229a0e8242bc4592979215628f860e909b0f1c7db46d982be1b649fc45c58386032c2e2435989ce0d62423c0110086011c8e3483b844a4f723b2c511040e099c2de87649073115c305482d84ce4d62415c4cd23e1209e896898e8fdf47b415247ed89d2165a3b8c18105ed1d8e28e823c8eb7119c9aa84648eb3115c3aac51f23411d2e23b83628e8326344b983ef12f51cfe896897e8df70ac473146f58d262362357c69f23311a9e2d391e28cf71394278860e8cef0bb4338c6250c99199e17182e714b119965be85ff287d19863f787ed005519661e283c31ab9193e327912b1d25193e1d783c11cf918ee31d83c1079a41c231dd031078e4082306c74521b9181e2b783a489230efc24845e189b652fa2c7c1df1cca3ec41568dfa8a0f0f041e68ea489f7446c1e383bf1aad13d627a90fd20a20eec6b544f5a0d235e41d7905c89b713ec2768596898b438c85344c3a4724ebc9eb41ed8d4e07b2260c5110df6527a24ac5290aad124618e87af07820ef46be44818aca163a23fd21306451106029952a8873074c05586a2801b07440064431a42a1de220ac5d90829105e28d92b68823013406b43e181560f82204c18902810f861f084db09b2101e9c7824487c342741b786ef09ba0e7685e8244872f142c112912123d64c421b7d2f921390d5624a848f08c10af649b8145134506a6282821f0b764f620d1c2df052e186c32a81a30f524e720d1c71b0e46068a0d2c29724fa053c15e8726834306c4184419f8c0a180c2804119a2ee174a087c1c724b100262f184510c0d000e896810f0012131c2618b9d108e21142628b9b06de04641a9835113da000c0cf86230342106430180fd036a25ec0a284a1093a0c7c22d81a88343131c0048b9913da000c2f98677034a0684338897b02ee2e8a0d4c43916e1067e26284c700122e6c0878003033e06a40da860d0bc6177c23e41a9821e002426384c3173a211c42284c517360dbc08c835306a20d5425081a90022067c00191ff07450d56001819f021e50a219dc389008635a20d4c4c70012067c5cc810f09862e744238845098a2e6c1b7811906a60d441aa89ed000606a42f184270a0200ac5b8839d093e25ec0a992df0ec506a600484c709862e742628b9b108a211c087836f02320d4c1a8819f097e12720cfc009098e067c4bd418b83161dc20cfc4c5098e00245cd819f28f6043c1f0419f898e00242628b9b0232130c5ce841921c62bcc1cb810f108e21141b7835306a20d544f680030be619dc0d081a90ce206d40b3849d0942128c22b838916e22e8c03b8403067619843e086d3033d100e02195348233131c0048b4d2a7204642158002823300242638b4d021e13145cd84c3173a000c20c845707ea4ad486f8119023648d407e436f821e131c004840306de2d32201c009021e000c1bf84c709862e742628b9b108a211c2038b9924722bcc4f685f30cf606840d4867112f6100c1cb94771741101e19687608807131c2628b9b09862e74311925f0e6d0e5e16c82e117420e46311838f8d3619321acc4f70c1d0cee1e383bf17a9043e19d810f06ca000c28c85210a3e139c00484c722120d645b880030a32147c357435997c22f7c5e98bd50b720e3a19dc009098e2dac5b84283a44e1992087c0030a3e139400484c7169a1d649b887548013000c08785190b9e043c1ac80030a32147c00483910f1e0cec5af86671689043e0048681072251743c7833b021e0a0c34184f5072e2c942808399219203a4200cfcb0b950e5e34f800887230e44262833b10a62154087828300121a0c0018b83072e10045da83fd07f224045aa80e92389100634b8606872f002419d84c5072e0e44141885310aa043c91583990a0220e45da869707c3182400143978722131419d885310aa043c14180090d0619fc0018457089a0e5c1cc850107c254e45aa43e1869e0dfa1c8c33b098a000c28c851f0cb22e0a087c0090986) (ReplayFast.packedGroup 6 0x1d5c3ae47658eca3a0240cc09b126d1d9671c8d1126de099c12a8e488eaf20643998e3d216e1252091c3210a5231ca05dc7570176048c284800b06ca53543b28e9f16fb2e9c020807a8ecb53543ab80bb0246142400583650eca3ac478380410a524b3a3b2c50900160d94a6683bf103238e4688936f04ce11fc72447578176048c28485cf00160d94035831703ae011c01587650b761d5c1df881916fa4dbc55893891a392df61df85bb06ca002c40c80470a122e7489b8321007e10d40ab94f308fe33ea42dc5bb173920661df85bb0a122e743ae47a58a66188c1b147579df202ec3b285bb0246142400583650a52155c3c18789217a42bc39c84e106fa0d94796847f1ad613ec3ab4765a0d23c1c05d85bf062e01ac0eb80470056048c284800b06ca14a42ab87890e721d746bc8403016e1d94190936f064a10d4133803f02ae36ea3b2c3a920b91d761e0875780760c923a5d2e923d61cba31dc7830f1642bc37c80052139048e091837d205511fe0ed806b062e010ca994123824602ec2dd850500160df41b28c090a52155c3c487870eba445431d81db0e9639fc23f81d51cf91d2e31d81db0176002c2dd850506ca302429485570f0e44541be806b062e011c015901d0186075480a463b801602ec2dd8c090a0a0d9429485570f0642f485784e106fa3c82270c2670aca38ac003824488ff0df473f836500d60c5c20193771a16444c0838e43080a0f442c84413846a4a72091c0bb0b761414005837d06ca048c84e86f1216e155c2948ee6824700f418b806b06ca0df400580bb0246104c23f8df0882700f418b806b06ca0df400580bb0246104c6d0847f80860542209c37d06ca14a497487830f0e42bc88a800503aa099c20981db03c236ca209c04300d60c5c201802b016e3c7a091c50508261cbc84e8d191aaa00b429492e90f061e1c8579115000a07541338d530246348a209c5bb0a0a1bcc3789115216e155c26e852925623b8c1d3c3c71a3102ee005837d06ca02ec95983a7082a32f481090311ab6041c2de93e3293d0e9e1be80bb00160d9403583170086104c01581db0b9e11fc13e827b0d0606cc86983a7204240c42de885a874f13fc2769059074d11fe959847f21065334833447f83b6173c8108ee920623c8c2de82671031104e05b80b9074e408477490311e461d2c3b243a7a566104c1d394df20c1104e838912320a90e9e3a58cbc81770df420980bb08fe0e9c05c80b70b9e5354270907120424d8c82a83b3156113862e780b9016e3c148418f3704ce1d2c558447f80d60c5c75781d725010e9ea6a84150b9e11a423f88f081773abc20983a7086a0df4035831703ae011c01580bb016602f487985cf0c76535427044838906295a31dc04702ad104e18b84131d5e075c0239180882709ec75781db00d60c5c023824900550e9e0058413074d120e5078289113111a60e3811c8827535420944158c7610546bf4413862e01ac0eb80470056173c005837d08d2104c2418a57082b18ec20a8d6e890702dc9c480b914ae285c3a5936288270df418b806b03ae011c015841308d2173c11a8483016e4e2405c81e109c21d2ca6490208e970efc60544e193ce25d455881451b52099c6dc4483862e075c01580a909063f645e98ff51a9a041c3d2803b2429120e2e7838f08ff1d2c833438f90ea0b7417388c7121e18941c7446981520d94818907104b635fc31d810708fd104e18b806b03ae011c01580a906fa0d9407b8413206247446bf863b08fd104e18b804703ae026c035802b0b9e002c1be91d10826030c8c78a1726c6295c20ac63b077e356a209d0f314ad0e9e2e7837d06ca01ac18b8e851d461bb475c9327077e0c8439a91150b16444c1d385631c96025c0918e98874f0df47428ea3077e01ac18b858b2226158c7258e9903b6030c201802b1a26026408388a28017002ca17412383b6030c015400b8016084c77c800b04262ffc783800b0b7e084c6018205236a140c1be8c0106ca0efc1908735222a444c1278ebe8017300c10291b50a060df46008bff06ca002c7858efd077e16f41908735222a444c1278ec08017002c1078ff5040a46d45ff90711806140c272837d1802011c1b2806b013a0e9c70a803f064e1cc485e825b049e35bc4168f308017083c6018205236a140c1be8c0106ca002c20983bf0b7a0c8439887330e6a1d7c3ab91150b161384091813522a1048e8da84e5008e0d94035809d01ee45442028123026204bc09983d1074a0d8c5e78ffc882708148da84e5008e2ffc0358b7d013a0e9e8a88135026204bc09983a5980e0bcc4c38c048017300c10291b50a42139c28184e506fa300402381d717fe0d940358317001638a4846803f064e1cc43af83a707820ea41de8d7f20c2422405c840326aa0e94091907b090610521d3c205236a140c601836506fa30045ff806b008e1394273800b1c5200fc193873b0d8a096c1278d7f17e63cf2005c1d7062e0efc2de83210e621cec39987350ebe1b143ab91152226162c270856304b6093c6938f29020e00ec0678405001602a41e8802b06c60e9c234842708263cd2601c37d18063022605c3ad203130261be8ee6980f2bcc602d4d106c530060238205236a14846008ee71807084c8144c0198023c241099084980310d421e8c03042630048c990769807))) (q (q (ReplayFast.packedGroup 6 0x4704833b275e0df41a690cb0ade165c3e584e90eb60a8c8b183e9225a381c5d443e98f7245fc6bd906b0c822f921d2d39b1d3d0cee03580c3120106a62d785010ae209fa086d3af0d4e030c8ba93af04ca04340d4832fa82a053c49141a999f6387c9e98d94821b030c8ba88fb0e7e27cc0a28e11020e33ea061c09b275e44e404d90a7275e0764035831723a2059406140bb8ad615c48db4005843e3ab2000c06b062e00141f48a130002025c05d87130055030e035853722660084073809b022e48b409c832f2196131205dc0210176000404d8a130186043429b9127271a06a420484c510b2432a0d4c10d0a6e01ac8998a130002039c0e38138821b02eca6a800101360df400283210b9e0d9400582bd179d02ee509800101ce026c061806b017604d4099812f02620434140852f0749043604d84c50ee644e205dc001012e0542000d4d50186284c0d4800100d6011404e82332462173c89682eb05e2497489685cf16022cc40d18bc48003173c000912d171900060d485cf00022db40868874800301ac000820503520df405d833b013902ee005820507d2001403583170176460c262859104c6100c21391108177002c29b80c322ce173c19e8077069a44b416c8bb505da26345aa8bc2800306a406185cf000208cc52b912d0b0d00060d48a1306fa00141908365017600840008eaf0eae140c31d8e8707523a6a31dc3bf075a39f2000d23104ca1be465e80011bee40c401e909d0de61c4488a82910b16041c2af85632219000665e863b0f064274000803d1b4214a49d38e2a8f071bcc5cd86f08df3008428192f521e518ee77587831bf1140e91894b70a0506a65098265018600140d48205046602eca6a86f90c751e2e8338b7d1dc637c43c1c529007a4b3a37cc37d06ca1be231dca1304ca0df4002832106ca1e0c65e8ee3204214a431d85568f070df400283210eae3a8a37cc3210df23a9497a93748df32e9c3c1878b215e1be484e800100823b8c7159020835301ac04e802d1426099400290691d3e06a48334b6b89ce4b6a509d4d50b9e030c509800b1742173c04d8b9d16d6030c178912d05b2173c9d18bc2979f36547108e11299a37ca5ced12d28e12db60e2912d12112dae06182eb0186284c00585cf17412bee4c3813f21c5284e11993ae8d0b0ecc7f245038b2209f2244d1150b1911c67408ea9087e3652216c41d071d0fa60ec802701750e3e0b38af286434acc9938e870a0a3a12061c00506fa0d940358317225a11c43428205013233dc11b853722660c8426f92690d3606cc33b864d25921a2c311861f07d209fc061857b22e200ac0cf8503085a029c2e780d7097e1224a318415092216fc1c7810719e60acc68544898b9e284a216c1b1035e029c89685cf04aa0a7c0a0842d09121ebc509cb8d0dda32f451243218d0a0814896800506fa0d94190901d264e3a7c8348cbd1032449421a84be9033010457d432186420df4002912d08e21a1410285cf06ca20648148e8123f218d481682b3054e37cc9688faa86430df4002912d08e21a1410294d50b9e0d94993881916d60c8421a8b6d299a47e43058a1296db0d949938321086a1d7404c8eb11a2244dc01f8d9521d2035a190c321064e0efc0208eb096d74c9c39d86f928364c9c7578eb1077e2e72512d46514492bee8ee8326944b40842de9030942f3abc31a8eb294274e0c84148199fe23f548018e77264e5332342c47100d62fcc85386850ed71a6c33b4685a75e099423880050b9e1e2402194d516d62db49df4471a25a0c5c04b809b038e466434086830d0a11c40ec93af214e039c89c91b7212e4f9c23f44718b9e002ca6a846f813629ba002c5cf062e075c023846f000a026ca6a91990d021a6c50993af001602ec40c8a75142e00848ec8a2505c2093c5ec417583920472002c07700d60df4023846f179e08c405d94d502ea08141b28ff11faa400c8008509077e00145ce83208737068c5984175a25a173c1c7898d0042075c2e78317038a05d49de93d721ae0e6c8ec812702661a04299830906c606cc86492d305ce2814565814529e505d619e869b15f619dc32681610c2611c43b586d702ea0b74a054afb8d3619dc326862305ba2bea5ffc2dd150d2f3e02387888d4b429c140446f80d6011c11a846f013916ce918859088df284c2d9417b82c205ec352846e9427096c89c45b3846a46d411a804700d616cc04e489f94260a2444f4a1994320a244524a1194220a2444e45b380d608d49d780bb0016104c1be8307038e13942e7825b179e16cc1b186230c5e0bca5e7cbff08d116ce2729133004e008400985cf062e191c8fe85b317fe48b408e91410d1e0f745e74bff87be03a45e745b389ca44cc27484e706c616cc23e868f084e19725f9c0bb002602725e7d0f309051e26035809c8737009c0108013239d001600583650eca00141cd47879c421124843439b84b635e2002c36500161d941cd85570f061e243c390af0e7244541928bcf000a096c1278d24979f347412891131d7d0e6e1b2800b09ba0e6c2ae90f50f0d0e6e1be80bb0a522fcc1b285cf0c662f3c192803f004e004c0358da71e12467c0998521046a3b641cd93bc97e710f477281351e012f3e005836517391d9601d83250e6642dc2ab8529173a3c1a3abc00b06fa0d947408e9f0eca) (ReplayFast.packedGroup 6 0x3a341b38e9e82a713e40128029062a005c18c831b02a640548128485065219ac18c831b109648cc24c8851035e19fc26a87b886530c6c18a90250052005c21a843b02ae37ca0a9c381002e0d9400f80a3040a00a418d85170082427437b87390cc20ca421a8437088a054c70d466186320ec41de905089f3009418a8317204e41141b3906482b313f427584350c1e213a012c029062a005c18d8783142a0092096cb75286240541d78d56804b1e0c09683810052009400b8159109e20a43fc84f9018e035c04d87f1100a1d6c0a282e310a212d48e444f9862a0c6433090f309d613e425f941d0b2d1e0e3fb8782905f2f7c7ea47f786360c544178461225a13f42758609070212ec18d8319003e0c5400b83170fee45ac93482f1229e06bc25047f7a4ee0dfc05146619aea284480a83b91aad04b6096883f14261fdc1c084fd0052007c2758025062a005c4178609293619848b58145040a1d4c6f94a1380520c5400b831b142628560a88464942700a400b883702b2213a3afcfd5054e3eaa238d1031f4d0c8e18a80171f564c946f9412d862a3a040148017142a04b472482551cb60c6474a8d11015a0c54740847114260c8c39d86c5074a033a238c029062a005c18d843502b211c2096ca13062e3a3418d8ea906323a5418a8e8109fa00a418581d3016215a41518e6d14c604b421a8471068700a400b8152825b04b41918731218e1d7c351839306864a82531c3151d0200a400b8a15807e05446ca4a1386323a5418a8e8107660ed475882611a210f8601c83e093e70acc6f9482f8052005c0a84381870227cc896882e94230ec41e58d6293e70c5c18a8cc6920324047a4492989d6005c8614901855e3e6247dc517213922b67b1889f8ea6396a337c52d0cdd213e18a831b109345fc8168e23087e41e2104c4090411211e34a80df07ee166c145854d2215207e166820090330ecc82948018d3e1aa23dcc8010966213a3c5c0cb235d1e260a785ff28691e0e27e84eb0c1d1d6e18b831b02be058440f905f10911d5e176862505a606c48824713a14e48c237cd37927691a7625989e482f7004c008818c80030004052806b28ae44e40bd44f389e612fa346c519035119de0e3910482f700040bd80a48b1f0a1c45644938e2629ba0bdc00100d6515c0e391b9000201ac051948d02f64ebc999835d06be404427284ef0926165c42344938d3e466434f8492899b071c8dc449385e64d4c4c3446fa03a41ac2248e10884b288c5398a3513420a5c0e084b52985102e2998623257d10265dc93c3177d0fa69cc83a286ab294452d8e27133506ee0dd820717d906ee68f821f1a0505ee000933300d61a6c0e3945726c251f49a887a506ba0d7c808864709ca13c4347860f01fa450a061c5a52865002e732858e800301ac00080c3001611bc0bd86970ba61a2c2b58b2b0c8e06ec04b949b0a32095c1308807084906ee0bd80c3001611bc34b85d30d16191c9cf841300d60df41b2912d013a010c02288a10b6a1e0a0bdc1bb00d611bc204809d008e011402180150026004434d912d0186002c000837d00ee0cf412b835507d206cc18482d90926191c345862304fa1334232840b14de1be444f941102f5133625f871314c5124e0dc83170c861904346819f07c61e4c57994da87d3095c34d827b07d20c1426f864d273e541c311831f254d0fa634d8677225a0c241f4868b0ad613321f4c3170d1a188c321816f06c606f4864818d0ade2fec3ad849307d2298a346c6470c821a3c28c950706a219721aac01500261a6c33b831709ca13c4297834f06a614cc8ad868f295e05bc326864722860c143078355037906ee0358409013a011489680c3001606ec3468bf105021c4c15e44098002071c20481bb29c510260358001038e11bc34d84090eae190434e47578a660d8c07494e28d3b0004237869b099b1f2c32344098002030c005846f225a1a6c18b84cd06a60d3431186470a321904204880721a119062b5856d0d1d11be061800b0eae190434e912d08dd1d5e00087890b2a1d5a3c4d12d0186002c40347578d3a1d5c0358789012e11a4a3e80e324da478a3c4cb2b23c51a760358789002a0d941be80010186002c3208757008a011c5d085950d3a505c3c1ca5523c616944d08a5d01960fc46aa8d6f1a1e14243c5469d862e2d3426b869d0362174c26881190d162cac59f84bc8eaf098400046418c82025c061800b000201dc0e3912d04c204745398a35067a0c5c5388935100e26840d181c105ce49fc5118b5515f629a2320d12d0186002c320871391420a2450a43e987d2284237cc9290512218a320c0c30c821be457d90e31852261a37cc06b0002030c320809d008e0114009829d1c0e182c8a2947b0372095c13d4641818648c42da800100d60d8c31dc4e525c915c628b8818898b0ff41f7889a881348c40358317012e51449be80e704920a04015868b0852536a19dc353021b18bca2d40c3a75e1a9c03580c3013a010c8ba80011c120cec9d78265214e102426291830c5e11d4086947b01fa53fc8968ffb22020bb42b891451c0d15c64848b8d177a2e7c1f8838d20aa3a4c9e98d60884f388c6ca82af1bc104362049183098a01ac061809d0086000470490a71ff64404176860b021a030c8ba80011c12381a204c06b01860274021801322ea)) (q (ReplayFast.packedGroup 6 0x1aae22c80a68c3f0f343a945cd847645221d5c3ab264631422e4c00f245d133e0229324899701140a844c9820610c2263c54b0a9e26920edc1db173110ee17392e287570eac26484cb17222e1c25689e4875710ec1d58c408877380421d43ab87563122252ca730bf629c221dc4cb099e444462b83cf17b90c4e310861f0d161fdc2e642998b920462137c5af1019090666d82b9094907ae00890f083b70fdc5d4410d821a07369d79238829b2be4052411188a64c12070c3cf1ed1000e001843a80c3341469482af1a75000e34f90a90005007634c928a80070184001912d0039007e64192491949007641e83f11089005e0e184b50f15000e3eb87e9040e13fc0ee802703ae13b40ec81db002a000c18987e70c121f540a885fb028a03846d6802880071fa410387e10b3e018400187dd03ba076400e87db130e005c08887e30fce1ea430c941e803b1f6410381dd003a075c0ec801503d60a5c7618e31013a007a088c1dd03b2261c00b87e30faa1f9c30c82e7273903860ee81d7028a02be6ea8dbf055e361a030d12d104644b43f280af225a21143fe87d310be0184065883c815f44b4103830303ba075c0e681d901c20a1442287d3100e167c189885d0fe6217c0d180af1042261c42940e1a25a1f92030c1810386131c10380dd0606073408886cb0d8e1b2438287230e9e1b7413780e124fa47bc8d781930482018414c84ad096a0534355874d257903c6078802a89f3195427c482987ee228240ec21f0a1600cc02e810b22c24baa374c3bf0ea50d263748348903704c40a848158d26161492a48118d161a0c324455d897213540d880fc82af014409a845302ad156e2f2852107ae0a7c00981f1218513662ae84d90ab5203e2979444801b00345fe41a9801a06a2346c00d0d1920360069236900b0034482419f801a067a201c00d08050d4600683508ec300343b0418b801a062a08cc00d0231200e00695048ff300348ec47f7801a474a3fac00d2691184600686108fe3003493f47eb801a4a322d7c00d0b5d1f3600691d08f7300348ad47b7801a42aa3cac00d0f991e2600690ac8f070034850402b801a00aa280c00d0a0103ae2c88859203603aa3c0c27504c51bee37d8e4e8ed3075c0ec942e8c031edc3c086008ecb1a242e946b589d21ad21fac3f52595183e27f860e8bc3187c2f04189808223ea046c18901191d6e0018c468d7f003413282072301056e170815a8d731a44a0646b589e2528a335c2df20e9198684d87688c1f18a47da4605844a1ad22f0c4f128bd17162988eec8ab345349e444fd81d2432200bc1dd03b2005a27cc1810f11005e176801689d709ec34181b3061112166cc82a91ce111ae7358e75055236421c6c4ff09da183c32341858caa12a41c68184840f081c21fd45103b2076c802843ba6f61782168c14500fa05e2103c81d0fea1fac0e08207101a203c21f924e840f0b44176881b103a1a44103880f0caa0b640ee81d9130e204430c87eb273a1eac3cb86630afe0584a5f87f5018e46a2168c1dd03b2068616882cf0d020682103c7f5103a009c00a843b0fd60544103443f894649ec40a4207901e07740eb81d9087e0bb4178880d10060a5c0a28d891b3e081c6df443f83ba076400b880d05ba0a5c0a28dd6887717ec40d440f801a03a40b6862f1b1a4d44a7280b50239103617880a487ab16c4a5b4395a89e4cfc941439388ae461a1c0cb6313b212b45ad43678a52142c10685588687145c2848e5e8683188429c4323864652147bd83a91ec90c8e7bb8f8507623d8218dc5a528c10c660b88cac862f0034301860525190c560418c7a86270bc411b430b8d2e191a0a9c1c50ff5034609383e4805336146d882af1b7900961fe85c4803f08741038c98802f1894168400d801a0c54012838102a608c477390291ec600a412e902b049e2364790400d804a13ac00b90c3004a097418b8319001a40e4012838120b60da42848f790462081401480c7062a43cc82e85bb0ec90036012825d001a143c2849082801b00941c0801f062a005c18b832301a20d940a982311362003407b809e801b158c01480ad076a00ec18583170636033c18986bf0d8a431c39d8795072a11ac9589077208e3c14206840f06820032068c563005202b41da803b004a13ac00b83250f921cc439d8735218a42bc86386c5222a0e4c1ca80cf01a2447c329818303861a4c8618381062e0c6c102823106863dbc7c68c191d920f5435c43438b760a248238b771e090c8e01480ad076a00ec0128381062e412419183250e621cec85786c5019e054c10282311f2e420c783876505122dda191c31720920da4841415392520092014c02509d6005c8618025062a00a412d8d568053054c012802904b634ca014c20500520c5418b83190636454412d825d1aee357c6b98cfb21e635e4284843f10b646320a9c315062e0562012c02502a60c5418b832306ce50ea191c153062e009418a904706e650ea0acd43b06ce0dcc823415382a610d41a1815882a70c547408153064610ec81682ad255637ca21dc31506460abc7404323862a3a047d5843b205a0ae4191443b862a054c21d8df31d0200941b2838109fa00a400f84eb002e0a949a082b31faa0bbc051443b80520c5418c845b25f6423c87988368653145c8de4153804a0c5418b81531d02) (q (ReplayFast.packedGroup 6 0x14a499643bb87763fa2653ce91194d348e7a883c11a552c2e62e8fd695b32d245858b4b03462b625d6c4b1096a2eb262cca2314e629c40d18a34937f26fc4ee49d1940627164e281a313a1315649089911c4e25fa215c76517720562202d4ef024210ac1198c550b9e475c86a808f0b2650842024c5585e210aa31cc6910bf618e25f8cbf116c51db61a885f08857173c13085cf05e604842ca825723664a6434b825d0b2644b49b085d30b4616949bf81c70fa61da428085e318aa10ac3b68d1898ab1a5c2e9937f0b4a3164a6d8c548ed31da44034d1fa59208e24e5c78908f920ee83e8ead208a20ec66e4405880a478c0938f82880b071c8dc869f21aa16d407b876523c611a45dc812717b605646248404937f272c4ef81a3137d10a601384289a3b087475a4d1982b23436a178a4698b3177c18580970b9e16542c986970ba631540e38c5929c520ae415868e9a1301a490480708df7050c37d4d07a2f60a72681c5e3028130a63408c2899db03041d04ce18456087c6474005800a41f266dc5df190931562d1809718aa0dfa669c78b03f932f64c393af20bd10ae0cf842a839b07344c34c99836a03143db442f885e212263bc7b7005606f409d82d6811b00ac29e808c98d30e4c1bf40578316015a327c64f18d2342a63ac3a91acd2116a3e884498e71a5c2ef800d0a321922253cb8716f2129c4f24a6d94da12ac4d0474d8e9a499a14dc29b0fe1310625a89a082b350ec0ac900f06da40a25ebc03f19d918ae0248bd682cf059c62043538c560d4a634c64f1a193176a498ff30782352a62dc5a7243d316621487f098af394c7b582af1e8910162028f8298ab16843aa4c539dfe4a4c77544059d923dbc7bc932107a61012058c56901620f4c85d932098a30e8c8794a7992760b9c53c4c4f969217ec5a5466fa17e19ba626c37524a1312e7ca83731ec5253e0d1894e92f325e44ac81a31299312641f83c1075234ba623c03f1b0d30ee2ef82d2920b045c61d47438e86241415a8e18988b07144464c43976a0b4a161c15f25760b0a618c2dd16052ffe61882e717fd30c661889469883107423d438b871612ea61fca350caa29ca61ec691178930ee08a874f0f0529fe289851714fe3af261cc7d90c11179e3ec85e708c930de7ea8ff106ea330a617c687185d123e401864682f7123c0bd4c3580d2230a619d1890c9218941014c3185be24f2617c57d176930b64c6814513fd30a602180b908061e2409c847c8c4318841014c2790060c2a612c2f1047916862d08ba682df00640b74c21a30a080a60ed10119e92fc65888bf115bd306e60b82028ecb19fc3b2447788ee0f7c0de4c198fb2451a609c5d502a2172460947f38d361fca60bc2eb047930564ca899312be068c4a8420f844e083c64f439b97860e6c5804c13804203d2608d339192d303e03881fa8faf1e2c3eb4c0d84fa09fc0368bfc9817429c1c34c09926205144cd4c078b7e042c4514b9f9cf62e7c6f54c0584e60b5a601c5a704ca081c34b88030d1d3006000837e97fb1e2c1004bfb859a1a3a5f9c2ad05723c62415c82b0c56140242ccfaf055a37e2213c42710b251547594449889235ea29cc8591a210d4e1a9853897e3068c5b048d192da255c0d1894a918323fc47e88c1034623425f6c7e5225105c60b88ce097cb455c6344bdf9a9e35141db8d4a97bb0d44a474bcf82962efe2ff8e22977b1124223902697731f941af436986d237dc63d836b1c050da65dc837706d231da5dccc7506e237b25dac62d0c5214025d3c19f26fd15de2bb868e973f0ab47d447878f0e40aa5cec6430c8a1a3a5cdcc8f1d5e0ddc740416f804205ba5ccc1410d7d0cbea0a832f0e7d2df61158a6288ef01cc23b4b6d8b2243ca5adc4e50401207e29a881e82e305c47104b53a3060e125a6c1bd0f6e1f5a59fc6870cfe192257dcd851c8239323a1c9051b2110163a1840495f308cc8e14a638a124db250ac2c52591230e3c582028ca7321426f851910050a0e099802a8307060c32982828df7230c37d4a1380ca5022444c51f08a24a92437c86f0296053c430486f90de05144444a1185660adc73149b18316127224cc3510931261615982b71d6524a60c681bc920b0acc15b8ea691f70acc74f48c38572261232fcf930cbe3e6242fce9f20d60abc7db485d9cb6216e6e682ad1e912166213885385720ab47e2485190a20acc1538dde90a3379c1568fa4909f0ab41598fa69097384474f82ad1f6d211608e936102821fc223bc477240920fe6968f61075e3d7a2a9d3310a36154a41ed10711863dfc1d48f68906f05940a043f394de291c1f988a106622972411c51b0351208613981bc901f12e407e868109a91c1625987048ffb145c9f7407180e201b40de413f827e17bc98344c9806a0f0426447fb808a17523f9c62528251fbe2a682e90c791fa67318fa1044a32d23f3c3a3074215dc24e45338d1614cc27e835e87570eac90547e58756203a3f1c3ab16a519061d586408fc30eac3f747dd87564d4a3edc3ab2965179e1d585e68fb30eaca83435b87560d6a3ebc3ab21251f561d5951c82730eac09c47d3875644623c5c3ab22c91d3e1d590cc8d1f0eac34741bd875606f23a6c2d919a64d6c6e547058d22511a365c1810caa0a0a0a3c1470ff517561d585d48d931bc4363d0b725cd) (ReplayFast.packedGroup 6 0x3a7c6b5903d1e5a018c13383e08d871f545fe43e9805a00e4056862b229218cc89c876b25320f4e7c18f791d923e5472d8f6f06da4c848608366821b312408640ad815a0004006815906fe0f4c87994d5168d0f4e056800106fe382468c803907a600b2056c83f005a03dc7c18d331ef202b47b18d3300763e546258509242a0c921e9d1390ed64a62067c135099500e601680f7001a0f4c00089f507d245246f3942f267200048338ef91d3e35ac81e90511de21cbc2858063015a00e437b836f0d86099c0678f2d04ae13d205dc51b0176165a6f3c02d07d245240068b73a27211a48e180e309ca13bc2cb91c687d30f4c000802d07d2075c023837f291a1fc21f4c3d300020fa40ac837f1a19284e3a9901c87d300b41e9800113ea00340ac837f2272470c2778b450c760fa21e9c02d28fa4d841e981d7008e38248da914921e613942909139038e1fc49a8948d29224ee45c782f30ea10f4e509802d0c5627d40068f831f2a3dbc7bc8c4926722e3c1e9854d16e5284e41f802d28fa4d8489c8a13038e4d445bbc00d14bb3e0ca17933894274ebc0ac837f168900b68968de7009202745098dcb005a012404e8069001a00046e5942f2672419c77c8e9f1ad640f439786ef215e2ddc1328a5c9bcf02946e58c01005902fe1f383e501e606cc0dc80be901b1a6c312880c9b97029402391491bcd00b6896802d00920274034800d1426372a411c2e523f100b641180a506ca0dfc035809d005a3e0c7cb8f631f2a3de489b911703a9208e8968822909f213c6e64ded85c61cfa6e4cdd105723e82411c0a506fe37b441f80a506ca000c006806b013a011452a8e5b1f2a50bca1282230a6e1f2c6bc864506b11bee7b08e591b921d4c15982ad1d8e3d548938f468c8b191441140af8df602ba6f6c83f001a3e0c6f5cdb11f2933ce1e38d3294bb124c52e906704263be205dc4ef0176470a66dc04119e5297e1fc83ed14bd2fbe7b38d3707823e1a1dac3b51add297652e8cdb121106ee5f781bb07823b1a32dcbdb08d10e86a5b83a30742196c5ce47138e2603ca012c6950049379ea9d809c97af00ec5eb4cf3807200f46794b7191de2dc41fb8b8c8fe31fc42344ddf9a663e5c7ca8f6f1f0650bc0428e5a9baf107c24c4dcba85e375a263c4c7140a15444d14a199b9628626ebc8291f052b365668287051622ea566c911050a2b326e5cdcb050e0a2c45c4dcb95960a144874a5d850e0a2c45a4a19943229d2414ca6f105229726dec7f507d536e669680371b8536ce142828b156136c68fc8a550a9a2e326d6ca3d169215345a341f983f2184214dd0011fbe149c14d4da980d24a6407387be8fdb13dc3f64da1802645a26cfc8f10a9a23ca6c6d3af0a6e1562217c435085d35e673b8fd51eae514c3a94c5b9ba2397c1568f4a987b3dac7c083b51a752ed6285821f27b1208e3218641033d20761d1881589ce46d2316c6290c5a1fdc942480d85da4d72402c43f104513261ba84c8828f07040a34317887e0c5a0d4c43f03511a3621f868c834b17fc0d245a18b4616823fcc4a910291fae1bc881c8f734a5440646d989ce20120cbc4b5032d1ad621f87ea8bdf10fc3dc45dd8bda0a7a2c4c6951879129e020926a83db0264049809b000600aa0e8c1d103d905de0e08176886300d4218433b86021b62185c33b2471019e10c93a8801b025c6ba85cf0b2a164c04b81eb014a000c3fc80670d2e003440187650ba613c42d28c5b296e1684185873708261e4c3158001263e4c0441f858915e606d425084bf094e177472e8ecb1f36083460440678b9e3824033410d9ede3c4c7c18f7901623b22033c5cf0b26025c00185950ff20bcc5da8305225a1a7c0f580a523c604642d285a70b46316ca5b810d2922012404e83ab0036019c0c682950bde1264251942f0d6931266998f83075e3de25d6cbad13e11fe604b81eb1892012404e806922921fe266dc28528451fe62ef809700061fe466d8209225a3162624c5cf012e02941b281eb0d3e0c2412b825d036646441bf91e300024ebc2d294b71afa20fe624883f1eee0ed46984bd397a63f6227dc4fb205635e41e090688d0b36341df86849b1b3fb41d48ff6888f409c81684471be536266d082ad1da1361672a8e571c5e39640588e3e9aff370c72982ad1e8935f67b18e5b04121d4a6bac04315fa02726b9c2b91f31340e7b58e530572370a3a1c7432521310e2f28d0296872d2c5a489d712c64e045a14bd185a651d43db4097a9de025c0904405a85a337a167cc4303b20b3a04bcd73012e1014a3e85df05ae316c8f14a41948234e48d58d30948329047b083cd1f1129061e383c11ed11f4e660821d1ce9025e04b85ce8d5f00640ff409784c2133404b86ae8e972f44739442b9cea15c47e9429b9fe240046a48f570e9639da04bc4050cee10142ca81dd0d3e10ac09084690232025c14d442b880a0b140e3869f04ba10ac09046b5934229cc49a94c5146910ae7fd82f90b2635cca10948d09960a8c9b087d3085650bc35a8849148135ce20282eb0d5d35a6a3a87f8880b10143574b0b98ba2c2c1e28d429acf25e44bb494f931e25744a789909ac70c4c6424d61975a280c25789f09abf0adc6aec2a91f890fa61f490f29aaf0f047ea4d538bca09c26a2c6970c9134be293874a9a4f164c3294d2580b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc452e40918fe20014921800d022e1a6c12d8091093a0274a4d811506ca010c1bf80d304c20d9ca128643071a2074015436781a610241b387690f990d9e21a8633027211841b3883d0742122c1ee8b9c86cf1bec1b3942f181110269bf8647081254a43d2449d822a045c3fd420986a2127205dc5b91f390276002800d008601a404e8117220a09546d44005801a010c3f88117225a001405d83090d02034c12d8d690412316205dc2f3000a208c896800d0fe2045408b80910c56010c8a487fb017620a40699149225a025c3e68c7702761a2c1f5942f091b4ce442540bb81a6452404b88150f9a31dc3db868b037a48b41f58ced04c226d2002c00d0fe2045408b80910086076406987cd0276001418482550d022f446d4400590461fc400680bb1252010c0ec80d3022e045404887cd05e607648968097059612348a4922d29aa3f740028a6e8177025c05d49298fe200340ec80910f9a045408b882302761d3c8a4885c913f1a2c617484f89ca462a411cc01104520a627f84ed0c1207740ec9407100d208e3f8800d0122045c08a87fb04b620543e6881d8276217240ac4ed03ba13fc30480ae8ffb15c46e147f19aea00323eac9af050e279a399c3bf1f0519c634c86708d87199c498460d8542109a2c8c2e7125d161e50f8a5b13360694516457b9b1e3a741588e688a0f0a9421343e99b8a0fa47ba448d8f6e48b425d440988ca04e4204413b827604dc0de44838572396a234cdad15aa295c2a58a58881350940eb802a87e70b6c4a943cb85c60b7451341eb9b823d741588f42820b0c1449440e194223d5a016c02d1a5a03847b2402d805a0f241e58d38805b3e741e68d348047213c72d400d820a01240f5800d0042008c3f8400d820a07ac0169139229200342bd41eb805a0034082914903d6012404e80690377140c2bd400d820a00b40068416820b06ec23480e3099a00b440e8105037644e4016840908d106ee0528c0103750f4673f85071a1d0416016856f0cb602941b281eb1c1206ec0008105005a00341f9853d07a246740798c49284e120c810900d1cfe3554771860d0e5d120e29e83d10ade120c7518d0f1d1638dc284803b0796437475090c526aa1f2c3988d93064d120e29e83d1031215c437790c5090612341e5844519f1123677d90dd207d120e29e83d10ade4d543e58da521ba37fc15c904287e706ec7048105005a00341f98c49284e120a1f9c00103d603cc29e43ab94263a7a111c21b0ea506ee7c18105805a00342468105229201240dd83ab04460fca204c0e30af50fce04e806908121b0a1d5c105229200b400683f3044606ec082862b22921234016800d03d646941d5841701e615ea1f9cb73037604140249149091a00b4006809d00d2102420b909f14ad06ee0dd8105229200b40068223a2724b4c20b826283770414024862b229200b4006809d00d2105c6ef410596e60414246800d0b22088c00080f3234a161c0dd9463045210520ddce090c76470c0dd4223820a12340068d2314822fbc70483f304461b0e8d2858687e734141e08e52875720a41718229043621cc0838d12820b0414000912d091a00341bf8159014a510ca4680f7233213343f886831be2011c1f982e31af104161d584cd014a0eac246802d06ca0dfc03583dd07be11a46e581050d36453c3618d7c820b0dfc01683ab07be11a4896800d00ee227c411810506fd0eae1d5848d248644b400687331be2495c1738f568e670eac2469243102a0dfa2bdc2630af6471a2c8c02d0b2207ac1d1853d09ce46d4131448d801a1234052936128fa44b40e393510cc115de5fc8466891b00b4006912d091a4d84a3e9139038e11a49a88bdb267213bc27391c3236a50ba246d12d091a00346e58577180234cc1e08f628aef161c0248dd486cf370c6c38dd10ffa0dcc39990b706ce3672246c48d014a51f49b081c726a2003489687d4891b00b45bb848d0d36071c23480e30aed367ea4587d88aef51f49b093511b6246d48a4841309ca4c24a4845738ae615da5bbd12d1b9612341768b770e264a64a178a54974f15cc2d68ba6891b12345b9c02d08d22dcc8da84e717b52dce016947d26c2071c9a8846901c636c2246d12d001a2dcc00083ab01e629546d988f1050e22ba1d5c1eb005a2ddc93d81cb0b22367c6d081eb008e12341d54db18b22367e29e826296ef00345b84b73805a00345b98b77113e0dfc7ca8d331ede452472d8085082e3e5a44fc365005a18ac1ef84691ec6372c44f4b77a25a37ca5b9c2d9005a003403b8b73020a0dfc0799149009250bc034921f06620272082d12d067a0d341ef84691f2a34cc8fc8d9f0a9a04144ba8b5517092dce896800d102a0dfc8a48f95285e2dcc6d84815a25a00b46f5913908d24ebc5ed881516ed37ae0068dea9be7003499c4df1a9d226320bcc14502f1379e02487589bab0274034942e9b7336e401f803b19dd372606785f09a3316e47cb4af795ee295a624c63b2385293e5278a5707ee2262508ca111b0e0ad46ea47d5a1362d121f4c2b91ca90f861b3807b8a1601ea1dad021076a41521aecdc91cbd02b61ae92bf0b5a13f201cc3590f9500b68968039005a02b48a483e1001a0fa489c876b2532535427a942f14ad0f861f4802d007202b4315800d22721dac94c914913ea095ca1793391df2) (ReplayFast.packedGroup 6 0x5d2283cc4b1f050cf62e5800505e24b742e58005046a01ac19e809f0026011417587ed0a0d0e561b98b50867b172c002823505d62dcc19e8823084d0cf65b984350b9600141758365046a08143f694eb067a24a45e9433d8b960014102823505d61fb48518099225a0d9419e82d910be0c141e891f90baa0d342c483df0c9e2e341ca89788ff71fec74f4b738b9600141758235014e2dca5f9cdf7055a3eb2241c4831b99100e076840307cd2fbe00192f50805026e04d800497d708cc0024001800250cc918812697d3211c9644bd39a06428c62b45cb86ea172a566cacd143629dc14488a6908f4534423951709ca4f1a5e0c10b020e3192255cb9109562f025e6c1450df9298e531890a975b3acc3a9902c884712fc053860b0eba45cc9208c54817f4b4c05f41b7884606da5d1c06f01e92e669ea84668b6716cc9694b7d824e21725bbcc87058a17ba2e5d12d0b9509e696c87e304f2341a5b9c7ed053e109a2e5c2610242172a33ec935134229c45398c3f146a05140e08589188219f22e5c25d0712172c5b9881d148d2dce17582f117e117be6ed80ae884717bc21186be96e3384c509886e8d7f1afc13d49b9851626e2585c22b043e324257fc847275d0e562df839517052bee1758d1e95ab4ebc1c24a63921a23140d188d494bb219c43b8869034621e2513caeb171e2c740d18b9094273e146b6810119ad26e64dc82851345284614582851589193e327857129a527b6115821f1911191626d8644936b09fc0d9927892f7486c86944379b9e3e3421b8f6292ef00d401f8c6e87ef0fdc964496b9ca63d9c1128ca892a73d8c494c5711cb523de16292d88c8b1fb431d86450071212e67a90e325910e0e9648382908f4534a8b85ef29da09ea415c04f24010f461e88b70905334142b88d2c83e307c411c43bd877a46b47c243bda75634b41de8d30836f09ec0db81b91731208e17c82a108c9166613e85ef04f61a2c34486bf0266166240ed3f51cb23e1c1128caa902b1afc13f48079cba1d4c7b248019cba3e6c1128cae8c8b19148a243f797d6460a1f7c87312f60fdc4c643d187a223dc1f7890881e324341fe8bc481db03b407847fb8ae24072333c66708f91fd61fc83fb114500965258025141903160628788875f40641d78d5a86df14a41b747f180364c4a3d7d26314ed12c63d784b30962296a3d7c9a7095e266a3c6c6810ccd1d765d68b788e970a7ca4587e28d3b27fc44683f713d9199e343868b1055162e48580cb14010c96192858a89430d44250443d9fa610f47f7462d8d3a2e42315c1330fb9083e1bb8b7c80cf083c04b80031a4e019a1e5ca2305ba24d2107c20f0476025c001936703620f2c31682d48893112467d420f986e083c3158261041d18ae11d825d0c55019e11d80668cb30fec4504325a22e0c92315c2210b6a18ac5e9874b0a16199c97f909c8c57025c2da862b0cb22262361c1b9193119663618659020632fc5e68c9a8cb3318c6a180350cb2345a361ccc502063532333c6f70de21ce485b85570a523b5476b875d1a2d19662948d4d14c6350a315caff1fea3f4c76b8bcd1a8d15de33386c305ca25da1f9c1c310e50f2e1f983ca842f1e3452a4067a34a4a14642821700ce20049d78cc709163f3c523421780ce0e1440093ae80cf4a146428067042e15da033c5b51eae400432c8cc320063b647ea850506ee019c12a8bd88aef0f2c16a81b126cd11d623284750c5510ce2bb8432844f1f6c06b41f98b4e07e2107c20f1eae330c76c805b044d083e1078ca6844f3f548018ff1105e042c626421588823f52107c20f0429086e10d822719191e968348d6b079e41923c6cbe911411da61e78d468df71e3484e46858d0a3f6c7e88fd28dcb3f543a98e768cbb42cc3a8448d8a3612322bcc45906650c662bc865c842b3d5c65682151d9108b67ab83191b9906668a981991ea9085e10b822d193d0dd6a65837519be0dcc665437586f20dd48144217842e085466f422d845a08547824659998640047ea837728c6330c76c90011a923f5410c8bcc8c8f040c44b4643991e0dc4746462b88ca119c23984f28b2300640c680708a6b25a42a6896a893b01f40e2884687970f2c49c82df12550f2e17383ca89230a9c15a8fc4891b115c199446188f233d216dc46105b60b8c4a5448b89160b8c172896a88f3438c853847908f614d49af448b8b22292a230c92f05ba28721f9c2e305ca0fca204cb0b18ba3f4a1f2c7f507c900a60148bf315f50f4e7dd82ad1d450e863d7849107410f461fe86e48743196481783c71ab10e365e2890d07ee2e8a1b6d4d31d010d9e6c18d411a290d560c58cec813b053c0a5891e81230f0463a400da7620f42002c09d225a00140069331014a515c035809700864c2c220942f01225354537409da25a0014006945700d6010c98581591a1a096c00640919f063e547b7942f06da291a002c00d000a02743f88097022a526c34d880d093a096c048800106ce0e3439b84bf09ce13a428f937f2976191c198862322124e5c9fb8355267229b49a5438da9360cac1c69397100e180c14f80971b7a12321c6d49b012e4dfc19887e3272e30421b3cc0101231fc40029243001a096c04e949b022a024431580d3071a1cdc28f8366871b526c319832b06ce180c3b48dbd07420f4a1b3c09726fe)) (q (ReplayFast.packedGroup 6 0x261c16b81691655023665481031a5900e612e80390222073492d808d273e518426f823d01320e4c210851b04c20d9485983e511f60a6a088c039011a095c12e81110a32076c00087ed0c764f9411e809906fe085c3468559102a06e4579842d0f25085e12e8039011a076c000863b046e1dac61041db811a000c2c981cd0ca50436428810d1b21073601c82f10119044604681110002137a0b3c81124d21a6c0d9827f186504460468093800624a2048c09107690236049808d25b904361548e6a81a341ac062c2b51d3d024e12e80390126031492d808d0a3603448d283e481a3024c7f8808d0fda024c12e810d20d5031612e80d1007208141b280c51159034601c820504c2095c12e8365018a03440888bad06ca0ad46888e811c92144c5fb4111818a0d94049825d0072081437240d1818a00e4102825d06ca0eaa062c093011a098406891a501e247e42fd80c481a302340498039040a0d94130825d01a241ac3f6810d8e860ad415592751cd50346948842b0812113c05340c59af60f048164093811a4b740468001082e00e4130825704ba0d948968093014e12fc062861d021a4b0c0ed914d01a10316046912d012600e40538307060a0bac12b825d046609e41c38afb229a059a049c08d225a0c1c182803905d6000420b851b04c2095c12e8003065a1fb431d81110b2e4f942b686410c62024c30e83e5018a1d8422584a920c9024e196809300ea11cc26d83db08c5059e25f81db192d024e196876102ce164426d408d84ba00e404681cd012503862678dc8812700e4046825d23c6024c5d982f901c1073611e84cf01271d949b3869f23c606c42d38c3b0ed9023604680390b2a0814130825d06ca024c04c91a123c644b425f842317660ef44034093807202342ca825d12f1023621a80390b261654102825d06ca000c34f91e305322ecc0e68233011a513430e8952811b00e434f90a923c6169c182800304ba16542c981cd0132304c0498bb30b46135c14c82eb0eca177c595808d042e178c4d88736842f118c20f8736811b31a404641cd8d3e42a41fb823881df35ec69e82af1a2101be10d87d28073001410b806f04ba1d34077826100061fb431d84df0712146418f88890072126421081cc842f01bc12e874d01de15fc8d2867c820b12d437e40ef80de09741308005070e46948f185a7275e284a046c4bb07164bcc04640739a3a3392037c06f13a2146c002826104ba000c31d93e50b2e15b40828b9d00e60bb489681570b92014423680ef03fa26c464381cd8952172c450407393a2146c03785970fda001412e869b00e504164e8851b00de165c002810525ba0442082c7ed04ba0c1c96e8073859217bc057406f80de1a5c4e880030ba61684896825d000a146c2c9876518061a5c2e985a32342003c0ff8c87260a169413084bf042e12c45b8406f85e6164c4e8851b00de468400781cc80df1a7c4fe82f30b26274428d80050006478c08c85a50b4651241c38b2b0032006c039806f0746375c08249fd93fa274423682f3000a098412e8457060a135c21382c51427321c66488a093fb507425f49d1800a0e223b6c23d046e024c4614745a292000239bc4a91f2512ae6208a72895312ac4f28a03095227f21fbd1e3070e169c1fb438b89760e2c3b645cb94261d142e541cda3c61cdc2d381cd165525e639b91e30b4e2bea494c5950b26309a1d7c6950d262822048c091075d11ee401864c818b031423d403988ae00e247dc8fb1c211e26108878889c3084c270484195fa2fba411c45b0c151b6621f86d88507077414147cb8006025c420408d89fe02321a4c30f06911e262dd8d248eeb31cc2e74183895a060a1c6c1d91699083e01a820e83b7076c34e8e2707191dce5a9823a83b7076c47c4383870608e20dad0a524f903160da81b901891d16085810718d518a65ff93bd05124f0221ec4f10c525202215c42b087a3fe2306c37f071201ac78144b189621d721cac9cb0f120e52185c13b053907361859239142a0732088c3070002146c2cb864108da04445f187ed059218ec12e927b0eea01442bf81510c1a0bac1668005190e19f633e8a548c1b18c40b3834d07a21834a7089d1095752e425542c9853e0b2432046bf8572320a0d4c4011f0503be2cb863b0fda1b6407781a88bdf06742f78de3180e325a333cde3192e0de40ce464f8e8a4c82308cc711ba20dc46e2460da0de3ee41578ea08b9732bc0818d348b13412c671452f83e61842279c2af1e95136e308820287cb000c3f692b707ca0f42000c001000a172a050c013260e13c498940018002056417582f1014244b45f844cb860e457c5f842a58fda0a9223bc5c9247d11d600993d088bf0bc4002433d81da0faa191cf670ae2397a050c00106fd025618285d48003025429785cb067a026ca1985b115f201ac00280a1040a026c9d6868322be15ac344806b09b61f2c9bf80010a0e22b4191883f07b61f32124c09903da05d612486be812b19142e58005067a025404d806b014205d4177809b00d618ec26d835f06c213f42b780570b1251f457980cf0c190e56340866682eb0cf42e58005012a026c035863b09b60d7c1b080e909fa15bc02b8175072a11d406784cb08be04bc27981c708ed0e5621184bf210241f4813839520c9162606987890ee505d60e4915f1852) (ReplayFast.packedGroup 6 0x81435b828b0b1d0846102800504211fc64e3821383462812108cc7f042608ac1088f048427337c63f8213193d1bfe11787f121850ec637f9057076241b21b8c37123d6527a374c373043e1ba25a9c50f076643dc3bb44e1a17a42bc2704b4d8d2646c2221c4431c450dae1b594d68d5b16fc3564b2f80a24c92596c441198d061e1738186965736646c385bb1b2d285e50b8e76844f0134113418f831e2cba57dc5110a163e7a57bce611cae0eb46c24a5f92d61cfc0a789148c6b18d471145098a12484251fc4d509512156178860881db03b41f347c98bca21523ded29b00260f5a3d0c097126d1de62e788a28e9708bc853466d8f5e29322e3c07f10f510e62238bbd088a42021f8c89707e228fa218ce251105048e28481228323025c46e418f94be2bda09bc097053a52b43a5813726a104963de866d21dd03e60028c7080b308c4002402f8156143c264830d0aca06440c7802f0f920c943bc84310d261cc407c90bd26b216742e387a1035a049402c84389373416c1d690668dff0efc37f41db8026076a313c4ff0c4d02b604d80ac85df0bbc002476d863a1db22f7c5950bdd1a6657d823c8807010c20143258a1e0c92338c20513710b4617182d085870b84161462789e2189a0b9c2d902e604420e4c1c9097253e2310c6990c9a19c43104b0b91d20a145534af98b4a025c01c83f495e71a543498b6882ab05549fc45978bde165a56cc2eb05e22b62551d12d168929fe07386b494db1dbc1414a15a6620002509ccb102063e1a505c3791959230e15c90328d7b06cc93446b791ca2a8c1428a488afb453c9cf857c8d5b04844724007800e1ab2260c04911850e5e04d803886e30de40f7434ba3e6444a044c26510950176112805d0066022484e86b7072e0dc40e286ef0d2a4b8c1a541ef8a1616e41e390cf0981054e1028004810f0864294805b00664c6c37790af03de1bc485b86f70d7a142c1bb930d010e1254105869502a507c60f882f10fef2ecc8f141f183e2508428341f186ea16542209513091a0cdc0098cd10472177c3b28097000614dc42587f703e20a742f846278c4e2f724fec94f13db0b9c618420fa9f62ea201ac035041d27465f48cc68c1f183c15141ab88ba06aa126d2d50499272e0348818930f0ab469442b19e8a370c1588f6a90ab115c42a497b822208f24bcc565223a444a1f0c20d07c125ae0a29436895f12bc37a492984ca07fa323c3790c8d23ee1558fb6913f025c01c46c3886a029a16ac6c3113e0b52461c06b118501ee03d92e891870df404f46c984aa09fa1b8c50b044a44841b886c8915b142c36493ce912b142c112837100ba0222107c3770b76141410784dd0649214611a80048aab527c26086f109ba155237dc0ed2375082e02d820b011117ae28886fa843717ac10d8df5076e37ba41dcddd0766376240cc2370009205610280050e99201e3e985d48fe313a427287f1260d0d36403834c85eb0bd489e478f82c232821a6c34d0f1e47dc1f54807869a1a0c4bd47fb811e0012252d1d70fad0d7e1af927b028624d42528a71134229cc0e082ed144649cc9268a34894b1f4c16c863305e6025c53786950c6624d40a181c702a2175499289a1026a039c65e81c114d2129497147e7800a047a1afc35f014e001422c864b0712291a3ebc00502410d7e1af8795800a0dd21afc005014e1f4c0e3845924f617540a8802701d217248a4845906ca03dc3c88a550f2a1394536835f10751f4e022804b02410e9e77183a71dd51e4e01d931923d11db666d8bd68e7b026c04b8660861f14b41874737a046404c1db901e8dff0f2440c46fd8dfa2faca17850711591bf61f98b3511591b9625c84190aba13543439400811300cc044406580ca03d20cbca3d1456266444b819714991afe7a58ca5044a393a346c91d096a25b230ed1591ed111be91885b117f50e0e0af81c10d2a5012088c1110241078634782cd1185044623780a703c21dbc09a8131025e096c183915f038e4d4488782eb086a081404b82390c3a1f5c8a1811108b20e0c1ba86610ff519f67c582670dfd18c60e48486817716fc05d446fa3b64824175947f29b2081404b81c7221e44b4a52935115f613941c383370cc23344237461d838e0bac88794a488df11bc3fd45ef8a3600022edc67328d516863448255236d16462dd82908adb378c2dd82408a2716fc9c544e79f2634cc1e78f96880f0ac4788430f84ce018c20341d1861e099c03181d089b714342828fa0898f15cc5ed448f8a4a123a24dc4e71b7912663f2836088e7465c73f446d853225aa235cca31785118e263899913ba15344ed444f8a9618f2120c2411f9a3af41568e2c889729fc81a442d83b201d401541ab8a3e06aa060c0c1074510aea6e89fe8847391c71b82671cb1107e2ed873d0e611076428846a8813291c1c58b60880b2bb40d18b1e87ef00041314073961601ca1f9cb2d19c210121f2ccbb192a0abc67543dba11a0abc7e443b5997233a21d5ceb521160abc7e3411b82361e146074393a5de471a1c5c5510a9a2d7a1a1ca490b0a293218fc51f25690be60e083f285af28dc505828911290b26175829c85374ee4179429993da4fea10dc3c90766382a10bc3431ca6142c7b341db804210744e541cd98e21afc65a416999de34ec1588d2882231f9c24d40998d16))) (q (q (ReplayFast.packedGroup 6 0xc4c89785c916b50c4e102843d00de08440028313060a545c8a48cc724f22d7c102800519b20a2c9d08431028a21aa189c2ed04b61842037c205000a1a6c8cc91a5061242640d9806f2292093c102800504220c4c297858e887b10f43ba8205000a1a6c4769199234a426412e806e91db0814000914926621f5c896909927e910f610285950b26478c2d38211268a0bb421e4775840a00148ea80388c4b0564a108cd08bcb000c6b1443d8c4a351404b80030eca1dd460185e508791b9e90186e691b3025c5ce48cf810622123cfc79f03d2203245fd12d13c910ee43d89a5122a268c4cf89a7075e17ec0e2843a910b0014658486d80d20842311c781024d17e6879816c896712cc7c944998c922cfc3128cd288fb17e44ce43458d0e188c24c416b82d611f40dc83448ba32ecc2e8480f80662a3a3ead4f112190dbe159836e8e6f05b47ab43b187621cda3e3c4fb02d91ee62ba868e885710ac4f2466f9ede3e5c7648f951f0619bc976478ba0ce3be479690691ad623647c145af8f1607fa103c265040e16ba3d5c237186a08f23adcf4d1cc20ab46e945f98eb617e2017c75b005d1ea63ad922286771d6c19d477d8eb64a5a07dc75b01f51dee3ad877c8dcf1d6c37341ad8eb606b2358c75b0d611d863ad877a8e5b1cb46238e528e5b010401e8dc28e4b370c6e383b31ba50a0e1418bd081d74534075444784e6093221cc1151d2d0476090811d01d21cf21fac44708720fd470e47219ade16ec6b844b396c627642598b4e8e3b08ec38acc1d17d11b96127914c85f70a5c17d46b38dca1a0433f80fc8d4f1d848d0467b879e05b2332c36525ed198625280388c6f00ec28793028833087484e43a788320e9a308c78503cd17fe4dc90708307070c0c145f9828a28bca438a208ba744b455c45bd870e4ebc108457792fe05144f8452fa73e09fa09ec13d02d9027604e89e089af0f340b6448b8d261f1a222c149175d110e88a81d485f7060417d441988320f041e68efe883334841df8d1a81fb03f420c8d9a880b00e499843f5888a110a17bc48b05ed0dee15382b31bb10dbe15a8e2280bb18446c38dc51ba231c457d805c85ef266452588971492290c49793b303864e4a089c1c502250aee330809707e90a560e093f08327051414b819327f100860088021052905d6008817483fb142c1b74193852e0604390871d0dc21c543928193269a0aec54282f682db05b40fe90d706f6025c93b8d67080a2e545918b9715e21a5414b8b9127f234048d2871b15b21ea42a593ea880b49dc20285871ace135c5698b210a5e2c7226bd27709ae2bbca7a85ff2489135e0d193810aee2baa202c9c113d227340d189ea86f7135c0fe816d21ae0dec17884048aef4eec574452f834627342c3938127762c6a202d12d0809135e0fe816d21ae359c178837b83fa46940b690d706f6359c202caeb11de27945c7865716390dee8d28973234a27940fe91a502da435c57581fd080a46940b690d702be2c740a282dd052e03ec611923b17cd0156196805482eb00840ba4313aa2e331a14ac52f0f7105b600284d702da0dec14a863303fa443c189914d07a215dc52a8cc104563fd2189c00502da135c1898a5489af46940b6c00503fa443c14a863309ae0dec0b6886d0b7a174c477416d86f6135c14a863305e60b64145897500fa07145ca837b12ea0a5431986910bf606545c2816d171a072c4f393810b0e203c5c445bd91ea0a2c5ca44d792620a543198a5514b616f44cd425784ae1aa21bdc69f233607f214ac1fd052a29641bd88f305161a9c5c94295852a0dee002910f03f90a5614a8a5b1262266c5168a55234a0bb493d8a1f094653d214ac37b080a0a2c5ca897513ce2c7c0e28295094649ec5c6429592ea0514926924b052a2bb2202c8f510da2214467950f028a1014926924b117e0a5614a8756880b128c93d88ee86f727e40fe4313849e1d320fec37b03fa16d43e5869f062610140fe431385e20c4c32644058d3e10121bdc37b0396135c0fe45d3910a161c9c093bb11d916f62c393810bf10dee0fe809706f5101609385d286f723bc52a8285155d07f60fe837b11e236cc52b8b95171a519c8d28b9305d610121bdc37b156a0dec0fe88af0516283c5468aaf28ce469455982eb034629f21bdc1fd05120a1c44c88cf11ea0dec17882eb11e6068c45f437ba34a23ba0fec1fd13d6199493b81fd13ce26bc48f89e9075e16742fd82e70cf601dc04d89d70a9618f43d987ab0e5a1e5c4e68655034618dc33189c113c616f4175837b0d6519ee090927713d2096c4e681a3182e27020fec1fd0ccb192c5578a55050e2e322fcd3bb14a507f693b81fd12e645541758d6683fb49dc0fe85f9171e17fe93b8b9722aa0bac5908aef29ea12b49dd8b8a8bf307f42fc8b9527022e349dd8b888bf307f432585f882ab0a5c0aa45f98d2a07045c881450bf64e0417392e3170e2e0c90b833915d507f60fe85ff24ee247c4f089e913d617e4053860b176117fe3ea899a8b0f029c04e858683fb029c04e81fd15562dec1438a5124ee161e33294f683fb029c0e381fd1c46199493492430cee0b642ff8587172a0a1c55a41fd838e182c33d9269248619dc16c81fd0422161a04ec145013a25c25cec0390b9d024e04b809296e708145b8c00507e51ade2e783d08b1f) (ReplayFast.packedGroup 6 0x140ad8b6316d22934318854d190e2d2c16582cd0ada131c937415b824a071c0c28137060e017c1758155028a001416c815b14e62f1c2a780830d2a32e40be415b838e061409b830700be0bac00280970c6215cc1af87af255105560028a03134e277c318857280bf04dc0c2812505b2017c1d78a09139227544ef854b02a9017e02f8b0501b30c1c8af405f824a070409b82f3030a017c59d8b170d2a152c0ad405f824a051409b82f3040a0a5c0c0815f060207040e380f705b20a543d486cf01b21c6c3918807057e0b043b88dbf0a56017c33e4137830a049409b949b16c504de34d81c705da039c93b8005026e27244d389d5052e01bc0418ca4826f1a6c0e382ed01ce49dc0a2833906be28a4a4a8a3a81cf04dc073830a867349dc002806f0a9e020c6584185824a025c0c28bc52936072604b8a0716720b645e4819316120bac00283f314ed064e0a2815f0c360a5ca1e8294830b04940c2949b05da49dc002809716be30b45988a6f160201bc041829718e232943e99324830b049404b8185040a0bac0e48193096a0ce458394f5166d0ce60a281c1062a0ce456b43158caa1b8c8be41c98fe2274a0c9c09705b22e4c04b8b1f0382025c07b819315d906160e48185067d0726002809713fe18c40e44185800a071c04b8145030a03a4318880714de2d7c18a8bc2867f025c5a3816d08d2233c52b41c985e6025c16c89a308c628144ed89ef04221a4419f9517247227ea0c2c09705b2051425a8185146e2cdc58980830aa21c020c2c14503820bcc04b82d90caa45f436f86e10da61f148ae8b6514ea08443c7951705960b345dd4125812e0b6429a8125131a26544ba892312be12d432a8185132630542fd915d05d61f043d087ad0aa218f20c2c655012e0b6493b800505da18c44a8897d034a0bec39f872b03921d1c0c28988824b14d416c838b24ee0bb40da806f0b362644493812510860724053873f029e3732092d277000a25542a787270e521c7c384879d024a443c4a4459b8a9e01bc93b80050b8625344b988bf12b20a5c318927d12de1ca42cd8b4c8b8701bc2c285c30f321e6c39187970ff2161434981c70cd21cfc30886f50c0a12d4372461192ba07244ad46058caa1bd417d84a329f224820dac931127624ac48a81b512590e2e1c582eb0c96253a0dac4b5052e06d437a45c18b0a1a4c2fd86110f62170433986048c2317ec33c867527e618e21c5c097000a18444b9898f126a26440908585071628549374611800a14d40e386a10c62025c2b9893b127224cc3ba892d0d2617ec2a5859b0b821954302d13b0cc515ce1798097000a153c64382cb059a545c2b6926f0c0a131e4dc84c70ae603040de460582da32722b6c6410b2d14d604b896912da258c4b386930b0a247434689570caa1bd43dd87c30e461e7417d894b05d60bb4002892f0c6214d48988964889f17ec2274555855a31c21bcd3af268a0faa1b8c3e7174e0faa1a0c1b32a3509c60b68f8284bf14442aa42598e7a4262129d39f068109462b2830e84331da47fb42158bc609c20f4c56d015d07563b7890482571e0c08a813a8207182c5df40eda842000201acf5702da00d4661812b02064ad404d899d0b9e03b2081cfd521f61d242bf882e81db46947f8840107a22674076882f0e6d03b60018035198601241be8103068e4bd407641039eae352401a8cc3009204ac19b8ff1133a184201ad0010206400c7f880351336352201ac25b0206400c7f88077006a0e243e78e7706e244846a486f3222a07541a38fe6806b040c801807702563fc471d80351cee00cc1b891211a921bdc39c913721be3f5201ac103006a11044174035842a040c80180351ead040e7f881e91db201dc095899d0206352412f82591cee08f47ab87eb15fe3f7a081cff10206031c4ce80771c763d5c09086ad0456191c0c8823d0882355a0f4cff106f214a402d821903d201dc7ab823b021616fc30292fd1cee2f64128825302421de24cfc52904324c3c8f081d48ca3185432885f50d221d849b5499d8f9e00e2308c6112005266e1e387368f9f266c04d823d216a026c3e7499b894a026c80083890e923fc42dc809b198604ac04b8f57045605b41e18fff234e0af46f440f3817200e407946c986121a0c3644207840e09fa4bfc9b91c5125de0b6822c807f01044bb4031807e00f401846b38382070c52e44b989721aca4b8c99316ca01fc487491f89d24ad247ac3c71aed0c562a88314817702ec7cd45ff9f0e17fc0b648f3858a20da477c9b9211123b66408ceb1d7a42347d18f411e1e00cc02d826703f91fce162825517d11a1695a84e5257d196632c8a4683df527c8f581ee81e71a140b640bf81e602fa3bac93b24e224da372d10512311ac622080491396027a308c3c702d915a62b4830e86e308941b845a18c162994a86458f897e387221ec0cb02d90c4e3589316823731440b6406f840a001403787f305da1d5c3de935a80df0844037820516e61b940f3406f82360bb40378205000a302c108411b82360814002935a823708148a4806f000a084408d83130fe64652189d149000a156c3ab9194823745240028ad480df10f42e78313042201bc176869b040a00140e3811b1a122ff42d081fa86270c4c102800527ea4264297c1cb24f110c689683d0862701bc17682050422)) (q (ReplayFast.packedGroup 6 0x1ee002804b040a01ec7b38f871efa141c1d4875280f705b40be807b01e703cc2ff407b8136025c50a40638096018c03d816d028605f65ea8fd880f7012c04d89f500f6018c0be857f037a3d620bec5ff01e605b45db8b3c81e726e483083a92061018e4fa809b012e018a03dc9f50136025c0ac8063a66217fc89682588097001403d81df0096018c08b80f306ca017a079c08f06ca1ffc11b80ad2a2e13f4865840f295101ee3328063832e00140258063248e43b401c820502fa3d8a031c063032e491c025816d21da00e49ff4063832e491c57e804b000a010c128806301e6027a031c16d040a08cc876803929d6018c02086e900f614a4629406385020eb477580631bf10a066f780631dc109460cb92470096142c002820503be43b401c94eb107a1cb43a9909d1ebe3da422186f2837b026c04b8005040a28547b4817d907a1d4a0a1c09b00bd012e00281df0096050c0be81bd012e026c08a808f022e4a3c86f84ed04a21f343a7813b192d09461d688c8837b012c0a185630afe00141029247015202dc05984c10b9e0f9c2188035207a3cb41198f83061e3be20bec04306ca4b141b2817c8287050c260837d02f9050e0a18197813605f602f80348287012c01a9247016e02a4202850b000a081411990ed29d60d940a18dd31f123b3c7b9864f279d050e0a190411de63814031c52900c5050e29381430ad23ccc0318dba82873bfc6d58063807a01ea025c005040a012c0a1817d248e101405b903b1fda3cac1198f7f1dee53ac03182671c1a00f40fe417d81364cc482e414380860df43429331066a437c27284ed26e2050c7bf8847098213f40be81268097012c260837d21be13b402183350d0a01ac299818d83b61f320a1c06b008602dc23f80d70a66076a025c255000a012c04d811701a64a3c86f84ed120a04ac049c1df084d012e00292470152012c1028fe51e4e40dc11985651f060c3c77a404ba48e02a42858005040a16e401a823321da53ac1b2804b279e22b43778eef1eda1384792404b9b6a37f46d182511b8d00560c6804f009600540a1805114821bf200ac2fb031a06f400a80510002024c0a1804f008a012c0088b35032e540c29e8b511cc63dac3f48c3d0ea5065e59a84bf0965024e0a1804f008a014421a8b3507e6254a00ac1bd031a014400a8093000100560de804f00a2012c00a8263032e092c34d848e847f42647c141978096013c131823f031a0bec0a1804500a2003c59a82ed05e21f4c0fd8211032d06f617d92ab008a050c028804b077a2cd455141b9877a1bf20c6c051008a050c59a8045009e1d3411e82fb028601140258a3d1f0604841f88897148e0ff4a818a4882f70b2c410414385820afc176833905821f4c01c804b057e050c028801102f60b3414a417b8582013c02583390fa60c1401c814304c60afc028801300220b5c34490e5037206f40bd818d092e04f20dcc1b9180906f614082cb03790b5e19c82c10fa600e4025804f057e0c1c0a1826304960144008846f0235050e160804f00a2012c008833f00020fdc8f38143238e0c1c3dc4143809e0b0415f8045059a08e4028804b009e0b0419f82bf02861f4c31782cd07ee08fc0008a1925a604f45668211094617ec16b950b08750cfe19c804f0096004404b803904c6479c19f928504c61a3c2ba91c6867f0c1c160433985820afc0228051067e44b41758338867f013c02283f28583013c022805105820bec8d2935b06730dd452342fb808a01441c442bfa25a012c15f80450fa6332453142bf85f60bc415f42fb857e0b06027804504790afe027804502860afc8d2935b0582490c49a83cb1342288c0af88a101f628d2160d1a518b10afe022805107120bcc03787d305b20114028814306ea287444b8a2b133224bc0af80fa852b140c2fc41c98b4a40420c2c6870c560b4a05dc513017505f69bf85a90b5a067c951417999b6342c01b8d8a82e7169c2d185a50d5e52da0aac7dd192d04de1d0816c81cf1944375405f80be096c073805e824b0d0c51e40e7a3961f5a02fd12d038e017c073810505e20bac04b894f17e2289c1fc839b0391041604b87e701d2063a073c05f038e08143f380e901b344b415d405f824a017c93b82ed01b2039c0378f8281cf109452a40d9a936017e02f8185024a071c04b82d901ce0364002813702aa1a84318857302b6170408289a482b7152c2318105947207040a2810482ab001404b82d9024228540aa854b0a9e29c20aac58524de1704538413781b2039c0928137012e2954234816d119d04de06c800501ce061409281c7012e1a8431888bf08d205b42b9814506be374206cc0e700be061409280d9026d04163498585020904de17582d9026e2c0c500815f03820514599865505f61c9c369871702e617cc9a6413785d60b6422787b30dc21b544e282eb05b24e1c0bc80c700ee1d9c3c2811104720394427820281cf039c17584ca81cf061402f8693024a039c350813716922c544ee8585096a07045e6413785e6001409b93b3133228ac51e81c1096a0c5209bc5fb0d260b642a68c870b820b3445f8b430b0e15740e0814525c62d02073c18500be025c16c8b61081217045a2405f830a04940e38097026e017c18380e705d60b140aa8211028a29341af87af1c3d017e09b8185038e025c183805f05d6) (q (ReplayFast.packedGroup 6 0xcdc00781c923c500662e780b100324f148f140198422173c2ca80b10eca025c00180190d2e0c6c08c835b177217843e882ca8033173c058800500ce16542c98765012e000c179869f23c602643f285a520222584a2c800f00320e520fdd4ef000a173c05880971992225c0b9c0b10c49024600285cf0b2a02c43b2809704224ebc34f91e30b5e05cc57e800f066e0564861846d154620741e083a9107e02441158c6680db1c4c0fd806d06f10b4e0e3934110890b3634d847a82fb0f440be42cb94be44b4258858e8583436c658425199b204043904063822a045c3e6813900c508d65b6826282fb3e0c1d8816c829b08142b8412990e60ffc4c6403782ca001411a80590422011c12d824f029a2044921869b101a192404f84750fc2102c2e48fc51c4604a41548edf1eba354478e8fe3015600dc0be414da10e059402c8005046a096c127814d0422011c16082511e750b0611a91a500b2011c16081c7023a3e0a160cf5d013e43b423a85c90582388c14e8d5c84a315942dd8251013e43b423a806b05824ef476f8d511fc602ac18742c18c1e0682128c5bb01ee0a4c38684e11e1105361088fa11e1a360479f8267105a02ac2b28703061e1c3c827828d00d603dc0a64165800a0594843823509be00d47cc90850b764ef20b2c09b000a08d411890d7234a06849eb8e0f02ca06c40d982510d16093c7fd82c106fa0fac1654165800a08d411881a11c1e4f5c8d290d70136011c0eb8309049e1a043418ffb239a0594160837d067a0b2e1e8906a858310bc23285d329423e6215fc25902d90af62888b28852b026c8ea415b8f1a0e54013841b02b5028637f800f01410a0663d810119f903ce6b080f2836b072c8d2832f050249a4176949b10de06d403783fd1f0506d64b581b485030cbc8d282810e7e0514a0183af13ee273c2fd85850caa068c33189c30f820bac3d687ef12d50a0619791a505b2053c0a5891b124e24944c181a3095e24643e082eb0f5a24542a6863c84df070c065807a84b34f342554251a39a001210ac7ad0ef50836659822b043e32520fec387057507c61b983bf17950776248847082f31db40bc41db80661062020c041101d009e01381da83ab13a431341d180be10320dfc455042906f616e80fc832f367c280416785e2059a0c8c1d312f106365bb874c82fb14b40e8416b841a07f2086c2d9021902365e0808c82b710fc137413b8572402a092c3972841042643180cb122900965248125112e26640128a3c814b44b4538407fa34a0c14183805f014a01fc0ad93b30276042466f84a302d6135449a413b927205144d2410980fe04ec9d9815b057a017c05282d919be05ac431893b122a24b40808109279646ba0b5c1450b8d04ee02f813a82b7056c15e413b814a32b47ca813b02b706340a2846280ff056c896807f1269056e02f80a519be05ac0c6805f0cda118c2d081c102fa056c452418d9272152c497415b88c6070c02f817d1496056c234417d88c6152c2fd948908120bdc25c8a4482d7017c05282d914ea20244058937114629240df86cf0da21b5466f87230dba1ecc2a085470cda28dc9308463281e4e7400b861512f1050e2e4801514d901fe02f88a100fe291a09dc937114601fc52440b78d4202b602f9198810b44b409d8005010a08c410280b7098200442e7816d1f0602b44b991f9006a0b843374085816e04ec26080110b9e05b440c8085225a01a40018f8307a24bd42014085816e04ec0028205098200442e7816d1f0602b4042912d12e60b9c8fc40859ca23d6c7ac8d2b010a3d4a09dc0b70022173c0b68f83015a04ec3a8912d23f104ee0b690b3025708b407ed12d12e502de07e812104b602da07ec16d015a026c95a851f0ea244b45c740b7815a05b405b865d047a1d3452c40f38c5a1d72056c16d1f06004405680f3229245bc26f845724ee10842e781d707a203f41be86bd06e103f6079916f09be115c859842112ee25ca079c4df01e6379c2108973006a0b743b58aea81e7137c85980b782da08b411e8815126102b6220816d09be147c95a8337001e1dac34d864d068a00d46128c9d05b50046008851b015a4ad486f8cc8815b004407b80388023004405685530163098433040ad82da3e0c01c912d080100460b6851b0b6a1f2c05685df0eca02c446c8593284206441998337047208f4007801103e2327429b83610a02106c07e860702d502c604b8039088102b604b8899229200e4a1083f2811f173c2c991e317660bc4329407b8b0a122a031c00500960b6467b807b03aa018a03dc2d919ee045c047811502761f32031c0d304aa001402582d919ee010c03187b705a61a04a37406383be001402582d900ae026c11b871500c6023c10189f505b2490c8aa884f0e7a325a031c04b05b2045c08a86c880af010c05c884101360454047811700c633dc11b890504aa1c5402b83d504fd015e02b84ef09ee0e3424d835480af00ac1d18057066220dc2e24063822e0774095404b8096065c420404b84c20014025806300f6491c10290ed06ca03cc0b687531ecd01ee9238405098202dc05482050bfe02b4119807b06ca43b2056cf59201226e40b6407b80f605b44dc904d20c23cf42b48f0a80f73dc47be8f9f1e2a3b344dc80b080c70014021809b011e018c056853300f60cd486f84ed0319) (ReplayFast.packedGroup 6 0x45a03ac06300de03dc17980f701220a2c03a40f781220a2c8d288e28123018c524806f16262d9c5b286911492239441889db0346070c57084f9012225a406d938116ae485c5ae4017802e05b203ac2ed119a2394473869510d601d447188e9110617ec32a938102ee01de47093bb11bd01d60c0888280c7018c03a82f10bc901d63fb8063822a018c03b8111137e070403a8b1516262b4446686950c3603dc0af949727022c349dd8b0e80eb26fc0e091a505b201d408b815f15c62b84572869509f24e0456d93bb15b9044608a8063022201da08ac06300ee519c08a88e280c7435c17591a500c501dea36896721ae519c03b4117828a03ea08ac35715be2c444ec815f05ba03ea088c8e315be2c445b0865713b103de5728657162d01de468882680eb22f447388cd034623a2031cb5f11c60a24550402b805601dc090825b1d3e00ac15281df005601dc03a811100c608e475b951680c700ac03b807503be0444031901d01ee145c1b5903c8223025c5d0802b00ee3e0c8ea94d480c74a3c4bd402b8056335480e807508823a7c80e8075256a147c06290fe80570c7466a82710222010c08b8005022a1fec069806303ae076411882330056015e09c805683af054c08882611f06001407b825503ae08dc16c804b1d4638dc2118e471d4a07b42c841d784b60442031c261000a018c12d847303ae08da031c2610ff600140ec823100c611ca088c111063a2dd414a84cd04690a562b7865a8223097418e84fa80eb026c03a8cd481171b0c2b8407580ea026c1c44075894a035404d831b0662022c28f875508a20ccc11e809b241251fc06980d5070e08e421680750a6e310c4798a7f0405022e18d8331052a3e0c18e825301360d9407b81111316022c9f086ba8667096c2524331863a031218dc31d04a6025c5d082959f060a549d2403b80764ca208cc1190aed0c4e9d08dcc81832dac427839f01820822187c0fd028a22fa071c0d301c61d9a106c20d24dd0b4e2a5854f01490b2e89f8e52852316147cb41db9372420a088c09b02210346a6a8ba0818b407412982d3062606ac0ed8035297a10d422c84532856031412d80d0818b41ac83185d9006a031412e824f0595076e0d5906b000241a42868beb19aa4cd474f81571f060c3ca6a81db19a21bcc42588470e22099412a8cc905210c4e80e825305a60d9417f8001266a2fac74f8cd521660c3e835803320d2419c2828f8329aa076c37890b70aae136426e85fb0bd50bfe058901d2166407417f803520d6031441588fa85ff00d421a845d08b2114c835942b01a2418c127825b0bb20b2a03ac06900ea0e1a17dc6ef0aca0e7217cc35113610bde11e80a485af3e0c2e782390b762e82169d01d05a642cc83542d3a03a0b4c00082d70282096c1278f8320ce3be48348cd519921e2479642d7965e17cc42f42d3a03a0b4c062803485a705042e642cba0d641948348d6b0c023cb2152c21d1f05094e80e86c11f06054c9fa41ed89c21c320ebc2d900950596858935882830164291920f006a05041278441013602c40b2906b0f160adc9668e1082cb110446c80b10136148c90780850282137c896816523f217ec0784141a2de148c907845d08a206bc12d805303ae0504260924305a506bea5a876b255d0506291920f08ba114489691b5266e09742e7824f040a115c0eb81a1054a49dc12982cd24d2157c0d781b1036608240a0837108623e0c95a81ed095202a481f8f2f061e3bea152c523241e09f689689fd00690886268834109a5083e10783c7078a401a107cd4f0786352a0f5c1eb056e0aac6df41fb85420e3c14e41c98bb61c120dac4851cf506b615982a71bc905c673682ab1d6505ae275827c82972f944c583c702e104660a594a681e700542ea40dfa4ba1a741f7814528f100c60188d8a8133088499c406781e6019c39f80990232029c39f808f13e2051406f8de91bda0b745308af521ae174c107859d0f3e029c4f8873f028a037c6f48ded14c20b7457a90d70ba603741818ba502c21c2c0d68181164d046605380f300ce1cfc4f8814501be37a46f6805b14c1037e0a282f101be2982079c8f900cf03cc0da806681f305144fb40f3a34a0bc4053808f01f223fc44e806f01e503e617682f105b2029c39f808f01be299c23e80f38002374c2c2806681bf01bc03e80f881b7060417f82e900fa1a440e1861902c246fc3bf8b55032a0c4c36785510a8615242fa80db01be1c8c3be83490ace0bf204ec09128ce2ea2048c4450c16029c1978e22811f44b45d4405b85e20e42000c001013a016c7c1800123c644b457c405b812e000c0474001812200e4000401380b605aa000c0010a360274175833700261e442208091225a100432282a5192d03b62948508813b44b40488039013a006400085ef066e003c40f83070ad9027604e8019012200e4076409d81e6027400c8745156e02447c1816d0072000412c848d20c903ce00c809d0e8a024400080390b2e146c19b87910ad6004c183815480e701cc400409d812200e415d809123ea100204cc2f91889024614a805e80cf026403382f1012102668d28b7880cf026400280668133024452880fd00fa23aca4d867715ce2dfc07988bf29ea2c62048c587117d019e0b6809d014e31c200cc01923c6169c04881fa8033173c2ca80b10032))))) (q (q (q (ReplayFast.packedGroup 6 0x8340f48073000a096c3ca8347009a1d640ed81a911da0ae475841a984b6000416b4019841a0062043d4fd20e5006602e80630032021c00283b104b60e2c000830503520a7416382270711021e039805d00c6001495c838880bb00141d8825b0716083412c81cd03f232740008afb0e5a427437b873905b2509404383850be64d0c4cc805d029e129c6bf41f9841a09641d8825b039a001412a81f9010e4ebc1c4884683f3001459a408780022beca128f630be607e46388d9d010e37420fcc571086a25ac656820b1d910736106800504aa0e2c1ca83470822013405981cd03f200046568f831d923de47cb899f1f2907e63df93af229a07e45d08f8307360ea20e6c00500e601343ac8259041a0ec412d8299193a26646e681cd06ba0fa40a28894853300141c3425984b6396a106c25b16e101ce002825b07e601cc12c927b14a901ce7c9820d000a096c0398cdd20fa0e240318377204d01ce002807302da00041a388ef000241fc2dd822b80322e82106c16d000a096c0008259041a0f241db8299068e26e4115821f191507a61b2840107820fb41fd9521067106a60f48ba0805700ac0d442f980561ac2001c00305f10826001820881bf00ac06f441180561042084c02b021110860158ba2859b000c166441980564eda033c02b00cd04a60158128832f000c0cb415b8006056a11fc02b047d0076015801c882f00ac359440f805625c2206c02b0fa9102e0158476881300ac218440580061a9a201c02b0d6d1006015865887f300ac20242278056089a1f8c02b25990fbe00186fa85ab000c16a4065805601921f5c00313610f9e015860c87bb00ac31443d5805611d21e9c02b10810f460158a62879f00ac20043cb80562b321e2c02b092503c601580f0878300ac3fa43bd8056162a1ddc0030f190ec601594ea875f000c25043a98056293a1d1c02b14310e8601588c0873f00ac471439d805621ba1cdc02b0989067e001819e868f00ac1a3418b8006062a1cbc00310050e560158afc872700aca7343918056533a1c6c02b21d90e2e01592f486f300ac8fc40d78056035a07ac02b01e90dc6015887486d700ac455409f8056027a1b0c02b10f50d7e01588d686b700ac46a43578056236a1aac02b11a50d460158868869300ac4594345805621f21a1c02b11510d0601588ba867f00ac457433d805622d219cc02b11350cde0158878866b00ac4854333805623a2198c02b11b90c6e01588fc85b700ac48142bd8056242215dc02b11410a960158862852b00ac458428380562192138c02b11710986015887284af00ac43842358056219a0fec02b10ed07c601588a683db00ac46541d98056244a0ebc02b111d071e0158880836b00ac43041ad805621fa0bec02b11210486015888c822300ac487410f8056231a082c02b122103a601588b681cb00ac47840e38056222a06ac02b110d026e0158892813300ac48640978056241a02fc02b02f9015e11c884f1835000e001802b81aa026402b805f0136192c088802b0576443c175810f259210e202fc09900be015c88785bd012d035607480571855025e325802b00ae025c61580e9267102668aa802b00ae025c0e39243221e30ac090810524120c2407180e901ca035434087410856051404c82831bd20b9c2358b8e813345540158057012e08f4607809881832f7c1e783ba801300246b580c30182182c22b8ff304320ee420b8fe4818320e400087a48013182c22b912d0012083c008c12523aa0042004c0c30a3e1824000934121660c1c3ec80090b62026c20084f507ba0e1c0a08b7d0009002628f860909fe115c00480c109e906965cf81ad0369063e1078ff28307499424f417380ae4bda035c057018601ac0d480571f7e4692035c04700ae027c03580630282056209cc0351b9a0adc7cc411f80ae130208ec057247d04569dc89b2816f02dc8968063035102de08a949b016d04560e380570056121c15d40b7816e276a088c02b00ae07f2082c25b0135039e2c080e68137048402bc09b000a081402b40ab9cbe38bc7308e530b7207c2017c0ab079a143c01787928023009400840f78a3e4d02061c0250b9d028611780a0816f030c5b38b5d13b62d9405b88e50d2217ec0c180cb168d030e05b88e503864eec04791a516262d9c16c84f9034a1a4457082ed16c9009644f802501a600e68fa82ba804b02c401c802502e5014e1c280628073018c7c14025803202c401280c323c500960588001047647d4a8b401d918a0ffc58040118a3604149f280390022014c02480f7082e000411e874d031e1fd4865801d0049041601c951481ef00e420040d380024692056c15906fe018a048c515057901de1e98e1480eb4bcc1c9406380c601d410287d700be096c40a407580c6015e056868300be46940e380970056041408e825b01a60aec59284fd01d2047c02b878280c7018c03a912d148d01d603a809100ee03da03ac06f00ea239c1428aa481ef01d4585409180ea26b4142888280ef1a4404880f710d623340e0938109f201da07bc691012201d414281c312822a2c9c084f9153e4eec2e9409180ea238c1428aa080ff0afc18a407580ea1a7c03f80010d5101fe03a869f26ce06cc12b919080eb018c03a809101ee01fc52340f785da4694523409180c601d444b8a2b143a266449782db02be) (ReplayFast.packedGroup 6 0x4ee455e401780de017414282e5002e252454d8657022e2a240b093b9157d005e02f805d0d2217ec17282850b6a015c00b872b0f661f149ce90170c7a51040e486b90c26185c30a8549042212d425685d300e64ebc03f925f158101ce548881303220bf200bc2850dc21b541688017127d01be02e805700e601ec13882e500de0d0203dc07b00be507404c407b80be015c03d941d0669025e0fe80a70c162f3c18d407b80ba01cc17285fb0d2201ec04b814503824b8c1aa8315096a05b204bc5fb00ba0b94348835104ae18649f4865506061c8c3b0826b05f901ee03d835103464ee411a407b80e6015c03d807f8536469203dc1c1028a0d6c206831480e7017c09083450136015c0be81c7034606b432a81b506060094a9080d50b3e01cc9dc80e280e71a4430c8215030d017e02e83cb00be01cc1a2828703ad01ce02b83a30d2217ec172806f050e0d7c32a818106e24e040a281c102ee0af404b92e3011e12e416d406f86d619540c082830d2217ec9c08145038205dc19e834925c6174c25c829480bf015c1d1869105160a1433881c3102e2a5c27c808f128a4e0406d8a11158612e455d405d80ba017c02e941d1341017602b80a500de469402e80730bf61a4449a8c5905ce051497184c314d101ce02b80a5127607c453c8a3b0cae045c5148161098629aa037c05705e60b64037893b03e228ec0a280fb02c24ee4535406f80ba0b6402b80a50bf61a44037892d270205149718a351466168425c8a3080df015c05286910bf601740378145054a0afc21e86ca80df015c052807f00bb07040e182a480af030c02b806f00ba46941e2405d8186017202fcba1132e0a241b040578186015c02ec00100de034202bc0570d360c240d9939f0ed61a9202bd14f000a137c029876b0a3e1a6c9cf864d181a092c1cb4053998e014a00dc29d053e006c2c1404b861609dc3f14043833e354a020c6351bd100fe4b68a4d00fa0cca019c1d903da00cc19b809b03260d5a019c2df03b100c613986b4805300fc02080308033018c0154013870e3344031400b8716096c1d88013001600640b9802921be08e4274930710b900a600583b104b60004021875b00260bac00c817304b6004c0258033005208e41ca8203009b139427888548087096c00c8013009605cc11c800b0762010c01488f68067096c00580328097002c00c8173166900ce1d8942480431ff46c3401980420e2c12a825b0762004c0058347082202a400c8033047223dc12d885c80670d1c1b2800105b2012c119811f15ee3e0a00cc2050002099400c8033009a361c6388daf1ba20bec890404d9cb62bec01e909d0dde42f49ab8f1280673c5c6e98e611efe2bec01e93de80430d9400580130716000401080191f2e00a61328255229a096c0058e5b04b60ec40098205001608e40148d7f0e661d4a014c3b104b6002c3968013040a09541c58043260e04fc9a184f71f22442468185711c7e2d4c72b402184b6002c10b83b10e5a0d94009820504aa0b64014804311ee08e41e9804b004200cc7228e5717ea38fc6c38e5f1ca638bc192831116a6074c5f0852901da09b40738730808708141c5800105b23da47308571009618749a1823880670f4c02582ca8053096c00583b110b9008600082d907a6012c7308e3f1ca6395c2b29390803308cc124400b84b6002c021801304720bac019825507122744031400b81ae004c005830505d605bc3ed400b80260bc406b80b9016a02cc019825b04aa0e5400082d90016012c00c860b00ae46448a680210d12060c014912d0975006616c804b00660ec4020801305e202e405980a902da081412d8255018e0004225909d0dde1bcc85e8711060a0bac3ed830b02ba17440268019229a0174014d27b00bd006600c84170051006600c8289137a01cc4dd81a31351006604d817d0032068c0d64029813e0a3400c830300f600a419b84a3028a086a00cc01906ad00a60c086e704d200a204fc28900e601ec5448acf0cae2522039c243005101362258041039e02a410280c705264f6418180dd013a013420b8072809b128c026409d938e281c10989d280e71b9c0c0817f104a257c351807903390176010805d0d161a242f881d5083612f202ec0010a4a1ad2026c46707ea0272005c25b0066035c1ca800b00c6027c5cd400b8172096c0b6800100660c1400982eb01660c2c1d882f1001605b405c8e830c16113489687df080611ca005c57b00160ecc120403380260ec412d825507160e54000834708220134a778305060e0bac17887db02de01cc019812700ba08e41c983ef06a644b420181550a3e2dac0cb405da592080c0f084e5080a450a019c41101520d1c0b6820504ca05d4119805d006501ce1a3816d0002076a02ec00100ba3ac428593cf0dde42f4039877720b901ce0008f3880bb01cc722805d048a392202ec5bb00b901ce2dd803d176900ce1a3800112fe00cc2dd8db70aca091402ec7030e1e0a3a019cc7d1b3238346dd9385224100662c282408027000402e816d003208341b28073000a0ec412d8255072a00cc6638347082201343ac90df0166162427281db0c864c542dd8ba1232207fc15c80128067095412d83b1000a017400c8365108e4ebc0d4801398f236546db8da71c3e00cc1338012835300641b28255108e4ebc000805d02da)) (q (ReplayFast.packedGroup 6 0x5c0348f970b0a02d2072c205002e03942a6888481cb44b4046407d81ca01f408840b5868201f44a4404d955e04a400b852f156603f4026854d156a1a4c19f877f093a0ba45568aa9069a02d454e4129800a286c1158017141e161406a8f9701622cd450641098b0a00fa00ec12905ba0072041c1091cf204ec6f440818102020c09b40a390da028a054c14f015104261b78108822b18cc08a40bd87be02f209bd12d04c1047611b8037047501ae25f8436802310d40084037806e01aa08ac55101d504266cb82b71d75033601b80bb80fe00d44c28d9480ff0dbc01a404791ea05b201bc037082600d403f8047006e104c99b81a1234a18cc173894e80ff011c31994b5006d011e01b81af006e011c94d80cd046200dc2908413028202c48d281a101da0b34127857d021201fc16684ef00b602c47c1949101760e6425d4109806e104c06691a504620684058825b0946139c0de8aea81db27b44c740cd846200dc20980cd034204f4127816a819b00dc2908413028244b4058825b026e17e425d82cd00b613bc1cc949080ff042416e810480b3045416e80f0806f02c412780ed019a050401b805910a205ac26f91a500fe06849eb842f006a023c15b831280ff01fc84a8751175503b605380cd849e2144066814104b6011c05880ed08ca0a84002805903ca4f5c21982d481db03340239324819b033442884df00b209f491e9150819b2144066813881bb07ac7cc40cd90a2011c002823103ca137c0db81a100ff04f401a4079a03a28947b385bf1a3101d64618df6801b105400683e1074d00fe4b68b6328d22c5c03f803f000a07441758b6913be01d4572403f80fe00fc19981c5019a2b949298078819b02dc17582ed149a2da42a68cde80f300fc572829702c64fe45ac8b6903f632da01fcb17007e01e419980dd016e167418181c500fe0bac1788ae516d22bcc30d82970cd60cec38382f50ef501fe8d28b6280f32a9c1998079007e01f40e28b63106a20cc05b80630d42072c86b926915ca0c245b48af30602186c0af800113be3e5c0a2807f0cd64b84161853b0a8a16dc3bd85f70ac238aa016d14d02dd00460b08e230152047401640079f2e143c7c183bf002216e41608d371426001c26440119f062cd40088365019903ae169822a819b3e0c7cb80ed1f29030e06680ea813b030c04e40b7818602da06fc0c301bd019e0618066811f030c0474129818604a201bc0c3006d05be061823e803b030c00e416181860cba04fc0c3013d05760618c1482ab030c207414d818610220a4c0c307ed04fe0618fdc827b030c1ee4127818611a2090c0c3277904760618148822f030c1bc411581860dc2089c0c306bd04460618944821f030c4c9410981862c02082c0c31319040e0618aca81ff030c08840f18186043a074c0c30209039606180e88193030c07240ab81862a5a046c0c31589013e0618a04809b030c558402d81862f22001c3b1009a00b48cf81bf0a42214402780a708ba116c02983851aca0bc493d884f073e172400183810b950136016919f009a00b40df80a7009e054409780ab0b9242cc4288305011a1752055d47b071e451a046c36307120f8c1ef8f8e805b029c22e802d06ca102c1ba402d805a115422d845d086a00040558beb026e29041c48f830662118472d814d011902ae000845d08b610d40618211026e29047cb832310523e0c45f85b903de039406480aa805b116c22e802d17d61dbc0dc8001037604f2016c00108ba116c029802d08ba1bf2076c0c30b72282c05b40d581aa03c40768d33078e3e0a076d2b901d903c67c183c31f2503b600580e781da3e0c07881251f2e00d40738085075a0d1c15a8f8081f707bc67740f181da3e0c0928f9719e60212076c0e703be137c3a880e281cf030c72d81411f063e540088f970b72137c3a8811101ce0fc466740e7818608b44c940e38e9a0bda06dc4071b5d00ee6e18c7119de00ec1278dae807718dc39a91150e761b1439890bd079a1434997803b048e4ab424080ff2495035e7cc848306ca01ac59a40d580d23e5a00dc2c5003500ae061802a80330e2400c40d1818603f44c885851319030606880c1200d034e42380168087010ca5a40d1894603045ef83b91fd9031e1e3834b226902f605e8420807300e41e740b587fe02d205cd3ed1d1d02d62a58695016a1e8c3da863f0f4d02d636686d70226069c76240b3877610a2054c435020501ce33f8072813f03c45c84025804a18ea04dc127002d02662518a3e80ff0b841c1407b80262db203ac2df032501ce34481848097098c025807480df00d40ee817080d3034c009405d8e323ffa00cc37500c5004e0588025000201bc00985190a3a1d8c02f83cf00d204743a1401381620174031806f00320094000805f25122fa40ac82f9002501be0588025005602c400280250032018c00b863b0fda1e5400987132956201200cc01900de01cc0028cd080e70004058806f0032017c0fb815908323342037c01901620004037805f2432212c1ec8cf480df00040028375063a00441fc80c51ad6094c4c5810901f9006605880250031017e11b806b0475017601280b10055005e02e806f050a015c00b89bd137617ec34882e5122e26ac03e81c50346065408a89a8802f0174037828500ae005c4a38a9905c6045c0af8161150e) (ReplayFast.packedGroup 6 0x7d402640e184e6013206cc275009903260068d948173003472d4093801a3a02048c00d1b0d022e0068c92810300346304077801a3ab203ac00d1d7901c613f804c80c3003475d404f801a3a7a024c00d02aa31bc014c10f028a013a00fceaf001b01dc01480b5003e012400681df043a087c03880030769007e03a8049001a077c0388003003e08940304075805202d2038c071043a087c0454071809200340ef80710d7e08942aa4051810202d2023c31d070e215c06c80e88053011c00580010052014400187c7019101c602481df18b500a6005800100520144001807100920f6a038c05100061aac01481df00920eac0308071055e19ec6c0407180c201240488d3e80c3012403a40518052077c02492a88053000402880290006002c2858205009200340ef92ff00c24c6c02986f30d321c4413293d9051a16ec1b3810107c900a610281df001a0144014850b0002012405c80530d3209947e093d880a3077c0068c170472024c005830500a2206c038800103be098c079876f088d0326024890081270c1c10280930016147c0ef800d184a08e400080b90c4630e2030c049001a077c7cb806118ae2cd430f40b98092216a049c001001600340ef8c5f26361bcc88a804910a609040578e230b760abc678884d04be17ec2c6408b809200340cd4049811600340ef80490036022e0ef800d047a305c11c8307060a09e200dc01b01a1021e14e933d053d01fe0c7820f043101de00681df008e01263a680b4808f00340ef823c807b018c05b81091f2d00e602b80ea801b003401c90b3001a00e401e8491006a002c0068039063a031403b8049008e003401c803d024a0f6a024c039001a01240ef8153007a0c74062836500fe07bc077407f80ee003418e8039009203141be836503be00f4092908706ce34bc05c4077801a0c7401c8049018a0d940ef8153007a04947cb806103de01d62798fa08093102c01c403d80924804099845d054617b42f480e0807300e400581df001a00e403a807f024a021c1b2837d011600f4189809319fa38a403b810711ea0322049c1250626054c285809319f61cbc0f786f10d8e37fa049ccff1c2e34bc702403d81160494156803d1a7e3f24048c84d02d900f6156803d02a6142c98d86f1216e02442dd822b115a12541198ed281233ef49758fb2811704940a981df1f2e316c7c181ef130e33ba043c00d063e01d203fc0f705de4aba03ac039001a04940ef809100ea378c05782410b76214c71182af00fe002c678407f855e054c9b4884d04be1bcc2fd848880eb00e4006807f001604940a981df010e01d4115823304c605b42d984f4810f0d94092815303be3e5c1ae8d7301f63e0a03ac08705724e8201cc035054e0acc6f0800d006a0dbc15987c9010a00e470883c31c3900e615981251c4100360a9803906ca00340458075001a024c0ef800306d9024e006803906ca054c04580750ebd0036078800b007202c40ef80f106ca01d4049832101ca054c0bc909d0de242dc07e8571086a003402b860a801b00e41b28153016201d407880e50126077c0bc8321213a1bc485b80fd0ae210d4119800d0c66182a006c36502a61d4c0ef81790162003207ec1df0642054c42c8bf30b7608ac24a82331b1103c603a803901620d940a981df006a03c40d280fd054e0acc111861f10760f4c6784075899e00e4058836502a601d42b8843501fe002c081845f0c15040e224861f0f0d03fe01c836502a601d40c486f1216e15c421a8035019a0acc305863301fe136470f40ff856602c4189407580ea002c07f407581ca00e40a980ff00ea02d417592ae80eb02c403a40ff93e600d2072c03906ca054c7b180e50ea503c601c80b11f2e0d940a9803501e20acc30f875319de0f4c392407582a6077c0a48ffb08ca21240478075065204b42d98233003501d603a85bb1bf20ae484340fd86f600d201cc039001600e40e88beb01fa01fc20581df10b6018c1c68069109e2dac8e3923126e2056201cc07f0816077c8d2803881fb01fc205809280ff0f541eb807e81e300d41598dc280ff102c1ea8153016a0b2403f40398072107206cc0c504420362074c03901890396058883d07a62902012c203049a009413140d1842202d605a912d134102d605a912d14e502d68968a55045644b415d826f1469010e102869b02a60c24108874d036206cc12780b504fe14c42d588110a424a6c0078043059e080205ac69b03ce12643de875681570b9c08b408d81fe03c407481a3022501f6019817d035a068c0e34013809a01f4082813700260a240688f9680fb013429780fd026e01f48d282eb02ba0ff41448f8280fb03f409b804d045624ec36d8914809b01f4046804d0252252405a89471286469417580aa816b14bc4a140ab834624f2046c08d225a2b22046c0ab136e01f4055808d067a09bc55740ab80fa02d429781030d2202aa05ac07d0a5e02d413889bb04de2aca05ac69300fa02ae0268129234a0b6417585fb03460d0c4d481c5028a4e0427c92e31506174c25c8a8080fb26ac1b581c300fa2a6454a8a9b01561a540268129127e469417382eb028a17ec9c08a7b25c62a4c0a38a910972174a03ec52f1529013603e852f159208140268205002e01f42978013052214bc046407d80fa44b4563407d840a0134072807d040a))) (q (q (ReplayFast.packedGroup 6 0x1e00380788017003c0f284df0036004c005800f0012017c9cf84df03ca018c3018011005617240aa4013801600240078069007a018c01b812a802300240058063006205d4016400f8012002c006c0630171002e178803524d206cc005800d049e4e7c038400da8ce002c087801d001208f41ea840b053a0432005c011006e0024068876b096e2cb2004c009001600dc006869b0ed6003c26f914f002649a4053816b036604b2009c0050015003600480a70026116c006800b234a01140a8812f019e172401a8037016202e4010807307d601dc080813e804304040904013801a00240058045264a00dc037400d801202c4001800b008a0544053801317320014a6081430ede033c8968131040a2fac18280f3004201941bf80bd0019008621a8009008a00dc05883650222050412a807b003e02e4078836d0202048a009c00b001202c401b831d06fa0ec413180c5017e0532005c0090016003c26f90b30711003e3b5869b00060bc4a5d80b50b922ff4108400b8016003c11e8021071208140098009014e021422c831d04b6469405882ff015601fa010c00b001e08f41c4810f023a03940049151026a04c405381e504b64694058845d08b20214104804d0952030402e80ec801f002c00480b50e9a45241f3400d89760d3c1d7400b8016003411c81e5001200540a8813502621dbc05385c900060c14183824f01e6050407a8389063a116493d8047018a0d3c08b809f041202642fd9080801b0bac117800901621dbc2e4830501e60ec401280c28017002400a80b502a2084409a847900164cd41c2824f1b19002e1f980b4801300240058037001a001400780118d361dac8a7816a801f00240058005001a00d4102801305ce00dc05880b9020200a4064400d8012002c0668035006e02c4002810f255e008c0d2800d02420164934939f036601c412a8128801b00342dd82a901dd002e00480d10016002411e825b040a02c400780110025006e1ac82cc802308b401a814b02d9003e004800b047a093c00781e303ca4694072801124d2016c0d98109025a05cc03385e300361d54056401b8eaa01aa008c0090016043c8d289fd00124694087823d07a2096c0cc400f8012137c1c4800b040a003c0098009047a096c8d2808517ca00d417383bc801f0024005823d049e079412d91a50162043c07480ff02ce003c8d283850ee600d4008829d053e13dc059401187a203746af80ed00820a02007c0df01ce006c042400b8016002405a88150086093c8a4929b109e003c49480b5102a04e45b783848017002405a8035001220548d280b106ca0b8c025803b1f2d002600480210016005c17882eb0066182c14480108017002c17880b11f2e0024305805509b63e6401b825b049e03e4063400b81623e5c010800906ca002c12d9149049e00bc05a821101fa0284176860b1f3200440b482b101f214fc31b830d1b7e107c6d7402180c2096c0108009016201d411781e503c6468408d407580ae182c05a801105160e747118391012e0762019c07d074202a401940618162002401080af05e2182c008800d01f201d42dd80608023004404740af8042015c004860b016a0014048c18d05e5008601080b100120bc402a822f04b600dc7cb860b1f3203e46778c711ba23674127931d02ca36ba02ac0910c1603e47cc40218012002c01b9149004201541c240218162002400591491f2e182c26d8f9914ca084405090950041002e048800b0a5e0462005c0f70122297c4c0854d02c100260058009006e0e2204ec3071831015617882ed016a1d2c108404b826e0a2c082402184b602c41b28f971b720ac40b48f99064e093c39890bd26b2036a00dcd6b07a20944065809c801700840049149266a093c005820500260bc417594f300360514144807c8043002499a815f02260cac196815b22920bac01b824f060e052407d85dd02760e1a00dc04b02b9002e06a830f1b990026005836501620024183830504c610d400d820500aa2fac2d9802080ab00241c4404b828a0272010c12502da0c3c010401b816a00141088055070a46148538b81103e05c406c818b0d1e179c18c400980160cac05882d9060a0c1c083816d003602bc02592690011012e05a8057002e084430481330fb1006e183830500960bac00d40af815e042c0b6411b8222057c089811a818f3e0c7cb8daf062631c40638cee8217090429c83c7192d041e06a830f012100ee12d82d901ce3e646dc82b7055600ea068c11d01a100be12d8037183e093c01740f9930217ec4c185fd01f100be7b38d371ba232c40178f14818703841314081829e042c083808080270994009402584ca0092026c0c3009900b6016804c817b099405e4175936a013200bc265002d00c6018804c82e7081c026415b82b601320b8c17b009905ae13287aa801b00345954163801a285a0afc17500990556132862080cb09940324153801a531a0a7c00d272905260db804c828f211c02641418b32013209ec00d173504ee5f6804c8273156c02641338f020132096c317009904a600683a4824b003437c41138db20132088d2310099026e132809a821f435c02641098ab20132081c00d1ccd040600686ec81ff453402640fd84ca079a07dc27b009903d613280f481ef003472f40f1801a38e2077c00d1cdd03a60f9804c81cb) (ReplayFast.packedGroup 4 0x4c00480b900c6102c0a9401b8882014a00cc01300120064003801b003e0794897824f003a051c0ab8088803f006c0048019000e018c009801f002a002411e813d02ae02240a380e10129007e004840a8037006c00c80070012018c01b844106e9006e0098009081608e200cc01300160024001860b00be11540448147049e102c11e4007801202e401b8007088200240348f97166a197c01f40078012079412d803700d2004c1028579166a001a009c0090026110400c80090026079401b800b049e4d0400d8053028e026c04e80090e39006e009800900d200dc59a825b040a001e00380b68033002400984410026006c01b8018803b002412780370476014c67a947317d1006e009800908823e6400480690016035c01e8c4e8027002405c8063003e004c00d801d04724a3c0a987f3084d007600480b900c6040c08f80128037004c004806901720404031800b0036222400e823902a6020467a90e301190076004831e8037004c00f80090172018c00d823902a6199c00e8cf48037006c009401f801208f4009831f0175004e00480b90026018a00ec009058a0a7414f80870bd2009a00dc00907aa109c48f82a28027013c00f83730125002e0058057001202d4108852f0ed601b40b74011806e452459a400f81ce2cd2005c2f10015)) (q (ReplayFast.packedGroup 3 0x24034800b001e001c00880b88003002400080630016003412e803d0026313c7d04013801a001c004800104ba00f40058126801b0024000800c801f00f409340018012001c00980012292093c66380d316690006009800f0002002c0048007002a04f40a9815708c2084411580eb020203da00ac013001e002c00380910169003e0048007002a00dc0078017229205641278146802b002c0048007003200540b180a50146038a00cc00b000e004c3a680eb0105004e00280078012006400e80370036002400e824f04ba004c12d801900163e5c00388230356451c2eb8f631f2a34cc7898f6f1f26149c271401d8032) (q (ReplayFast.packedGroup 2 0x240318069000a01440458ce704b6452463684d719990006003800f22920004290800d0012018c01c8229006a000c002800b04220454169824f15fe00a41b4400f80160024003800d00c600e411480350002000c002811505a60122006c001000e02e48cf800d006e32c48a480691f2e0144017400d800e) (ReplayFast.packedGroup 0 0x8007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29413 : (runProg 6 (evenMask 217) (s29413,get4 s29413 0) p29413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h48 h76 h86 h88 h90 h94 h96 h102 h104 h108 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u78 := (R u96 (R u94 (R u86 Z1540 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4176 u48 48) u78 78),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u1 Z3 1)⟩,⟨Z967,(R (R Z5188 u48 48) u78 78),Z967,Z967⟩,⟨(R Z2051 u48 48),Z6219,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2986,(R (R Z7140 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z160,(R (R Z4756 u78 78) u93 93),(R (R Z7845 u44 44) u108 108),Z160⟩,⟨(R (R Z1180 u88 88) u95 95),Z5437,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2241,Z6748,Z2241,Z2241⟩,⟨(R u127 Z3249 127),(R (R Z7252 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z365,(R Z4890 u48 48),Z365,Z365⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5647 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6900,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R (R Z7383 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z621 15),(R Z5040 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5802 u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2755,(R Z7035 u116 116),Z2755,Z2755⟩,⟨Z3773,(R Z7545 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4454 u48 48),(R (R Z7751 u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z984,Z5240,Z984,Z984⟩,⟨Z2116,(R Z6395 u88 88),Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z190,(R Z4780 u48 48),Z190,Z190⟩,⟨(R Z1285 u90 90),(R Z5469 u48 48),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,(R Z6776 u116 116),Z2347,Z2347⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7274 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4917 u48 48) u76 76) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1733,(R (R Z5678 u93 93) u102 102),Z1733,Z1733⟩,⟨(R u113 Z2576 113),Z6930,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3578,(R (R Z7448 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5069 u48 48) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1919 u102 102),(R Z5833 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z7058,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3831,(R (R Z7565 u88 88) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4610 u102 102),(R Z7780 u104 104),(R u1 Z45 1)⟩,⟨Z1037,Z5270,Z1037,Z1037⟩,⟨Z2146,(R (R Z6612 u44 44) u108 108),Z2146,Z2146⟩,⟨(R Z3097 u44 44),Z7189,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),Z4831,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R Z5499 u48 48),Z1364,Z1364⟩,⟨Z2401,(R Z6822 u104 104),Z2401,Z2401⟩,⟨Z3375,(R Z7304 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z455,(R Z4956 u76 76),Z455,Z455⟩,⟨Z1771,(R Z5755 u102 102),Z1771,Z1771⟩,⟨Z2655,Z6969,Z2655,Z2655⟩,⟨Z3645,Z7488,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5118 u78 78) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1937,(R (R Z5865 u48 48) u126 126),Z1937,Z1937⟩,⟨Z2880,(R Z7083 u88 88),Z2880,Z2880⟩,⟨Z3876,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4733 u76 76) u78 78),(R Z7815 u116 116),(R u1 Z102 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5294 u48 48),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2184 u108 108),Z6714,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3198,(R Z7213 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z320 15),Z4863,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,Z5614,Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,Z7354,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5001 u76 76) u93 93) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1815,(R Z5784 u48 48),Z1815,Z1815⟩,⟨(R u49 Z2705 49),(R Z7009 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3699,(R (R Z7524 u88 88) u104 104),Z3699,Z3699⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5158 u78 78) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2019,Z6095,Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R (R Z7102 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z4018,(R Z7657 u116 116),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4241,(R Z7685 u116 116),(R u1 Z9 1)⟩,⟨Z972,(R (R Z5192 u78 78) u126 126),Z972,Z972⟩,⟨(R Z2055 u48 48),Z6279,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z7147 u44 44) u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨Z165,(R Z4761 u78 78),(R Z7849 u116 116),Z165⟩,⟨Z1192,(R Z5442 u126 126),Z1192,Z1192⟩,⟨Z2326,Z6754,Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z7256,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z370,(R Z4898 u48 48),Z370,Z370⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5651 u126 126),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2544 49),Z6905,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,(R (R Z7391 u44 44) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z657 79),(R Z5048 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5808 u102 102),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R Z2775 u22 22),Z7040,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3799,(R (R Z7550 u88 88) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4564,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u65 Z32 65)⟩,⟨Z988,(R Z5246 u126 126),Z988,Z988⟩,⟨Z2125,(R (R Z6475 u44 44) u108 108),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z7170 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z194,Z4800,Z194,Z194⟩,⟨(R u26 Z1291 26),(R Z5473 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2356,(R Z6796 u88 88),Z2356,Z2356⟩,⟨Z3320,(R (R Z7278 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z414 1),(R Z4922 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1737,(R Z5690 u93 93),Z1737,Z1737⟩,⟨(R u49 Z2598 49),(R Z6946 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3594,(R Z7465 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z737 15),(R Z5089 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1925,(R Z5847 u48 48),Z1925,Z1925⟩,⟨(R u127 Z2846 127),(R Z7065 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3858,Z7576,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4652,(R (R Z7789 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u86 Z1052 86),Z5274,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2156,(R (R (R Z6636 u44 44) u104 104) u108 108),Z2156,Z2156⟩,⟨(R Z3119 u116 116),(R (R Z7197 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z258,Z4836,Z258,Z258⟩,⟨Z1371,(R (R Z5505 u48 48) u126 126),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6841 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3393,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4965 u76 76) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1788,(R Z5759 u102 102),Z1788,Z1788⟩,⟨Z2662,(R (R Z6977 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3661,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5126 u78 78) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1941,(R Z5872 u126 126),Z1941,Z1941⟩,⟨Z2885,(R (R Z7088 u88 88) u104 104),Z2885,Z2885⟩,⟨Z3880,(R Z7630 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4739 u76 76) u93 93),(R (R (R Z7825 u44 44) u104 104) u108 108),(R u65 Z117 65)⟩,⟨Z1132,(R Z5299 u48 48),Z1132,Z1132⟩,⟨Z2189,(R (R Z6726 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3203 u30 30),Z7219,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4867 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1414,(R Z5620 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2527 113),(R Z6882 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7359 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z555 79),(R Z5018 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1821,(R Z5788 u126 126),Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z7014,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,(R Z7529 u88 88),Z3716,Z3716⟩⟩,⟨⟨Z917,(R (R Z5163 u78 78) u102 102),Z917,Z917⟩,⟨(R Z2027 u104 104),Z6131,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4046 u126 126),Z7663,(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R Z7738 u116 116),(R u65 Z20 65)⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨Z2104,Z6335,Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R (R Z7153 u44 44) u104 104) u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z174,(R Z4766 u78 78),Z174,Z174⟩,⟨(R Z1205 u22 22),(R Z5448 u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2338,Z6760,Z2338,Z2338⟩,⟨(R u63 Z3265 63),Z7264,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z377,(R Z4902 u126 126),Z377,Z377⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5668 u48 48) u93 93),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R Z7398 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z682,(R (R (R Z5053 u48 48) u76 76) u126 126),Z682,Z682⟩,⟨Z1893,(R (R (R Z5813 u48 48) u102 102) u126 126),Z1893,Z1893⟩,⟨(R Z2779 u22 22),(R Z7046 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3813,(R Z7556 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4577,(R Z7766 u116 116),(R u1 Z37 1)⟩,⟨Z999,(R Z5252 u93 93),Z999,Z999⟩,⟨Z2134,(R (R Z6551 u44 44) u108 108),Z2134,Z2134⟩,⟨Z3068,Z7175,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z213 1),Z4807,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1298 26),(R Z5478 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2366,(R (R Z6803 u88 88) u116 116),Z2366,Z2366⟩,⟨Z3325,(R (R Z7285 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4928 u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1758,(R (R Z5702 u48 48) u93 93),Z1758,Z1758⟩,⟨(R u113 Z2633 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R (R Z7471 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R Z5095 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,(R Z5851 u126 126),Z1929,Z1929⟩,⟨(R u127 Z2852 127),Z7069,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3862,Z7596,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4672 u126 126),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z70 65)⟩,⟨(R u86 Z1108 86),(R Z5278 u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2170,(R (R Z6676 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u63 Z3125 63),(R Z7203 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4842 u93 93),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1389 u95 95),(R Z5588 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6851 u44 44) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3433,Z7322,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4988 u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1798,Z5772,Z1798,Z1798⟩,⟨Z2667,Z6981,Z2667,Z2667⟩,⟨Z3682,(R Z7502 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5134 u48 48) u78 78) u93 93),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7092 u88 88) u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3885,Z7644,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4745 u76 76),(R (R Z7830 u104 104) u116 116),(R u65 Z128 65)⟩,⟨Z1154,(R Z5308 u48 48),Z1154,Z1154⟩,⟨(R Z2214 u44 44),(R Z6734 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3235 63),Z7225,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4873 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 Z1438 96),(R (R Z5624 u102 102) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2531 113),Z6888,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z7363 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z579,(R (R Z5022 u76 76) u102 102),Z579,Z579⟩,⟨Z1828,(R (R Z5792 u48 48) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R Z7020 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3743,(R (R Z7536 u88 88) u116 116),Z3743,Z3743⟩⟩,⟨⟨Z948,(R (R Z5174 u48 48) u78 78),Z948,Z948⟩,⟨Z2034,(R (R Z6152 u44 44) u108 108),Z2034,Z2034⟩,⟨Z2961,(R Z7130 u104 104),Z2961,Z2961⟩,⟨(R Z4096 u76 76),(R (R (R Z7668 u44 44) u104 104) u108 108),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R Z7745 u116 116),(R u65 Z24 65)⟩,⟨Z980,Z5220,Z980,Z980⟩,⟨Z2110,(R (R (R Z6381 u44 44) u88 88) u108 108),Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R Z7157 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z183,(R Z4775 u102 102),Z183,Z183⟩,⟨(R u26 Z1241 26),(R Z5452 u93 93),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2342,Z6766,Z2342,Z2342⟩,⟨(R u127 Z3296 127),(R Z7269 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4908 u76 76) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5673 u93 93) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6922,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3569,Z7422,Z3569,Z3569⟩⟩,⟨⟨(R Z696 u30 30),(R Z5063 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1911,(R Z5819 u48 48),Z1911,Z1911⟩,⟨Z2806,Z7051,Z2806,Z2806⟩,⟨Z3826,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4598 u102 102),(R (R Z7771 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5256 u93 93),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2142,Z6571,Z2142,Z2142⟩,⟨Z3093,(R (R Z7183 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z227 65),Z4811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1308 26),(R Z5490 u48 48),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2375,(R Z6815 u116 116),Z2375,Z2375⟩,⟨Z3352,(R Z7290 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z447 65),(R Z4935 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1762,(R (R Z5706 u93 93) u126 126),Z1762,Z1762⟩,⟨(R Z2645 u116 116),(R Z6957 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3639,(R (R Z7481 u44 44) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R Z5099 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,(R (R Z5859 u48 48) u126 126),Z1933,Z1933⟩,⟨Z2871,(R Z7079 u116 116),Z2871,Z2871⟩,⟨Z3868,(R Z7614 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4696 u48 48),(R (R Z7808 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R u86 Z1112 86),(R Z5283 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2180,(R (R Z6687 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z300,(R Z4847 u93 93),Z300,Z300⟩,⟨Z1394,(R Z5608 u102 102),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R (R Z6866 u104 104) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3445,(R (R Z7338 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4993 u76 76) u93 93) u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1809,(R Z5778 u126 126),Z1809,Z1809⟩,⟨Z2671,Z6997,Z2671,Z2671⟩,⟨Z3691,(R (R Z7509 u88 88) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5153 u48 48) u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,Z6079,Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z7097,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3982,(R Z7649 u116 116),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4750 u76 76) u126 126),(R (R Z7836 u44 44) u108 108),Z146⟩,⟨Z1174,(R Z5312 u126 126),Z1174,Z1174⟩,⟨(R Z2236 u108 108),(R (R Z6743 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3241 63),(R Z7235 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z354,(R Z4885 u48 48),Z354,Z354⟩,⟨(R Z1469 u30 30),(R Z5639 u48 48),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2535 113),(R Z6894 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R (R (R Z7378 u44 44) u104 104) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1837,(R (R Z5798 u48 48) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2744 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3763,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3763,Z3763⟩⟩,⟨⟨Z960,(R (R Z5179 u48 48) u78 78),Z960,Z960⟩,⟨Z2042,Z6199,Z2042,Z2042⟩,⟨Z2977,Z7135,Z2977,Z2977⟩,⟨(R Z4164 u78 78),(R Z7672 u104 104),(R Z4164 u78 78),(R Z4164 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4194,(R (R Z7680 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z969,(R (R (R Z5189 u48 48) u78 78) u126 126),Z969,Z969⟩,⟨(R Z2052 u48 48),(R Z6223 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2994,(R Z7142 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z161,(R Z4758 u78 78),(R (R (R Z7846 u44 44) u108 108) u116 116),Z161⟩,⟨(R Z1181 u95 95),Z5438,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2295,(R Z6750 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z7253,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z366,Z4891,Z366,Z366⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5648 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6901,Z2541,Z2541⟩,⟨Z3519,Z7387,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5041 u76 76) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5803 u48 48) u102 102),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2756,Z7036,Z2756,Z2756⟩,⟨Z3793,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4498 u48 48) u93 93),(R Z7752 u104 104),(R u65 Z29 65)⟩,⟨Z985,(R Z5243 u48 48),Z985,Z985⟩,⟨Z2119,Z6403,Z2119,Z2119⟩,⟨(R u127 Z3050 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z191 u76 76),Z4781,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1286 u90 90) u93 93),Z5470,(R (R Z1286 u90 90) u93 93),(R (R Z1286 u90 90) u93 93)⟩,⟨Z2348,Z6777,Z2348,Z2348⟩,⟨Z3317,(R (R Z7275 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z406,(R (R Z4918 u76 76) u78 78),Z406,Z406⟩,⟨Z1734,(R (R (R Z5679 u93 93) u102 102) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2577 113),Z6936,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3589,(R Z7450 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z731 15),(R Z5070 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1920 u102 102),(R (R Z5834 u48 48) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z7060,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3832,(R Z7566 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4619 u102 102) u126 126),(R Z7781 u104 104),(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),Z5271,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2153,(R Z6619 u116 116),Z2153,Z2153⟩,⟨Z3101,Z7192,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z239 65),Z4833,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1366,Z5500,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6824 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7307 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R Z4962 u48 48) u76 76),Z459,Z459⟩,⟨Z1783,(R Z5756 u102 102),Z1783,Z1783⟩,⟨Z2656,Z6972,Z2656,Z2656⟩,⟨Z3647,(R Z7489 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z760 15),(R Z5120 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1938,(R Z5869 u48 48),Z1938,Z1938⟩,⟨Z2882,(R Z7085 u88 88),Z2882,Z2882⟩,⟨Z3877,(R (R Z7625 u44 44) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4734 u76 76),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u1 Z104 1)⟩,⟨(R (R u86 Z1125 86) u88 88),Z5295,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R Z2185 u108 108),Z6719,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3199 u30 30),(R Z7214 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4864 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1408 26),Z5615,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2524 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z7355 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5012 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1817,(R (R Z5785 u48 48) u126 126),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u86 Z902 86),(R (R Z5159 u78 78) u102 102),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2022,Z6103,Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R Z7104 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z4026,Z7659,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4243,(R Z7686 u116 116),(R u1 Z12 1)⟩,⟨Z973,(R Z5210 u93 93),Z973,Z973⟩,⟨Z2083,(R Z6295 u88 88),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u126 126),Z7148,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨Z166,(R Z4762 u78 78),(R Z7850 u116 116),Z166⟩,⟨Z1201,(R Z5444 u93 93),Z1201,Z1201⟩,⟨Z2329,Z6756,Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R Z7258 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z372,(R Z4899 u48 48),Z372,Z372⟩,⟨Z1659,(R (R Z5663 u93 93) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6907,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,(R Z7395 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5050 u76 76) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R Z5809 u102 102),Z1871,Z1871⟩,⟨(R Z2776 u22 22),Z7043,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3800,(R (R Z7551 u88 88) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4570,(R (R Z7761 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z989,(R Z5248 u93 93),Z989,Z989⟩,⟨Z2128,(R (R Z6476 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z7171 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4801 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1292 26),(R Z5474 u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2357,(R (R Z6799 u88 88) u104 104),Z2357,Z2357⟩,⟨Z3321,Z7282,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z415 1),(R Z4924 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1752,(R (R Z5694 u48 48) u93 93),Z1752,Z1752⟩,⟨(R u49 Z2609 49),(R Z6947 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3595,Z7466,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5090 u78 78) u93 93),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1926,(R Z5848 u48 48),Z1926,Z1926⟩,⟨(R u127 Z2847 127),Z7066,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3859,(R (R Z7592 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4656,(R (R Z7790 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u86 Z1053 86),Z5275,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2167,(R (R Z6655 u44 44) u108 108),Z2167,Z2167⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7199 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z262,(R Z4837 u126 126),Z262,Z262⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6843 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R Z7316 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u26 Z475 26),(R Z4981 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1789,(R (R Z5760 u102 102) u126 126),Z1789,Z1789⟩,⟨Z2664,Z6978,Z2664,Z2664⟩,⟨Z3663,(R (R Z7498 u88 88) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5128 u78 78) u93 93),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1942,Z5963,Z1942,Z1942⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7089 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3881,(R Z7631 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4741 u76 76),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u65 Z118 65)⟩,⟨Z1133,(R Z5302 u126 126),Z1133,Z1133⟩,⟨Z2203,Z6727,Z2203,Z2203⟩,⟨(R u63 Z3232 63),(R Z7220 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4869 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1425 96),(R (R Z5621 u48 48) u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2528 113),Z6883,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3464,Z7360,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z556 79),(R Z5019 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1822,(R Z5789 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2727 113),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3724,(R Z7530 u88 88),Z3724,Z3724⟩⟩,⟨⟨Z922,(R (R (R Z5164 u78 78) u102 102) u126 126),Z922,Z922⟩,⟨(R Z2028 u104 104),Z6139,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z7116,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4062 u76 76),(R Z7664 u116 116),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4347,(R Z7741 u104 104),(R u65 Z21 65)⟩,⟨Z977,Z5216,Z977,Z977⟩,⟨Z2107,(R Z6363 u88 88),Z2107,Z2107⟩,⟨Z3018,(R Z7154 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z177,(R (R Z4767 u78 78) u126 126),Z177,Z177⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5449 u93 93),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2339,(R Z6761 u116 116),Z2339,Z2339⟩,⟨(R u63 Z3266 63),(R Z7265 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z378,(R Z4903 u126 126),Z378,Z378⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5669 u93 93),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6914 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z692 u30 30),(R Z5054 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1894,(R Z5814 u102 102),Z1894,Z1894⟩,⟨(R u86 Z2783 86),Z7047,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3814,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4585 u126 126),(R Z7767 u116 116),(R u1 Z38 1)⟩,⟨Z1004,(R Z5253 u93 93),Z1004,Z1004⟩,⟨Z2135,Z6555,Z2135,Z2135⟩,⟨Z3071,Z7176,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z221 65),Z4808,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1302 26),(R Z5479 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2367,(R Z6804 u88 88),Z2367,Z2367⟩,⟨Z3326,(R (R Z7286 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z440 65),(R Z4929 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1759 u102 102),(R (R Z5703 u48 48) u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2634 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R Z7472 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z744 79),(R Z5096 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,(R Z5853 u48 48),Z1930,Z1930⟩,⟨Z2855,Z7072,Z2855,Z2855⟩,⟨Z3863,Z7603,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4678 u48 48),(R Z7799 u104 104),(R u65 Z71 65)⟩,⟨(R u86 Z1109 86),(R Z5280 u102 102),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2171,(R (R (R Z6679 u44 44) u108 108) u116 116),Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z7205 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4843 u93 93),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1390 u95 95),(R (R Z5589 u93 93) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6853 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4989 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1799,(R Z5773 u126 126),Z1799,Z1799⟩,⟨Z2668,Z6993,Z2668,Z2668⟩,⟨Z3686,(R Z7503 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5135 u78 78) u93 93),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z6035,Z1978,Z1978⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7093 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨(R Z3959 u48 48),(R Z7645 u104 104),(R Z3959 u48 48),(R Z3959 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4747 u48 48) u76 76),(R (R Z7831 u104 104) u116 116),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5309 u48 48) u126 126),Z1167,Z1167⟩,⟨Z2229,Z6735,Z2229,Z2229⟩,⟨(R u63 Z3237 63),Z7228,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4874 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5628 u48 48),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),Z6891,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z7368,Z3491,Z3491⟩⟩,⟨⟨Z586,(R (R (R Z5025 u48 48) u76 76) u102 102),Z586,Z586⟩,⟨Z1830,(R Z5793 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2738 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3745,(R Z7537 u88 88),Z3745,Z3745⟩⟩,⟨⟨Z949,(R Z5175 u78 78),Z949,Z949⟩,⟨Z2036,Z6163,Z2036,Z2036⟩,⟨Z2965,(R (R Z7132 u44 44) u108 108),Z2965,Z2965⟩,⟨(R (R Z4106 u48 48) u76 76),(R Z7669 u104 104),(R (R Z4106 u48 48) u76 76),(R (R Z4106 u48 48) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,Z7746,(R u65 Z25 65)⟩,⟨Z981,(R Z5221 u126 126),Z981,Z981⟩,⟨Z2112,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2112,Z2112⟩,⟨(R u63 Z3025 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z186,Z4776,Z186,Z186⟩,⟨Z1277,(R (R Z5453 u93 93) u126 126),Z1277,Z1277⟩,⟨Z2343,Z6767,Z2343,Z2343⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7270,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4909 u76 76) u78 78) u93 93),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5675 u93 93) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6925 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3572,(R (R Z7429 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5064 u78 78) u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1913,(R Z5824 u48 48),Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z7052,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3827,(R (R Z7561 u88 88) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4602 u102 102),Z7774,(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5257 u93 93) u126 126),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2143,(R (R Z6583 u44 44) u108 108),Z2143,Z2143⟩,⟨(R Z3094 u44 44),(R Z7185 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4812 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5496,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6816,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3353,(R Z7291 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4936 u76 76) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1763 u102 102),(R (R Z5707 u93 93) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2652,(R Z6958 u88 88),Z2652,Z2652⟩,⟨Z3641,(R (R Z7482 u44 44) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z755 79),(R Z5100 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1934,Z5860,Z1934,Z1934⟩,⟨Z2872,Z7080,Z2872,Z2872⟩,⟨Z3873,(R (R Z7615 u104 104) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4710 u48 48),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u1 Z91 1)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R (R Z5284 u102 102) u126 126),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2181,Z6695,Z2181,Z2181⟩,⟨(R u127 Z3164 127),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4848 u93 93) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1396 26),Z5610,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2510 49),(R Z6867 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7340 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4997 u76 76) u93 93),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1812,(R Z5779 u48 48),Z1812,Z1812⟩,⟨Z2672,(R Z6998 u116 116),Z2672,Z2672⟩,⟨Z3692,(R Z7510 u88 88),Z3692,Z3692⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5154 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R (R Z6083 u44 44) u108 108),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z7098,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3998,Z7650,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z148,(R Z4751 u78 78),(R Z7840 u116 116),Z148⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5431 u93 93),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2237 u108 108),(R Z6745 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3242 63),Z7236,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z356,Z4886,Z356,Z356⟩,⟨(R Z1470 u30 30),Z5640,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2536 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R Z7379 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5032 u48 48) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1843 u44 44),(R Z5799 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2745 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3765,(R Z7542 u88 88),Z3765,Z3765⟩⟩,⟨⟨Z964,(R Z5180 u78 78),Z964,Z964⟩,⟨Z2043,Z6203,Z2043,Z2043⟩,⟨(R u26 Z2978 26),Z7136,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R (R Z4173 u48 48) u78 78),(R (R Z7673 u44 44) u108 108),(R (R Z4173 u48 48) u78 78),(R (R Z4173 u48 48) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4228,(R (R Z7681 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z970,(R Z5190 u78 78),Z970,Z970⟩,⟨Z2053,Z6227,Z2053,Z2053⟩,⟨Z3005,Z7143,Z3005,Z3005⟩⟩,⟨⟨Z162,(R (R Z4759 u78 78) u102 102),(R (R (R Z7847 u44 44) u108 108) u116 116),Z162⟩,⟨Z1188,(R Z5439 u48 48),Z1188,Z1188⟩,⟨Z2300,Z6751,Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z7254 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z368,(R Z4894 u48 48),Z368,Z368⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5649 u48 48) u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2542 49),(R Z6903 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,(R (R (R Z7389 u44 44) u108 108) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5043 u48 48) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5804 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2767,Z7038,Z2767,Z2767⟩,⟨Z3794,(R (R Z7548 u88 88) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4503 u93 93),(R (R Z7754 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z986,Z5244,Z986,Z986⟩,⟨Z2121,(R (R Z6431 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7168,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z192 u76 76),Z4782,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1287 u93 93),Z5471,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2354,(R Z6793 u88 88),Z2354,Z2354⟩,⟨Z3318,(R Z7276 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4919 u76 76) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1735,(R (R Z5683 u48 48) u93 93),Z1735,Z1735⟩,⟨(R Z2593 u116 116),(R (R Z6941 u44 44) u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3591,Z7453,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z734 15),(R Z5071 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1922 u102 102),(R Z5839 u48 48),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z7062,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3847,(R Z7571 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4634 u48 48),(R (R Z7787 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),Z5272,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,Z6623,Z2154,Z2154⟩,⟨Z3110,Z7194,Z3110,Z3110⟩⟩,⟨⟨Z244,(R Z4834 u48 48),Z244,Z244⟩,⟨Z1369,(R Z5503 u48 48),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6826 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z7308 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u26 Z471 26),(R Z4963 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1786,(R (R Z5757 u48 48) u102 102),Z1786,Z1786⟩,⟨Z2658,Z6974,Z2658,Z2658⟩,⟨Z3649,(R Z7491 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5123 u48 48) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1939,(R (R Z5870 u48 48) u126 126),Z1939,Z1939⟩,⟨Z2883,(R Z7086 u88 88),Z2883,Z2883⟩,⟨Z3878,(R (R Z7626 u44 44) u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4736 u76 76),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z1129,Z5296,Z1129,Z1129⟩,⟨(R Z2186 u108 108),Z6721,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3200 u30 30),Z7217,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z331 79),Z4865,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1409 26),(R Z5616 u126 126),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2525 113),(R Z6878 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z550 79),(R Z5013 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1818,Z5786,Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z7012,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7527 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u86 Z903 86),(R (R (R Z5161 u48 48) u78 78) u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2024 u104 104),(R Z6115 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z7105,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4034 u48 48),(R Z7660 u104 104),(R Z4034 u48 48),(R Z4034 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R Z7734 u104 104),(R u1 Z18 1)⟩,⟨Z974,Z5212,Z974,Z974⟩,⟨Z2089,Z6311,Z2089,Z2089⟩,⟨(R Z3015 u90 90),Z7150,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z167,(R (R Z4764 u48 48) u78 78),(R Z7852 u116 116),Z167⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5445 u93 93) u102 102),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2330,(R Z6757 u104 104),Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R (R Z7260 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z373,(R (R Z4900 u48 48) u126 126),Z373,Z373⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5665 u93 93),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6909,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3545,(R Z7396 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z5051 u48 48) u76 76),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z1873,(R (R Z5811 u48 48) u102 102),Z1873,Z1873⟩,⟨(R Z2777 u22 22),Z7044,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3810,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z35,(R Z4574 u48 48),(R (R Z7762 u44 44) u108 108),Z35⟩,⟨Z990,(R (R Z5249 u93 93) u102 102),Z990,Z990⟩,⟨Z2130,Z6535,Z2130,Z2130⟩,⟨(R u127 Z3062 127),Z7172,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4803,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1296 26),(R Z5475 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2358,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2358,Z2358⟩,⟨Z3322,(R (R Z7283 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4925 u76 76) u93 93),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1753,(R (R Z5698 u48 48) u93 93),Z1753,Z1753⟩,⟨(R u49 Z2610 49),(R Z6949 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),(R Z5092 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1927,(R (R Z5849 u48 48) u126 126),Z1927,Z1927⟩,⟨(R u127 Z2849 127),Z7067,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3860,(R Z7594 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4658 u48 48),(R Z7794 u116 116),(R u65 Z68 65)⟩,⟨(R Z1075 u93 93),(R Z5276 u126 126),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2168,Z6667,Z2168,Z2168⟩,⟨(R (R Z3122 u108 108) u116 116),Z7201,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4839 u93 93),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1376,(R Z5507 u126 126),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6845 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R (R Z7317 u88 88) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4982 u76 76) u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1796,(R Z5764 u48 48),Z1796,Z1796⟩,⟨Z2665,(R Z6979 u116 116),Z2665,Z2665⟩,⟨Z3665,(R Z7499 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z811,(R (R (R Z5129 u78 78) u93 93) u102 102),Z811,Z811⟩,⟨Z1943,(R (R Z6011 u44 44) u108 108),Z1943,Z1943⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z7090 u44 44) u88 88) u108 108),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3882,Z7632,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4742 u76 76) u102 102),(R Z7828 u104 104),(R u65 Z126 65)⟩,⟨Z1142,(R Z5303 u48 48),Z1142,Z1142⟩,⟨Z2204,(R Z6728 u116 116),Z2204,Z2204⟩,⟨(R u63 Z3233 63),(R (R Z7222 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4871 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1427 96),(R Z5622 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2529 113),Z6884,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z7361,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5020 u76 76) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1824,(R Z5790 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2731 113),(R Z7018 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3739,(R Z7531 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z940,(R (R Z5168 u48 48) u78 78),Z940,Z940⟩,⟨Z2031,Z6147,Z2031,Z2031⟩,⟨(R u113 Z2956 113),Z7128,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z4086 u76 76) u102 102),Z7665,(R (R Z4086 u76 76) u102 102),(R (R Z4086 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u48 48),(R (R Z7743 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z978,(R Z5218 u48 48),Z978,Z978⟩,⟨Z2108,(R Z6371 u88 88),Z2108,Z2108⟩,⟨(R u63 Z3019 63),(R (R Z7155 u104 104) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z179,(R Z4772 u93 93),Z179,Z179⟩,⟨Z1235,(R (R Z5450 u48 48) u93 93),Z1235,Z1235⟩,⟨Z2340,Z6762,Z2340,Z2340⟩,⟨(R u63 Z3269 63),(R (R Z7267 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z380,(R (R Z4904 u76 76) u78 78),Z380,Z380⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5670 u93 93),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6915,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3564,(R (R Z7408 u88 88) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5055 u76 76) u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1896,(R (R Z5815 u102 102) u126 126),Z1896,Z1896⟩,⟨(R u86 Z2792 86),(R (R Z7048 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3817,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4587 u126 126),Z7768,(R u1 Z39 1)⟩,⟨Z1010,(R (R Z5254 u48 48) u93 93),Z1010,Z1010⟩,⟨Z2136,(R Z6559 u116 116),Z2136,Z2136⟩,⟨Z3086,Z7178,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),(R Z4809 u48 48),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1303 26),(R (R Z5480 u102 102) u126 126),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2368,(R Z6805 u88 88),Z2368,Z2368⟩,⟨Z3328,(R Z7287 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4933 u48 48) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1760 u102 102),(R (R (R Z5704 u48 48) u93 93) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6955 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,(R Z7476 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),(R Z5097 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,(R Z5857 u48 48),Z1931,Z1931⟩,⟨Z2859,Z7074,Z2859,Z2859⟩,⟨Z3864,Z7604,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z87,(R Z4680 u48 48),(R (R Z7800 u104 104) u116 116),Z87⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5281 u48 48) u102 102),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2172,(R (R Z6683 u44 44) u108 108),Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R Z7206 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4845 u48 48) u93 93),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1392 u95 95),(R (R Z5594 u48 48) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2504 u104 104),(R (R (R Z6864 u44 44) u104 104) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3437,Z7333,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4990 u76 76) u126 126),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1800,(R Z5775 u48 48),Z1800,Z1800⟩,⟨Z2669,(R Z6994 u104 104),Z2669,Z2669⟩,⟨Z3689,(R (R Z7505 u88 88) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5137 u78 78) u93 93) u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6063,Z1989,Z1989⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7094 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨(R Z3974 u76 76),(R (R Z7647 u44 44) u108 108),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4748 u76 76),(R Z7832 u104 104),(R u65 Z130 65)⟩,⟨Z1168,Z5310,Z1168,Z1168⟩,⟨Z2230,Z6738,Z2230,Z2230⟩,⟨(R u63 Z3238 63),(R Z7231 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z349,(R (R Z4875 u102 102) u126 126),Z349,Z349⟩,⟨Z1467,(R Z5634 u48 48),Z1467,Z1467⟩,⟨(R u113 Z2533 113),Z6892,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7370 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5026 u76 76) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1831,(R Z5796 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2739 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3746,(R Z7538 u88 88),Z3746,Z3746⟩⟩,⟨⟨Z950,(R Z5176 u78 78),Z950,Z950⟩,⟨Z2037,(R Z6177 u88 88),Z2037,Z2037⟩,⟨Z2966,Z7133,Z2966,Z2966⟩,⟨(R Z4130 u78 78),(R (R Z7670 u104 104) u116 116),(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4366 u126 126),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z982,Z5237,Z982,Z982⟩,⟨Z2113,(R Z6387 u88 88),Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z188 u76 76),Z4777,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5464 u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2344,(R Z6772 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3298 127),Z7271,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4911 u76 76) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1712,(R (R (R Z5676 u48 48) u93 93) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2574 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3574,Z7433,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z726 15),(R Z5066 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1917,(R Z5828 u48 48),Z1917,Z1917⟩,⟨(R u63 Z2815 63),(R Z7054 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3829,(R Z7562 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4606 u48 48) u102 102),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u1 Z43 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5268 u102 102),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2144,Z6595,Z2144,Z2144⟩,⟨(R Z3095 u44 44),Z7186,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4828,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5497,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6817,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3357,Z7292,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z450 65),(R Z4953 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1765,(R Z5753 u102 102),Z1765,Z1765⟩,⟨Z2653,(R (R Z6966 u44 44) u108 108),Z2653,Z2653⟩,⟨Z3642,(R Z7486 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5101 u78 78) u126 126),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1935,(R Z5863 u48 48),Z1935,Z1935⟩,⟨Z2875,Z7081,Z2875,Z2875⟩,⟨Z3874,(R Z7616 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4714 u48 48),(R (R Z7810 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5288 u48 48),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2182,(R Z6703 u116 116),Z2182,Z2182⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z7211 u88 88),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4859 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1397 26),Z5612,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2514 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7341,Z3452,Z3452⟩⟩,⟨⟨Z512,(R (R (R Z4998 u48 48) u76 76) u93 93),Z512,Z512⟩,⟨Z1813,Z5780,Z1813,Z1813⟩,⟨Z2673,Z6999,Z2673,Z2673⟩,⟨Z3694,(R Z7511 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5155 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R Z6084 u44 44) u108 108),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z7099,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4002 u93 93),(R Z7653 u104 104),(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨Z158,(R Z4753 u78 78),(R (R (R Z7843 u44 44) u108 108) u116 116),Z158⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5434 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2238 u108 108),Z6746,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3247 63),Z7249,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z359,Z4887,Z359,Z359⟩,⟨(R Z1471 u30 30),(R Z5643 u48 48),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2537 113),(R Z6898 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R (R Z7380 u104 104) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z591 u44 44),(R Z5033 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1848,(R Z5800 u102 102),Z1848,Z1848⟩,⟨Z2750,Z7032,Z2750,Z2750⟩,⟨Z3767,(R (R Z7543 u88 88) u116 116),Z3767,Z3767⟩⟩,⟨⟨Z965,(R (R Z5183 u48 48) u78 78),Z965,Z965⟩,⟨Z2046,Z6211,Z2046,Z2046⟩,⟨(R u26 Z2981 26),Z7137,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R (R Z4174 u48 48) u78 78),(R Z7675 u116 116),(R (R Z4174 u48 48) u78 78),(R (R Z4174 u48 48) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4238 u48 48),Z7683,(R u1 Z8 1)⟩,⟨Z971,(R (R Z5191 u78 78) u126 126),Z971,Z971⟩,⟨(R Z2054 u48 48),Z6255,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z3012 u126 126),Z7144,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z164,(R Z4760 u78 78),(R (R Z7848 u44 44) u108 108),Z164⟩,⟨Z1189,Z5441,Z1189,Z1189⟩,⟨Z2319,Z6752,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z7255,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z369,Z4895,Z369,Z369⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5650,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u49 Z2543 49),Z6904,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3539,(R (R Z7390 u44 44) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z643,(R (R Z5047 u48 48) u76 76),Z643,Z643⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5807 u48 48) u102 102),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2774,(R Z7039 u88 88),Z2774,Z2774⟩,⟨Z3795,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4554 u102 102),(R (R Z7759 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z987,Z5245,Z987,Z987⟩,⟨Z2122,Z6435,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z7169,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4783 u126 126),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1290 26),(R Z5472 u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2355,(R Z6794 u88 88),Z2355,Z2355⟩,⟨Z3319,(R Z7277 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1736,(R (R Z5689 u48 48) u93 93),Z1736,Z1736⟩,⟨(R u49 Z2597 49),(R Z6943 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,(R Z7461 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5072 u78 78) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z5843 u48 48),Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R (R Z7063 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3854,(R (R Z7573 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4636 u48 48),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z64 65)⟩,⟨(R Z1048 u22 22),(R Z5273 u48 48),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2155,Z2155⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7195 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z247,Z4835,Z247,Z247⟩,⟨Z1370,(R Z5504 u48 48),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6839,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R (R Z7313 u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z472,(R Z4964 u76 76),Z472,Z472⟩,⟨Z1787,(R Z5758 u102 102),Z1787,Z1787⟩,⟨Z2661,(R Z6975 u104 104),Z2661,Z2661⟩,⟨Z3658,(R (R Z7494 u88 88) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5124 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1940,(R (R Z5871 u48 48) u126 126),Z1940,Z1940⟩,⟨Z2884,(R Z7087 u88 88),Z2884,Z2884⟩,⟨Z3879,(R Z7627 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4738 u76 76),(R (R (R (R Z7824 u44 44) u104 104) u108 108) u116 116),(R u65 Z116 65)⟩,⟨Z1130,(R Z5297 u126 126),Z1130,Z1130⟩,⟨(R Z2188 u108 108),Z6723,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3201 u30 30),Z7218,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z334 79),Z4866,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1410 26),(R Z5618 u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2526 113),(R Z6881 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,(R (R Z7357 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5017 u48 48) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1819,(R Z5787 u126 126),Z1819,Z1819⟩,⟨(R u49 Z2713 49),(R Z7013 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3706,(R (R Z7528 u88 88) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5162 u78 78) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2025 u104 104),Z6123,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7111 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4042,(R (R Z7662 u44 44) u108 108),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4322 u93 93),(R (R Z7736 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z975,(R Z5213 u102 102),Z975,Z975⟩,⟨Z2090,(R (R Z6331 u44 44) u108 108),Z2090,Z2090⟩,⟨(R (R Z3016 u90 90) u126 126),Z7151,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z173,(R Z4765 u78 78),Z173,Z173⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5447 u93 93),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2331,(R (R Z6759 u44 44) u108 108),Z2331,Z2331⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7263,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z374,Z4901,Z374,Z374⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5667 u93 93),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6910 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,Z7397,Z3546,Z3546⟩⟩,⟨⟨Z676,(R (R Z5052 u48 48) u76 76),Z676,Z676⟩,⟨Z1892,(R (R Z5812 u48 48) u102 102),Z1892,Z1892⟩,⟨(R Z2778 u22 22),Z7045,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3811,(R Z7553 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4576 u48 48),Z7764,(R u1 Z36 1)⟩,⟨Z998,(R Z5251 u93 93),Z998,Z998⟩,⟨Z2133,Z6539,Z2133,Z2133⟩,⟨(R u127 Z3063 127),(R Z7174 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4804 u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1297 26),(R (R Z5477 u48 48) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2365,(R Z6802 u88 88),Z2365,Z2365⟩,⟨Z3324,(R (R (R Z7284 u44 44) u108 108) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z434 65),(R Z4927 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1754,(R Z5699 u93 93),Z1754,Z1754⟩,⟨(R u113 Z2632 113),(R Z6951 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z7470 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5093 u78 78) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1928,Z5850,Z1928,Z1928⟩,⟨(R u127 Z2850 127),(R Z7068 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3861,Z7595,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4660 u48 48),(R Z7795 u116 116),(R u65 Z69 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5277 u102 102),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2169,(R (R Z6675 u44 44) u108 108),Z2169,Z2169⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7202 u88 88),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4840 u93 93) u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1388 u95 95),(R Z5508 u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6849 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7318 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4987 u48 48) u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1797,(R Z5770 u48 48),Z1797,Z1797⟩,⟨Z2666,Z6980,Z2666,Z2666⟩,⟨Z3680,(R Z7500 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5131 u78 78) u93 93),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,Z6023,Z1944,Z1944⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7091 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3883,Z7643,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4744 u76 76),(R Z7829 u104 104),(R u65 Z127 65)⟩,⟨Z1153,(R Z5307 u48 48),Z1153,Z1153⟩,⟨(R Z2211 u44 44),Z6731,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3234 63),(R Z7224 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4872 u48 48) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1429,(R Z5623 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2530 113),(R Z6887 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,Z7362,Z3488,Z3488⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5021 u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1825,(R Z5791 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2732 113),(R (R Z7019 u104 104) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3742,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3742,Z3742⟩⟩,⟨⟨Z941,(R Z5169 u78 78),Z941,Z941⟩,⟨Z2033,(R (R Z6151 u44 44) u108 108),Z2033,Z2033⟩,⟨(R u113 Z2958 113),Z7129,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R (R Z4088 u76 76) u102 102),(R Z7667 u104 104),(R (R Z4088 u76 76) u102 102),(R (R Z4088 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4357,Z7744,(R u65 Z23 65)⟩,⟨Z979,Z5219,Z979,Z979⟩,⟨Z2109,(R Z6379 u88 88),Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R Z7156 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z180,Z4774,Z180,Z180⟩,⟨(R u26 Z1236 26),(R Z5451 u93 93),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2341,Z6763,Z2341,Z2341⟩,⟨(R u127 Z3295 127),Z7268,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z390,(R (R Z4906 u76 76) u78 78),Z390,Z390⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5671 u93 93) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6920,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,(R Z7409 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z695 u30 30),(R Z5058 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1897,(R (R Z5816 u102 102) u126 126),Z1897,Z1897⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7050 u116 116),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3823,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4596 u102 102),(R Z7769 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5255 u93 93),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2141,Z6563,Z2141,Z2141⟩,⟨(R Z3092 u44 44),(R Z7181 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1304 26),(R Z5484 u48 48),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2369 u48 48),(R (R Z6813 u44 44) u108 108),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3341,Z7288,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z446 65),(R Z4934 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1761 u102 102),(R Z5705 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6956 u88 88) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5098 u48 48) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,(R Z5858 u48 48),Z1932,Z1932⟩,⟨Z2860,(R (R Z7077 u44 44) u108 108),Z2860,Z2860⟩,⟨Z3866,(R (R (R Z7613 u44 44) u104 104) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4694 u48 48),(R Z7801 u104 104),Z88⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5282 u102 102),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2179,(R (R Z6684 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u63 Z3140 63),(R Z7207 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4846 u93 93),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1393 u95 95),(R Z5595 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6865 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3439,(R Z7336 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4992 u76 76) u93 93),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨Z2670,(R (R Z6996 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3690,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5148 u78 78) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1990,Z6071,Z1990,Z1990⟩,⟨Z2912,Z7095,Z2912,Z2912⟩,⟨(R Z3978 u78 78),Z7648,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R Z4749 u76 76),(R (R (R Z7834 u44 44) u108 108) u116 116),Z141⟩,⟨Z1171,(R Z5311 u126 126),Z1171,Z1171⟩,⟨Z2235,Z6739,Z2235,Z2235⟩,⟨(R u63 Z3239 63),(R (R Z7233 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z353,(R Z4879 u48 48),Z353,Z353⟩,⟨(R Z1468 u30 30),Z5635,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2534 113),Z6893,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7375,Z3495,Z3495⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5027 u76 76) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1834,(R Z5797 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R (R Z7539 u88 88) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z951,(R (R Z5177 u78 78) u126 126),Z951,Z951⟩,⟨Z2040,(R Z6179 u88 88),Z2040,Z2040⟩,⟨(R u26 Z2969 26),(R Z7134 u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨(R (R Z4156 u78 78) u102 102),(R Z7671 u104 104),(R (R Z4156 u78 78) u102 102),(R (R Z4156 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4444,(R Z7750 u104 104),(R u65 Z27 65)⟩,⟨Z983,(R Z5238 u102 102),Z983,Z983⟩,⟨Z2115,(R (R Z6389 u88 88) u116 116),Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4778,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1283 u90 90) u93 93),Z5468,(R (R Z1283 u90 90) u93 93),(R (R Z1283 u90 90) u93 93)⟩,⟨Z2345,(R (R Z6774 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7273 u44 44) u104 104) u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4912 u76 76) u78 78) u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1723,(R (R Z5677 u93 93) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2575 113),(R Z6929 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3575,Z7445,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),(R Z5067 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1918 u102 102),(R Z5832 u48 48),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z7055,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3830,(R (R Z7564 u88 88) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4608 u48 48) u102 102),(R Z7778 u104 104),(R u1 Z44 1)⟩,⟨Z1023,Z5269,Z1023,Z1023⟩,⟨Z2145,(R (R Z6611 u44 44) u108 108),Z2145,Z2145⟩,⟨(R Z3096 u44 44),(R Z7188 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4829 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1362,(R Z5498 u126 126),Z1362,Z1362⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6819,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3372,(R (R Z7302 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4954 u76 76) u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1770,(R Z5754 u102 102),Z1770,Z1770⟩,⟨Z2654,(R Z6968 u116 116),Z2654,Z2654⟩,⟨Z3644,(R Z7487 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z758,(R Z5117 u78 78),Z758,Z758⟩,⟨Z1936,(R Z5864 u48 48),Z1936,Z1936⟩,⟨Z2878,(R Z7082 u88 88),Z2878,Z2878⟩,⟨Z3875,(R Z7617 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4718 u48 48) u126 126),Z7813,(R u1 Z100 1)⟩,⟨(R u86 Z1121 86),Z5289,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2183 u108 108),Z6713,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3194,(R (R Z7212 u88 88) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z309 15),Z4861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1398 26),(R Z5613 u48 48),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2515 49),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z7342,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4999 u76 76) u93 93),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1814,(R Z5783 u48 48),Z1814,Z1814⟩,⟨Z2700,(R (R Z7004 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3697,(R Z7523 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z864,(R (R Z5156 u78 78) u126 126),Z864,Z864⟩,⟨Z2016,(R Z6091 u116 116),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7100 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z4014 u102 102),(R (R Z7655 u44 44) u108 108),(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨Z159,(R Z4755 u78 78),(R (R Z7844 u44 44) u108 108),Z159⟩,⟨(R (R Z1179 u88 88) u95 95),Z5436,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2240 u108 108),Z6747,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7250 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z364,(R Z4888 u126 126),Z364,Z364⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5644,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6899,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,(R Z7381 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5038 u48 48) u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5801 u102 102) u126 126),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2753,(R Z7034 u116 116),Z2753,Z2753⟩,⟨Z3769,(R Z7544 u88 88),Z3769,Z3769⟩⟩,⟨⟨Z966,(R (R Z5187 u48 48) u78 78),Z966,Z966⟩,⟨Z2049,(R (R Z6215 u44 44) u108 108),Z2049,Z2049⟩,⟨(R u26 Z2984 26),(R Z7138 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R (R Z4175 u48 48) u78 78),(R (R Z7678 u44 44) u108 108),(R (R Z4175 u48 48) u78 78),(R (R Z4175 u48 48) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29413 ok29413)
