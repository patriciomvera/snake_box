import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s39141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 111062083518506) (lf 57349)) (node (lf 15503646887) (lf 15033983072) (lf 15503646887) (lf 15503646887)) (node (lf 15839396042) (lf 8265006130714777223212) (lf 15839396042) (lf 15839396042)) (node (lf 16040943819) (lf 945837291984273428) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3539291) (lf 134154378182736) (lf 11476787339)) (node (lf 7583686673) (lf 95667175669776) (lf 7583686673) (lf 7583686673)) (node (lf 8929206034056095482002) (lf 954868679756480564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 10939924496) (lf 9002983986652628320312) (lf 46732801155093)) (node (lf 94902964506261946789871642) (lf 1080958476085461016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709622509781) (lf 123158187999296) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153055660596461752) (lf 8707691939896383438856) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 85837127663781805736230924) (lf 1008913530458210348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 100066027552796) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 105013293342740) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 114359142055956) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204359) (lf 3350935) (lf 129754318340146) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1135023665269669972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 9298113870836938735660) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 12819333180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723237347941498886) (lf 3260771) (lf 7453313359374526644262) (lf 81605370723237347941498886)) (node (lf 1089973376620322978) (lf 100065222246416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 981901273039798324) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 111057050501194) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 100066497314840) (lf 7969930291925018607676) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 12885426200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868874) (lf 116562057658446) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084829) (lf 11408850956) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319067) (lf 105564055535668) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 123155772080156) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 936823495659749384) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 7674674278363839266836) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 114361826410556) (lf 10000343173)) (node (lf 4094009387) (lf 1135039060579942512) (lf 4094009387) (lf 4094009387)) (node (lf 15101206735) (lf 7822284274044454305838) (lf 15101206735) (lf 15101206735)) (node (lf 7584210991) (lf 14093639762) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 3178869) (lf 7969822200036403380274) (lf 5435957261)) (node (lf 11363716799950966136852) (lf 131951059927056) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704470204565) (lf 8043645207327418089526) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1062968266563772504) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 878304192388087836) (lf 8707908141265799938108) (lf 84626873552489231146975240)) (node (lf 68723839311925) (lf 1080980466318344216) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839366271999406669852) (lf 131956025983066) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653501) (lf 1062942977795899404) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830105) (lf 954870335600754742) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 9298167905236374257692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 93464864047116) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 9002893894868871446548) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 118760544075846) (lf 13356032135)) (node (lf 1433647) (lf 8264843985735028801552) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 8265123225404600696878) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8657969261) (lf 882796792805621798) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 3408255) (lf 7674755362948341383224) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 774704900767711256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 9298023806540972556346) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577667257) (lf 93467615510536) (lf 16577667257) (lf 16577667257))) (node (node (lf 14698111123) (lf 107213926858796) (lf 9003074071839315427408) (lf 14698111123)) (node (lf 139101174472877) (lf 9297933718055750565916) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471084095471648) (lf 8265105231896812109908) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 1098987168514752524) (lf 2105595) (lf 2105595))) (node (node (lf 1008911880453062800) (lf 1080971125435793466) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 1135001672419278892) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145191) (lf 129757338238988) (lf 16175145191) (lf 16175145191)) (node (lf 3391773) (lf 101166210285606) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3359031) (lf 129753781469226) (lf 548869)) (node (lf 12416508041) (lf 954876383787122766) (lf 12416508041) (lf 12416508041)) (node (lf 44535523139655) (lf 116559775957036) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 81370236551188) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3342685) (lf 134154512400466) (lf 13624500363)) (node (lf 7583834129) (lf 8855220860888101011472) (lf 7583834129) (lf 7583834129)) (node (lf 64327403610195) (lf 1080969471201902644) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679219) (lf 107758515617860) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 954870333050617872) (lf 7674728343549600366652) (lf 83418980840614172431630340)) (node (lf 103916399648939) (lf 927837185984806936) (lf 103916399648939) (lf 103916399648939)) (node (lf 123159866687700) (lf 8265069192104676802624) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255135803) (lf 7969930263337716285448) (lf 8255135803) (lf 8255135803))) (node (node (lf 87971467575444) (lf 1135014320024813612) (lf 87971467575444) (lf 87971467575444)) (node (lf 869299194305118368) (lf 8264979100320919928860) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925351) (lf 666607518017028104) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 127553281785876) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3506497) (lf 108863999754296) (lf 1335435)) (node (lf 129204361732267) (lf 1008923975214694486) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 9298140892434703007788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 14966882372) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892722831) (lf 3211625) (lf 7748515307749944885286) (lf 13892722831)) (node (lf 33538930286643) (lf 8264979093723850162192) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 1008923970718318644) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781667380) (lf 1004421478118785104) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14429642899) (lf 117658683621400) (lf 9002947960054632546364) (lf 14429642899)) (node (lf 35738222026805) (lf 1080969471201902616) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 131955220676686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 13153894412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 117658683621428) (lf 1826977) (lf 1826977)) (node (lf 1459212463387459588) (lf 8043708243428550230044) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852564549) (lf 1004421473286946824) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 8560117993903508357140) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3195211) (lf 129754989428796) (lf 1105927)) (node (lf 59926403964941) (lf 79168327057424) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573265) (lf 9298023799943902789678) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 14967046232) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170760) (lf 3309941) (lf 7969840214434912895026) (lf 87970662170760)) (node (lf 65424633258023) (lf 8855364976076177129488) (lf 65424633258023) (lf 65424633258023)) (node (lf 9002984002601856041108) (lf 116560447045686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023639) (lf 129749620613212) (lf 2023639) (lf 2023639))) (node (node (lf 84628054252200188107210760) (lf 954852741669879836) (lf 9002947964452679057476) (lf 84628054252200188107210760)) (node (lf 33538661785629) (lf 1135026961187029016) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 138554572243056) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 846777889042399244) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214797329) (lf 1080963977066709046) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 95669054717996) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 108858027065356) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 7969930269934786052116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188959098322862084) (lf 3342675) (lf 134153707094086) (lf 1188959098322862084)) (node (lf 131403384971407) (lf 774698304234946576) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 864791188308672564) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279995991999184976) (lf 1004418177973239864) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 107212047581200) (lf 8707773031077955321912) (lf 12013723795)) (node (lf 1515577) (lf 954848888546885656) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 131953878499386) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 107761266884616) (lf 16443580633) (lf 16443580633))) (node (node (lf 8043618171440365453450) (lf 878304193461829676) (lf 1098997064119582808) (lf 8043618171440365453450)) (node (lf 1135012671898730668) (lf 8855220867485170778140) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1013431976446263456) (lf 9298140914424935563348) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2105535) (lf 1098993765584617484) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 13087801408) (lf 1368227) (lf 1368227)) (node (lf 15772377291) (lf 7896026213243641315372) (lf 15772377291) (lf 15772377291)) (node (lf 16175145189) (lf 14966489108) (lf 16175145189) (lf 16175145189)) (node (lf 3359007) (lf 114360350015526) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 107764085456946) (lf 286739)) (node (lf 12349390984) (lf 1080977171206242382) (lf 12349390984) (lf 12349390984)) (node (lf 100949364644900102929465358) (lf 131952938975276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 12819152934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 134154915053656) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 9664102416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995624981) (lf 14362001460) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 1008895936393117712) (lf 7969885255928744820796) (lf 117108525670533)) (node (lf 138001394393259) (lf 116553870114840) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 9298113881832055013440) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598971) (lf 9932275724) (lf 16980598971) (lf 16980598971))) (node (node (lf 103364831715476) (lf 13087653934) (lf 103364831715476) (lf 103364831715476)) (node (lf 1153027620231119008) (lf 8043645193033766928412) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 14966390792) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 7748380189865518874644) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 118759604551736) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1135024766928781398) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 864786790262145070) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177901) (lf 14966898758) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892706439) (lf 3195245) (lf 8560226090190170095654) (lf 13892706439)) (node (lf 64325524299827) (lf 8265006115321614434320) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771155) (lf 1135030259721961524) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549875) (lf 1004421478253002834) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 138551552344088) (lf 8707809062073997606972) (lf 963870385950048390)) (node (lf 33539064504365) (lf 14362001432) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 123159530176596) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 14093533196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826971) (lf 131952334995508) (lf 1826971) (lf 1826971)) (node (lf 15369674949) (lf 8265096193911231774748) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 1098983321566609416) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 7674692292762348781588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 118760409858116) (lf 9597689991)) (node (lf 59927477723149) (lf 1008885487810838544) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174948497) (lf 119858445107246) (lf 16174948497) (lf 16174948497)) (node (lf 16040911055) (lf 15570108511) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233928) (lf 3219847) (lf 9002956961756329164850) (lf 936836693155233928)) (node (lf 101717107957927) (lf 9298113855443775946768) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 138550679928886) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 828737101985054728) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 972885277826285636) (lf 3959660571)) (node (lf 95509714830349899516968988) (lf 6420241642551826022428) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1827035) (lf 8043744299713359953998) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1062950674377408524) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 12483584058) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 819749693805723692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 122609505796108) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 945837291782946836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9731907719) (lf 3424599) (lf 13556744266) (lf 9731907719)) (node (lf 1071961176664260750) (lf 7600833256674315042832) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 864793387331960884) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 1099000916973879352) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161436819) (lf 878297594512916496) (lf 936849883737489464) (lf 14161436819)) (node (lf 35737953542169) (lf 1134992876326060056) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 9298113878533520130106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248886969) (lf 9127559176) (lf 17248886969) (lf 17248886969))) (node (node (lf 51129505521677) (lf 11543273516) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898615964) (lf 864776894657495068) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 843877) (lf 8265123247394833252438) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 91269397528596) (lf 2056383) (lf 2056383))) (node (node (lf 10846928735012479320070) (lf 13825761358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 7084387488397454164012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1004403881905946644) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 127554489745446) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 115460666966066) (lf 1204357)) (node (lf 127555698213000) (lf 963886881576763476) (lf 127555698213000) (lf 127555698213000)) (node (lf 131405666967755) (lf 7896161321232462676012) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590572) (lf 12819251250) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3539297) (lf 129757942218856) (lf 1171471)) (node (lf 133603213631667) (lf 1008885487811067920) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076869) (lf 16912449588) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 936859779543466058) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 1134996725959720976) (lf 909830484996472892) (lf 116558232961156)) (node (lf 138001260109979) (lf 1008906378532012056) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 9298140903429819285568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 972858889278226444) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 1080971124630487086) (lf 221199) (lf 221199)) (node (lf 614467) (lf 113260167282716) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1004410478170505224) (lf 1990819) (lf 1990819)) (node (lf 2105537) (lf 9002812830075578630164) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 134152767569976) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 1135026965952036954) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791076880) (lf 7084369475098456277038) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484269) (lf 13960208464) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 3342701) (lf 6936777505910978658346) (lf 1140973581)) (node (lf 64325255864341) (lf 116557896908816) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 7822257256844736544822) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549845) (lf 1099000918718709842) (lf 16980549845) (lf 16980549845))) (node (node (lf 31337759285257) (lf 107212853116956) (lf 9002983988851651575868) (lf 31337759285257)) (node (lf 68723570860077) (lf 954876376337989656) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 123159664394326) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245757) (lf 15838576652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564815) (lf 837769597188259894) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 8265123215508996046876) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1564684) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 9002857866071852417044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 134153572876356) (lf 11208351879)) (node (lf 15839109290) (lf 702640710196887568) (lf 15839109290) (lf 15839109290)) (node (lf 50033618231379) (lf 8043735274921919152174) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 15839518828) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3506557) (lf 7969876246530466807864) (lf 5570207763)) (node (lf 135802102669479) (lf 9298140877041540218896) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 8855446061760190873654) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896665) (lf 81372987424776) (lf 16577896665) (lf 16577896665))) (node (node (lf 10537361547) (lf 1080971123422527516) (lf 9002956978249003581520) (lf 10537361547)) (node (lf 103916399599773) (lf 7822194192156302082076) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555800657) (lf 8855419053356566134862) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007727) (lf 972880879511109644) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 981886984287633466) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 954857684640104492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1621357445551800420) (lf 122610042732556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408153) (lf 1062930883168403476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2885787659) (lf 3277145) (lf 118761215164496) (lf 2885787659)) (node (lf 3154485265) (lf 9297933711458680799248) (lf 3154485265) (lf 3154485265)) (node (lf 8929206034056162730178) (lf 1008908577555300404) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1085498367919587536) (lf 103360469106748) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 29139004497941) (lf 878301992559493136) (lf 945857082992246840) (lf 29139004497941)) (node (lf 1581241) (lf 11543085080) (lf 1581241) (lf 1581241)) (node (lf 53332287348761) (lf 113262583201856) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913526968) (lf 6789203534629336137736) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 51131384569869) (lf 963864889196724268) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 981870486713958428) (lf 516143) (lf 516143)) (node (lf 942183) (lf 8855446081551400173658) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 103364025614356) (lf 1958111) (lf 1958111))) (node (node (lf 12282355879) (lf 14362894422) (lf 12282355879) (lf 12282355879)) (node (lf 15906513093) (lf 9297996777246626889772) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 891794096455729172) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 101166478721066) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 114360618450986) (lf 90117)) (node (lf 15503515783) (lf 16107462768) (lf 15503515783) (lf 15503515783)) (node (lf 15839346884) (lf 8855301941074556616748) (lf 15839346884) (lf 15839346884)) (node (lf 16040943787) (lf 1004418175557320724) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3178845) (lf 118761349382226) (lf 13624270987)) (node (lf 4362444817) (lf 7822203192758487072784) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 963875879145439284) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1004418178778546244) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 13087408144) (lf 1062950674377703480) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 1135001672419213336) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384981) (lf 131954281152576) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 7674692286165279014920) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1080958479508570156) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 7822239228152575868956) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 122607492390962) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 115458653700116) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335431) (lf 3375425) (lf 134152364916786) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 8043744281021662281772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 14966816828) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956875) (lf 3309923) (lf 7674692302657953431590) (lf 9731956875)) (node (lf 1089971177395601554) (lf 8264961079325340647440) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 1008922871206674484) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 1044946171204460618) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838675991) (lf 105564055535640) (lf 936852082760745020) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 954868679756480536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999919527894007962) (lf 117661569302606) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889558109) (lf 11945787404) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1319063) (lf 1335348) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 131951865233436) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1004417075240370184) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7748461254658811691028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 118759872987196) (lf 13221568645)) (node (lf 3020251149) (lf 702640708586242064) (lf 3020251149) (lf 3020251149)) (node (lf 16174948559) (lf 7896071250339426730030) (lf 16174948559) (lf 16174948559)) (node (lf 7449731119) (lf 14966997074) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957257) (lf 3195253) (lf 828760194145517618) (lf 5435957257)) (node (lf 1499191) (lf 138548129792016) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 8265006136212335362102) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 1098997069152944216) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054144109948558278664) (lf 864780749122306076) (lf 9003056046445689634876) (lf 84628054144109948558278664)) (node (lf 35738221912093) (lf 1135023662652096536) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492372788973043740) (lf 138553095848026) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 828760191729549324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2214830097) (lf 963877534855512118) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 9298239962830412316700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 97862910623756) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 7748524305053594992660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 13288308806) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 8855139796094808195088) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020455122562727954) (lf 8855446057362144362542) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194641) (lf 882798991828877354) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 3506559) (lf 7748542339243313807416) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 85765396856856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 116560715481146) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985321) (lf 97865662087176) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627467) (lf 819749701120606252) (lf 972892974407680082) (lf 12550627467)) (node (lf 139101174472861) (lf 783712100559470620) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471083827036192) (lf 9298122900026426048596) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105591) (lf 972891874627551244) (lf 2105591) (lf 2105591))) (node (node (lf 319523) (lf 1135009371618508858) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 7084369473998944649260) (lf 14698537163) (lf 14698537163)) (node (lf 16175145191) (lf 134153237331980) (lf 16175145191) (lf 16175145191)) (node (lf 3440925) (lf 103365233573926) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3408183) (lf 134151828045866) (lf 90119)) (node (lf 15637880999) (lf 963883580894396494) (lf 15637880999) (lf 15637880999)) (node (lf 61028331806795) (lf 117659287601196) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224444023324234301610) (lf 1044916484390510612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 909820593553129611) (lf 3318163) (lf 14496268376) (lf 909820593553129611)) (node (lf 1369155862459154448) (lf 9297942718657935556624) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 48933972369429) (lf 1135012667535654964) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 1044942872669577284) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 963859940119330832) (lf 7969876248729490063420) (lf 83418980840616371454885892)) (node (lf 103916399648923) (lf 1080959575597105176) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 8043735284817523802176) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 936823495458422792) (lf 16980599027) (lf 16980599027))) (node (node (lf 846764701413228692) (lf 107214061076526) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231151800) (lf 9297996768450533867548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1004384089891045384) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 129752305074196) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597579) (lf 3522881) (lf 111063023042616) (lf 1597579)) (node (lf 102815948431499) (lf 1008923977362178134) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 8855446056262632734764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 13288128575) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 3260777) (lf 9002893904764476096550) (lf 11745222795)) (node (lf 31339638579221) (lf 105562780467216) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1008926169741606964) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 114355585384528) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159239) (lf 117660831105048) (lf 7969939299124273365052) (lf 12282159239)) (node (lf 35738222026797) (lf 1135012667535654936) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817045) (lf 138552290541646) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 13288128524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 117660831105076) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 8265069172313467502620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906709733) (lf 74773166784520) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 8707691946493453205524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 134153036005436) (lf 2617319431)) (node (lf 4094009357) (lf 864770297587499024) (lf 4094009357) (lf 4094009357)) (node (lf 132505178595473) (lf 113261375242286) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 778332) (lf 16175194287) (lf 16175194287))) (node (node (lf 936836693155233928) (lf 3252619) (lf 846774592655032370) (lf 936836693155233928)) (node (lf 93694038668630720082395158) (lf 8043735258429244735504) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 117659958689846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023607) (lf 134155384815708) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252200188107194376) (lf 954870333855924252) (lf 7969939303522319876164) (lf 84628054252200188107194376)) (node (lf 68723570810925) (lf 1080987063388209176) (lf 68723570810925) (lf 68723570810925)) (node (lf 778327) (lf 8043735292514105196622) (lf 778327) (lf 778327)) (node (lf 1153060609606910140) (lf 936849882931986444) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4362346521) (lf 1080971125167358006) (lf 4362346521) (lf 4362346521)) (node (lf 127008023044231) (lf 7822203208151649861676) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 111057050353676) (lf 16040911015) (lf 16040911015)) (node (lf 3211535) (lf 936830092528189460) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188963496369373188) (lf 3391829) (lf 114362765934666) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 6715389541134645952528) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 12214255668) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107241) (lf 972882535221231672) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 9002920936257845018680) (lf 14161207443)) (node (lf 35737953558581) (lf 981870486713761816) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 138550948364346) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580601) (lf 111059801817096) (lf 16443580601) (lf 16443580601))) (node (node (lf 1286173) (lf 864785697394393132) (lf 1062977062656868444) (lf 1286173)) (node (lf 1135012671898730652) (lf 9297942725255005323292) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564909216) (lf 8855446078252865290324) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056439) (lf 118753430536204) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 8264961094718503436332) (lf 14698504331) (lf 14698504331)) (node (lf 1908965) (lf 747678908379611156) (lf 1908965) (lf 1908965)) (node (lf 3408159) (lf 115459861659686) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 108863597101106) (lf 77978150488493595035746308)) (node (lf 15570763942) (lf 1080977173353726030) (lf 15570763942) (lf 15570763942)) (node (lf 100949364644900102929432590) (lf 138550008840236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630956) (lf 14966636582) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 15570108508) (lf 9887652990688889487364)) (node (lf 92487031319405306755432466) (lf 954842291477315600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158341) (lf 14630469684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1004417079401119814) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 1008913528579162128) (lf 891816086486958140) (lf 85771907383428)) (node (lf 138001394393243) (lf 131948911951896) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398212635) (lf 8265105220901695832128) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 828743699054886924) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 954870335063883822) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 8265006121918684200988) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004400582565707784) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 9002758786880050085908) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3227973) (lf 12348784696) (lf 1089541)) (node (lf 129204361715851) (lf 1008926176385433690) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 11677368366) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484325) (lf 13557555274) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892968591) (lf 3244397) (lf 8707800042780114944038) (lf 13892968591)) (node (lf 64324987412501) (lf 8855301925681393827856) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 1135039055815114804) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662549) (lf 115455097012306) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 774708756574732316) (lf 972880879779774524) (lf 31337759301653)) (node (lf 33539064504349) (lf 15033171992) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 131955623329876) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852565098911132447113276) (lf 14496235532) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237135) (lf 131954482479156) (lf 1237135) (lf 1237135)) (node (lf 14295801989) (lf 8855392004271011168284) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 1099000913752653832) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 7969840197942238478356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 13154091076) (lf 10134560903)) (node (lf 130304812884139) (lf 1080943082922508304) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353681) (lf 123156980039726) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911023) (lf 15571083368) (lf 16040911023) (lf 16040911023))) (node (node (lf 114359947894920) (lf 3375485) (lf 7674692312553558081592) (lf 114359947894920)) (node (lf 101717107957911) (lf 8265105194513416765456) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254355) (lf 7896161326730020814902) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 846751500762972168) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 9002983993249698086980) (lf 6107144219)) (node (lf 106115557187757) (lf 774704901304713244) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827031) (lf 8265105228598277226574) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 909830483788398604) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 13087752250) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 837764092583641132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 115455096930316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 9002956945263654748180) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9731907717) (lf 3178841) (lf 129755928952906) (lf 9731907717)) (node (lf 1071961176664227982) (lf 7822194185559232315408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 12482723892) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419347153) (lf 882808887433527356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 89619861766160) (lf 8560226100085774745656) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 783720896249823256) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 8855419042361449857082) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 127552476479496) (lf 17248755897) (lf 17248755897))) (node (node (lf 33537050976269) (lf 13087637548) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 10469408796) (lf 532543) (lf 532543)) (node (lf 876645) (lf 9298140915524447191126) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 93468420816916) (lf 2023663) (lf 2023663))) (node (node (lf 10847144912193109418018) (lf 13826023502) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14027415749) (lf 102266124582956) (lf 14027415749) (lf 14027415749)) (node (lf 7315742763) (lf 846758100181942292) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 129753513033766) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 118759201898546) (lf 1335429)) (node (lf 15570763912) (lf 981901280086278228) (lf 15570763912) (lf 15570763912)) (node (lf 131405666967751) (lf 8043735273822407524396) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314358828) (lf 14966734898) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3154255887) (lf 3162467) (lf 134155988795496) (lf 3154255887)) (node (lf 133602945163411) (lf 1080943082922737680) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672078421) (lf 1008919572671742004) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315699) (lf 945866978798223434) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 1135014318145765392) (lf 8560199080687033729084) (lf 954848892909928580)) (node (lf 138001260044443) (lf 864793387331960856) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 8855446067257749012544) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 81370034634764) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 1135014320159031342) (lf 778267) (lf 778267)) (node (lf 680003) (lf 116558702215196) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 891817738707189768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 6936804515414115024916) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 107764756545596) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1080987066810892384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513271052884099088) (lf 8855256906177794457646) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 9298240007368016167084) (lf 13959422032) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973577) (lf 3285391) (lf 7674692304856976687146) (lf 1140973577)) (node (lf 64325524299797) (lf 117657408552976) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771141) (lf 105565330604086) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 118753631895640) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 819744752848519196) (lf 1044938474623041596) (lf 48929945329673)) (node (lf 68723570860061) (lf 1008919572671741976) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 131955757547606) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 16375513100) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826959) (lf 864791194952532022) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 8855419025868775440412) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 778252) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 7748515297854340235284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 111063962566726) (lf 13355835527)) (node (lf 129754989961386) (lf 7084252365015470014480) (lf 129754989961386) (lf 129754989961386)) (node (lf 47834460741651) (lf 8265096203806836424750) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584211025) (lf 16376127604) (lf 7584211025) (lf 7584211025))) (node (node (lf 5570224147) (lf 3539325) (lf 882806688208945208) (lf 5570224147)) (node (lf 100617327796375) (lf 8855446040869469945872) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 105565599039546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896633) (lf 7674512142180183867400) (lf 16577896633) (lf 16577896633))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 1062963868517236816) (lf 12550643867)) (node (lf 139100906021037) (lf 8043555121041219354652) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537232) (lf 9298140911126400680014) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007711) (lf 103360267517964) (lf 1007711) (lf 1007711))) (node (node (lf 12953329809) (lf 981891933633462330) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 981879282806980652) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 197919140266084) (lf 6376095756) (lf 197919140266084) (lf 197919140266084)) (node (lf 3424537) (lf 1098959680724238356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033271307) (lf 3359067) (lf 13959397456) (lf 5033271307)) (node (lf 7583686701) (lf 783705503489703952) (lf 7583686701) (lf 7583686701)) (node (lf 8043744303020015894674) (lf 1080966172666970164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837136) (lf 891820484734795844) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190542357) (lf 837759150552727568) (lf 9002956965054864048184) (lf 46731190542357)) (node (lf 1531963) (lf 954857684640038936) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 116561118134336) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153056760913395896) (lf 7969795155348894924808) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 85835946946058649289785356) (lf 963877534184423468) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 1008892084880834588) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 9298167939321234718810) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 107762072190996) (lf 1958079) (lf 1958079))) (node (node (lf 11745419399) (lf 14631067738) (lf 11745419399) (lf 11745419399)) (node (lf 129756332376260) (lf 105564659515436) (lf 129756332376260) (lf 129756332376260)) (node (lf 16846266603) (lf 909808494965243924) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 103365502009386) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 118758665027626) (lf 155653)) (node (lf 127005875364007) (lf 16107724912) (lf 127005875364007) (lf 127005875364007)) (node (lf 15839396036) (lf 9298023798844391161900) (lf 15839396036) (lf 15839396036)) (node (lf 16846250187) (lf 972858889748545556) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3244381) (lf 14093615186) (lf 11476885643)) (node (lf 7583834157) (lf 7895990169053459496976) (lf 7583834157) (lf 7583834157)) (node (lf 51133264076883) (lf 981890277923356724) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255348851) (lf 972885278027612228) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980732527781374738436) (lf 927831143100301328) (lf 1098979471933538360) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 864786790262095896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 138551351017536) (lf 15101272279) (lf 15101272279)) (node (lf 8389615707) (lf 7969840191345168711688) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 1080971124496269356) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575929) (lf 7084387479601361141788) (lf 4362575929) (lf 4362575929)) (node (lf 1876163) (lf 74773166129160) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 118757188632596) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3408193) (lf 103366441533496) (lf 1597575)) (node (lf 102816082665643) (lf 981902377450422358) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 8265105209906579554348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 13154902084) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956871) (lf 3342691) (lf 7969840207837843128358) (lf 9731956871)) (node (lf 1089973376418857106) (lf 8855256889685120040976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 1080980466318344244) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 945870277333106768) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 1335320) (lf 8560226102284798001212) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 981890277923356696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331868826) (lf 119860592590926) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 12348489740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319055) (lf 1597492) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 138548935098396) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1004418174752014344) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 7969822183543728963604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 12617220156) (lf 13221666949)) (node (lf 7315234859) (lf 774698303697911824) (lf 7315234859) (lf 7315234859)) (node (lf 14027448465) (lf 8265006131814288850990) (lf 14027448465) (lf 14027448465)) (node (lf 16175194347) (lf 14497079384) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697059465) (lf 3228021) (lf 8707691962986127622194) (lf 114908697059465)) (node (lf 31339772796967) (lf 7896134284241535614992) (lf 31339772796967) (lf 31339772796967)) (node (lf 972894631594852500) (lf 8855301946572114755638) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023667) (lf 1099000919121363032) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252200188107210772) (lf 10940022812) (lf 9003074060844199149628) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 1008923970718318616) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 131956428636256) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 846774590507466764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346525) (lf 981891933365026870) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 783720896652492844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 103360468844556) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 7748542319452104507412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3227987) (lf 127556637229126) (lf 1122313)) (node (lf 96218744414351) (lf 9297861653864642740240) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 9298167915131978907694) (lf 120410953392339) (lf 120410953392339)) (node (lf 8657969257) (lf 1004403883919212594) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013707411) (lf 3539327) (lf 7969903268128231079992) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 864776894657298456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 117660227125306) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985305) (lf 101164197019656) (lf 17248985305) (lf 17248985305))) (node (node (lf 14698111115) (lf 878301994438541356) (lf 9002984000946279481426) (lf 14698111115)) (node (lf 139100905906333) (lf 7084333436405832597532) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709622460577) (lf 8265123246295321624660) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105583) (lf 114355383959564) (lf 2105583) (lf 2105583))) (node (node (lf 352291) (lf 1135014320964337722) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 100067101294636) (lf 15772278987) (lf 15772278987)) (node (lf 1908967) (lf 12819005460) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 108862791794726) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 101167015591986) (lf 155655)) (node (lf 15637733513) (lf 1008919577168183374) (lf 15637733513) (lf 15637733513)) (node (lf 44535523139599) (lf 119858310889516) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 1062930883168428052) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 3375457) (lf 127557845188696) (lf 24740957921293)) (node (lf 1466419) (lf 837748699420852240) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 13825065012) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 1062957271447494724) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371656237060) (lf 981874338628845584) (lf 882808887232200764) (lf 83418980840616371656237060)) (node (lf 138001394393267) (lf 105557411659800) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 8265096213702441074752) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 7969939270536971042824) (lf 16980599019) (lf 16980599019))) (node (node (lf 103364831715482) (lf 878301994572759086) (lf 103364831715482) (lf 103364831715482)) (node (lf 9445602264933595545760) (lf 105563585773596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892547) (lf 12818907144) (lf 1892547) (lf 1892547)) (node (lf 2105597) (lf 134150351650836) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1335443) (lf 3547567) (lf 114361557975096) (lf 1335443)) (node (lf 129205167038635) (lf 1080981569252753494) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 9298167914032467279916) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 13289119814) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 3309929) (lf 7748569350945473429542) (lf 13892706443)) (node (lf 64325255864371) (lf 7822284257551779889168) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400518164) (lf 1135026961187029044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676543674628493180980) (lf 1099000918584492112) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642887) (lf 131952334995480) (lf 945859282015502396) (lf 14429642887)) (node (lf 35738222026781) (lf 13825064984) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 117661971955796) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 13556596748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269903) (lf 119859854393396) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 7896161312436369653788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 1044909887320743944) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 9002839851673342902292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 114362363281476) (lf 4764803079)) (node (lf 7315365933) (lf 9663873040) (lf 7315365933) (lf 7315365933)) (node (lf 16175079633) (lf 116559910174766) (lf 16175079633) (lf 16175079633)) (node (lf 16040943823) (lf 1826908) (lf 16040943823) (lf 16040943823))) (node (node (lf 114358941237384) (lf 3449251) (lf 8560226096787239862322) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 8265096187314162008080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070629994644) (lf 123157516910646) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577880279) (lf 666607512983797768) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 963859940924637212) (lf 945863680062013508) (lf 1269787)) (node (lf 68723570810909) (lf 1135030259721961496) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 8265096221399022469198) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 972878680487821324) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865442498) (lf 8264925065921484406828) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 122609103093772) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 9002947938064399990804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188963496839159814) (lf 3359063) (lf 115462277578826) (lf 1188963496839159814)) (node (lf 855780147877691534) (lf 7084324422609508073488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 954863182198259764) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107217) (lf 1004421476508172344) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013756563) (lf 878287698908119056) (lf 7748569360841078079544) (lf 12013756563)) (node (lf 31339772813337) (lf 1008892084880637976) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 8043735281518988918842) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443449529) (lf 114358336749576) (lf 16443449529) (lf 16443449529))) (node (node (lf 51129237069845) (lf 11543085091) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401632412) (lf 819740897712701468) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564843680) (lf 9298167936022699835476) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056431) (lf 129749620588556) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 8855256905078282829868) (lf 15772246155) (lf 15772246155)) (node (lf 1974505) (lf 1004400583371014164) (lf 1974505) (lf 1974505)) (node (lf 3440927) (lf 118758396592166) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 111062620389426) (lf 1106053)) (node (lf 15570616456) (lf 1135020368882270286) (lf 15570616456) (lf 15570616456)) (node (lf 100949364644899552838074382) (lf 8265069181109560524844) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144620) (lf 12819185706) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 15838576732) (lf 9887652997285959254020)) (node (lf 92487031319406406267060242) (lf 963849490866274320) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 46734814781461) (lf 15033172020) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 108858027245638) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 1080953530431176720) (lf 7674755365147364638780) (lf 954848892909928580)) (node (lf 102816351084699) (lf 864791188308672536) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072694811) (lf 8855401031261475225664) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 936830091722391564) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 981891932828155950) (lf 778273) (lf 778273)) (node (lf 565315) (lf 8855301932278463594524) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1004403881100640264) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 7231925398996240449556) (lf 2105585) (lf 2105585)))) (node (node (node (lf 872488965) (lf 3260741) (lf 127555697705016) (lf 872488965)) (node (lf 6862972516324592599178) (lf 1080983768276009050) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192721) (lf 954858784151732270) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590573) (lf 13556768842) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 9002947947960004640806) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 9298023783451228373008) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319301) (lf 7084387493895012302902) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 122609640112210) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143619751945) (lf 878296495806578716) (lf 8560262131081817030716) (lf 18143619751945)) (node (lf 68723570860085) (lf 16107044888) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 138552693194836) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 753676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564823) (lf 138549404860468) (lf 1564823) (lf 1564823)) (node (lf 15369543813) (lf 9298113862040845713436) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 81370235961356) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 846758099980615700) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 127556503011396) (lf 11208302727)) (node (lf 12617883818) (lf 1134986279256260624) (lf 12617883818) (lf 12617883818)) (node (lf 1080987069898670224) (lf 131953073193006) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 15839256684) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3391869) (lf 846777891189915704) (lf 1204243)) (node (lf 135802102669491) (lf 8855401004873196158992) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 8265096208204882935862) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 972852292208394248) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 1008913529384468508) (lf 1098986069003305028) (lf 6107389979)) (node (lf 106115557187741) (lf 7084324429206577840156) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 9298122896727891165262) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 936852081955274764) (lf 1056863) (lf 1056863))) (node (node (lf 10805813393) (lf 954865386523361338) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 864785690750517292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 122609640030220) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 972858889547218964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79174032212100) (lf 3211609) (lf 134153975529546) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 8264916043329066860560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 954865381221548084) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445818464107210014928) (lf 909830485197799484) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 107212047810576) (lf 8707800052675719594040) (lf 1220629)) (node (lf 12953526455) (lf 94561490010136) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 8855446063959214129210) (lf 53332287348821) (lf 53332287348821)) (node (lf 15638143161) (lf 129751499767816) (lf 15638143161) (lf 15638143161))) (node (node (lf 51129237020685) (lf 927848737165393964) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 927827290380206108) (lf 516155) (lf 516155)) (node (lf 942181) (lf 8855446079352376918102) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 97866467393556) (lf 2023647) (lf 2023647))) (node (node (lf 10847144907794593103878) (lf 14228414548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513099) (lf 7822257251347178405932) (lf 15906513099) (lf 15906513099)) (node (lf 8255266891) (lf 882786897200971796) (lf 8255266891) (lf 8255266891)) (node (lf 3211559) (lf 134151559610406) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 11946131506) (lf 1597573)) (node (lf 1400875) (lf 1008922877850550356) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 8265096202707324796972) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 12819300408) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 3195235) (lf 134156257230956) (lf 5301739535)) (node (lf 133603213598867) (lf 1134986279256490000) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076821) (lf 1135020364117164084) (lf 51133264076821) (lf 51133264076821)) (node (lf 16309182643) (lf 972888576562495562) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747780) (lf 107213926793240) (lf 8707773033276978577468) (lf 116558702747780)) (node (lf 7010609527555859234970) (lf 12482723864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 9298167925027583557696) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 1062930883167813644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 107214597963828) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 117658213859356) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 909801897895477256) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 7231952420594004721684) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 108864268189756) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1080987068958376032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 102266258800686) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 14966980688) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 3457393) (lf 6936804531906789441586) (lf 1140957193)) (node (lf 11363464596172608782356) (lf 119856431841296) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311307415701) (lf 7822284278442500816950) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 122610042765400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846101) (lf 878301993364799516) (lf 1062952873400959036) (lf 48932092846101)) (node (lf 35738221977645) (lf 981901273039798296) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 138552827412566) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 1098969576328445964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 12215148598) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 9298140883638609985564) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 1826828) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 7969876226739257507860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 114362497499206) (lf 11208417415)) (node (lf 129754989961386) (lf 85771570872336) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438020456222141603906) (lf 8855392014166615818286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129722695761) (lf 16375513183) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570256915) (lf 3359103) (lf 9002893914660080746552) (lf 5570256915)) (node (lf 135801968320663) (lf 9298167898639304491024) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 7822284280641524072506) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577798361) (lf 7748299118475156291592) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 1098992666073071696) (lf 14698127515)) (node (lf 139100906021021) (lf 8264916049926136627228) (lf 139100906021021) (lf 139100906021021)) (node (lf 106389051217826615441096736) (lf 9298167932724164952142) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 974959) (lf 1044938474622779404) (lf 974959) (lf 974959))) (node (node (lf 15100813457) (lf 1008913531397734458) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 1008900880973856812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 197919610052710) (lf 127550328922124) (lf 197919610052710) (lf 197919610052710)) (node (lf 3490073) (lf 8707908119275567382548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 5033385995) (lf 3391835) (lf 127557308317776) (lf 5033385995)) (node (lf 4362461201) (lf 6715398548333900709904) (lf 4362461201) (lf 4362461201)) (node (lf 8929188018558074372242) (lf 1135009369000722484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731804368) (lf 909834883244310596) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 29138736029701) (lf 878304191582781456) (lf 972878680756518968) (lf 29138736029701)) (node (lf 32439015923739) (lf 963864884028997656) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549291054346977364) (lf 117660629778496) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1108019664322756792) (lf 7674674271766769500168) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 85837127663781805736280084) (lf 981879287706239020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1080949679992504348) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 9298239996915272777818) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 108861583835156) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15503581351) (lf 14631329882) (lf 15503581351) (lf 15503581351)) (node (lf 13960298692) (lf 7822284272944942678060) (lf 13960298692) (lf 13960298692)) (node (lf 15906726091) (lf 1004413777510744084) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 107763548586026) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 127554758180906) (lf 286725)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 113261241024556) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 1004421474092253204) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3277149) (lf 129756465823826) (lf 13624369291)) (node (lf 7583670289) (lf 8264925050528321617936) (lf 7583670289) (lf 7583670289)) (node (lf 48933972369477) (lf 1008911876090232884) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679251) (lf 1004421477313478724) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237074) (lf 954852740864573456) (lf 8707908139066776682552) (lf 83418980840616371656237074)) (node (lf 94905178124558541550600218) (lf 11677319192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 8043708263219759530048) (lf 15101272277) (lf 15101272277)) (node (lf 8389615675) (lf 7969903241739952013320) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413228692) (lf 1135001675037114412) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241696) (lf 102265050841116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 122604673400840) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 9932865556) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3440961) (lf 107764488110136) (lf 1204363)) (node (lf 96218878664843) (lf 981902379597906006) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 8265123224305089069100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 13154115652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239183) (lf 3178857) (lf 846767995585265702) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 102264245534736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 1135023662652096564) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1004418179583852624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159251) (lf 1597464) (lf 8707800054874742849596) (lf 12282159251)) (node (lf 1548349) (lf 1008911876090232856) (lf 1548349) (lf 1548349)) (node (lf 1126021967331803290) (lf 123159127523406) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366077) (lf 12616957964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564833) (lf 116561319460916) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139394) (lf 7822347314543632957468) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315693637) (lf 972852292678778888) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 828743701471100948) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107762072748165) (lf 3162443) (lf 127555966140476) (lf 107762072748165)) (node (lf 33538124898317) (lf 783705503086870544) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353743) (lf 8855301942174068244526) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 14496292952) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817673) (lf 3277173) (lf 7674692309255023198258) (lf 114909770817673)) (node (lf 30239992635415) (lf 8043708236831480463376) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109332) (lf 113261912113206) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023655) (lf 127550328922204) (lf 2023655) (lf 2023655))) (node (node (lf 84628054252196339615170568) (lf 13087506460) (lf 7748569367438147846212) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 1008926169741606936) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 138553498501216) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1098976173398310924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 7084333445201925619756) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 107758515421196) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 7748569341049868779540) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9739988966106397196292) (lf 3277139) (lf 129755660517446) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 6420241635954756255760) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 9298239972726016966702) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584161873) (lf 1099000916571226162) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 1597475) (lf 909828285973217336) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 10469212184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 123157785346106) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 103363220307976) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698373275) (lf 837764099630121004) (lf 1098993765584699474) (lf 14698373275)) (node (lf 864795044787617948) (lf 95667980976156) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564909264) (lf 8855419056655101018196) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105567) (lf 115454895603724) (lf 2105567) (lf 2105567))) (node (node (lf 417827) (lf 12886237248) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 7822239236948668891180) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 9932890132) (lf 16175145189) (lf 16175145189)) (node (lf 3522845) (lf 111061815083046) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 103366038880306) (lf 155659)) (node (lf 15637880969) (lf 1008919579315667022) (lf 15637880969) (lf 15637880969)) (node (lf 43435743043599) (lf 123156845821996) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930661) (lf 1099000914557960212) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 129756868477016) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 864770297587728400) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 14227767348) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 981891930814890000) (lf 9002893916859104002108) (lf 117108525670547)) (node (lf 103916399583387) (lf 426008) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278171) (lf 8855392024062220468288) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599003) (lf 945830694713180168) (lf 16980599003) (lf 16980599003))) (node (node (lf 103364630364308) (lf 11678277678) (lf 103364630364308) (lf 103364630364308)) (node (lf 1153027620231151776) (lf 7822284264148849655836) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 9127583752) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 7231871355800711905300) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3178821) (lf 115461069619256) (lf 1597587)) (node (lf 102816082649227) (lf 1135024764781297750) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 9298239971626505338924) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 13288333382) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222791) (lf 3178861) (lf 936839988132839462) (lf 11745222791)) (node (lf 33538661834773) (lf 7896071233846752313360) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530437) (lf 1080987063388209204) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936101521842143284) (lf 972892974609006674) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14429905047) (lf 131954482479128) (lf 8560235109484052758588) (lf 14429905047)) (node (lf 68723839311931) (lf 14227767320) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 119860995244116) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 13959299084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564827) (lf 123158389325876) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 8043735265026314502172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1062924286098661384) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 7231970434992514236436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 115461874925636) (lf 4765048839)) (node (lf 7315234829) (lf 954842291477086224) (lf 7315234829) (lf 7315234829)) (node (lf 15101206673) (lf 117659421818926) (lf 15101206673) (lf 15101206673)) (node (lf 16040943791) (lf 15570821224) (lf 16040943791) (lf 16040943791))) (node (node (lf 114359947894926) (lf 3187075) (lf 8707800049377184710706) (lf 114359947894926)) (node (lf 93696104730989123407757334) (lf 8855391997673941401616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 9126903816) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378251) (lf 963877533110681628) (lf 9002956971651933814852) (lf 1946378251)) (node (lf 68723570745373) (lf 1135039055815114776) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843423) (lf 9298113889528636407886) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256956) (lf 101161244229644) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 4362346513) (lf 864793393975787578) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 8855220876281263800364) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 114355585286156) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 7969939277134040809492) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188963496839159812) (lf 3408215) (lf 118760812511306) (lf 1188963496839159812)) (node (lf 1071961176664260774) (lf 94567664025616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 1008906378532012084) (lf 133604958691475) (lf 133604958691475)) (node (lf 141303419347177) (lf 1098983324787834936) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 774708755769425936) (lf 7969930289725995352120) (lf 14161240211)) (node (lf 35737953558553) (lf 1080949679992307736) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061472918) (lf 8265096210403906191418) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 118756383326216) (lf 17248887001) (lf 17248887001))) (node (node (lf 51129237069837) (lf 11544059948) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429847708) (lf 837755296490618908) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 9445746397715736690848) (lf 9298239993616737894484) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2056415) (lf 134148203970572) (lf 2056415) (lf 2056415))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 9297978762848117375020) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 828743701672427540) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 11140825126) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 114361155321906) (lf 1138821)) (node (lf 127555698213000) (lf 963886879429279828) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912858300615) (lf 8855364991469339918380) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 14966669354) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 16375513180) (lf 9887652997286160605188)) (node (lf 102816619585683) (lf 981863889644191760) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 16107044916) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1062958370959122502) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558702747794) (lf 1080971122617221136) (lf 7969903270327254335548) (lf 116558702747794)) (node (lf 138001260109995) (lf 12214255640) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 8265123235300205346880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 945837291111350284) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 1008913530592428078) (lf 221207) (lf 221207)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 882780300131205128) (lf 1990851) (lf 1990851)) (node (lf 2105569) (lf 7748434233061047418900) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 129754720993336) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 1135026963804553306) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1513271053890756686) (lf 1080959575597154350) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15906676909) (lf 14966931530) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 3309933) (lf 9002956955159259398182) (lf 1187857)) (node (lf 64325524332597) (lf 113259361976336) (lf 64325524332597) (lf 64325524332597)) (node (lf 117112149942421) (lf 102266795671606) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 1062964968028889170) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188949) (lf 878297595318222876) (lf 8707836083671761879100) (lf 31338296188949)) (node (lf 33539064438813) (lf 16912449560) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 119861129461846) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 15570108428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826967) (lf 138551552344116) (lf 1826967) (lf 1826967)) (node (lf 1026937276495052932) (lf 8265105201110486532124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008067021611204) (lf 122605478772748) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3227913) (lf 8707709960891962720276) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 129755526299716) (lf 13355786375)) (node (lf 129754989961386) (lf 6420169578360718196752) (lf 129754989961386) (lf 129754989961386)) (node (lf 1728595) (lf 138550143057966) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 15838576735) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3416479) (lf 7748515317645549535288) (lf 3422724115)) (node (lf 101717107859607) (lf 8265123208911926280208) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 8265105215404137693238) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896681) (lf 74772964802568) (lf 16577896681) (lf 16577896681))) (node (node (lf 10537361555) (lf 1080953531236483100) (lf 1062960569982353482) (lf 10537361555)) (node (lf 139101174472891) (lf 94568469331996) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 945859281344233484) (lf 1007735) (lf 1007735))) (node (node (lf 12953329821) (lf 963872585778118714) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 11543150636) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 118753631862796) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375385) (lf 9002983966861419020308) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3227993) (lf 115462680232016) (lf 1138699)) (node (lf 4362461229) (lf 8855211853688846254096) (lf 4362461229) (lf 4362461229)) (node (lf 133605361344659) (lf 981886979388424244) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837160) (lf 105015977672764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46730922074131) (lf 819744752043212816) (lf 7969939296925250109496) (lf 46730922074131)) (node (lf 1515703) (lf 864785690750451736) (lf 1515703) (lf 1515703)) (node (lf 48934106603545) (lf 9298167921729048674362) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153056760913527000) (lf 134149546344456) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 51131384569877) (lf 954857689941966892) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 954848888547082268) (lf 516151) (lf 516151)) (node (lf 876647) (lf 9298167937122211463254) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 101165002326036) (lf 2023615) (lf 2023615))) (node (node (lf 10847144912192639614982) (lf 14228676692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906463941) (lf 8855274919476792344620) (lf 15906463941) (lf 15906463941)) (node (lf 7181262891) (lf 1004410478975811604) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 97867943788586) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 127555295051826) (lf 1138823)) (node (lf 32438747504683) (lf 1080980469741125716) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 8855392013067104190508) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177963) (lf 14966784056) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301985295) (lf 3228003) (lf 6936777503711955402790) (lf 5301985295)) (node (lf 837769598262853778) (lf 7084369458605781860368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610181) (lf 963886874261880884) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1004421477716131914) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 13086654488) (lf 7748569363040101335100) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1008908577555300376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855771) (lf 9298239982621621616704) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 11140382732) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 107214866432052) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 119857237147676) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1004413776705437704) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 7305739396888977145876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 111063291478076) (lf 4630683653)) (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756624) (lf 105564793733166) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211023) (lf 14094426194) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3482023) (lf 7674674294856513683506) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 123154966773776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 7896071254737473241142) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 1044953867785855064) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846089) (lf 837759151358033948) (lf 1098981670956793916) (lf 48932092846089)) (node (lf 35738221977629) (lf 1008922871206674456) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861204) (lf 123159932829786) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 936842186350477324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 13087719478) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 8855446047466539712540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 105014769303564) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 882786896999645204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 115462009143366) (lf 13355901063)) (node (lf 15839232173) (lf 7822122127965194256400) (lf 15839232173) (lf 15839232173)) (node (lf 102157552558725185994768402) (lf 8855401021365870575662) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584194665) (lf 16376389748) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 3383707) (lf 7453376419664914595896) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 9298239956233342550032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 8265006138411358617658) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798329) (lf 666607517815701512) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627475) (lf 94568939159596) (lf 9003056057440805912656) (lf 12550627475)) (node (lf 106115557073053) (lf 8855211860285916020764) (lf 106115557073053) (lf 106115557073053)) (node (lf 106390194929471084095537184) (lf 8043744303011894837332) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 1062952873400696844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15101075617) (lf 1080966176089964602) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 1080958476085526572) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 197919610052708) (lf 129749620613132) (lf 197919610052708) (lf 197919610052708)) (node (lf 3375389) (lf 93469628776486) (lf 3375389) (lf 3375389)))) (node (node (node (lf 5033517067) (lf 3490139) (lf 129756331606096) (lf 5033517067)) (node (lf 7583834159) (lf 7084333429808762830864) (lf 7583834159) (lf 7583834159)) (node (lf 8929206032956583854226) (lf 12885426228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011597586640) (lf 936856481008582724) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46730922074117) (lf 864780748316999696) (lf 8707836081472738623544) (lf 46730922074117)) (node (lf 67623924949035) (lf 1008900880973791256) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691792317210438565912) (lf 119859653066816) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153056760108089528) (lf 828737104401334280) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 85837127663781805736280076) (lf 981891932693938220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1134992876326256668) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 9298240000213807661152) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 111060607123476) (lf 2105473) (lf 2105473))) (node (node (lf 12282290311) (lf 15033720928) (lf 12282290311) (lf 12282290311)) (node (lf 129756332376260) (lf 8043645201829859950636) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906726059) (lf 936830092729516052) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 108863060230186) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p39141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a62a785688acf153c2b3456d8a9e15b2952c39f25494a1e1d19286a4e707ac939524983ae49228eac55323a948260f69208a3c70dfc8f152bb828a4ae644887db919a1f6a3f5c7eb033d4ade01f83aca4af495c1d6480d919a203295ac05903794ace3258676a5631aac1d68f93906e23227c7cf8f1f254abe0eb838ea55b1f4c46452ab8b9e171c37c52a98c3a189c2cd52a78efa09ac0de52a580c217441ea52a3815e02ac01843ad872a0eb28bcc5470f16157a854c16322f13e467c884890946127c7dd4f919f22125c2498fbc9f233f3c255914a88fb0e8c23e4f8f9f1e3e4425590a89f1f125c2498f8ea5430e0405391c6a53f125c8a6529d838e22640be87e7905a1f9a94dc1550e12116428b52998e220c7a2b1c5470ac50ede02183b6a52f191c322859aa52b151c0e385390abd4a4e7e091530916453a948cfdb22aa12548b350b78ec61dac3a250ab872a00fc0849257075911f634e847c9f273e4c85b8495215511f6078847ca51f0e84304859a86430df4190528d81ce11fa945d28b091a1214828528ba106126482752899c9a390c2428e48a50f15442a98478a50b173c2e5877ca507089418f429183ce0a42940c3a301ce11f293fc7110641483e3c7920ea4fb0e8c23e47bb915a222c3dd527b873e17141e8527983aa0d7493a432386fa0c8a93bc37d0e220c8a93ac15b031949ce3048089047549c60ea80ce84e70e04139526f86f6075c1c44f41849a09047a0526d8b46176a935c26f24d3194c327859a87530e541d447fd84921ff27a6cf4d027e04ec7894f4d9e9a04e478c43918f3e0e42933c5a3075949961f884190809498e06080c31da149863b587610dfd497e1be868f0d260c9292ec03d075d088e0f2807f04450ebe2d383ae8ffb169c2f9839503ca01e401e82230ffa0eba41bc88b106d1f4e44587d2a4b7218446788c10d5549661ca817523ba480c92bc8390fab20843ea52558b02160c38e5253820605f2928c5ab0b8e4892927c37b0f3e077c1c6524d8f3e077c1c7524b814e033a924c363248f1e4c1c752458f0a0e1a921c5470f0e10d42b0524183b60e3a91fc3950b4e0eaa91ec6890946035c084829101a61f3291dd2250f1a1df2911c1dd244515be3cf856ea4731b7c378877c900701fc11040d3919e200a066c0d3034a03322b7c54f03be15ba91bc0a9019548d60788480859b0ddc16652338e0220c2918c039075548be1cf805b01660f52916c4f509f22d0a14dc03123360a6c171522b8aa646740188157037948a6447922791ae1f82912c70d0e16166a911c0a701a148863008656a43f0dec3cc82f5072148761bd8390a4371c3c3a544278aaa02cc21352198e2611ac2925217814e033290ac829112b225c44a52138e120554182521186fa1c64907c6450ef915ae2a7856aa41b15441be871b0ef9482e35c8748a4131a7407882a2a40f029c902c1db0191064634686c70b35063e0c781a1032147be2be91ef0c31480e15984ab01ae042a900c5bf009e0f0a3dac0850b1e16342c4823d02be00c2380c8d10f691bf638087630df947fe3c78744a3fb1c3c3a251fb82d6044a8fcc86d11be1f5a8fbc7250c3147d63d1882ea3e716142bf83d0a3e315f48f7c8af119e226a8f6c72509521ab28f5c0b700e947a62f88614a3cf0c3c0de51e5875618648f0c8331167232c45947fda3c21ff28f1c6d5025e0b8a423c84723c3233c41751df803e005c03a51dd8b5200fc25583aea3b719bc335877ca3b31a6c38d82a4a3af125c06c810aa3ab1b5409784eca3a7071c0cf855f0fd2237c44647d191761f428e8c847119e1efa8e7c6d70dc61df28e6c175012d472e324867aa39306940d182730ee60b928e3c64b04e504763878524822f047400c8116a38b3b3c1278ef4a387153c2b7461b8dba1bbc3be46178c3615cc30b467fa376044a33cc6790eca19fa8e0c5f10c3146fe2cd86570d1e1df28dec5770bb146ee07180e1037946d62ed87f3a36a1fca213c655084d09c61c082708e9f155432a842a8e9b1d343b0874ea30b07b48c247fb8aaa109a3d8c7b10ff5210e4458842a373230441dc8cf108d1e8e3d1883aa36f001c00085bd03e946d646788a690cf233c3fe47ab8f56219a8d9c5bb078122a62ed87a78f4e22a241ec7a7107946c62ce85daa35f212c4658864a35b1ebc3ff51ab8c32211c46788ae8feb23443fa484f8b5a16bc82c426d870209b23d7c7af109d46a625e91a4a34f233c3f951a5873a0eda8d1c5bd0bb5468607384b30235467e0ea8188a33b04a40968030a33704ac0938030871f0dec1c751998e1e057429251978cf616ac33e519586aa075c1c751939026237c469519181ca0a8a8c7c07100e600c28c6d08f049e3cca8c5d09d049e3cea8c4d189090a126486b5189a1b2123487b51879e9e02f477f51078cce198c883518581ca1a4c1515183834606ac0c651818b421a9a8bfc1a5035a06328bdc4a5091a43ea8bbc1e90b160a641034999a2ee26648bd517da05a410415490169333266482551798ed21d841158322a2ef45e415b82a920452666156900e922f45dc4cc827d122d45ee8129179a0720ac480651418cc6199c8a0517784fe0a24478517580b201740de5173890e12647e85171872a12841d4516fa2de45c401a8f10a2e33b648b7c03700763b3a8b6c1d3070d) (ReplayFast.packedGroup 6 0x4db60fc827326d706cc17253698ba201841e9532586a64c929b3c225254f02cc953536581261f2441c53638bb64d863d38830a66b0df499a535f80824914018535da2723ecc255910aa6b749942af53598c121fea96fc70f25bd4d5e26091a4a6ab039408c52eb847208d430492eaa6a71e7c0ef856ca6a321f4447534f8fca20a29a6c79125c94c969948225071e06840d29324a6971db497853498f3a49029a3c15702b2463a9a2c22524ed4c860a89320a687055c0ac8030a683057c0de532186764c82923c1db248d4cfe0ae818ca67b158c95c814aa6771f2445c425d847a097299cc6cd0ef94cde3218410a66b1c5419093338d2e1df2998c1d70f3a0e3a997c829112a158a993c15b264d4cb602b8074a65714ec3c18560a65308943b08765064606b49785327844a4c9697893238eda0c8a990c707060d4c7e2ff8236a63b16d48d2531b8f364b9298cc79d0cf94c5e398931591762092989c1f905ca06cc8e3531182ba4b7a987c56325720522986c11103114c2e3d388b0a6131e44961530784da09cc327823aa60b01cc0665303870e1f740a45301a3360b9297fc09f08254bf638d85288c5718ac2cd52fb824a137297cc6310cf14bde3cd92c2a5eb1c540af829d06494bce05392f1844a09c2977d20906494bb643d87dea5d7059c29348db8fce236a974c1550e120c1a973c0a724e1499e9338560a5cb07642b652e382ba149a970c4650a414b7e1f18526a5bb0f9c04552db87c6109a96cc0a9019d4b5e1f192d582ce1c6c29352d381f605f2968c77309dd4b3e0e38560a59b029c13852cb814e4ac2964d2150ac14b1e7c983a6a58b1c3c29352c383ba113c2b647dd8fba20a2960c1530e0a116428b52b18c9609c2953c65504e14a6e22791c2a5271eac41a52838e0a145a935c55f24cf1cc4932c8bb111d0e461bd8390a4b31eb4446525183ae4872922c05100a606f2009c0130fd948f60cf88a0a46316a4958520f8c9609ba905c81b1131480e078869d054947de00a8021023547b63ed8148a3cb0e0495351d38742499214dc37f053547362a391d2a3930e548f251b3870249aa8b8c1e7247945b67c892929e83092c7a048e580764732471c5a523d923862d291f691bf152494d48dd8072499a46bc70d241d23561c0928291a307a492848cf86e649121d7c395075d23361ca9230919700fc92c48038bee200a463c1a7239122fe1cb91b2912f00fc901488b8f1a482a110c1e504410f861cc83e08ac3151c2b043bd872e0ef21e1c39707850b3e1bb82ce83ef078c0fb41f383c607ca0fac1e303e907c60f181f087bb0e641ee42cb86ee0b2a181c37506050a560f382948527079c149487f86e645b21c3c373070d0eae1ca83aa905b00fc8b843a7872a0e9a230c39b08c10efe1cb83be87830e5c1e043c5872e0f1222ec39b08b9117e1cd845e8a33152428c44118a9a10423f4c82d0fd120ae416882a903720b440d4811905a20420cfc897033d1f9644b87e490af225c42b4821912e21fa3eec8970fb91f2641087c88f7b20843de480590422012009c88b00251f1e44587c6917b22fc45e4855917e2152403c8cd100d21c646688709177235c46a487d91ae21f2435c8d710d5205646b8814913f237c44f47ad91be1eb243dc8df10f521b646f886c90a7237c429481391be204a404c8df1011229645d88c6910f22ec4434879917621e240ec8bb10392216465888490bb232c42e484b9196212a400c8cb10011f0e46587c281432344050487591a221d242dc8d110b51fc646787f08f43233c3d04861919e21823afc8e50ebd228e470875e9143238c3af489f91ba1d7a2bec8a10af9227644f857c913722742be47f1913615f23f7c8a50af91fb6451857c833f1fbc0cf47e98fe2067a3e5c7ed033d1eb63f4819e81431f2c05040138f5a004a3d4c7a900251e963d280128f431e8400947e1838e151c2b0888f11ae1f840a8817d11aa1c1c397888d11be204c159830486030dd4180430586ea0c12183c375060d145e2a4851689b7152c26d44dd8a96137220ac54d0829104e2a6841287b70e641ed43df87320f7a1ecc39907b1118e1cd84628abf151c2af455b8a8e156a2aec5470ab945ce2509172a2f3074c8bc529986fa4a621dbc39d076d04762a8811c8723077c1c8528f83d64a3a93fc37d24fd4a361d1928ca487074492142238bee088a925c1db249548d634e9234a3bb0e548ee52bf83b215aa8f9c05723e547660f691d8a4270dd49095201872e480290cc5512431471e1c091c6a57b16bc8d4426f870209ba13ac38104e910ae2aa842a846b07ac11a423983d608e211bc1eb046d14862a8852087e30e841f8519183da4642212c5550849108e2aa84228853155421442e186fe0b82172c37f05c90b9e1bf82e688f30e8c23c432586fa0c9218fc37d063d0c761be831c840f07a4103423b83d608ea14fc1ed053d0a8e0f682a289030e8c240447b874611ea1e9c39f07a513c62a984f089df154c27744ed8aa613b216fc37f05bd0b8e1bf82e2a32b0df48ca42a783da0a9a150c1ed05410a960f682a4847b07ac11e43d5873e0f521e8c39f07a10f361cf83cc879f0e7c1e7447f874611fa274c55309d113ae2a984ea87170dec1c5438d86f60e321c4c37b071114a62a885288a4b154429245238aa2148a293c5510a4d)) (q (ReplayFast.packedGroup 6 0x16ec985546980aa4ed2985c5d92616185295ec7c7290938e695e87b91c2251dc3bd81b90ed2069c7278e2d1c4a36e4564c3f907ee10a471c8e33081219f4067866701822b2295ec3a50f723844a3b949d1c9e52347164ec3a91620c271fc281051230fa6d8c28105122c123dcce1106fe0e042e3820d0416081c00a80491b62363470e8de528fa04e471f946900d61ee43de87d1107204247618e2523ba5222761c48328a939be348927c9bc716b425d91a49b6336c43508e1106fe0e042e3820700920054105820d0ed21ddc6f18e25257a1bea6f1cd8d0b5252b41d588390f7a529c0344db186fe38441c0820d0372069c064820b0b8e081c00a94ab257a008473794b31b623b0c6f1813f017a2932a59c021002a52ca737ce6f2967130408c54b186fa0e04a5054ab9c4a0dfc7088381041a52b42e382070042012400a8d8d294e01a43de883929560ea2a57ce15290238caa56c0391b1952ae2418118a9130834a3b8e2d1b1a379472d80390272525c3dc87d11c7e51a408484a10dd23912a34c2ab2912386271fc0d701b23864a348e3ea9531a1c35554a7817a36e2a52c72906a1528e01c83ad246601a2a50c25f04aa17fc11e549f90621e9c936547386fa0dfc1c0823728e608d2a4ece4f0b463892a4dc37d06fe03941534c4185120a046205499914a1aaaa4bc04d00d55106a208c7ea92b12fc37f5493914a1a9aa48c69101ce12e493e408f80f2023aa47c01500420462a46c5bb26c5522e3d3944aa9130df41bf8381290f0a8414f858b0042081aa42c0790125366ea3b837f070216e42dd820700aa366aa41c589040d52061be838128ff1824044823ca6df4dbc2ed547d806e3792a3dc7ab108151e62a6809f033d51de1bf838128eb17440308206a8e7162400f8206877b16ec1de547189be51be02b83d2a8db01fc2fb83dea8d701ec04a546986fa0dfca33c0f10d3a0a9aa32c0452579518e1be8381263d518622880cea8bf322413e8c36a8bb1a4c150545b865a31f2a2cc8e126760252a2bc02702314d5e0229356a8ab16bc8d25453906e0eaaa28cb7116de0cbc5bf544fa37a1852a26c5bb009a0f0aa25c5bb24d9512626f9280a88f137ca22c5c507a5510e34580df08c15106619827f192d50fe0738118a87b16d425d83b6a87731ac58782ef18fd4d5e2da9356a87301148d254378b6a0edaa1ac6890d5550ce2d783b6a8631a44946542f8682233aa16c3750e0e227aa15c1a5035a061aa14d42918fe0cbc6395429866a0d0466d5427865e0494361828f05d60b34467880910455096a1294271a4e10cc55f5427886a10bc55b5425958234a42188d44a847162c1e8941ea84307ac0f4826ea83f11d4278541d8f2a17b433b53338d364ccaa0dc7070e61208601892a31041506635a86bd24d1505e1388273045207f42cd54158ec613baa09c1dd08a61e6c8e15337813e4cdaa08c7630ee619da9d9c1d1013a4ecc2b1540f83aa0632a06c1670e361492a05c78d0d721beaa04c7970df5501e05180a5006150163cb92bea80705443838304a8030d6c93b53ff8f2218e41ad874aa7fb1e0c2968560a7f71e5c2b553f986be0e3a9fbc6c3024a0b3a9fac1db27df0be49f753f3869e0cec5fb417f8a7605fa9f8c80d102d49969328734a7df1e6490e53ed8a6a14cc6b653eb885e2e8a9f4c44507a14f9e1278f36a7cb093c7924f1982ee05e478c4b5b96b630a42978b6096b714b429d8b5aa7c704bc278530f839a4c3a578c52d15e14f863829266a7bf04840918be882af055c0c353dd81de03ac0de5275831a49d40ac823a99e71c1c3828cf2a7b7072c1a0878505e20e1a9ecc37d02b606f2909c15b0645206e0ae83e90a4d1466382878b02aa1464440887b1056206c469887f24260ab439753d7a61a4ebc0185359847219349ac53d58caa02cc2144f938b520eac7c986a6a73304949cc53d387ce0ff29e8c18523754f3e9d48998a79b20544125363a6c60eaa9e5c5ff04714f261b2863904bd4f1e0ad927ea78b076493a525382a614cc92952eba726059c9758322a68b056c9a2480f824a1b0c0cf880f0599496623284ec8f97151c27c812324b2158a05cc15106ea070c9e2817b017202f43e587db02814f163f187df0fb61eb405d8140a76f4edc0b0829ea73719549cd53c384da06cc17353b7a4124edc15053c18c0e08ea9dfc17d277b065c0a053bb81f207040be53b98e0a1cc29bdd37b02f94ede34d8524a76b010403a53b38822215642a8892a7630d6493a53af82ae043c0c453ad851e484a9d5c28f060920460928810a753039414f53a7825e13ba9d2d2650e5d20462a583750d860a3c166875f90221d7a9d1c4810995499e3c19266a7434a8c1395397a72e11943b58524a73f0e8c1d08522a73b1db4139539b816609ca9ccc6c305994e5e232852309da0fac8ce5395884e49cc953539387d605942935391808201d49c7c02102254e360578074a70f0f8c9c3538b8d4a040c7ed5389824a1b0c91e53878ec21d949c2c527270706b43fd538185e648749bfc7630eca4db29bec8db02fd4dee3f28818a6f31f6c3e553778b460eaa9bac8db0e5d1f8629d87e0a19b197c8664821844e09c2183c307104214629b9c37510261eb4182811f051a0b8a410c82110314dc60d68526a6df1e9c44d536b83f209bc136877326d5) (q (ReplayFast.packedGroup 6 0x1f3e38087ceaa531dd42ea87670dfd549e25d87670eea50dc37c551b8aa61554a8d55058f7a21126adcd4b0a6e356aa7ac4b9299136de06d8db6a6ef0b4415051e185e235f60a287fd8fba0e1a30ccd7d1785036e06d94e90c320fdc8f087fd1c2d478601e8e288ffb0fd471e83f71ca638a49bb88390f92030412194848c3337a472c80db29d2394c3bc87670a9e385c72686191c5253cc72187fd1c924a248f08e5f09820fcc33a8e3d0cba15646b551e18b3e1a1c6cd8e19295d1ff672994e91c2e393430c94f51c5118662f9824900f2167c1ca803d23c2397ca938e492a0a390c246925d0ffa20bc41c883305f621843e488b32a22025430c8e1b0a6a3952a93d1e11cbe00f42f9824900f2167c2a78551093247241d587fd105e20e417d88610f92544404a8e1b0a6a14ec72a8d650972390a8f0c395094a366c8f0925caa4b098c145411b804e046aa91c8390f9252126becd7d0a5e35faa90c0e502254ab620492acaa3f16f402581f4aa3b17fc11d551b8b7a16ec952ce13254a38c206dc0db1bd14a1e2a98551095e4a1a289c0192349036e06d85130ece153c2a987750dee12f428454f5897a2d02289ce4d0a2638a4a7a8e371ca6168ca828e43007a12346c68847075953d628994f52a0a390a26ec7d710da1372a7ace4d1c52123401e8e530b460eb441887a70fdb15dc2ed40118a1a0e646c6884d0f5e1eac3f6801108c5144e06d94f48a23144c288923caa1f0114711c5b32349036ea878e531bd2545472680db1c465466246848516823a1a711d4c70a9e154c74184990a123ac206dce37298e036c6c1c50d1c852ebe2ff863a81b7531c7218e290aaa15446a5854f1aca100c2d8860d1c6e01ec35081a9036215142d1803d075a20bc41c8835107621843e488871b1a544c2bd85f508c6036c06e8e23175e150c048818d0e3e1e0c04e81d1064e1cb435f88d90d26360c0cf4e238a9e15446b2840302d605e429d94ed0e86388aa8bc54f1a6154562da9438aa1f543c6f455138a1a3952a87ce4d1ca6120c26084b92a1e385c71b8e290bee168c01e83ad105e20ec6c68e42aa231a4c07282a4aa1f12e426084831ca606a40d885511c5239347218e370b4600f41d6850d00f620bc41c883510c21f244438e551c361a4c07282a5061206347118179012a150c1a58b78a8ef1a4ca3b550d9a7210bc69d550b906a0ea2956c04f0b7e0f028ebc687255a475aa84c50d173d541e2a88555081214345d4550589665322a81c123039a13e43c19501a576157a1d7c5f110ca1eac425883507be000c1d7528788f64a1c00c8583234953fe25a94c6a9fb16d425d9438a9f7154c2aa94c2a9f310bc6b354f7835206c42a880f502ea06242868491175d53d63b387750ded53ce25b94c8a9e312bc1db4d9b8492366aa77c591090104260848838a9db153c2a88bb51ad214bc6b654eb82f22d82a74c5510aaa539e044860907e1539634982a4a9c719d45784b418a9e154c2844b398a9e155459f8b39085e2d0272dc03d1cb553860d481b10319537e98a872c95d3153c2a88ae8a9bb154c2a89234a9b718e43a254d9808a12f408c52ada55a1ab2575caeb29b22d1c29d8b48a9b314bc29a8b4c95d32cf459f852f15d1535e3168454a9ab487468954d38c5a19daa68c5530aa214b429b8d5ea99f154c2a88d630a5635caa66c87510611ea63e187a8a997098c0fa5453a8a622b2a64c5530aa25312a63c691250d5316073847aa46b0e8c91a54c380ae0f3aa60c7830e6952fe3c892bea97b2ed4a5dc52d175d4c6e226931aa7d707a41094af1a7d62e62575caeb15e22bb2a5cc4b5076d52de3ca86fea6c34d842ec54b58f2e4b0aa59c04f03e952b677182b31db152ae2bd84629dd7010c7758ef6a9271f443e24eeba956010c0198687092e524c1fc83f701b23bb47758ef100f605d4286846310d221943e4884b110a02441ed84310a81524e0218ef52956010ca56824f1de2524c47054af8e4a1a9aa56d4ab008617c477583f31de23bb412787252926198c30b54938e4a169424b8687292622d2a55c043008a3b62a53c8a52301526e3ca86f729131dcc33a51bd8e1e1482309d1bd0c25520603d8092a8fb51e43ca877ca8f31b24284547786120a929e2c07b27894f8e285845ca78b17c41ee530b85a20a8a084c7d502114af60438089064549b636a93e2a35701ec2f891ab07b920061ae93c4851707d414588010fed396e94983ac9cab037c3458462914351e44504e4f8b621afa71cc32f17a938b693688ad106e0e9a70cc8a51169385628684629c231ec441c4de5a52611826dfc37d06fe4ea26cdc5f311c1363603d850d07bd2b262dd86670bb11ee609e81088c2b01ec1ee4009817a024a003c7b91c9e2b2400385f30be252ba003ce111b1a0dfc1c08055040e162c70a8db900763794a4d8e19007a38942bf8ac900ca366c2cf8009000e185445787f10d120edc2608e5a9b1b38546c680351b712b2670a8e551c2251dc71687b91c9e1dec0dc8769034e36e401e8ac91c49311e13c8283188d18562cf8e110cbe185411f8245049e51cc6df4e338b76176270ace390f721dec3b4838106f6393c6dc8e550b3e38cc70a85f30492096433b865f179e300c30a827d257a22da719c7b91c9e197c3dc8e4f1c2251dc7169473047e520471985f10b3e) (ReplayFast.packedGroup 6 0x82c7fa804b109e09342ce8bfb0512570aae3c76d0eca1d1c82595a92b8d570e01c95c2ab93015c93d55c7ab8e304a60bc431182d571e3929044ab8701a491988ccab7b029cad148bd812e17ac84c4893814e09b2334c893117a19a204bc0972b7a56a4ae155c18eca5702ae1c65f0eca0e2c60195c3204a57165ef83412b3230baae1cbdf05e22c025e7c27d179d56f6ad495bcab831dcc37c55bf86963412adec765012e0e2c82490372b770e145fd55b997ae2fec1a08c12ab6f099c32b55adab5a2fe6adb834106522fe2adbcbf1066a3012acfc5830b0215fc3b6959f05a20a8c010815f040e099c19155b5834206b406455af81d20a8aad6cbe117a60cbc19d8bd5255e2d4a0c3c1d5030d025e04b95a927e7199c608536180ae0f428dbc5d9114e22b48d38837236e0eaa8f9c0c114ed32ce35b874685271a2406b8292812f4fccad48096883310641a58345069e2df49578c88883332cc1a4833d17864abc68f4097ab5a025c32f84190b3a1db43b2874b185e1c9c3958f35212e3fbc2da85bd20a6384601e8bf7a6c20eaa20cc5830b021db43b2874b17ee30bcacf872b05a23cd48c8818f1f0e05cc5af4097ab5a3ce42ea876d0eca1d2c84a8179012e3fcc10a84190b6a0ed41d8909d0e522d84610818f091e50fc84344199e7216042ce857f20ae100c01e84190cae47cc1309067009e3844aaf409782f216042bf82091dea02f401a80970f7e1f2443388392b12415c2da83f3213a41cc39495af14f256ce2228656ab63106cab655af84c2099c4019008ab5b412432f8c109c2338441d555a9ab5256ae126824b1e7156a6793824f2091569e20d91f2ab4b042c0078094ab47075406453f3a0824fcc126907ea7e74104acc95a297ef30bc5fb93f3065e4abc60155a3a0fe197c617872b20f5568600f8238ab3f1db418f832104ce56760428238ab37099c11b55998eda1d943a553f396be4fcc61751d7892e475a9b1c5a326c54fee28393fa904350844105417a4d2505a407c54b101d4cf60e6933c8a330d0428c47cb839a1f2a8e9c60123a50a6e2cb829aa393169c8e455978b421aaaaabc48d2aad52be2d294aeab2b00f41d553e18a5a4f829d9c43127654f9e9f3909882ff071c0bf52eb8e364baa9c5c53d27154b6622892d88fc30cd43f05171856645c2ab7c49f2b0d55a62e0956e9bcb12446f252b78b464adaa68c03d0759533ea6894cea7db14bc9f6532786b24c9a960c533258152e63ce921c825704acab45237888a48daa24c5b52971507e366941ea8070ceca0153ff896651229a2c71127fd4cfe1ad9344a657076499f525d838e4caa1cac39524b9200e0f2880290ff1e2c43f554f8882553aa18c4b92861564e2839404a33315448cc5591834206b4067558f8182030c767558d83da07acac5c36906e2056c19255898b462332ac3c5a9075956169838234ab070f9c0568424ab03010408c53a78daa4e9aabfc5c10b861df29fcc1d727f155f669f8abd08623492abdc15d0a4955e60ec8568aaef010c03a55758ee61db434f9296aae7017c1e755718356068c0c45423804204a4a11556f8bf216ac2cd556d8b920f42ab5c05b037955a60ff82e4aacf351c69a84fb166d3d8e7b180c301823b527b1cf09017a3d8aab2c1190311558e0ea80a503795586143828917f5557e2de81f4aabb4ccc152555b8aaa02a40de555983960512495c1e9073e17449124929925224ac2cd55578a1a544c2a1c5432aab22144324b23aaaa555c64080f91645555e08180fb161955565728b7102022e3aaa9c4590a663f4215fc28f057d5546326859aaa9f0f8caa6d3870ada06840d285272a971db43fd5545813a10cc31f84128f3f077c3cf856aaa531d943b68744aa131e3437b550783ba114c06754e3888a02a4a00c1db019d48de0ea9236871b075c1c64ebd838e05f275ac54f0aa234fc5cf853b1a8538561598e1a91bb4a940d481b10baa538c46e94ff1c2a376475880db01ea06242ea80db1d7a05d42a88eb507e6542474f4eb58baa3aa4a8394011d3d385672692a511ba175475a848509a2153c2a981a9036254a45ce818901ea130406d8e151ac214342ac8dcd07e63742a94c4d10a9e154c2a88d370a5e34e275ac8dd29fe384c0d481b10baa375406d817501ea062475a9529027a08247345529835206c42ea88dd29fe375406d80f5031205d45734eb59b4a04ec5734e158aa6154426884851abd379606c8e1491bb538c2ea8eb501b63764aa285d51d6a36dca7a94e31c524a9470983972a52082470d8e4311ba134434580df090e3792aa4c86108c1551e268944291bb3644721848711b955162ea8eb51b6e538c709918505a254a2aa1c69109013ad67148eb5254a168c01f8ec30759550602a8074aa7f34b427c8d30a9c754dca718e28aa7b50e46db54bda97a2ec2a9bc4bb1681538e2ea953729c636daa9dcdbd02ea3932a9cc30905c554de01f85a31d6a54d61d688310f4e546c2ed54e3897e2d02a55c50d29563632a00c7790ece153c2aa83f729c62e82765c0f919293b1611294009d6b120c5a084831d6a531c7628ecb09463af2762c4a9093a3b1275aceb52a6712742488eb09d6b3ad42458ebca54b154c2aa92a4aa63197c699552f802a4692a93c7670eea549c37f47b981b2122c3dc552d892e1aaaa95c6b906e1)))) (q (q (ReplayFast.packedGroup 6 0x48498784f309f61bdc35d8c08ac270bc41778bd0979b09fc5e6560f981e10bc603865501522f24068827f2c1d584634388e2ac1f076c5fd560d825e0b92b05c5050dfd58260219540ac0f5604b02c02100e9580eae99560ac030be41c855ff85f2086aafec35d0e9557beae995eea96716fca5955fb85460c82af7d561182157ae40482ceabd30714af3c347119d569e43e8824ab37077422780cea06b1bd481a537d82a64df49dc553981f205020c9c7652585052e232940c828f052c0c98146a77f070c29d925d0302224444780bd0fb6489c9df50f5832e05f2879d2730805060629d925d245206022edc7830fc115be1e880af04d9025e3b280970bb615bc87a90f3243a068c98195390bd6084aa9cc5810afe1dcc02a82672b3654e410350f38bb615bc2f590f2aabf16fc027883703e943ce98190f30425547e6818ccf05de2cd29f3c285050e2ab29f2c15f231d43d62b785db012e16042bf87650ee643d490e81a304224c0c133959b04720c2400f82e3040d43d6108930321e7099c6234a89a7ca40da52bca57148e03e453d4a7f95120a14143827b14fd229e88390f50cbe43ca2b7c56f041e229a981d5e72a3d229e17c85db0ade0824af493e72bde01c42ce88a72bf546c60e59302914f15bc2ed93e7041257a4afe95a72bd6013c13d955f234e229c2de91b0abfb176c2b782092bd24f9caf780710b3a1994afdc5bd1a06311c2ec82770caa229cab691a72bd6013caaf55f985663dcaafbc3b10b6d57d68348f7d0566404aaf7c5db05f2574eaef95d2a0af415c1278f28abdb07349f055eb9e56093c83355e99fe6093c78f4c47988e5766142827b187d15be2f5856eab671c7c356532f9a76351427c8b348adf15bc2ed80972b664cbc62a82772bd94cbeaf5857f042a0334aec95b304ce57cc3b9932f0346077459a84ef2bd23512af5c4f3019a10b4ad982e9064e113c6a295db2bd957a627c8d3aab6719942c0857f2b6657a410a558f82ce0c922b7c5db2b1e15bc560558f8bb615bcaf595f52b1e579464486552bdd57d62ed82830ade340aaf9d08f048a4012af8d08d0cbe423aaf0c0f91f0915be13d8287050a57ac2b78aab2bc257be3cf8454abc31954540456f84f60a1c14295eb0b3a19942d7820b15562a042b78655284a5782af5d5eb15820a0caf6c2f91a0557ae37a827b050e085454095e984ce4f9c32f951fa012090c79c47f38b7a547c3f985d8abcf093c1228f20a95b52b477b55e5a0fe093c79755e3a0fe091480155e19dda41347f4804b2b85577e143828515555776aed8d6aab9f06b4ae7826cabaf294c13c8b0a986f2a6c13c8c36abab017c27283d299132b0413c8c54988f340c13b8c549567322413b8c369513311c55982771511574e56082831a0546d623284c29fbb199c3318fdca0cb11fc278505581823cca81ac6ed0b6d3fc679780bd1dd9176e2ed8c109de7420415690168bb7176c2f587651de60e4453c95d32ba93bce81a8bd717f60bc457c45db85f2176a41bc7f910864802332c6650cc6575a332d0990cce41fa2edc5eb0bb51986ae683708bb7025c17483270bb6082433290991fe23cdc331907d2b4e41942df804f0cc201942ce87650ee62fec57c827f039607d41c387f9104e210c41b87db2402048c0a484f32b2a1bdc2da90548ccb025c2ed82090b3a197c3338ff320fe569c833804f0b7a2fec13f91b52abd176eab085db0cbe3bcc3328214abb7074c602466583de197c33080b7064e2fec13f8bc903f219942da909b17ca2fec5eb82e90eca1dcc57c81cb02421bdc1c384f3104e1f6c406814505660b2a332c65f0b3a199482a55d9883601841e846658cbe2fec13f8bc90caa07ecab68a6d20c9176e84c86650bb6195445e45db842a07bc77a9099064e16042ce857f0cae07e40fd956d20ce01345fd8be50b760ba42ed8af9114e072c3d183870786209c40693f6aac3558453755d5a84a1154aea95d78cbe41f2aead42508aa41faae9c65514cd40d681b865f2069488e2279222aba3113c90ac1dd0b0215fc91192149dd300dc774529b83ba4a6aae7c30f010a4c1a8f6c30f0475299e5338a6e97d313cc0e58387180a209c5f491ecab9b07549974be9824604845f4850517d5571e07c95c5a576158aaddcaf705122912ad6c101028929a6534828917a94cbeae792af8366032290ac0d10152195a8bcd179242a21fa602c78b265e21fa5e3c7bb00d12d86283845494f3076c90e4a6d809a570a533c281179122f65e4827f17f5213e427828104fe29b2427cbc70512299a04bd5a9012e22f43b2884f07161db453c8b610b5a1d1c6028c12996704bc0fc82e4980b16b439395bb20712d8653c8765109e0e2c3b69035070a571c6598c0494f317ac823484f8eca213c2d69047049a29e45b08c03255e2d7cad68c2f0d7a307c08b8bdf02063e22ad6c34d17bd2d862d695c5208d29e642785ad208e09343b295cd14f24abc5b08f36a9d704045ac4b61a08e1db43b2874b29d6424a53cc84f2b9a16b4823824d1e6e411c3b687790eca1d2c8498c0502f20a245b08a7903aa45fc8c193d92b59573e2c0857f0ef656d4064955b014e195aae6c5ad208e571e39590928fef1f0c3fb484fab8e093460882f9109d572e05e8a6e909f571c4278727049a1db43b287471825213e84d820f1dee) (q (ReplayFast.packedGroup 6 0x1f5c3ed880910da209c16684db27b60a3422b8c2d0d621a7a964c1f9042925ee57c897b2cea4b22659c2ed17a925ee659864f0ca6195404b8773259213cc4bd84fb2ac259ac2cd8c092b9b119c096c4ed09d204b41e852c999664b24b3d80972ac25734ae8567bac262feaae8d66b039a574444c882b0c9e194c5fd89732bb6166c1938bd70eda1d949ed8c130d621d22b3cc3a3073e13a2964c64f0ca6025c3b981f905ee0b84b0681ed17f625cc9648c0b17ae0bc42cd829917e613e419495daacef07b41d1869d0b3558ee14f869e99671954b388cb3181e1e1c57c963b2ceb13e4605563ba7022f94b1d82ed17ad58ee9fa8a6f27de1d9417c838b064e075c5ab963b17ad4e0617993812ce707e44634cb38caa59c43278653012e1dcc65993f527de0be40df81a303ae59d460787872ce559d69b083d103f60842b39c54709de13c427983a30ac625bc6038af917ca29bc5ab888d0b360ddc090809d08e21eb40a98c0cace3303c2178c0699670bcc65956678d8604943b6877310e22034b33566f85320c82b36c2bb21214aee159901aa52b13ec0e680fb25764a5228bc70902aa145a4c0c6910ded25ee1d1839f130213a427c897aacd707ac0f48892a9d753ac57a8afb02062b82b34d19d09dd599e26d939908ae0a3434f5663acce09dcb315667987e09e45555665979209f4537566395020a0c61f566186ba1d1a634c4ef18d213a2b2fc081047159762288678acb70734090964cacb31c140a996578e5e236e46d817c8fd720543f556538e0e0c0a9add35b2835594640682cca77f0d048bc4097812e4efc2f39650a77f4efc22880968d7b1af4a9453bfaca64efc04b8a6f0c962aac13b8a80aca74efc04b864b2ca62fec13e8bc8aca70a0c13c8c3e95e72bcc13e8af68f531ea404a5649861208da9dfd64b012e17a4325876505f20e2c90e96490342068c1b793bf0b0215fc3b6877305c60c9411c801f23be081c10853bf8eca4efc04b8a6f05f20e2c314836f06124c0a9dfc0970bd2594c9df565581f2590a9dfd3bf04f2025c3258b07012e17a4b2793bf04f2192c629964b012e17a49df864b039209e46198b67011a03e4b21964918ad4efe04b85e9277e594e21696518c5219e2b27c629089a19e29dfd3bf15f1593695d855ca77f2f5c9df8b572c97075c9f753bf812e17a43148679089a303c9df964918254efe07c81c90eca1dcc1a68181277e02f4174964509e61bfab24c6b72c59591e09782e6ac8b03e41a6925d0a76224444787db244e050c0cb8ebcac870d340c054c1a6b65302b20c309054158fe09284daa4cb14ec92e834d24c958f6b1f963d16f958fe07c80fb194958f60808bb2a9d758f4a758b52ac7b03e407d8bd8ac7707342b1888f244e03e4ae2933d032e02f40bd529da53a1582538c43514e158e613d828714f558de0fc8212ac6b0bd437c5229a016090c79d4a71885e29c2636d2290abd2db65b680fb18d9407e7c4901f213554168408f810566405a0c9c04d289a54140344097812e064ab19c8bb29812da679282431ff1298e531827916d158c61218f28ac5f015c212501f8566407a04bc0970b5616c4b16c7650ee60be437c561584f60a1c53e4a6794ce583e13d828715011d7e1bb86c30ebe4fda5f4c1a10a49106620c8b2883272fa40c98b3488330a0c5294193ac1e2fa420c80972c2a0a0cb168193158158b62d585b10ee61d9437b84f30df20ba417b80651a8a325c667878b067a04848d8561d84963ccab0acbe91a05583e5f48c10a3f347e40a456038a760d1c8bc55df885e57660e6961a97d3580c0c98be898d304a423f4be997d20a14634961d1a0131a65f482851a0210645f4828500ca025c2d585b10afe1d943b987870df20bdc37b82e909e6576432a936118d22c82ab2c02702b255925f4cbe92b9b303c964c42f117a19546034be9812e16c42d5841900ca2fec3c4876d0eca1dcc37c82f70dee0ba49648aff17ba2fa41a083270e9230b2964c7892c294856090930e8fc301a438087a48fbb0cf4aed46618f164b2443f4419ac1e574c04b962b0b56086c10a81f90fc2340c2d887730eca1bdc279960f05d21f7422780970b5658ac10d82e9042a07e4b0787e10b621dcc3b286f709e6340c3ee842d0eda573431983f50cc256d429384192bb62efc6bf8d790a6a41123eed2152b9a2cd464b8ccf1a8a2e8c090833d01f221fc3ee95588fc3583c3f095deaba31e1c2b1559f824205123f0c0970b56086cb07962b042a18cc330959f2ba218cc14286552b9a340467c8c7f171a336c6828787085e1f82b07d60f182157aeaf587d6ac1f5584608960f089e583c04b842d0c1a1db45fd8c0f2b9a2d5c0e9863307ea304cada8527068e4f84606560fac56025c2d5821504d6086c17485b10eca1dcc90a80d103aa1bdc2798bfb181e583c5ab8bd7179f0cfcaed484f94fe213c53b8bcf180558ae6239629917a3042b13caf72c4b2bcc13f8b00ac43588459a5623ac4609ec1428b04ac472ca413b8b0aac430a14590561fab9e06f265fcbc71c6532f68dd813098d34cf4987811f0242048c6348cbf020213bc2818cbc88931124067561d850a10bcaec865519f1586e3c386690ac54de69bc81448ffb072c07c833f0ffa051ab0cc7dd028d585e07681bcac2b2be410782e900ca1d943b982f717ca) (ReplayFast.packedGroup 6 0x9fc5414b918a5a2e4268ac1d30ac52a2e5458ab4953b10d459a4a9b953a0a2454d4cc5ae2200c2631c77b0ef25bdc95a820698ab03c423f4a9d953a33125cad6c109e12a0662a8a8096cb2e541408b649893347c1408c4894fb2a7c53e8aa4953b0a0461c4a6594ca0d041a38a5894cb299419f8a9c98bf06842b64c459322310e13e89e89617245413f88fe953709f461d4a7d84fe29f253dca9b14f52b7e220935295b7517c144828118612a6e54d827f151d2b563c395c695172a2c13f8ade955f09f45904a8195562a045604a8595aa2abc5424a8795b62a1a56acad5050209f468a4adb988a0a245854ad598860a2462f4a87950e2b6a557caaf04fe2b5262ace3f18a9311668d827d18c52a0613f8a8094a7294c6d88a4b04fe291a585c2811889294e5948a5304fa2c2a877c5f123dd3f265268b3505022c1a543ca8704fe2ac25c1c0e709852db65c18b6c9e133c247e490eeae2f314c13e8abe98ab315413e8d02ae2b0a3cb40498193022ccab89c33319b54d6e29d935aadb70a3c29d96daae231dec3bc80e92c2d5c3e115808aa7cb058c9f2444983ba02a4224570d8f120e1ab85c32704bd5c26171820905cd5c1e04296ecae0b2e4c66f833b1a395c0e09082caae03045c0794c5b84fe316a892d1270cbe4492b7fc2d10429319613f8c64adfb4274b7dcf8b05664082b7cc693054529b6054842480c7029403145a78b4e29b2b7bc05d2d6d5bd623484ec95cb074c0e381cd15c95bce64c8c950a5a324ab78c5bf00215bbe3bd87790cfd5bb6301823cadd70ba410d56e98a5e14e46974fc982723f22b73c1dd23855b963c39682adc717241e652af83464abab70d5db2d8d5b7eb5b8214adbb2e5c2978d189997048c0908ccaacd359e4b344b8b86520cfc1a08b8aadb703e4b4056d9964e07045c956b18d265ac2b6bc1eb04b15b5668096c7ad8e3512b69cba304fe2d9ab68cd3304fe3132b67c25b064208f20c0c1c703015b3619f8ba4ad97169cae156c98eda1dcc2cb869f08de00c25b5d6c904fe0cfc1a08b6aad930cfc1a08bc2ad6f1dec3b687790eca5adab63c27f18a55b168e98402ad8727a44a3833f1349587e3bd877904ce09a4b0f51e78ef61de4a09965f23cd0c2e076830b053d5b0602d83d0ad7f113c06644db88ae136ab5ec60304715aee1479398ad7302140de56b7a50a081ab21c1c72c855ad6016859908fd5ace26180e702255ac6b3b84c8ad5f00bc01692f5252d5a560ea95910311599e0d68324ac9b0d241a78c8aab4303ec29e878309f65a0aab0c1a32d29473627d85392c9931b62978153239905fe29d8c6d02fd464e8c993aca827180c11b4b8381f204045c153c388d6503297bc287154126062178b2c92db099c46348bd8a725a0a436c1eb03d207b49e147d78ee604bc3eb926d073e49a40f481ed05cd1f5e32786530ee60e8cb3b926903d20b9a03ec8bd00fa5accb578c0f012e22f403e85ed0c8e19143b287730fae5ac437c47d795f221b445e86470c9201f404b85ed2b420ba417b96b52ac21dcc3b286b30dee13cc5fd86b30eda2f945eb8c0b2cce209c43f93db064e222c609407d812e21b445e85ed0eca1dcc03e96b30fae1bfcb5a92f70a1217b44b647d795f21f5c2799413181d1f5e2f695a105d20bdcb5a896d18124bdc9ef8c0117ba2fac61281cb02021f5c0a2496d8c8e192460787650ee614144c0812c80fb025c43688bd2d662be432286490c8e25b42ab85ed0ee61d9437f85092d6e568460484f32cf601f2b5bc7730256478c097956d2cee13c24b6cc0912da25c627d8af892db2be4ad082e905ee302403ecbfb0bda01f42168bd70cf24efc3168c1280fb1e2c05b86490c7a07346038bc912e225b45f2812100f95ad632386452a015ace04b886d117a5994ad0c5ed0c8e1924322962d2b425ac63599500ab430be43b2838b0ee61bfc9f781d703460684b1696010a1254043b986b10d220dbc278925f2b420f42b57c507282554064b9896f0b3503fe3c1950081ef1d0c35f407d89f6151c2b195c5261e223407b80ff00f95ab601183d0ad571db43b2866d0e895aa60e2833f070d5a9e0f48210ad4b11c434f56a383a210c42b153bf8a6e4efab32d66517f55a862c585910cad43d607c833f03820e1c41388290fb61f9487a569faada13c245ec8bd18215a7619f8934ab3b0c7cace8320ad37058c11c56998f0603e429d9682ad2f03340679591275e06240209406ad2b06cc067569388a20332579caf314895a4619980b8ad1f119c276565782ba4862533c1a1071d1f8629e965680fb0de4429809f25fe4cdc3d6804d00fa1f8245ec86d14ce22f2a80c1cd09f6040429b950094cf4fd4533568d83aa02a422280cead1711ac1f18520ad1317e431d568783d207b417056858eda1d943a456838382157c448888f0fb6489c87ad0f50289228e2a592c10e0a21f44515681a8060cec0a8937a96a309fc5a8567f979609fc5fe4bc584fe2f12aa8c6512aa1299e4368a66aac31dccae6486d90da192c60852b98a7203ec2ae92b9028521b63b2886d25865582b3ec78910130bc4404556190da5804ab04809839620225e7c2eb179d573628195ccab8f04840e682ed2b8d574635986fa9afb1a4437d47a980761ea24bdc7bf012921b64bd8c0e901303e419f8d7c8faf1b0c090876d0ee6))) (q (ReplayFast.packedGroup 6 0xe47208049093e12942558ebb1d6638249ff97dd1d2901262ce80489b5b16746d68ec7094a0126061883280033974717859d0a9a152c000804900ae48fc1d3882f106a1e8c44383bf1c8e3a5291fc4a51c95000600093b5247d5ffe24f97db894a3aea91fce2f0a9a151c6f391dd1062216cbff4e478a92151cc004e4189266022717d8051ca1000605b85830a9a152c2a3980b093e12ac24997db0872216442d87a3106248fc00083bf1c5e379c72093ff1c8d5f6e05b859d0a9a151cc0197db0755602e05b859d106560261d69293300f15242a5868708b9600ec0198058b56395a419c54d0a8e10e441983a6b00700f46ee55558a92152c343848f3006555422e58038a92151c392848f0a7d6006392853eafff198c21b57fd8a9a15242f883d8aff720fc42e97f9818610e21dec54d0a960ef2bfbc07b07b55fd6aaa8540afe705d42a057f18a92152c06c845eafdf0f6c41d8882afdb197421b57eb8cce10dabf4c0e700615f9e2a697e58a8e349abf1c79725c95f863cd8566afbf030421e57dd809a0efabedc83308710a463458290afb31e4c1c541ff804207fc14f57d78be20f7abeac03500d15f4e3c385608cc3074c33057d18d621adcaa8462b86fe1b2c3be42cf8d821dcc16781ef04e51886310862aaf9f192cbbf57cb80c25f2a2f3c5e70bc2166abe6c6c90df1465e04b9196a2eb45d410357cb8ba20f42be4c6d109dd5f1e18893c0af8b3dec1599010af87192c8e397b9af7209babe0d33305414dee0a8937b26415efe188836e8d2b1a6434a877caf7b1b343be869909e1413e247904eaf77124c84257b9815608ea419c85d10655ede226867caf6b1a3c346877cad171c4cb4553a58e220c92736c10f02224a8a181d3cd0605156e3c185370d4a1c1c9d2855a9cd739b473581bcaf671b1c362859aaf6318bca0e57af8f2a4aa436286b10df1440687b910109264362bd6c6c90a061bdabd5d48123a24f12bd4c79914f15e963c397a4af4f1e343a257a583a210d42b157a386c64d22bd0c45108015e7e0ea92d8abf33c441598f229fef57e47fb579d8d625422620c4e700be0f4a037c6c909dd01b6037800100d91ff617887fc95073104541579b8bfa0fc2bccc5cd0ef95e5e2c083f0a7cf50a49f34adb8802388c1fe4a7b95b629eabcad1990e1e52443a25793a6d209cc32a96e2af2311049ea578fa84200c4951805504e55e360f48274af170e841ce8402aa871334aa184c499bb0cd41a08cdca7cf34141948cea959f18ec2014a6994d22f7a556c69108f129ce53993e705120a0c60f4a73955a2b3c1428a72a7cf2ff49f38d0ead5b163cb5655b9ab7256feadf8c7f068a3262adfc33d2b7d5e264b7897300615b062c596c0af0f15fc2c4863a9c732fe45e98e3917c15e161b286390e995e0e2fd863a98cf209c411880d1026319c16657818eda1d8433b45e98bc617a491248dd91ba394abbfc5ed021b1e5433e4107821a001408357058bf648e265fc04d0cbe167c65f4cf799ee5c1268fc7870f06347abbecd791afe14d45df577b8a7214ac5dd57799a8e34041a38ba0ab6f180cadb568f8d9a5a3a97fc64325fd508e3669422aadf00e4ab7560d8daa5832a0fc129283d206e38b881aa78f0d749e345118a9214429cbd39f272d5dde6a28d410a5e2e8a458c85b11615dd60ee856caa4700f4a9183aaaee70934824575b95f6307427c8c1895fb13d427d8afc849b0934bad8f26862b021418a80ed02d15dc62178a02aedf015cab6576d8b82195abb5d16d1f2212842438fd2aed334345c7852f1a155d9e93983fcaecb2e34680852f19fd5d8e2e4841d26c15d860d58524aebf14fc44288329fbf3c7c1238fdeaebb029c06446698f0e19a42b055b78b9656dab38d671182147360e380fb23995d6e12482511ff53b8676782491dc15d662e4841b0cad5d5e4c08b34aeab122c24e9166aea7128c24d84891fa15d4625292308027013c009574fa10a3e1c24b9096ae9b07ac12b574b8b52426aba4cf9d1f5a124c7d15747807248c2ba2d7450956125487d5745a1ba125c86b5743914a1a1c35657419a6634842178d30ae7f224c32b573d9a7213dc599573b8b3e4232b6ccf85027240c2662c1ed1989315634e8c54a66f4c0c03e4bf397e62e345fd833719b52bb626f850895cb2bb4572485590aa4cda5f9d6d906860cb45f956d996ae0cac5c34ae595ca5b62b9cd3dd08f55cde0e981cb16655cd60e581c515cd5cce7e884931f7d5cc668097311a05331e667842f198d5cc62178cf8ae5f0f8c212569ba5325a6c93f4aed95ca072c0e28aec99ef33dc1978347171133de67b832d17815cb607884c8ae5708940ad835906455ca638381510e615c9e112835b04ad236e3b6815f2e220c92398c8db0e615c96073869ea41749749059320857f201c15f4b6b86ca486a5b2cc4916d60d345b257078ef61de4301823d2e0e02040de4c67832e0c12624cc6705123122b91cc7f04fa30cab90c07504295c7e8ef8214ae3b18c4b6b571b83d60952b8ccab5069a2a3ab8ad20324d95bde02781f6a5a714f4969545f850230ca629c1a30ad52a6e1408c5294fb2a6c53e4b9786660cd45cb52b5869a33da71fc21b05ae085262ed4ad203e064cafa4c41988231746874c67989209f46334c5d84fa31726d8c1c101f25c52541caad159e) (q (ReplayFast.packedGroup 6 0x2b163508aed069a0d1c64143fbaa9e0fea42fc5c528dd0feebfb805b885a016c0d283fb0cba14148e143fb90be10b41f18423078e0e7c02d954f0372151400097b50906151c364877d0e2e2b141fd85b113fe166a6c2d21d06d5217e02d81b3035a0004350875b033606543aa85470ee61db421084ef0a0a2ccc98892df1742351c576834d1929016e42f842d1c5e217c02d8d8509be10746eb4d85885a5cba576c53d26ea4b4a562c5b5234a006c2cd485f90be016a326d1af0091016e02d842d0ace197202dc42d00b638ba21bd7b50d221a340da84ec80b7016c1f18ac480b7000421684370d221dccb3c864d0ca2016c2cd4ac5800216b45628aed2ffa38d2576c84910b65fb47284ac5800216c472b44378ee6374c276841d1d5d016e2a3954f13fd0006216843723d6159c000842d086e2b148f593830ec62bb49b88e5d0a9a36146904001885a10dc56291eb27061d8c576937100b6000472e854d234a00540228569034613bc93d8ebf1a412bb65769258a70715342a58d2326e347acaa78ac49d7f3afc2518e0a9b5b05840184d859b5a127c6c251eb8a9a151c6938ac5086e00042a3842d23d60e8c970847113fe55449b883c71b4e166c1f79384a6e35544211842907de06ccbe4859aa62f1d9497ec20f0df54b862a585471a7147ae56283e3085a21645624eaf835606ccaa585289c5f0f8c3fd4dd389d613a40d98773085136d698b838695db068c2b44ac58cba10dc2169810886f36bc2a485471a7e10dc562842d1ba636bc7178db509062bb2742c70f0a5138be21b8ac51baf10b442c4dd3884610943b6937090b31484291876d270510de2a685471b5e39746da8859086d37260b392fc90b336bc6da8ac500b6000472e870f0a42149c0d784830a96151c2a68d5308e213843878a0f141a151442c86ef0e8a55a43be4db59b5e15242a38db51b92140c6b24dc99b5e36d42a685471b92140c6a64dc9885a2b146da8dc90ff6108c0d684df0a4537265628db50eda4b846d785471a6136d62a585471b5e34e262fc79118bd36be28297f7158a10b4aa685051c5d317e62f92c49b4f1c4c38b859a958b152c2a68ac507c6348c282854d0a8e2b141f18d2690b315342a388591a9935760548428958b5fdc42fc5490a8e141469f48599d8e12942548e8b2872382a32ec5490a8e34fa2e1c0a924e110de6ae86a51935046e00b811a817f170c366859a80b702fc725805b0cba3974000854d0a8e10dc42f88871c8e120c25491a5008a379a419c043265902fe72e805b017e389a21cc045096e469205fc5a12fda216c41894cc80b702fc21683fd106602fc72e85a10a9a151c02d843930020e9a21cc0bf1c4d016e6d38e89091e3a042548df501ce371c241854d0a96151c21680c1087221643d183bd1cf6137c9ff847b0b160f8ca388ac51aa60774065805b07a9369e2d0854d0a8e12942558ddb1c1200f41d5882f10621e8c42d83bd1b5e10e474a804100ae47aa419c0bf1cba20cc6d38dadafb63a126d3c5a11b5a361624d8e8890ef01049964833817e39742d088771d0a375c060883290ef02fc72e85a11b5a60146e397df10ed02fe0008e5d0a92151cbf580bf07ee36146eb8ebb1d3a012442688490f56221c42d97f51b4e0edc2418541300e05d475784b71c0936160008e5d1b0a120c6e488591076374c0248ddb095236d26e9c4831d4212a4a1c8dfa9b9300046c28483076e39746d784a91b6a5fd4c074db5a87236d26d7cddb2fea36aa6c2c0011cba10b46d783b71b92601c431886510b6212c6c297f5009236726c2c54d0a8e5fe46c24dc9876e15342a58547289a374c6c298151b925fec1de544d876e152cc0980491d363674bfa88590f465134c0a8e90b0270edc4268849110e216cbfa8dab076e15242a3854102ea603ea1c8d88afeb15342a3980e9b5f15242a384bd095e36bc43298071ba63acc74d8e0100923b060ba884d1bbf221c2a04daf8a9a15242a58547109622146d78ddb1b9636d42a083db07c205dc03b8dc11b8a094c9e5951d084e4b546ab85011aa136be442884b0a92151c0248ea12fe637ea05fd7eb1cba15242a38ec13026377c76480bf097a12bc7068eb702ea5fd4c0340bf9bbe604cbf58ec1000239742a6854b0a8e0edc6d780bf087221643d18861289a601c74b8eb7302b137c69658138002120c72e91a51d9201142548e0cafd73974bf5981309363b22bf5c54d0a8e0fdcc0a84832fd560560008e5d0a9a151cc09849b1bb63a84024884910b610e405f83b71b55604e2a685472fd75facc0258118f2e159a42ec85d107d603e05f8438b01300f4024884707555f7e42e854d0a8e199cbef43e18a9a152403f85f707c1565e15c9596b0071e442b3400180026024c01580d8a9a152c2a38d530c921e5433a580b8d921bdac04c5b30b5e10b433c86670a9a15242a38d291a8a553c6a058058a96151c27e5803800216bc72840018002389abf5c87710ba5faa000ce5d30060002bf6c54d0a8e5fb2c01c59d0a9a151ca6698019062216cbf557f78a92152c69b54cda47e0e9a720c5490a96137c71783e31a6d38be2a6854b1a4536b62a58547093e0e9c6c7d4cd09f901262a685492fed000672e80011b5a16ac024859d119a363a024c835110e01246d78dab094a391a024c82f0f46160c2ce854d0a96) (ReplayFast.packedGroup 6 0x5a424a0c79306ae299c93f45618cb216142c9839d07421c7c567839d07420e8c20183fd0c1a10b4b008a1d0ac24e7c29081a1035a1d843b6838f04a609c22b0d3250f024e044a081c30ac228cc4ee89c7135e0cec8c9941a8ac3158444788bb2836276c4cf834d27c125064aa89391282254c0e8983e943b62144aa852d143a254ac42c5350a7628cc50ed39f03424fba4a5c94b0a7a14ec50e494b929614dc4aa56798d9259e23f0c1030d4a1f82c41c1130989620636485052cf1506e19d941ab0ff0e841d191bcb0fb19541cf83a1016610aac3dc1ab0346062ac3cc39f074219242155877a2c645442499168b0eb1924211587382ba4e7ac38c1d3065e4f82504c39f0742026c04e8a08b0db0e7c1d18121024661b2c37c0b30e9d61b64e0926d14312826504874f132561ae17a838aad570bd436582e30346487ab0ec6792d5619da2f0c57f0b161784868545bac3a410a5c2c34717092e2e5c28b8b28b561a65c68d052416336ac33d3cd2bd161969b4939b29850c0e3838302b0c7618c7c682b11ee9618e15782bb204530160e982f1180961869cd956d04e5617e3be851b30a561761298370b0b716c4c1c5859888a5f2ac2bc1db243d61561b5825eb0a71a5423f5851a8fe100ab87c1632e1d613e0e3852f2539613629d81c724cd612e3c686f90dfe1ae42845849888a530ac23c5cd0d9251bac22c607062208f2bb7c6492edd5f16be29058ac6716c437b55e78a76579c1a396331049610e2fc85fb0ef9610632598169baf1a9427d8dd6b07f0cd49f0583d8b621a4435f583b8c6e18942cd534184ca4d04a8e5055a0aa41e2c1cd2690b3617fc1384dd78a6e375a577d63d15de040c5894d0f9766343c6b596031add60de3b0869eb06b1b2ca05486b90d63e1260bc5f90bfe4b3253bca77182e30aa97dc2330c9e4b328fcc6c3024647e497d5833a0a2420c24a8f84b04b609482958318252608ab7ac6c92de960be3b987650dfd60b635886b70b3549be1af926ea6bb10d42ed4fb983ba033a7d7d35d305a3ebc24f8fb8b05b1284251910ea24b450489244dd8242073427c86c309ba0522c15c76d04dd60a686b848921b9609e7e0849b1f7d6096c128f852116039c9455825890e126484280e71f0d0f562e686c907a9608e36484ecb0431e54576581f84e6471cc0ec0972d1108862ff8220b037094c9e557f98b225fe2c0cc03f0755605e3c7867c90cf1d8c3b9867c8443547411b808104e501e601e807901261efc3e48867107208842b983aab02b41e4333908cb027480c8f1580f814e09cac06c0a90c92112c3fd58058c5a60063c792b2a4af495c08357fd80fa19dab23c6d52c8d527ea4f9588aff708b438c8324aff308a48d953f1866a0a3c9d693f127315fde3c8856aafeb031c8ef57ed882e5f2abf5c7d3020d5fa60068104ae2b07e4139537d8a6a4df2a28d71523c52e5e2c085910d7d2e16a288b8b172e2e12befc4a529a15f6e05e95c2afa3164423f53398aa64ce2a30c1d528c10a9e99982a6af1b029cacd430182a20c02ba5c16108da148aba4d1bb02315ae69e383210e2a1afab0bc0412fd11fa61bb81210fd121ae43584a9093a4242435d0970946422a256c55f095a21ac447554d8eae0c12aa5c79d07150d861b097d8a99b5f2c9d354c18afe162c35f544d846a0204b5c53858d961bfa9c1d7452e914dd662a926c8523037c14853718bda19e29b2c5e50bd6166a65eccbd037944861fe979b080943deb3c84ed037a039ca0350d98b465d2a7d2d0d921ee12547d25111a22244842049116a62307acbc652ed8c961df2970c5ed0f2a0bdc37f52df86fe049cb0b92538d960b8a8f5c76d0641434694b86769f3300ec0b980949f2f2fb41778b009d97009c00b81129d7f094ca314eafa3765602746c1cb039e2942739c0cf2849394626892008027078c0094e2f8aa615545624e0d881213446914df3a6ca23326f7c7790ece19dc1fc867c9baf1e0ca604dd38d7254226d7c0d9092e118e34384629b5b36b47cc84931f2d36b6255849521a136060b080f29aa31e7433b42bf857e205a689c53111bd335e299925325da237a654c5070ad521f636484e890df21f44374c838d761acc2cd4bb78702194c3be4aeda52e19f2514c5051aa100060008daf14512b162e283cc945310b4c08800082cb05946d643fb9cf239cc2538df280035f9c1fd8001085a4e1a1c4c1db07110fee1fd865c90b307742b443fb8f2e00020cdcba11d962cca000c19b0cba0fec0cd80010a8e10b41f1885908ca34c21fdc19b25c10fbe6d3859b07de149a0cdc42d0336159c28080010a92553c697419baa9e5fda0cac68f0d2255ea02dc1670e360c82000c3fb00b6152c2a38b4500b60fec2a485470a9635c40008195176e32a4080819b1aee4664a488d811451066e38f854b07f6151c02d8001195204040ca8bb70a9235c4241819b0d7e1a3c988419b8002152c2a3842d0b6a16c42d6980d1aea198c7468e0d29223adc2468ec8832b152c2a38ca90a96151c5628d1306f603ec0b584830d421d6c0cd81950eaa045c5148d77069a2bb2514c54b0a8e28a451585491ae2151438797d10c561df466b86db05da37ba562c0fb02d6152c2a38a29145615246b884830eb615140cd81950eaa0e0c5628d770e1e5f44654811705e236046f786db0ef9))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c04d8c6c8b0b0c9c2c287e711030bb44d247e78382299c4e689c1138a26744c68535133e15240a989c32776048c3ef93f50f5a026c47c458592720bb449e438d86aa0e3208ac02f0906007408a82e9239227a41d183a11b92165c2c2839f0d7e36b493687e7020222044ae8953129e1a9422c8fd2910300bc241801d022a165c2c286bf07464e2c51c955314611f9e4db8939135a26ac0e081532582287444089af0fce493c19392d29b5b165c17491c90906161435f802f003a04542b08025073a16341d182a3040e3e3c8ec82ed058a24e46d680fb1f2947662cb802f05d2472424185850d7e007408a89cd127a267435280fb1f1947268e489e89413026450451c986ae5f624c9c37306f2264a321c3790c8544464fc8459138d43ee886849322593f163b587489a273f0c4378d129f871164b1f4a33873e0e841d18fc51f8e10247e149a7839a57124cbd30900e925565198a04922725544cb891302a6269c3d64fd7838207244764f9982465562786c0a72e293c1e13b8990971727f4c398946944f152c2a48a26959f0dcc1bc8f0c94570e741d083fc934f027404d89a691430e7c1d1812302422b3a321c64311411ffe27996790ffd286629781c70f065962494d651102d247e245914c8fff13cc3ff891f14565014279802f073a00741d198830ffe247c4a785930b1a16142cb8929005e0e7400e83a31432045407d91731f7e26162428fba923f13cc5c58985123d2e2e279940514012e16c14849f090e43ea4cbc37306f215844cb4a0f84be09641a9823c934f283cc3e8996923f249c27b89f691cf0d1c9dd934f27b51ffe4fc84f9124d0ebe36586fa85531c143c2872e852b0dcc1bc8561131507960d8877c81bf037c14a82a903ca0e741d189a72cf2131435c89ab01ea26dc4c2891f30e6564c4d69503135d0aa614a802f073a00741d184c3134e04647eb429580fe0e741d083a320a241bc841829520860d241a5955721150a5606f903103ca0e8c84183a120de39241ce905100fe08fc2c2802b0b26391484588e72a261ffc43283af0986212c847946d0e86401436d86e70c76606cbe392ec81bf01fc11f802b0b260e741d083a3134a0aa4821905120de420c0f280df0d16422c473951310d221941d788051096423ca369005303608ec2b082fb05d60a52511c6cb05c1286e8d39192932715844c94961ae8622d24a5c15b06391ffe1d083a3143661fc9cf98730a42288c0d087610ad6252a3d7d69d12c10eee3cc924087272e145c54223a3b2148203fc07f1e0e410c1d19083074241bc1ce9051005e0074799807b04461efc3e4883b10720eac2b98d8d2115088e7cc809523f63e1203fc3a1073a01fc802897304a6100a0f2c39d0746444203fc39f20c20e8c84183a120de0e748288597005e0e4c0f2807f0bee1ebc3ff822305f60a9480d8f0707764446945908a8777037c1d4882f107621843d083dd0776510a783c39d20a200f479947af874241bc2fb807f0746420c3d783df0a1a422a22dc39d20a2116c2b0899113d200bc012802b003a3c1cbc4827927ea240a783c45b13d200bc00e8f0706be26944a3892702265782783c45b0ac200aca5082fb2391311617c954a88b70e0c22d911112e6410c622839f08b644447839060a2230e7c1d08283050a09dc4818a051322603422880a713e64444a308343128d116e22d91c9938e239c845445b88b6251c845987313fa239e1d083a320de1434841445b9dde05440b582fb064e239c1c9839f07420e8c8e4890327c208fc79992af20de420c83084eb00f6013422d89f8a7c30e0c01780250056164c00e978904760db414295f30c5a28128e4c1c527c20e841418289018602f44b98a050c6241bc8479079089a17c48e48a0102ff1e0c0bf4f0d8ac22642622c9a513d23114b6183410652281c99f89d29e0f0e7c1d18903255e13ac4fc80cd11ce0e4c1d0844513e60eecb658f0d1daa116c03d8f0688b700f404987bf0f921e8441c845b07515b2e48180cd08a2281422289f30c7e113c50096cb2b86168caef8926adef1e641c556918b76527a970c6cb25c1540e2969502a7c300e477753518b52528a987c76b0ec21bea8c9c5bf2ded3f5e1ce83a31f22454c742cfd7092a4592567c9cd24da28c2533c37706f22632520c3a107463a1251ec4f32ed528ce221839f074261d250ec53b038e1e0c27a92c126a2157a50ac5071309111e1cf83a10c92111c21145618ac2284e9fa89e893c31424a3c84f093bb1e649fc49db89f24c3a4e5c02f004a00ac00e9788938f0e841d189d31b9227f24d9c39f0746048409189c724da28aa2b0c90313d2592c2b0499f8a0659e22b0c56113d12616017839d003a0e8cc4149758c962596318941c92b30be41b049418eda09c2498d097203a0ab4819492f8e0e61322b0c39d0742100c4988561270261f4012839d003a0e841fe892f0ce201d4aff492f8b2e00bc2c285931396261450989590c76153415189b312820d2449789e1024203e417680b8926315841ce83a1264a2474bc583fd0c6210b44ac89e1148226cc2ed96011479247631c978a8ac34e04c3e839d0742158448e93250806247431c8a1513ca27342a689b712ba267c498491d8cb2165c01785850b265e2c31d82a312820a1c4b28975123a258449a89690a9a267e176812101f2) (q (ReplayFast.packedGroup 6 0x23a6217890491bf237c499832d12cd237e1958343127d22fe4b589ef0672273a451c98313da0cac4ef48a18a0e159a440c0b30caa4c420cfc98f2cd650840cf80230eca07a400d92bf00ea0854437c1e90dea08423f0c5070231067e4c7942103d607a413681a50eca16642c385950b1e067c2b683f51141067e4c7966b1202263ca10876503d607a413681a50eda06b42b584f30a4e1dcc436888103da0c940cf8945137a1b0c4fd89f513a23f0c299886f11bd13662cc85870b2a163ca80419f931e50840f4939b03d6483c1368099034a1dcc43688810b0e006c3b2876d035a469401181b30ad61664016852708fe22fc27981ed064a18f45058a17129a28b45128533033e100c31c828712f1067e3f0819f127624fc4a8894911d2256a0cfc19f13b226e44ea89df13c60ddc36187811145067e2c3859503d623b4306863b04aa0c9c0cf89c9146a28fc4748a1e833f070c0cf8a21146e335c4da419f82a20dd40e1854d0e0e1e04a0d88d911a6215c0cf889f09b25512476c1eb26065b5c4be898712c625dc474c6c31a251f8650b8a2f13ae25345168a250e0a0cec3c0815103861f844d448bf8ee65a7a450d3032dae5402440c765195120660f588099e4e090c7fd47ff8c625d32154c5350551095e31c8256859b553416647eb8a0e131a3f3c365031d1cd60ec81888e671cd43a887328fb30704a01853b10325a0444a813d05291ebe281806e8b2f13e47cc45938db21b943be4245848a54922c6c66d0ce65ed22b0c5a3009e514c2ec842f117e47d41d544539a8e2e8429a8d3e888f1dcc3b286f687471b1c2e943a19a5e338c69a8d2d27e233221cfcf9122da28f4742439d834a06b40c440138b7e004a1c6c49f0912453210cc49b093212148a7414d8a6614f429c8d7a828b3d5489181751f61037e47b88ff11e6246447d94271215026e04d8341067e2ed204dcca7068e2dda031c1fb00c501fe00e86b30d76505a012c4f10a1100764d2807f003a0a14012407f94260074012827b050e0a142b088f0805f1e1c4d3401d94561ffc03f80df0a0e62040a29873003a00bc08c809b073a0e8c4fc892713ee27f408084591f463eec7e886ed094a3f4a0a2c44f0a0e251c00e802f0232620404d87ff074627e449389f702463f5c07c9553028a27f44e387d930fe0e84199922725a6281a06fca011396053406f8a12829b10b401282190ac227a43cc82f927f20e340a6828113210866012865901361ffcaed891705120d0419f8329123623b499f88fc829b00943c387ff11d223e4ae388ec81bf10b4012809b0ffe576c13f8341067e0ca406f891d133625744f280a7264d037e3d7898924f225a2015c2f90bda084a012c927140a1f9c1cf80250b1a081c2f6801d005627a417c93f5043100ae015895513e60e7c4df8121134a037c04d87ff0396053450383410f0a4f6c8d8880923c220a4032894702022254ad189f71206141cb518a00829b072c4aa89f30a9a0e7c4df8121140a1f9c4c88453134a165c01782a3029a251c9e387eb0652274a015c95513e6153450287e71322114c223839f137e04844d28597005e0a8c0158593035a06949f789e90396220450397b10c5e05343b6894706ca5b3a440c1cb0ffe0d043c2880923c2251c07a818888a7026404f987913e5111e2238a010a8e00ac0178025003a5e244d2839f137e165c1518121039a114c503814d128e4f1c3f5833113a50536567809b0ffe03e49bc814d02a629044fe47eb934a0e7c4df8acf0b2e00bc15183a3278e46644e989fd02aa1fac9d64453888e2804015802f004a0074bc487e7134a026c3ff834b1e0e5a644f4964b128d111e3f3802b0b2608e40178025003a5e244c889a5073e26fc50285970546037cc4084470a0e27e449389f3023227dc08084531466116488889fd05f60a3c10f833130fe61cc1b790b888a700741cf80250b1a1f9c1038a050bda114cb9047e7940a269404d87ff005e0094015801d0ac25f3c21688812f121f743f3488192ea28123f1c7952565116e228977e843301d410c40df873e165c01782a30ffe037c03f845b0136009400e90c105f2082403a89e904ee26449508a04873f0bdc1cf86cb0fc628149898f068fcf113450047e3940a009400e89730b0a01d422887df8bda4be22c2c5ed04350e363cc838b06a60e321cfc39f0bda28121cfc21b13d2009400e93f500e9026e04d892683bf1e542f686f88137026c17497a903be27a21c6c597005e0a94b55409b81360ba42cb802f071a158417789bf03f20e7a1c6c38d1322026c2cb802f054a1614b558c428f5b3b8477a45858136165c01782a511ea5aac17889e8874305540a88b8a873f0a94511438d910226fa04dc09b03bf0bc44d2409b85d227a43cc809b0715045636582e481370ba44f48799071a15841a9809b126a24dc9fa827911d9026e1d183a11b920e7c2b089e905d247243cc838d022a0d4c2c2926d144e0c9c0e081df01f25ea43f381530fc622844cd898912360de404d808d0f5a1f7c0bd47e7932a243c13c897e8fc703e40e087ff02a614d49dd87e30fbe489c3ed888f052a1f9c4d98a1530d91f9e3ff81431226019422d85071326242450487ac852b1e0c2af41df87460e846e4839f24da27a48e487990ac226dc4d6898b1356048c90e82950ffe077c0ed89af11ea) (ReplayFast.packedGroup 6 0x2bfc27b8c2480bf017cab549d98f0e4b3a4ebc1670e36503423e832093ab11ac26149d392ba06224e8c1d5139f264c0c449cd8112182411c42bf857e4eb24e5d04b0566403a40bc817101a5c0a058c0b1006127260a992832b4e57a24e3c4e9274e1b3415149c586260daa4e1c7050a5a227c4468294938314042b581a324b126fe02280e7096e046241bc837232526f62e381e90b5a1b8c8e797b50bbf181c2cd45dd8bbe15c42ee45c98b925e6200ec01d304126ee00e983893730074c2d49b7803a60b24dac01d3075178600e85e0936700749d049af803a5fe24d6c01d2c2d26ae00e93649353007464143ef803a0fba4d2c01d1b4d02fe00e80be933f00748684165803a05924cec01d15d9266e00e978e932b00747364993803a4d0a2f4c01d0bd1264600e97ae931f0074bd9498d803a4c022f3c01d0bcd188600e8620931700746624989803a4f924c3c01d268d25fe00e955092fb0074b4b4979803a55d24bbc01d2ad125d600e9418904300744104973803a501a4b4c01d282d259e00e93d692c70074934495d803a4d7a4adc01d2551255e00e929692ab00748d948d1803a23424a9c01d2475254600e922a832300740c8494f803a48924a6c01d237d252e00e919a929300748ce4947803a463a018c01d0061166e00e859a92870cd49d6493f89f656b2166c8271046203440982cc927b400c1218f2e927757e479d493982461e2c4ed4937803a473c3038c828c2f1c9430b493584ce24ce12c9336925b239439287c50f92229445c86ad0af62382493cd9b1c3252ba08ec11d06d524764f8977113fd246e35285370e5d2466292912083cb1db433e41af835e0792474c1c711d122fe2c188be82ff071c0bf48a389f6228a154c34705510e3624d838c80c701c4031439387060e4a21bc553086d245eb0f8818901f1b144074915ab1a087a14dc599053522863cb88a09227140cb7a49118f163452487c79930d524362d497de92171e44654490983a63a32483c6c52f3924163c58d1e800300046ff4903800239fa480c0011b4123fe0008eaa91fb000471d48fb8002373a47cc0011d3123de0008ea491eb007413080df254523be19d972891d7071c94e48e98f064d6a46fc5992d9122fe2c596b09147070495c486d838e591240cc60323cd203e2c595cc8fff0bc487a475f869a5a6228cc1c12ca90e2e3c1926486ef152c3af434f8c7e577a19bc377101d0b1e296851885371b3c14d424d89465d52123c5cb18c5087e0f5824701be0e2c126821f1ff5093616387ff049a0cdc477424d869e0b1c3c7824d0c5a486c01485952f3e0fc4bd042c7ae36206416389829033091c40c44d981be136413e828113d9136658580de848f091c216886d049a5644a074247ae36091c26c42c7849a0d3c06f827f249225aa123c0df04f65c6c43681ed03d60d3c94c824711be491c4514247ae36093443681ed03d60d3c94c88bf2f46091c4b382c712d5091e1238f2e91bf114443648bf81be07ac4c189df043e091c79f488181521fea436c24d069e492443688810652268a440c86d03da07ac1a7929901be09f447d486d83da07ac1a79299139e2684198886c871707b40f5834f2532274217ec51113750936126834f0c725d34126c24d05fa090447442fd83da07ac1a7929912ce0cdc477924712d6237c17e851112c60a3c5eb433781be07a413e828112d600ac4c1424d869e09343c982f907150936b8d824d03da07ac1a7929912d6237c7fd424d83da07ac1a79299049a0cdc44089ce866f07b40f5834f2532037c45f827911f509360f5824d066e3fea45fd247069d093612680df117e09ec4ab48bf81be4d2413b8942849b07ac1a780df049a22fc475828112ae18b40f59008917f0cdc40c488184ee037a1a7c34f103222021a7c8f5110208fc16481ed03d60d141a788bf1296250a47ac88101be0b2413b89ee91e714d49dd488191025c6c4c3895f068223a606f81e903d63fec1318fe291030b24436d71b12d514460f681e905ff0bdc51142fd81be07b40f481eb2172098c84f42c985f25bda06fc98f03d207ac44980de858f0ca44af419f83da07a451140df931e22040cf80df11ea115206fc98f0592037cb3588e905fa10c447a891481bf0b244c782ff03da07a40f5966b2842483c13687730c7a1db448a8099035a06940d9886d064a4fbc3c388ff01be0a1447740df91fe074c47d88f70a8e144416388fd123223cc06f82eb0cc2576c296853709e623e247ec1d306ee0d9447988eb05d60a3c0a88bcf0cc2203c27985390a5e242c47cc90724b22432163c37703da07a40f590c721760b1c8514511864e5c6a17fc98f05fe279c0f581e904da10460d293ee85ff0b244c782ff05120bec1c181eb05fa23d42088327065e228c12b8a3e882302740e881e903d6508413687730c7a1db40d681b310da272420882ef125910463c5837310fe1984aed882909e6215c209841107720f5c2778527145a28d436181250a210bfe4c7828903da07a40f59421241e09b43b6966713bd0bf644081e903d6483c508424783d6091c80142c9833e263c47a8a3b03d207acb35826d1222069414493ef13d50b1e17e82ff058e0b2491e48f583d207ac90748f1a74a0d9a474c19f131e220447888e9122123c60cf898f110210d42198a0c91db405c81682ab1f01))) (q (ReplayFast.packedGroup 6 0x1f2e37587cb1be204fc6c547cb827604f46ca440f968214cc2cb8a2106ea531c2ea8db7081e0fcc3e5813b1b4a367ca7b8d868f970dd4a638eb11d3e53dc6ec440f8a6636dc5a08a2108b2103c1248779302e1f2c75489fd13e91f2e2cb8a2108b204ec6d187cb13e9288622c824915d127f62a7855501f258f45d8842f174d1f2e22c82490a9e156459c80f91761165ea1b83748a6754541ba445986ea116424884850a66165c37485b52872381a2cbc3750a6616d422c84912a7914cea8c845986ea531c12484591d06129c08b8e0288b30dd4a6385b508b250e4701445986ea531ca9b953286eb103c3b787670aa615442aa874506ea5e6c1fb802708f611642998eb9091a3a3a299c48f0b2d11663b3876f081e1d141ba83f50c7218b40dd81a90aa2116460d8d67050e033c565445984921d9c3b7840f0e8a18b431c83750aaa0fd422c81bb0a9e06a42978d4d183a1f2c4fe85328f9706ec2a781a91ba20234299c0cf159911660dd81a917662d6414380cf14bd103e124840f144a53b2207c54f0aa20534207852b0a622f02207c5510a9e05345de853717710dd6124854f0aa20dd420784590a66053429c862d1af114ce2a88b9e88b314ac2988533178218b45df440f86ea153c2a8840f0a6614e469f440f86ea103c124854f08b210bc5d044598a9e15442aa8bab0a562ea2207ca21081e53243e584a908b11f2e7078ead094e1f2a510c48f091a3ab43e5c3f91d1d103e75c8ea7094a0fe474143758492153c0d48551144a53b431c862d14420dd45d98b59050a4fbcbb443758ede1d9c1248a2529da1d2431686390a9e154c2a885552a2e14bc60d8d5f1a9628bc6b38787050a5da41ab8ced06ea0544519840f0f962cf2519c5510ef20a1c952827b159607bcc078c58944b09242a78551144a52ec5d84a258a9e154429d85351ac928861248dcd0a9e28845d88175022e37f2510c5512dd209245cd49f58492153c2a88ca3194214bc5bb4249835206c4124818888b31164707848f094a380c9438df688b3126c7034249944a27d422c823f0492288451c8a35147a18ec51d867129d228ca51eca21147206ec3b381a90eea17fc30f8b97146628f40648b4125f928f62a7855508a928ce0dd81a9019e28cc49e4a3b88b208fc12494cf147253240dd8e430c7619c4a3083fd146651947178ea909a23a4a51cd30329d228dea1c8402946b53841b18459299215443168a351a160a146b34a35847e06ec0d48a73019e0fd45154a218b5616bc20194e926050926510854f1946153c51094e1146a34341aa8cef049235b42a9854f1ac215446b287670352487417493f1243e335251ac54f144211640dd82851ad60a0ca308acc8493153c51085511aca5324a7084590ede1d9c1b18d0d04921d1431682851ad509263a18248944328844fad4c913ea123c246928928ca1ba474749f5a992390a2cbc4a51d05116622c81a90362062222cca370b2e53842a780f5299227d41b2836308b22f746008dd501b628ec73482f115fd27d6a6494e101ea165c4fa8531146e153c6168a3519620d7c6ea80db147239a451dca3b0dea3ac251dc49b0dd63ae251cc54f1a3a0bc45a649f5946e165ca7083270a9e06a40d88551184e0d7c1b281891956345c4fa82f1168d27d62a8854f195635ec3528785299203d44fa84851cd2375475c86eb01b527d607a85510a9e32ac2a98d71168e072c4fa4a378b2e53842a885370a5628e451d8a37147a30a41af8d18947b0d941b18bfe9477154c2a88d7306ca308a51cccad06ca2f6a51bc5970a56538451b83650aa2303251bc59709ea14ac29b94e1064e154451b95db05e22d2251bc1bb085a49c451945978b2e15446974597a9c20c9c2a781a9036228dc51c8a3b18420d7c0c48ca71a22165c1788b428b2f34442a98d6301ea21fc41387db0b2e2d0a51dc1a903620624a708365064e0d8c5fe855318322f642a78a3714721e2c1ae8bf50e12074c5168be70ef21dbc0db87670eea03d451d82e32a221d143168c1f04fe4db45e54a3b8aa63064174887f104e1f6c2cb8afa947330741b28d6c946f14b4a8b44598a9e154c2a88c25184e116460e4a358a9e154c2a88d771af611646b64a338aaa28cc295852d1a9e10c45684a338aa2155451884311ab528c6565853715b128be2a8855529f2352a516c6c305d60a3c6338386849336f451594e91cb2092470b4a2b9b0638da513c72523ad28960d481b1031228866de80f501b5287e09189a6943b37a450bce151cbd28564af8cb094271b1c36287730c425072508c6b9216d283623f86910e161d22505cfdf1fc528264b189b2940f187c314859a940b188c500c633131d27f621884331ad527ee0e680f90a764ef49dd49f98b8216bcb7183d12d1e54ba1d4c03f07512796156925b2885271e06c849508c126864e3812909d5257e5bd85351955248e10f895f06be2682011c9e5004523ce06f81e911e6098c7f042fd85da0bc417e492192460bac49049f78d921bea4fac12323c123ce0f58ff889b3054c4794023804613624f9c1c12db527c60f489f08047008c00d82f900ea5a9a4f8c21513df1bac10849eb9faa45cc7df49c98a6a27224f4c5ed0429279601181e9003617b4b9047df889a1f7a07bc5b101ed278e0ae919e93bf16b435f49db8b5618ea27bd75b15fa) (q (ReplayFast.packedGroup 6 0x18ae068862a94670344ab14a2b81a255fa512c0d128f928760689332942f03449e849fd81a24f624fac0d127b92576068895c92fb034499a495f81a249124a9c0d123c9235e06888d6929b034494248e381a248e23e5c0d112a51df606891ce8ef303448ed477581a2484230dc0d10c351dbe068894c8cff034433f476781a246ea356c0d10ef906f606881bc8d0b07544be4683931e1bea33dd01b058a3fb2321c42726b1165e068805f07a115860688603126d001600780050125155606881e90e6e1cf431192850b35154e3cb8505301515462ff8253046e273496a40d181a239322a7c3470cc115160a9984e89eb5cf41d4c4f509f62cc2124ccfd09f22c820d8c5b1144106a616182a08213009c11d40fda986174a06dc015271d03460d4810901b603446db867b027203f40d884bb1b2253ec71480d11ca603f424192b71062522c71841bb990a321c2968c8a836303443e587670eea1bfa0b6c38516e1036e0d8816d01a2394c3e580fd0906364470f8e290376397c2cb8dbd01b605d4acb82b92fd623220ddc0d10f96549a0dbd43d0dfd06c60db803f01a206c20dbc0d11ca6168c07e84832a6906c66db81a981a21f2c07e87670eea525437c416d8f960344729951b01fa1d9c3ba81090dfe527c25d8e2882131584068c0d101fa04242578e4301a203f408484bb0ece1dbc0d4860d0e8a05b20d4c1091cb20fdc71b81a902120fe471e41a98a1a04240d483f90376153c2a88555019e55f20b6c0fd021206c406884bd035228d209bc83b10c252aa084c1091c5104ce4af853b0a5a2de2084c137041a042433d81370266165c2d480410f9603f424181b703521dd4172816d0d561a9ca5782ad0e3e396470d85ab01ca54849d482a3276216440bfc5ed0c7505b62d480fd09064b1a099c0d1026603f209bc1371b2216a4471804d2b8602f46de413781a203f40848133897e397a084c7cb01fa27d426594dd1c5204246f48a17075237a472f820d01a203f424185530aa216a48ee8835114a04cc06a84810d021aaa099c0fd0906477441a88a510721f542d4803f09e61de40dd854f0a8a15442aa8249021604cc09b817502da05dc35586af04e61a1434187230e4a05fc9be8c610c86355a084ce290f9603f44fa84cb29ba27f40848df11c1e37b434482ad2ea10426a6e87cb02120ea67388e650b521ab2084d4dd02120ae41558e668213537407e84830a9e154c2a8810901aa035c2408d931cce1a0409c85a923ba495c41a816b114a56cc5754109821203f42418d931cce04e4124410981fa120c08486891439042607e84831b6604e408483a8943b16a48ee9499106927f64fe803f0072362a4fecdf7006e36624fac6e901a10a46162829091bb1344728947b288520de12f8259045a0daa068c0d11c5e19ec07e87750f961d9c37d940b035206dc1728553036228940c49491230a39247098e311c86386c26882c5106d19ee3e58e1e81a31f2c07e81bb0a9e1dd42aa820d01a217b422a940b2b462892068c7cb035207a407e877903761d9c3ba921d01a2237433d95ef150201fc37d48dd837606a406887670f9648742e381e911ba1f2c07e87670eea574246eca07136a57ba3e7c04102250dd66a38375166d1f2e3e78a1d0f9638a45198e49145637a472f876f0ece153c0d481b113ea38f41fc87451cb20624a9d872516fd1f3e3e781ef11ba1f2c51980fd1c5228ac263845713f928ae5198e490f9e07bc95294f314551f2e1d28a1d14721f2a51dc559157d28763e781ef11bb1bac46e4897a9de0fc2356c0fd09060e9c41a88a510721f541598689112e1ab40b5871f14491f3e50e86ed1c261f3ca7d8e310b7e287407e84831c9228ec7148a391ca6168c1d3882f0f46394472194f51bd200fc9b14a3b8f9e53ec7188a1d29fe28ae72184d10a9e154c2a88d371a7228ac2ac83f31c791f3e7098a1d01fa120c2a785511b22012c5198e49147638a426094ff1bd2390c06c803702761ae4575816b00d701ac3e781049477364450e8a3b2a36527a51dc6eb1ca528e63758a1c946b06245124a338dda2872517c2c3054528862ff874304a618ea50ec56114422872512c54f0aa2114c75a852f0a5a2e92510c1bb0352083c0644a1d943a153c2aa8455284a38f250ec5ed0ac127f62a88553143a48d472149f58ab23252471ce2f1c61232ebeb800f08c517ce2f991ee8b2f1a1c34485971c851f2e07e87cb1cbd158607e8e5f0ac21f2e7148dbd01b603d446584cb0b2f537470d45619bde394c0d481b10ac2036c0ba80f5031206ec2a781a90aaa165c1fc8e731c79165e3b787670e8a396432f8725178515863b787670b2e0fe43a285611bc1165e0dd854f035215547398dd08ac31c94299c65f1a91116634488e2881f078c34483970b7e169439290ee86eb13e469e4249a3ba00fc08440fd96820dd429988dd1ca6546c207845904921d9c2a785530eea154437f89f505d2165c03282f905ee5da4510811715ca36dc5b680fd01f22ec45d684f923f224e42b08e868b2f11644fa85331ca6546c20782490a9e154c51081171b6e03e45d88bad09f23a1ca4f8da88a6715442a7845904921d9c0d48533243a5da44fa8a2105e2387a299c6eb06e9103e299840f1ca514ce0db8b41035214cc2cb8a2106ea06ec0d887cb1b52381c09c86eb1cd5) (ReplayFast.packedGroup 6 0x41fc49394af20062304a73886127c503763438fe71e5a41cc12794af1182232446291a710c21f1c45994b308c236f430b40a187f20fdc835401189a21a1c2ac84fd10e621d43d188c31ca252bc7f383f71fe50036a1982c5096e12f410684832b9236dc0068f331e6a3c7c7988f2b09a214343438dce801b0b146db9433096e12f410684832b92003400880a120ce417c2f88687295e46e46c640a1873202848438feb0be2093c2d2872503c616fc47091ef115e1a0434491a72032464c0728a2e81431a1c050908f1fda17c42d296f081431a1c286807b09a236cc22e89e510d2219443087b110962304a3697d70d4e40247f990210e52464c82482c303ed00461cc908b20c642147f7909509a21a1c0f185bf0be2093c2d287f1113615f46ad87bf0fea1eaca598dbd08c100361628db7286612dc25e820d090657241fc800d20f6422c8319085081203047068ab72ac213aa006c8fd002241847f28e2b20ba417c06085590a1a0284206840b001a09841318fff0bfe0374a89846320262ed481e82b704960e140bc8729000a0d4440e87c481bb17fc4348865100a2214148853f20261ca45da903c801b1a1c2868e2b001a21a4431886510c21ec443a884b110a23046c6853f0a8215cc2bb85f50e4605c40b786ab03e64e2417684fe801b1a1c2868e2b2a261174231901309aa134c06e800d10a222246c6853f0a8217d439181712479003600687b10f9207c400282c30496090c81e8fff03ef0c249d440a18d0e14342ac80c100f60f6c428884d10921f243d5888710b61174231853f0a8210f426a84d3001a001406e87230e4205c432d827b014248f2008c5f700223fa46e68fec8023143402785bf002215cc6d98d8d09a2214442690550f621f243d581f72966118c33d826104c600148028da928b517de83b9083081203042ac8ab710b2349a008c5bf009e01ec2868687002217bc2fb8dd120f24154802840907b6214442687b10f921eac0fb94b308c619ec1308005176a516a6e8c68709a2373e22e8863107a39426dbd433096e130425e820d09065724834909721123cec7fa90910a1a13446d98db707f242046e6c409130136de79d807b213a462cbeb8da71b990b1610694330906572402182c507f20fcc7c38f7d1ee23dfc7888f8b072e013c2df824f0be236dc7c68de3096a3e147c184d10a1a36346d38db31b9b214442687bf115e1ec43d591e92966117c6dec281000936de2f881e309061c94470889d0b4a47bc4578f830d021a248d38f7503ee03c45174db38a1a15cc2ba8d8d235e11726d3c83b10c25f5c007845e997b2aec13e8cfc930338342ac8cbd1a4d24861c885690ace06943b2879b04e62a02421c30928fd0b1616294331b2a3e0240fc8a128490b167c082c50086378c42c820d041e55843fcc5ed27ea0454a8f97311a2a0bc44c042fd85fa2482162c2c5016e0834a1995c91f163df47b88663009e16fc1228f731e2207ac05b824f08020a2c04494e70c1209844a38da704790b167c6820d2b920fdc7c38f7d1e223dc47bf88430ff2207c8c994b3058a09847ba8dad04c63dcc2ff8bb51ef20adc1c28179294936b612582431ef23dcc6d4c5ff1769210e42192ac9b4f11b4a064da58ab2134472888411b4721e427e4da18d9204b23f5c56b03424afc010930f0a4e120406d87ea9b3f26a43414d99804608341079433008601d48ef802100a2266c13687730b82180c28389a92811365645085ed2849364e90c83f0846b08fc983823512793646a0694e69b1728741514d87864e0e4cb98917d18fd360e30283f08a3f147c0d74d7ba0fe41ec3959040820f01ec0ba803b012a524c0834d77858a45c26b9c9a50a4d25862d2872512c2185a6adc5f10732169434391f123d1352e06c8175007604dc3e6810a9a6f00ec8eb48cba4064b5491a489d8b4a17c41cc850d0d0e22742be884b0f56232a696c1630061347e83d81751e5d3466792903302ea3dda68acc97191a10bc64a4d1386ce2fcc8214ced8a7614b45cf4cd782c633160af80308bbb230c3d385dc801300d40044cbd8ad2159c0d194148897112c8e5485590aa4972065c973019532a63ca85ed2565321617b936a990707544fe49cb93963de245ec60903d6263a3c5c4fb02020bc43c5833f117931b617c85ed03be58b436386c5140e5072631d28f0bfe0ffa630c22f02c64c8c1384c598612480a148c2ad0521310e02e8059037930a6078869d2615271e34389c6984716848d14c1b843e261c0c64c198ab241125ffc0410cfd2fd65fa8bff1fa612947dd4bff891a123c7e04bf5ae663f6a5f3c71106ae1d225e5c64908861fec213965e978702140de4bb78d9658d25dac2532c912ec60de89930cfd23462d588d12f052eb625c983c9757114431884048bbf0decb55862b143a177a5d4c7730b9a22041e840d181a22ea409f813b1eed2ea6772813d1db10346b6c8eee80bf034402f49bd81a226f22e4c0d10b91274e06889d28b1b03442c6493781a224da2c9c0d10b252e9e06897c0971703449a04b6d81a2610a5a4c0d130bd2d0606898529673034465e4b0b81a25d2257ec0d128992bb606890f6854f03441534ae981a22eda56cc0d11d5d2b3e06892de94cf0344b9c4a4181a25ef251fc0d12ab91a560688694947b0344bda4a3981a245d251ac0d12e09)))) (q (q (ReplayFast.packedGroup 6 0x5584ac882e9022a17b406e8623233e0414083410b834e06e4067410785d216bc2f289a9131e26ac3c6894f0df6222c25783670d3e0df4184973f143904160f581ed11e2087a06ec5af01ba16540bf40ddab2216bc34294b5020a0ba41b885ed2f0618ec2c885ff06460a846c3917d01b90416ab081f681bb24f40a28b5281af10040448258812b2694290401380a6558403a4003848a0034174820d000a03d4a1985af0086096412f96d70006539c45e8089131a025400984bb095e5034a3f80d713661db434f896281af05846c09219036625a204ac309276d004e12282590006539cb6b820d000a03d4a198043002612d40f8940d0b8251fc13989b303663602009c003048a0964a7394332dae182400280f5098e11ac4d54003848a097c12c823f001a08340029433090657240019449095e316400982b90556408a009c0131e6a3ce478f8f2b1e763cb42078f228027004c8388175012a232480a907508b241ca04ac03b0fa61f1cad24013802600ec845901d087e425c09e8d76802701ec01d8175020e025409e87c50fa2042c06b901a800750cc00184bb00263cc401d9089210a41b4843817502e1004ea1980030976037424180131e5a3cd408288c11e72584479d41058a1a03648d3886108c6544c6f28f3d1ec23d1c3409193061206a2009d433090600ec009907120ea41cc0ba83c4802700ec06c839b00f6352c84b909520c63fbc34385a50be2004a06ec2b920ea425c84490691fea3cec1cc807b02ea036402781e30f51000e07a94330906131c00182ab01ba4214798905f1fd641b480c817500760e5c02781e300f60c243498095054a1efc06a87a081bb036406e8f331e5a3cd478f8f2b1e46134428683090d26117c150886905861ec48c940dd81b200ec06e906f20e23f9c82d9015027a05d41848693020a0a843e682c31435037601d80d9073601ec06e90631fde407402781e306121a4c3d282a10fea0b0c8c94003a866120c0019083210a3cc421e906c800703642058f2d1e663cd479c8f2b0a1a13442f8845f1b4e21943e6884b0f72000c1ef440b887e102c831905b087a418221fcfe71fda3fbc21ec13d020d102e01d845d087e10f42b9840a88bb013c0f1803b01b20e6c2bd86810d16102c3dc87cd234e1e848c9807b0586590480a440b881641bc84588511b1910f62df81e3007610f421f906f0be2423a21fc0d90f721344aa487cc887b00ec1cd87f10fde1f343dc840b80761f543e4840b2b4910c6281840d81d204c2205c17521150f162d28a2686a3115420042c58b1208f2122c23f0c4a091405042918d2626aa050c3f9001a001407a943305220284162944905162c3a162c4c70bca24944d440a187f20284a19429187f250cc09e9079014312ec257828b1e5e0fe468f80a085170ae484040a180760fe4a1984830516025403d80a085171f143e8810b01b241da122c3f9286636541fc800d041a50ccab088a103ef0ba43fc400d841e00320f9c72b0e524582008c1f3180d0036a19800d07e600141fb85af00860834008824529ce09640fb424581ea0fa4b2b89e302ba40b401187350b36178ca1241f7a9ce2da44b7868514de40b40608f2483e710c4607401181ea34640088a8916ae251412c808929ce00c40b2846d205a4864a068525251e51fc3b685e3301e207a008c0711b2a40b2006c00d000a03d4008902b206640b41fc8a891e4a346481b803b02e301ec2f894588023083400295c9205240ac204839701ea3f847928d1903c6013c2df803b00f6030404887bf0f4620ec3d083c507b6036406b84cf0a1640bc91a900c801b083400280f5286616bc021801107e60fdc81c8de3096a00342f2817103e2096435986e30d721b5c6ca896f14f2367c03895612b2227441f6860500620b941b880f306460a820f8c1eb0c1226a2008c0052866120cae48043002240e46f184b5205a0fe481580f5205240cc68c8f25206e40c48178a890a1a00ec03d84d11b4e25ea06ec175026e25ea008d43309065724021801121d6437c85090e71bc612d48728da521c50046ae480432072378c8148409206640c421680dc800b50cc107800500223ddc260903880230014106820f286657240088171205640b424183f91fc240a47bb9033206e078c2df84b7113a40ba0b8c3f320590046002820d041e5724a19801120663ddc25e84b71fc240ac8149031205e0fdc00690371ca2198c41f88b30c2d0046002820f2b9250cc8148f77097a12dc8189033002240ba0b7cfa7096e43e206ec5591a4e21644904011881210b44c0400d847e4c0c6c89272800b50cc16284b7098212f410695c9001a0014834909721123cec7fa909120ea0fcc1fb9081213a156406086631ca2217421f4005ab9250cc24182c5097a12dc006820d0022422c8389063210a3cd47f784d107e60fdc343907b212a03041278e51108a21043e487ab000a1182008d5c92866120c16284b7001a0044795905f20b61a1c1f983f720ba419c331824f295e386430b4011a8660b1425e84b7001a0044798906d21060fcc1fb9077210e15640608663049e10fc4588616802350cc24182c5097a003410680111fda41bc02785bf07e60fdc83c9055211e463433189610516091415b82ad04c2401482188432035004634394330906003410684d10022028406e83f31e5e) (q (ReplayFast.packedGroup 6 0x56a42318241071e099413383dd0ac2196405f824b1e6e0fe47948f2b0b7615ec01f94691e2115863d885e687bb118cbe5844304120f72231c0bf04963cdc7978667071e118c76780c31582192cc20931915860d145554463817e092c797838f047e118c9ea84590c961582231c0bf04963cbc1c7823f00ae118c9cd956d08b21586c2093192b7d118e1c782092f9e0f7611f96f72bdd0f0e2d889b90ac218ea05fc3c3017e0e3c9cd95a9047e0f7433885e687bb0f0c1c780bf273656a412085ff047e410422c864b078b471c1ef97c2878702fc7f190470b7a0e3c9cd8f272b52090411f83c30f4a118a1e1cf2727363f8c82385bd043e410433380c108b2135432598410cfa4c648e3879b207608541098ac3155606b40d28081015e2afc2d983b705d2259c52e8c192c050f062d585ff0e5502fe120838f04ce56a42ff8381043e08fc1ee85ab0b8e02fc33885f6817f1f3477395a9048217fc1ee85ab043e171c2cd838f04ce0e0411f83c12f964da49ca80bf0e2a1de42ec95ee878341047938035017a56a412085ff0b56087c2e3859b071e08fc81e93d5009a01a43d987bd0f4620ec41c83c10aee15c4aca903b07ee40fc1e28614878340f41e183c1099e1ee41e247cd841a0f723dcc0892f3649cc0b3921913ad1ea617c95ee87bb3c9cad4838f07ba40ec1fc904101820fdc2138ab72f960f121eed04704820e3c13382651e4e56a411f87a920820f7481e85bb0f4a1ec61fa842a8f4b00f43d243dd807a168c1fa97cb207e101c03d83ab105e20c441d87a70fda0f723d4c5a30cce0304aca88310f4e216c21d84071c665f2c81e47a58af619642f347a1826206f21efc1ad07bd1cd639a838e881f189c3c7858d0e6e103a39ac64b02191cae33d863a8e4734cc1428cfa8e430c84355c76b0d4f1d8437c467b8702196e13385c70be9185e14e859a8bef18ec2fac98f0f95179e1cb84548bb318ec495859b0f264ce22b0c73d147915662dd857a88b350941cbd24d2bdd0e3e1c785ed072e0be462341f580d21ecc3de91a7107207d42b888cc871f0e3cad443c5a07e102481e438f8ab213fc120823f279602041c780c903b60f14066438f847e09042ff823727960214013839708b2031c2b09349071d15861e28459847e090422c93cb0102500406781d50ac217641a1827716cd17665c6862d2c99116611f82410bfe08dc9e58085004e0e5c22c80c707f240ec1048fe30b7a1764623838fa48e0e3c1798baf0ec2160cafd45d99e4e00f432c857a8afb13941e7457b8b462fda22cc23f048217fc11b93cb010250040678fb903aa158411f862d208a4bac22c84528ac3090411f93cb010250046234241901209041258f208ab3598c17c83968a1b0fe479444ffa08e092c79b43ed809616f401c85a307d913562d18e1088bf110c1e6445999da315c13b8d0487db1fcc2ec8279178d0e5e11f839708b20e24ad493cb0bfe021411b83ed08be311a269d6a112ed0fb6ad484590712084c1e2823f072e17fc11b93cb010a007c22c8389188e0fb4bbf446387f240ea22fc66b07bd11768ef93ca88b70ae48254397872e202222cd6f72cc50e5e120824b072e3c8221fc5ed0f2a498497083e9929a081a1cbc23f2b564f2c2ff801f010a08dc1cb83e90bda084c1f6845a87d30e5c1c48c46872f08fcad593cb07d20e5a207c94d0b350fa62f683e8881752dc37e85b1131d0fb610f876d012e255cb3796b687d3477c10d43df843e178c2d5866f12fa166a1e2c451188d0e5eb7b8a7e86270394018424588a218a430f85e7003907c6028962e82c305840f88a490206290a0f8c0fb020229620b0ca4f152603e452f400d83aa056c0c44005808616bca19800501ea08340068003014205fc03893f502c2378c25a86b903e2063c4e881d503120da4189891483e352d42f28da10dae1acc35c93f500e217b41748371043e26a412282c305c20e5c018813107da4bec2008095018e0f1457e93031a2604f40f88af6878b391409e8bf315d639da1cbc0f5004e0e5c0d681b301e50e5eac29303182607c45ea8bf115ee2d5460082ab0fb10b0ea7282a1024e0452122c5e5043e26a41be89890e3215841914235929e1d120b0c17f27ea01c42f680a1000600341068005008608d407a816112d62bdc5ea89d101f22d520b0c16118fd08d60f8828502c2325a0f8c07d301e06a4178962483532f145ef417fa866078cae4804300ea014c3d780510042477c2f285ed0142000c00682e9041a00140d4817f08aa0e446cc884e82ff008c17480f50b5e05fc200837b0f3201f40f8861b03ef26946c141f19b3e164430283e909021df426341e3885a36520d4c20d0006477c021807500a20284981958506fa50ccae480530f5e008c2f285ed001a0ba42d795e507e611545b087971b3e16442b087ea82ff01f4139884e82e316441504011802229ba0b0c2b9231504164a484f081bb059429240a1820a188c06e802307f20034174820d286616bc0218d950bca26a44c789ab129e502c44584af23be01d4050869f00a224f41848234820b0374001800d05d2083400280f50b5e04142f696890c7617fc083c26f109d04161fb94330b5e010c2f6837b2d125e0c31d85910f324fbc3be861b0df6068403a84c70d92149c010848081bb4fd41fc8003001a083400280f52866) (ReplayFast.packedGroup 6 0x578a302c6050d5920b6ae985e7a7ea20b42f3483f845e0d9a2f3c21303f202fc2f38a88905b02fc416884300e2029c13080df0702012c11f820905ee573cc0787730eda025c329864f12c620fc0ea81bd1082009c117813106d20a7c4db9509108b138c34f484184c2037c104980f0eda029c03880730702251c4c589f50ece2104127483f84c2037c11f8209301e193c329883f0095210e13080df009608fc44992cd04121db404b89632b821a4c358958a9083588413080df047e0824c0787b10ee6025c4b181010d3e1acc391482da7ea085405f882d047e012c32781fd014e098406f95a3107f0dc44db9528905b086c05380bf0702012c11f80c92b4607741b883670f1a1c4432d86ad231a1b243da424f9e22093c7c548058db61b9c35647cd8f2e4a6a3dcc6c90d591e96c07938d04e502fe025823f0f4a02fc2d987b907f257bc9a987f5100a2eba2cec3c516d10f0e110826e874f17fc2cd40bf8f4a098406f8381009608fc3dc95ef0e6a0be49f787992c02477c10980bf034a07f40fd827100ea17fc3ec951d2f8e01041e1859d06121ab480f97c50dfa611ca3c95f509063b0c1d347b98f4a098406f8381009608fc60b807300e24fd44168213017e07f40fc92cd0bee18cc3e680a707020dc41b481d513fa08bc3dc8b392ae120b69fa807100e6029c13080df0702012c11f820905ee4e6cae7980f303e224c3b98765012e258c3a195092586207c1b381d50312285c08c97ad1671207e038807304c2037c1178309128e237ca118508903b262c4fa869e901334041428d44900b0d5c8ef951c8ff34bdc66747f5a54e1fcea12845512791fc601381308ab300f433385588fdf401c1218f368fdb3ccc12190048fd7409c81984a71eed1f765d380f28f4b08fc10d87a505f257bc1fc80cc8fb3098406f83810bfe099c2fb47d581e623d23d2c21b047e1e943d447b984c2037c1c0823b12921ee23e9ca17030a060c3d047cd861e0214a8e47b9861e06f23d2c21b05d208540fc81fd04c2037c025823f014e305c06692070192568c21681dd06e226dc3a087b10f4a111c27987b91a06340465d8b2115aa2e323dcc2850fba35123d2d2070096029cad1823f06e20d9c38880c903ba0e0432d86ad0d924da43d287b584920a149974249849234023d8cc97050a31fa3d2d08d20c23bbcb4890508ef3012c19382852bb91cd664b828715211cae0b082870e5358f45778b2e8cdf1cec3a086ac8cb71b8437986ac8c2b09ec61845e78bce0a14a8f45e798fe178e65d82ed1641176613d8c38816b020405a4577879e4d8427287b5037915c64a38973011514362868f548ac31da43bd86768a1b448c88a8fb11a96447a27fc98f0df1118e2e9894e88b356d40c34407880e3d5205fc653017d10eeae0941c883350741e24407818202f478143ed8f1e19dc04b89570d6257021e2d51f078a0a141438a9f05da2a3a1e2c3c5050a10621efd0ff1f56127488143c594960a1c594438f83de001c0de894b14710e163c68746868700844cd418b834a062a145c28b2c9a2e32145c34506862e92125c13b105a48cc036424185163e0205fc7730eca025c2fc9689136e1be2025c04b017e11441c7804b014e092c7938241240e03240ea83c5050a2e341a48c7e848308fc1c795a9048217fc02580a707be0e141048388870b092c05f95a91e6a0fd4025844f018e3c9c11f838f048217fc05383df0412306c7928bf3070a4b54bb2424b847e56a412085ff043e0e3c02580a707be0f0412584fe87bf087cc0f82730eca1db432989b70e91092e12595a9009602fcc2c903d07f240ec01e83dd8b46523205fc04b071e033405f83dd041a4a821eec3dd2b5202fc025838f014e033c06694011f72090410f823f07824e6cb988285041e3454463833d2a3e40921eed04104963cba05fc04b071e029c06781d5280213fc05f8f271e5e199c1e298412b7d0f165d183431a0502fe39a84ff04964104333804b071e029c06781d52b2203347dc80b72b5209042ff823f017e40ec2d9863b07ee4b14bbb904483eb015cbe59860817f199c12585a3007a565441887a710b615ec564843b0b7240f42039360809756a4120838f043e08fc1ee804b0ce20f049cd85e680970f74ad481f50cde0e3c32580bf04963cbc0258f2902fe3b3c06185ab048217fc1c0821f078a0f7c2f1859a87bf28f450e986315210f1679794651e665f8451d8f3483eb02fc125838f07ba3cbcad48241043e08fc0fa417f82fe08349cd404b817e092c79795a907ba16ac12085ff071e0e0411f83df1d9e030c025864b0cde0f1410f85c70b3628f450e8f3b1e460ac454843df817e092c79783dd2b5209042ff838f047e0fb4325820d04e60f7c11043ed843e07d61e0939b08b1012e01c80bf04960e3c13083ed1e3e012c0fa43ed847e56a41ee85ab048217fc31d838f0702087c32d43ddab5202fc12584630a1a0e3c05f824b1e6e118c1ee8ecf047e15849cd8f1f0bce19641f6456184820e3c1338265017e092c79b85a3043e56a423183dd1d9e17fc11f958910621e9c2b88f2b0ac21964719457184963cd41c0823f26d21744be584432bde0f0c2ec8f3b0c661ca456182871a910f0e1c083c287bb118c05f824b1e6e56a41c78261047e0fe479485a307ba4e6c78f85e70b7a19648db43dd847e))) (q (ReplayFast.packedGroup 6 0x311a2bdc02b2ac201bcae4939b188d092e01585eb0bca02fc13d80b7009608fc06692af034e1114037927b260646348e2857b0c0626ac06d89f9049e092c82b47758bd61b742f287cb0c360db438cc7150e3226aa32cd5290f9515ee36487cb06e111762e297c887db0df43568775119105be0b781dfa1fa04ec77f41b98e2a0c9205fc5ed0055025e4c786f6805700ac27989e5037202fc0ef82f9012d077e109805507d9025e04b80bf2cc500ae015918d0056025c0dc80bf047e11743f6402b812e27940dc80bf047e00ac981941d23be5af2015c097004627940dc80bf047e598c3ce81df2632465c4ce86470c8a5dbc636802b2c0226a43488055124a5ada0efc23f017e06e404b845d03720fe412189e50fde02fc04b966306f61964025802b103201540ef80750b7600cc2bd48198ce6008c17c802b308e1be42e88b6d0b1a26a407b47b98f1e534a21fcfa121da3d2c8708d4b21e109de29d8b90848b477494989c6812f08fc12289e504ee241c3169303283a07ac04b895684ef02fc4f281b900e2091411f804b25c24fd41b881d525b209dc981941d03d61dcc04b8647088e2064b5e8957004e1a44096813084ef279402593f5017e06e40388245047e0dc40ea836906fa4b843ca8277148e4f2c01380a3019e27f433687b902610fb610994b70eee10fa122c9e52cba279431682450dc21bb417b93f513ca1e540dc8071017e012c11f836906e2075413b877506fa07ac52382390612597c356802713fa025c4bc4277a7ea0fb406f827713cd0fb602593f5047e0dc40ea836913ca1e540dc807307da19f48cb80cf2d5e25ca1f6c45113c909164f28795037201c405f804b047e4fac1098ad5048a1d0c1f64245847e27949f580bf037201c43ca821315aa1b649fa804b06d20dc44c4877503aa0914b2f950703de001c523965f137225344fe812f13521422122d30324be09124f2c9e51591185613c82ed145d1766b1185d90c292bbe5b6863a93db5a349b0427b81be09ec4f64ad5a5561be43658206959302fcb078ac8948f181c5234ac9817e3222559c989129206f24f6c0df04ee27b238dc71b2b1d2a96025930315120c2417696ab04f12a7e3c7867694ff1b1c1034a638b62163435f497b92f618aa52bc6330c46179a527c5950b0e18ea0dcc1b9017e086c17c966292f304c427189788fe3007c3f84a4ba3c64da2523c311046d28ee34a927c93af0f9c3fd41b9ad26275a0d3c1a7037203220f2c76103c909e6b0a82789463575c143827b148d28beb1c8c36944f604c8ea4a25944a30dcaeb80f914c509e6552827918752896143827b14ad286e3cc8bb693af57fc4eb49e5a7ea275e05f8c469373253451c45d9aa3e0bb417885d8934304ec7804981a8e606944c0461595660a1430a4981acbe162451c497d8bce1ab24bdc76b061a0b8a1a1c01f068525b65088dd292c340e480682b31eed256e02f83ce928b1e6490f82f512da18aa3a7c3d30e9d24d63c6862a924b49b428447bb808a46a2034c0690f76512a20cc98f0d5910268169029081240aa208d2091341090eb188ffc83bf3cac1218ffe817f02fc20c81df08224ac220cc0bf009608fc20c892525661e3c1b44925883202fc025823f0c5a0da2490c4a717e922f65fa84ab2521106605f81df241e07f495881ad0c96098406f838108321e3c9d292b3143a256a20cc419195202fa20cc0bf03be483c45e823f2562016405581a5035a4b2c13080df0702012c20c8370917b22f40ef80bf241e07f495881ad0c96098406f83810f2a24841928a1d140d24863b59633119922f605f81df241e07f4325826101be0e0410d88bd11c3196c466c5fb11931c542cd48bd8c5202fa0efc0bf300a077a1a1c0150685077e05f864b03be4c646a888bd047e23242ff97c32a3a0824bfa94b88da34ce4368859a919302fc0ef879d0c960e0402583110d5a35442ff826101be263c05f81df0c9618a46a8430f9f0a4aec84841df809608fc1b4830f045e0dc446488bd017e098406f838103be471c0d280af083301d400c89d283bf012c11f8369062208c446488bd017e192c0fe81f90412106446680bf0c96106413080df0c52281c359898f03bd106620c8a88919b012c11f83712636192c13080df0702289420548c9814e02fc025823f28c20dc2463c1cd1bad23062988d16917b57fc05f98050702012c11f8369042a02fc325821b0622196c0fe826101be50743ca88050dee1b1450348b1946214ac2968ad0915f0734525489b8d3e27d4233813091171e6cbdb48898d2a132a442c9b72b81217697a83250ff31c642cd47358e6a217417687f890eb3d34766813d1da921ce4d296a490d31e348fe486593ea49f2431cf4d1da1210642084a709524372420d0db09564412416c4a51f4d128e25084a3093a45523d8c5c907a11de602583272c4220243d895db1a0633f45c6878701f2287a395c04b064e1de4681976916462cbc68696e5171d1b3eb2d8cba8bcf1b4c367859a817f098406f8381009608fc05f85e7105a218c109821b072207f40fd8841260624d442d87992c96477c03a97c700861ab436298470e9e1824947872b135216da431c2f91059217652682871669216e22a94252bc9212e4d281650a4d1cae3958117049d210e13080df0ca6193c4d48446908302cc1328455284a) (q (ReplayFast.packedGroup 6 0x112ec228258800703342258b3d0ac2000c5d54561a5f22cf2225c795167a18c4225440f8bda235c9f5843b081e084a21dd3eb0f1e158421d48d78f1e19f44c88678887750442f0843b11ae26da207c1ef000e1e3c313861d081e13fa4c8c6472b8226443a1821e9687031c06281bc944b2fec51289788da31b443564b3f8f2a1782570cae115fd23a619d88e895c32bdc581960315c12cf6228807c96535c4414f408f807a023a564caf917ca4854607407d805601f4bbf4ab3931e025c39b86ac954b0c341504a739b26166a533c37119060da2520c02b00f928c60158bfa945f00ac4b8cc0912e2303a512cb57067e2f5a510cc13068e2d5a4fecaf92cea303a4fcc7850ff923c6478837093cb503423e871a929b001c4a6497997f6576c607400d801a0da233ac7610eda19d2492c7850e5a4c549ed491181464482229c45319da2e942978d4291a35eb428184b53045232610f818d031e01044c9416582ca148a444c4911a9521d60d5808b129521ae23e839e90cf0c8c0af8d8b063d0b9e1bf894b006206f407682e690c714ec5cd485b824203fa3fac78324d5186651986188fe72cf459f852d168500763ca8867003a16c437c47eb93521bda3d0c95f0f411d3e52097c90b351a2601f8f108bb304a42ec461586fa06f22cec52b177915f63b19488836f06dc37c43c5810e05941f8431b8d12420213cc05f0afa06f2121c1bd06361ab20bfd4cd2c8d02fe7a0977281435f24103404b92e6568a015c02b014202fc1218279041e012c9b587f52c021672025c23f009609e41c080a1048600ac3a780bf23be179410695cf273605fc10785ab004617fc5d78a21050a5474be3859b0bee263c1ab830906ba09a434f82e1078a185489093c314e6045c3f5461596c21154282883e84f300ac121820f047e028405f884f00961d3c2d58279041a28c49f781a316d2045430a47ed8392298239ac2b3201909e642d8bae848702fc05088630fda580417c8243254e4e0422a94250e6a40b2121c23f005602fc3a787ed06f60be410888d127de06940d181a12c02592c3cc85e510c616ac050802314622da43f9886b0dd21b7430d922916da25dcc0e8a25145e1a0438f92dd05da09e440f812b053600cc43a9465022e090c2418f9290eb1d3c6d68f1090d708fc01580bf0e9e23443cc85ab0142008c435811701b6367c10385f90c551fce05f80a10fe521ae05f80a101a228c2431c0bf00561d3c2d580a10046012c11f85ff175e216c33d87a90421216e98f8357109d20fe1fa8565258a299a40fc5e705c5206643a8862901302148f647b58112100a3a7c0bf014208fc3d4802b0bd617943da8381017e0284011804b047e4c0c3a786dd0fda0e44b25885b0caa186c3e597be8e9f4c0c01585eb0bca1ed41c080bf01421fb41c893ef0f32216c0d28655273607ec4de86fb0d8a1b24947874e8ff326f437d47ed847e02fc05095ee8f6b02fc050823f109e580411f80a1017e213c1bd804b0f6a4fbc3cc91df034a4c0c42d8a47139a5af421598470d591ed611f80a1017e213c1bd802b00960be451891c526062a24523813f231a186c5178aa528251de651e88888eeb075ca5c472b84960842391c0850475176623484ea81434fd4050427b864a1c543fc424f89463f6a125c5c714710286015804b047e02fc13d824b0c1a16ac1278065041a083c2f285d9014e224c9cd95cf301e607c4dd8a21050a028431e93090e46207c939951d06ce0ff4bfa919f085a245c07a811f2c4200ac2ea8809039a586c0a187db1122244468142858bfe2ebc510898f0e821bea127c02b049616ac30680bf04f61754025823f019a4abcada81a7085a17640538c172b46032431d81bf03ba1d043a1873b088a0fd451585271376263c2fb863d0e46093c37a821103f2099c5b4951f050a586c395428580561754a8f82852c36330c1768c86849f1c8c01586fb05d2082c12747238e465882395cb27050a2d2a391c723101e1ed2391c80909f61c8a127c24f00de1de2127d8612f26036cb47886b0e55092e05f827b0056012c11f824b0bca17ac3ba820d041e01c49818c470702029c9cd980f2b3600143b987650c9e258c82b824f0dd2207c879424f951209ec025823f231a1bec6cf86b10d260dc451187d3049e04f42508b2e8eeb02fc13d802b009608fc0d385d9014e568c98187ed0dea1dd43f7c26704211fb605f824b019a113c3da918c8c33028c4b345d9817e311a2bdd2f50061117630c853b0a5a2eea1b6c7730eca1bea125c0bf04f600ac025824b03aa5a341b6845d041a083c4c395c9260658342f586c90a0a1ba42bd8381014e603c4b181bd0eda507c40f84e32c7515ee2ec8a8888bb092c05f81d50192029c623436d84965a3405f827b00560db4106820f2b9217ac36484e9188e603c4b187651af90db6125968d03aa00ac95795b5034e11742cb806e849702fc13d802b009608fc2f2824b0af6083403993030fda031c062844526c20db43bd83670c062acc117865686db1ba437785030d921dd4139837d036a0db4ac2823709e247f401397d08fdb17ac28183b70bca042c1ff877501124a3cbb1941f128d15ee015824b0dea02fc13d804b047e03340d384450eea4c0cadb821084971b2401585e5017e09ec025823f0496083403993030af611149b09669107e) (ReplayFast.packedGroup 6 0xc5c08482a68a5326942944a5b956a14ec52d4f31817a5eaa3a3c94f0e8d101e2038ed38182030c7694f2d805659925e1c081178528fe0728a3e94431b24b05428b85162882795cb8f1a1614d46884f2994be2b2c29a8ad09e4317a48ff4b4989c22d2278fc5090f6213c260cc3a31351178ea1d8c190bc53c1eb3d8af894cb140c3bc93a290832994b8c8a5a88a3247c228482d90823e744168fac90eb06cc43a4f0391622b3277ec1a5132a0622528c71106cd070e0e18a50948707440e38a429def5044a5b4b85970a4402771c69508f13b8677b82ad1dc538ae087882089eb13d47154ed98b5e50e20b4c02102d13b5615289ca9da33bf409d8fa09d9f1e044774ecd834a15aa757d7cb1d5d3b0e5fb82a29d731304201493783d624dc4ef4eb5a61e5e9a758c6ad1456195a757d60d079a55cc2e682e48d5f1954059827482d3007c0b48c428d53180c303877c850b07ac14245758d5e15d43544ead809a4d42273c4e717613aae2de949e93bf1b8c36b87cb147a277a71ec4451ab93316053965e93d72fdc1524985863e0c841178cc48b3b053429b859c923f3aac682834d171921768b9885d093a261242ed173123e27aa38ec6e7147a1c723f9d40d1c79128e42e87f2849f093c251485d89f221726bec5911af93aae1a096cc9d533414680852d19fd27265d08d3f1392351a753d75701f22bc2752d731067e2bc274fd42927ce326204dc09b19f5094684782511e653a660908cd29d275e9c231d52908c53a3eb87803084a30944821431b8636405a1a7c4f9069d3a3683b849321011c7638e88049adb4f349744393990231d46538ca316ee0e4c383853b178d0ac682c82b12021272ec3189ca9ac735b49168d629d0f3de4250903a9abf1cf439b897c90bb358c2968d5e85cf1b2c173415f82be2172742c9a50a493a0e3bb87690ded39fe15296a1147d39de0188bf781d22fda739c5cf0cde5e1a46bc8d717eb191c2e949219086603a45ec8bd17ea12a44904e718f2e4e12736cb231eed39ae31c82589cd33fdc8054e67993231cc9058b729ccb25fc2154e5f9be626a272cc35f031d394e0158bd69ca316c45b687370c75384612c8e1104bd393631c8a570e6e392652086ac835331fc01581a89c875be4349861581da03a430a82a086ef18fc1bb4e3daaf60daa71dc78d0df138de31c825904be0d6ca3f4e33ad4228f2302c6010c0938c6a7382589c5f11ccc114e2baa7e2cba714cc7f1a0a2c843af8b8c925b12a44964e1f948219ba70dc2b1202d385ea61946f0ca2220270ac7391b69384e9738e11844a0daa707c90712c62aca706c63906d5381e3e5866f043d380e07387ce9bff1adc3e54dfd81ca5cb26fbc42508464f540d281b32e0d37ce3038603100937c61bf86cb16d9287e3738a1e8e9f4b443a74def8f1a13fa6f6c06f13f928865108bfa9bd334cc626827f19f537963c687489bc70694215497d86fe25f26f0d1231eca05cc7e54dd98f1a025a6ebcf6b02e63f526ead147091e4522631d2a724e661ba2c0c5890b02318a6e8c089017d373e3b684af0762149434f897f29cd3736356980f308936f629c853717491a2601e8688810b056c0424db780ae56c26dac76b0ec21bda6d3cda728fd362e3b98d8a9b6725cca004dad8ee61db434f897e9b4f016ca734da5891a45926ccc46b012936562d983b695e32bc45d04d938f2e141cb734d918d8a26d24eac9d513692ace3c68ab29b171db434f4d87936a1db41d14d8183d603c4a33822b006135f62c1863a9aef25fc2144d5b92c609ca630c445110121ae241886a855f40447bd82af2075200e40191ad28d9287e36d8b6d135111762ab845c8aab18cc2aa49bb89f2287a48dc783123501fe6a8807e927f073449f49819aa226ea335c2651301134e33584d2936750844d94be780565ff24d7c581135d22fe2c888be92d335444b449559aa22552552c69b1549281e0558c608f271e4c5f348d791ae281a489c1291225235e46b80229aa359ac011494d83de253201cc0391be5352e0ad96b89a87072c8f04d1f8ee64c5a689c1c72bcd156e19a855a99db0cec9bd4a358bf228d2644c1f71231320e018861782be185a127c499049d128e64184a3304d320e8a8915309523ef2245cc831f3a122c86b424f893e093a641c48709423e8a631c59118c50906120902c98df44a488484ab1f611ffe3c287fe98db0ac480e481f8726207a62cc2e32d0e252a40fd4291a090b7e40f81e905bd311e59080f9171930ee12c8c39047924862488921229d30e612c830904bd2636b43898c986f08ac192443b8bda18bc21d4c3185de0bc46374c19a8760bac1788b16982f333459982ef1a01301e1ad823c8c2f087c30b832297ef03b40de4bf1a9024cec8f44bc59a025de45e24bdf85f20daa5e3c1c5176d2f166a38453176d27e66a38b331a022e844fc8c94977b0a7ca1182a09777351c6988d0119ce5cdc64a87070d4a2eaa5dbc7851b692e466a38ba11a02619c5c84bb5931202125d5c78529be233a5c8cba12642339a5b4d6ed003e5ada5a5c5ed0bc1185e116861706410a7610f822b06420a744a34b3d929213b24c8c073128e25244fa84f08bc31e3c2f086770c8a26dc2234085810a08f245ed291117a4a7c5fa48d7ae3a2cf2228cb7318fe0d1c64c400388a2000a2b0c9f51681)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31961448cce946731cc63f832d16e51b3e9b491d528e9064e83181932125080e62386ce8097012c376825504060334ada804b0c7228cc8cf8327085a13cc30682e906d62c6c1fa92d4946718e45198255064e080c066842d009613cc30682e9022e0d645dd95db19e633ea554cc651afd01a6a56901f2f8a57d402680689467095410180cd255e56d40d3804b1a16011c31c8eed14660c9c21684f30c1a0ba41b58b1b0e362aa410a4d0b84aa0c9c10180cd085a012c279860d05d212cc31c8eed1f220daca068b1b963638a46804b1b88a645e428a8c948d9f34043678b20955330a4265420396362aa46858203042a127c54092a7284a34f4a828c291179080e1018a809a3702f479d4d0b84aa0c9c554804b0c1a045c1b28359093e2a0427982e9254e50945dd95db19e7341463f88c71641330e94094c50b1635ca5a7cc812bb6328a592d2a72f962554b60826c95532aa458dc6ed00952aa654092a70c6e095455483591636132c9018455284a541469e4b1b84aa0d641c08023022226540c181851efe09c40de81fb03f21dcc3b689631652226a554c2550c72008c025836b03c22c6c0238215108607ec0fc85030de609ac46d813115512c6e12a836b254e12cca068455284a2c56229907a955318dc011821503f607f442189b5119a1dcc97a8d2d12a5295617b820690d7114c7da8515188d1f565438a5313762a1215fc26d035a06cc3ea404b90d60afc0258f931501012e15f8639009621ac95395bd14aa5304c1e86db08aa04b427a942520f12956223839d04e10afe31c8255009621ac776818503060afc54081a7255e556c52a85b129821b6c3738b970edd295610a82f7134e51d42c597c9250208646f449c983de001a4d3c21505ee28e215fc2150c723bb412a804b10d60ba419383591e7a4a9c0c2975d0c6e18944c7818301ea18345a786a1307a03dc373868f032a254c48c811f1c7e10b45e289a713922aa41448cdf1a2e321c15f8cc2934f241452a8b1509f6269a58acb1516362c3415f8b2494ab576c33084fb0a6e29525a7c25510d6061402592a72eba111c13881b32f96509422a806f165713d483c4aa995462a645548add15ae1a9415f4a5594aa2cac1448b4e978b2b445658bc51a1a35ac1448acc978b57b45974acb9596342c1448d66939335fc68d8cf31d1a24245db486b8c723bb412a804b022e011c1b5886b01ee497c97a95b502c600c410a81fb150121ae12a863906d6012c08b80471dda36d4223821505ee210ca3a8a812b6a4abc192806f10d637a2421c1fd03f626d497a88208993576c67d4203a54e1152025ceed042a07bc003804b008e13242668a1f03fa080c4e88a808993012c10a81ef000e095419386390c1a0ba457289c92b6a033421682f717be210c2648625088a0fd436d86e71a2202c496a8bc49393012c023821504aa18e47768bdf150207f470d92f51369012e77689c9021e044470d804b1501272617b8255042a0c9c31c8eed0c1a0ba457280db06d62724ada80cd085a210c103858b1a2246441fa92d5064a2f16229870324ce2f12421c84325e5272654082f7042a07bc003884303fa09c450f81ad1b6a0c9490484c28a2b2b943308d4713922e8469f8b33178a14544734a33946627427c9d5b5233d3e460878111009513262648db525dd3e3e6da83249eff09bc4aa826d0ee61db447a80e52e4923060a6859d118229841448bbe9ddb07a410a4e1b908623d413841af85a60b5418c81af0379308e81d8e1b208e3f8c82588310f4e308a69eca9118fe0a2464b4d2b9dda4134ba39080885f35246a3842f1a5533ae29d8ae713762e72516c905145a34141c58b8c945b074c5d58cd119d628b469e4f7da30a48242624f7b8a7614d46bc8d1705122b5a7b9cd6109953dc62288d6f88a64112058cd6f0d5902b605680b09ed701642144f6186522e1a7a6c7631f893d2e5a684ec9e8f2a4421a8c9499ab33548204f3d802e515a6b7c94d0cad25260458948893f33ec69982891571126e24d849e95272a4c640828919492e3e9d491910d36484a18cc1bd063227aa52fcbb3171e0a2452f4d119a0a33c662b827f1a912b466888d6f05122b4266eccdd1e7a33c27a0c505079d34be69a8b9b0a6a34ba1c6c6952501086610c838c9b4b326429e8b7299e3413c82c4cdda12e5eec8294ca7a1f644fa650cca70a5a32825bbccdd1a220ca46784b4599462ddc29d8639194d086610c8da5094a2d126d2c2191b4a454a295c52b0a6e32b224dcf410932126c8874f41a27212948854f3f8ec63cfa1c6d877071a45542439166893f44cc89f849f22192dee5bd85390a6e18e45bf4b7b96f614f431c8cb09d1b14c456b82891af12f060ae85229183230468e4bb9978214c45dc4dd5a0f63a346ea4f3f8ed61dcc3684d6388aa448220ec3fd083a448258ccd6309462c62636cc6d20893cf6252848d2111219e43382a12d422e9a433c32310ce06b4b508ec29c374364a684b8998fe32545b98d1319311a2603d9000855f1a24157433597820cd45c44d61a412272a677c03d1e5d335670d908098db31b484b4b4d8ed61dcc3bb86d08c2b18541514b45891e452a58fd0451ef205d47934317862e410258cccd51ac233bc9f88d64956b2c645a28b4d163e4fc45a34317a1020aec7c042a786d6483422941098c0e) (ReplayFast.packedGroup 6 0x7ac4eb94e688f3216408595910d4218344ad946f037e07542dc8b8908f2092448f8bab1a2111e68288f33302a135484643eb873e012c542807300ae18e4062862507ea11149b096ad2986530448982f9128e5c3c1f589d1098a2f7c40f84651c421c721f5cbad0f9e608c5e081b50e390e7e0258209150a603c03984e700260e7c1f59823236a133470192710b8624421f5ce17298651bc1f1858b13a90e7e542804b0412603c27382e90c72015c03982f92b22004c312863710b2611c37b8e8315ba0e7cc118aed26c2162cb56982307fa0fac013847887d7251c1f5847e95db0f1c9c396b50b3611d44eb44799c5e44821cfd5911c2e256ca61946f07c607542c58479073e13d4c0a8d0e95bb045ca1f958103aa00b44ad8aed0ec63d2a273c04b00e6015c06380c5089e11149b096ad2986162c17c82f71d063b0c56e84cd09ce130a56ec04b15b2273c56e824f1bd12b761878add2115275e01880ad13ad2a16025863904120be4542862516c62a0221bd4c11c9e10dc1e94b638dce611c02b838130ca0a9cc308225147a06cc38e92591c9d2a16c2386f70f2e2a041538253177513765298a7d150e137454249c586d60df44e2424384aa52c412194a095172a2c5be4689807a0eb441c87c901265214344495baab6256a592c27f18692a2e5b1827f16e128e61539474938b06f44e286ac93ab130c5c1848090d7312454542a7a54e0a9a340d793015e02cc1e7456f92aa4bd456642a7964a5f2c2bf856e8097012c37a82a7280a0a9cb5f8639054e012c34082530c4a008c2d5820b0bca2f7c1be88cd11c621ac32b8441302121ae3cb8ecd04d91a06153804b0c721bac312924d004616ac2f2886b0d02127c69e89d5098659dc51c8c6d1586297429a8abc854f0be402586f5054d1456a3f8df687432dec15f42a780961bac65382530096082c31c85ab05d214540d380cd255e56d4449842d0de21b7c17b85e516da510468884450cae238c153835903aa165c27783a11657037c501827f13cd0e86ada80cd233e0fd40d389b51ae63e4434a821907410a9e38183270c1a2f7c57282a7119a499c4ff4515994e094c025820b0c7216ac37885e50c4a2a040118381254e09b45928d3d284a11540d681a5036602ac057874f0a2a259c595451585ee0c9c30682e917be09ec9048c891b92114c58d85150491329e02586390b56329c06695b507ea503c10f85e508a235cc6b74ca7809618e412a820b17762a02641c0ff16412eee112939b1d3e11547144bb782ee05e478a4bb3843e51fc0448c8297072e0c2664b29a90e2e9c1358b28925f326464a8b73125e31ca025c2f9009528e651c8f2696f725542378acc968b3f2c02d816095bb2dec5a24acd91ea09b24f2c9e5159928e605e8ee6866b0cd419992b493cb2b742988ad6840756d451c405b9eca02f4785404b80965afc540804b0c72016c1018eed0702094c10a81fb03fa26d43768a1f280a0dac08b925f25ea011c696405b80965afc02d8a808fff141c1c6405b8c6e080c129804b164a18e4776821503f607e40fe89b5176613cc69e87970a0e14145db916f008e2eec972836b00b627945cd8b2f19f62b4469787fe9777094c1fa8565139e0dac97a88f51d1d2ede31b82e9022e0d64972818307ea330c6b98cdd07412ece776804b0c6e18941c64b77ae6a2edc6784b659dbe02f478d420384060852516c6910d261accb80486b88a23a7c0ec93b0908309fc628469994f62d9442046818906045c7d7438d8f2e025a101c20300965afc540420383de001c776804b03fa1e5c10189b5147a099c12a420384aa012c0fc879703de001c31c8eed03fa080c2828507044a099c5d38e9f208a1a04ade818f093e0e3466e4681822e272c6d28c8e84071e5c10142c7939634f2101cd910ded01a61448bb280b722f434e9505295a030c034404b809607ac12982c700b61a6431c80cd085a0ba4340886b09e60bdc22894411a225b846808b8d0a76080a435c04b058e18e402d868103d6094c34c80cd085a4abcada821d0c1a0ba417b8c8708a251043d783f51ee24b542938b910e0636d43508a2c8d3356d47c881868d0302dcade80a7047e120c1298225103e3c9c03f903b1dce4364a51800b0071016e31c804b042a0b1c06692af2b6a069c2ff825303d60bdc3408c871bd2510468886a50d321bb428494791a1613c461489cb0642016c073871508fd1a66643806f09ea18dc2229091131e5304373876e8d0318e40258215058e03342168253043a07ac17495bd044a07ec0fe811708a22e440238e67085a183431b83f5109621aa31ac1eb03fa099c2fa419383263bc2163ca81009608941c085ff04a607ac10a81fd04ce099431a8e9f0c6e26d434086b3058e140c9b48d2b27aa38a2163c9b51d3e275434c8e29080e109c5488abf15562a9c5618abd07ae0b1a34ccd2b0986119cbc946818d023a7c1c0860d05d22eec24f8dd509e6196c376869b0d3226945bb842d2bb63aa46534dd58702375471492db0e3a126a714d42520813756695849b2f261b9c21b46358bfe07ac31a85f49a5711541fa986e990f085417b947496ef321c6958c6d19ba3c0c5bb80c11e4d34ae66e8a92990f33546ea8d2a95332a646438289195d359e0888e2a9a175284a438f3d139533ce0f7800703d609940fd82271ced)) (q (ReplayFast.packedGroup 6 0x82412988930136031c06283f5088a5c3c595836b06fa16c410489470dce1b6c46d83a30edd0abe01285b10c72012c12a85ff043e023c03986a10412026c30682e908a21bb417b830b02165644ab0885900de2e242e182af0d260a842cd822507464104821897f1a2209245788d132d8d170e376821f230a044c08b8027143e24841d191eb29410c2e228807305d2031c062844f0b861c741578b88811f012c012830b086e082404d808f04a6189438a8a81073a09b238ac02309ba56043bd8c18811f012c21b830b011e00942d8809b04aa063c17b96f900464ed4ac0805107fa1acc03f8d771b4d0c2e02580250b62082431c84370e2a094c1b582f72df20c2a38ac04b086e18e42289391004a026c17b96f91a7a0abe82382af20760f7481e4343a7362462047c0250096082404d8639086e023c12982f72df21bb41a194051a562a021a1c5b106d60c2e54082c792aa09b40d681b88487207c1128698811f012c31c809b004a023c0c784510dda1b9c5408d2b0ad6410c0d28e8700fe127a047c0230b624e449da843700a25604359959308aa0fd4732402585f20d0c04780252d2a18e4163836b004a094c0258343011e090c104809b05ee0c2c90484cb117a37a2185cb2b2b221f52012c04b0686023c18592710486026cab0807100e6028c5958973135a043c6f482190de61b84bba802486170d0c04782c72b22094c02580730412026c31c836b0226548419292f5005a361a163c21f00960d0c039808f0486082404d830b24e2261c05189732856528407283210ed61db438a82c68617012c121863905ee0824228830b2882272c90488bd1ee637a2185c1170906308c793408f85f20bdc185876906b2012c1a180c700e201cc04781ed2752273a047c04b06861da4129830b02d6031c0388073016e026c11f881d011e273c06f892304fe26c2047ce69203e57d4be2944b115a1f1c047893a903b0c2c3b4818304a6012c1a180c5018e01c412183f501162cac4b389ad19ba37a23f0c6c92cd11da6185804b0686031c60d430b8ed20c2c31c836b06fa094c025834300e62cac4c48b4307ea21d2185c6390ed20dac1be825300960d0c03980c7018a082404d87e103da0c2c5fb83f50ae11f8659589890fab0c940dc8d868ed318e4025834304861da238ec255043e1c723b4c073018e03142e182f704aa087ca2089cb0e3b1c7401394b117ed1c764a3822b053d170e08980e10cfe5bbc01387770ed22714a58434385f20d0a273ca9109cb517c64b44dda76a0e360c2818312bd0d0e1218a80858f174c4da424385f2012c104824304a6224c1368051276a06940d681890686012c104824304a6224c1368051276a02ac0d6826f0ca61db4193939b1aa218e430682e906d60c9417b8447241210dc27982a30b0632246e4838d11420b1a1c6d42516350d0e17c804b0412090c129826f0eca09b40d28893273611542b581ad00a24ed40c483f50eda18e41b583250a0e141446582c7917a127a121c04b04124e6c31c8255044e08941c682c725ce090c3b293f905ee111c21b829f1a7a33544e5942500821f82121c343276a090a23cc76d2af64482163c21d04124e6c03282e9058e603cac880a71f72492c3b68b91120a0bdc22384f308f213744e58f73177a142226ece0312310e360258255044a089c104939b1aa226bc31b898f09ba115421b838d0a0e56040c782c689bb0e04039980f00e2031c06289470eda20744b142c785ee0be49c88437053e0b1a034cacb15a23ca4795853500d111865618d050512352221bc0192c090ee654389050fa90e4e2de8392873f0df447043938b4638b2121d42b04e5051e05684288137012c21b839f0dda0ee4025839f00ae026c2248f408137012c1cf82f705f2611c10483b9301e01cc02b84f30c72019430682e90486042c32d870309ba133c26f850309ca4d84b56858b01360754938897301aa45fc4e78327154a03d41c997571a2a5cc40a387db104e4f6c43f8aa887273374230409b8cb61c0c17c86f309e6045c5728393241a026a1c9c2f705f20ba45ef82a1103e272c68a8c6f0725139638184f30c1a5a34440811715ca0f8c04dc8bd0136139a26ed5910216004c27980650c1a530ca3785091c2e256cb46858b07c606fc27293ff24121374c3184e689cb1834265952109ca0c9c273c9f908a61fd468844e589ba114c63644dd98fe11442298b7684870ee4025839f05f2611c3798209301e02dc31c823f085a031c062984907ea111426f84e50a064d84b56858b0486261ca078b4304a63894a4e8cdd0d1236e2121c4f305d2045c4e288bd04aa090c04d8b4f004e08ac76a4461a09a436418d90771e5e396c2304479992a31ac68a9215161d0ee6025839f0412015c31c82e900ea01041dc82f905ee11e4282850309ba2a1c5418a7b14a621ac42d8a7c89bb0a9cc30939b044a094ca15942508ff207c82044798d022a021dcc39f0dda012c02b839f00ea010410482e905f20bdc1dc84df0a0a140c45e845527362a0a1dcc3b900ca1a04a61844109b90e7e1cf804b086f5d8c6db83fc87d7089c566439f80962a1402b86390c1a0ba41048073301e0e7c35083eb00265644085984705f221643738805086e1c0c23c8913304649645d683fd233e11fc12a83271656275c58a8d152eae5cc44928d1088ff) (q (ReplayFast.packedGroup 6 0x2cf2208d3a7082111f623e927d024e5c2249ccca31622327c49c8c8094d307e49cd42b1856240ea52fca41109e0e043564a438a764112457c1d1115d28860c1811291d32f845ee8b5311d22f4a369c6d315d1280e5fe95db183927ee5b680b093f3151c2a5854d1aa526763ca86b3133927961fc802493ab497c1b549c590d601ba4e1c3f9136318c401249af936e263c57449ad929a081a0a2d17f0289185e01386170479237689a85bd2149030689990cb225a444c46e90a680b7030402d46f3823250fc379404b8c62012a05ac2650169236e899912b1eb2445c4448fb289bb0a5c26e453190ea0452295c8db0a5632c42988caa93071a4c4da4967a79e0ad2127c4f3049d170ec3785c290bb13cc42e495b9aa2356a0afc02d02bd0cc61988bf892ab1e5c510466b835a19aa4a4c58f167d25066a889ae84d3180c134431383da0c4a1d3c1eb074d249601180031405248e01180031305226e0d9889a8aef015c2bb42c38d260b0a14ec29d064519ee0f4867a8ae301cc2b845df8f32177a48fc34d13f524462a489c291c3009c5c5401d803a19e2148c1ed05210e3e0f4838e913b123c44e459da97a16745dc48db9942328a460cc2d184e14d45ae4793a63e1e4c5d748b1856a46444cc48ad94ee29c453a8433182921ae0d581b31291216eb42968890871c740bc81771e25125e78d8f6f092e3d9a40ec273078606b493f47d5932606320a2c1450ed10d2e2978cac867b2f845a9853b17b90cc619e8331069633823b4c111021e00c21dcc3b91bc11c767cd90d502ea3d221a4c71d06920cfc600471d96ba0cf45c940c18186030476b46f381c213c2344d17b21b9194652083c3109d11862ff969b263d116e5208106827f04f409f8eda8577073452140ed85460a840769276856f00ac534426984d2597a15ac2bb056a116c7bc42b5856e0ad47c642bba04a40e415d8f7687431d8c5a6430ba05a420415b904085cb233419142bf8ec6314a121c20105c906ee5fb829e82b3410cb368f84828b0564045404b80962a02034c7fb084a19441e9404b83760094025814504a618e41fc879707ee16cc95388a125ca159c1db91a506d6141400c92d508f601a469e8461093d01a65a2907700d2123c18541bb83762a020f0cf47192d06ee012804b028a18e4306825307ee4a9c22a942504860ecc83d85b3057e0e8426384f30de6140c0dd835903c215ba0ddc3b3254e0e04193836b178206ec566826d034a4eba0ddc2e9284a06ec14681ef05a22ca40df8ea92bb62ad46a3942f104e2034b818cd905122a8a0ddc1bb2bb62a621d0cc2916f50afe012804b028a0ecc2d980230c4a263c1fb82530742082c0fe82bf136a12bc2378e1a880f26e410a41e1804607843b442bf84a60afc0fe8769136a06944a0869e84870c9c83d824306b2101ca82920317822f1418584a9091e3f1a203cc99152614dc54c424386d64b5483d88c114be3dec5684145809600942d98639028a1e5c1fc85670a0e0edc12a818f0486101c0b08f78828b009431c83f7009616cc30683f9031e1a24241825504860514257871d284a109c540471d862e14320a2c4c7028a509421387d4828b0c5c0a28b728d130edc12a8243080e1c74a1284270d111f5653d82f71ac11dee17b821504ce5ada38acba1173a13e4573446188c24e2c38a47698c72094c0fe81fb136a273c1b5884325ea09ac74740ad815a25fc3fd471d862e051452c471594ba2e8c2198b988b87108c21280592d6d1376854803087732edc0a2430b9f9a4564248915c83c73f548b4849722c5012e012804b041601142d981e304a63dfc54041e3804a16cc011804b0c4a50e44df863907ee082c02283f928ca03d4174830b021e460cabc917f0dbe0bdc4d5982303c60a7c34d972b1501078e34f876d13661fec0f183b88617008c30681132a42036c01386df1356604448985e50d3e237ca2288cd0846207c0f18cd5125d012e012804500960c2c07281131b7e0d6426e96ff27510c2e02582530c7200941fc83f7008a03d417489bf0b8612f438a810f03060614abc871d0616085238ec02323be3a0c4ae430b804607bc15780070616310ca128031011606cc05584eb07711c56129863902260dac0718f8e8d132a0c53d886b14a6231c543404b804a01142d983f90872012c9aa84bd0c720fdca9091832af2548407280f505d21a2410a91df276a07c402b942509d60ee4223899a8d130ba415782d126160c2c275829f0d365094b9583b88b87543c012404b8c7200941fc83f70b6626fc02280f505d2170c10a83b7097a4e448ef93b5086e004c8bf957903e2015c275804b284a0ee22e1c255008a03d41749439097a0abc18595b70b86043c8c1957909d650941dc85d983f620822e1c25505d2044c2ec981103de001c07a81e1284a1d9c13283b88617111c21142afaf96109c367409b91622792047c821040d012e4cd8d8b12d10096025820f05f22cac04d808f0c720094157968d009608241298893047e1bb4373830b02161a147198e4e8617261c0ea807100e602dc06283f5233e15c407a80e117623894a4e8db91c8a1a2424c9824855f075460d804a8137012c04780250b62082404d8639055e094c1b586250616564492f8e4f0dda0bdc595925f0b360e8c3b68f7d06490c2e31c8025055e0dac312808f0096) (ReplayFast.packedGroup 6 0x4fd4bc3815906e100be0178aed005e4fd404582e9022e036c49682d904be4abc066802b085a111493d818685b30334017808b05d2045c9fa825f088a10b449692af042a07fe01597cb030f1ebc598402f85ee4fd404580f505d20b640ea923703065d74a5a81ff0bca1bd436f86f1255e03342cb806f085a00bcbc28359089500be1938003030e4c0c4fe8bd715f24f7c017896b058b576c60141ff858a1e3416c81d52eba022c0c1923705ee568c0ff89a7014618642bf85c9146d0b1616293f506d2022c16c818303aa5d7491b82f72b4607fc10a89a7014619ac30c857f0b12162ca1c919108061c6c1f842c581160b640ea975d0306568c1ac80a304b20b144d342d9a7ea022c7658a77019a56d422282d90416179436f86f104b2238c6e6952908950b660458117019a111476582d90f1a17243a3896c85b34fd4045811714ee0334222842d255e24b406d8ecb064e03d41748003042a096459f97cb308a1dec3d782d90efe3444b6a8b4f19d609244824b4f80063444b6a8ceb0cc12d36892845882b307540ac4b4580065102598c9fd14492bb60ea95b503192b46053980f11be256a523c763306d280ea868d228c334abcada81d50c32568a0ffc58f03fd24b62278405097a1f323a3c4bd080511660158c1086bf0d7c12f433d8c0e08e216cc6ad05b20fa20acd75d03fd022e001808b148e4fd42f285eb0dea0bdc36f86f10f9a033422c92af15a2056455a8aee82b310b410f82e90e8e00ac14581591f5e13344b88a0282b30fcc19e9209125a056446d4ad18006279412f4aa59482603c0d448658006219407c8b3094e329c478c8dd694e33ecc7ac81752265291e9fa89fb93f6022c36f8a111c3e56d48cf8a70942300341b8496b805630045e68c2a924725ac13f892293f7022c00180cd13ca5b5c22295b5041617942f586df0de2238c32c844a91c709640018c3904560894bfd86571b99112e12c92af17be0754ad195bd2e0e112c47149b99ada5c321c2c21f2a1236d45028384925b13cc496408b81160332496c9fd05ee4824c11491780063a9a27bca410cb50cf64e5833d208913269fa8370848f16cc0124187948e245c356408b925a5bfc27b808b030e000c4dc962b030e022c27b89b9042a24b49048247089e10b417481fd08b24abc26588bd09922b4414544c9899213ccc1184f49373000c0ed92472f0e481c0ff492d811613dc168c9cb1ca5091e1fc81868117061c00184f7042a56d48cf844501160bcc16c82d106e219bcadb88f08117061c10a8445000613dcada919f011615ec0ed81ff048e39ca2bdc1e900060dc43a0873b140a27ea045c187000613dc0538d51042a0fe40fe81fb240e568cada804707ea0dc41b386330fb22604045857a89ef061c00189e484070b4430a41ff84060852017c1ff005e30020ffc7891a85061e9fa818683bb0ba450841939b6a5e9a0c3c44f032600ac10a825f2b6a061c95781dd03f607f40ff8db5070a0a2c9f4806f13fa410a0ffc42d05d213cc51241dd800658a20c9d2af042a064c1688aa503fe077405397a714cd07760c9821505a22a94ada84f703ba1e5c4dc44f7842a064c1688c29154a07fc643802b255e000c52081a90cb613ac2638b31000613dc54c81011f0907fe10a82591f2630e41b581ff26ee1e343bd8a1c83274abcada8193125a029cad18a6706ce23c418897a6925b064c643916f000602dc49681a88327064c7c98aed167f096410a8229044a0dacafb863495db45bc00180b7190e5104496d4ad203e57d465f96fc83273e4c12c823f064e45bcada8215085a0ba405b8b3f15da2d14911822506d611141f992c52f965e9c6da84f30a12133c62e8b4f016e45bc62e800303262d345a8865f1e6e426c4968f8896a35dec6574b4da13a12a47c54aed842a000c5764b45990e3e4c59f8259255e56d4001844f07e62d341b583110cb601bc5a24b4da58a42dcbd39509308a1c2c284802720c92cfe2db8259042a07a417b8b3f03fa08a411282670bea0daa59fc25900062bb4a3a85b704b24abc0f48003089e2cfc1168311131e196c2778b4589ea0c3ca204b3f964e0daa576c4452b6d21960158aed16a9138e2718864966300ac001962696370acc49644638e8a42dc2314b178b92100a092cccb1662049458b490580065104b7096d5171a311c59089052d052b7658d8d6a953300ac56e45c9a3fa360c3a241bb861206ea245c48b1f490f4e2e483d28897028c2254a3394662a6419f8f60965300ac6044b278c7238dc20144c9899234c2592cc81164a329258dcc5b1a192c5684a865f21252c469ba91e28e571cac10d4aed96a22d7a501ca0317fa2d6419f8bd895bb59fc60f4ad18c662ad2566c1e900c200c2172c21f05c92b2e32b8e0694a31d14528874c956b087c558c94f1bc92aa61d084f095472f2413f8c1095335c4c5c64a118056289244bca1128151abe012825884eb1b9c36d8aee81df4da413a86af2dc5021e07780868a3b1dac3b08e50810f021c28e8896823b503408e4a8594fa42642d2909a94fb16842cf909c8e2f5034939823b0e2e14820b8cc3902e230ea496c5a5125929de1b88a7186ce1c44bd3490987f20962460cb5b118122be48488ae8393242453881c91561070e0e081c294e324244578b268ac71e0c2b1427784ee5b72234c02708d2)))) (q (q (ReplayFast.packedGroup 6 0x12ce25985118c5257ba259c2f9094716c42d586fc88ef0dbc3ba8368835f06bc30a4429831e29c45ab440fa41250349db43a9903e2e44330986886bf2904a0e884e869f07bc00381e91bfd0bf61bd877114bd0b9e09082ed127d074e17c840e837712cca1f4171804a0d7a08dd68705c21a4c2cd41058c0a3ac2014c59500520fc2056ca3513b5013e107820d009e00142229561022a02b49fa80730bd6013c0028445015250cc038820f2ac2046c482810482370014a19850310be01a421483f7126502b603985eb009e001422280a9041a4e6ca198071041e07acac89561015a041437486dd0a06217c03484292b060fdc0b88dce820b041442f84291aee1acc1b6410592265a3c4bf89d6815b07ac9ac89cd004e01a405685032d1d013e0dd81050a220bf4027811b04b1013e02793f5020a074c9818bfa83a70bf42888105023717ac2f284450235013e027820d05fa06ec28880c500e201cc06382e703a60bc40018c97009e083417e81bb0a2203140388073018e0b9c0e982f104fe30cc44982271ca5074e0018b3504fe2c1c0158893044e2be208dc07100e6100c044928f29ce251c0fb847701b904169fa811b020a074c0e68b2084c7094c5d7411b823606ee02793f50bc5046e082860d009e0bf42f593f50bca52d4106807100e6083c2ea960d023606ec17882632c1a18342228c91069e3232131c003192d06ee0018b350d96288cb06851106fe183421681bb2c3619a427983a907ea212c2989235074e1a4c1b684c30f96128a0ddc63d0c8218fcc0784451611046e21682490376586c08d863d0c82603c58241bb8006340a08dc42d2bb218f4320980f187d041617e80c7018a17ac2f2820d00e201cc1078003020a0dfc2888a2305ce2b3c08d86ef1be226ac14c844507ea39fc29882270bed046e106820f2c1a288c28882fd0bd64fd42f294b500e201cc00183f5109614c491a83a70d260db42618219301e2b72082c04f27ea52d460b40798bfa300a027c2fd088a083c10685e50bd600aca5a8073000602dcae4804f0dd21b5c371807903d6387481889370d5229044d589a90ede13d43488227020901e67928fe1204e3fe41318078809f5724107820d005602dc08d8f251fc240a48138ff9007a52142df804f0fee532a08dc2fd041e083406380c500e201cc0f5811b11c623cc3da82e70062249470e90391eee06ec39a49259c3a1d9a479c11b03d652d417e95c9041e08342f580c7018a10b4038807300ca38743da80310ece00c49fa800317ee27d4082938312722b44a2048e3823607ac107802b00e6097c879898917ae0a7615a8999281e548208dc20f1c3a083c10685e50bd60bf400194b50bfe0e9c0f580c7085a4fd4038807300ca17dc12986390faa238cc078bb5053a5284479869d143a1bbc6d084c30432046c15a893891e7000c4cc8ecb103e1c7454548e38bd617941d386c503d6572406380c5296a08340388073041e0db426982271322262c56885088bef29042fb45fd80063e5a20ec0032eae5cc41778cc7000630c4bab42fd841e0834ab08115083a57249fa94b505fa17f4374806f11bf178c27a90308bfb0194107820d296a107447982fd2ac204542f585e50bfa4fd400185e3205a5d5cb9897410202237c0e58ccd1a8a04840a087db104e4f6cb868d47064e2ac246fc0032eae5cc43c584fb15e24efc973802b1a222c9c55145fd841e0834ab08115083a4fd4a5a80031a2a14a62f1902c85fb083c1069561022a4fd429482fd134514a6106841d2b9214a420295610f5e042cac886850bfa0ff214ec8cd053917f62f585e5000617f44d5921914e6539c0138ecb1126550c26592210dde1a52294c10b0bca1b5c37188f3135218145b683fe88eb000c55241058d920412237c0df0056248a20ec0a90bd61794a5a807100e6083cac895610216033c0ea8925004e00b44e088e312fe0db420e88df08de0c4c265441d805a25fc01395910a12507c23a97630a521072471d5912ac2042c05480cf03aa24940168d5d10be244c505859108ea60c4377811711c5282e44083e51355270601685eb0dae1b8c4e08881147a18144d549c1805a28b44bf496d84b225c2496d68f00d12496039807127a600c4479d3f512090bf617e88f2920b279c492827f01bd238e01680f3143a26aa243d18921b643e424390fc8de316ac2fa466b88ca27042b5876b17d1165e35682d5174d15d61298a4104a615d475f81eb0af7281433745758bfe2f2c5d7429385660a4a225c28b16ae304c5e38bfa880f51d47b58206872730445378435181d0b663178024858b32f462742b1960e2abc52641ff9e1e3bac76b41dd858a30aa0acd2af0192029c57e408b8e4a15d470c91c0805f0334017808b0dbe1bc45b685eb0bca000c4f289db1482381a045c0cd02b200bc045800313ca0e14227842d15da13cc9fa81dc81170564017800313ca4fd40458aed0515022e04582f7000600bc4f2815907f21114227842d27ea0ba40ff8aed000635f48c897871d96045c06d93cb0906081cb148b45208e282c1c982b083ff4fd405392af2b4608540ff8116830f00ac4fe4159811600bc00189e505ee0564311873b0c661d040c382d903aa060c20342d9805e111400189e502b2188c39d8633030e4fd42bd8214830f354427b8e0e82b300bc00189e505ee) (q (ReplayFast.packedGroup 6 0x7f45da85d10b9625340d886571c7a1e5c171904107ea503c2938d6e802706c436a8209071207bc00385b10cae2ebc03981eb0d221a340098225044e029cbc68267147a1b9403f8b3d09ea1f7440f90428fbb01c43d7c1d51191004e34686930b1606c436a8209071207bc00385b10cae17fc5d7807100e607ac30b8bb5040e25cc190970923c6566c00984450ede503c37286b3103e13d482146578c72195a36ac7af0daa16c42ff81eb019a069c222898f0dc6179449b87ef0edd1ebe37586d48eff08e401382a28dab16c436a8657175d1b5636a821a8de7029c4ad46d59386033232bc1eb0b621e342ff8737131e518c72444f1804a084a217c97f110110762fc865685c702840018aa2836f1b54217841d076e15fc9b08587286e245c02786c90d5613c40db82e3162203c49c98946836f000c48b86c9009e10bc0db87992e621074a1b86fd09e61dfc1db857f2eae10b4032821300e2081c9738af10ffa345236ac42d2ac110be2169561122e1b2420e83b70afe4d84a1b80430142245c027800309de13c40dd8d1505ee48243ee901e883b245c216804f085e558420e87ae885f10bc02180a1122e000c216804f27ea0bdc4898503101e34541518dd30daa163c48a812d289236d236ac9130d0a5584089837111a21b9c4e5442f8d92245a050c42f01421b540398071085a558448b804f04265f2c3d79437076e388c2bf825904be081c92586c91c76384a2acc0a712d110be05086d500e6000c21695612b22245c027842f0d9234542ac86851226140c40788d1128e0a8c0898dd30ec21b9c61b8bdf13951566001975727ea5cc40e58d15122e1b2417480a10daa01cc038842d2ac2013ca1b83b71c4615fc12c825f26c20c9c27886f31b02407c333887f2e823514667882705cf1f6c173442f80062472050c42d1406245c21695610142013c36484f1083b5f2c10943d589da0f5427540a18daa01cc038842d2ac2245c0278a0327ea107454e842f0142084a217c0032e6213cc26f85032e8215649e48d15085e4efcb6a4559aeae2bc48d080fb1f3a3c4c7cf85591f512a7636a93f5083a000c2169561122e5d5c0278065014e4b9c0fa8af10f5e01bcba084f3154a03ecb0c4a039362101236ac6d505ee3aba36ac003085a558448b86d52e1207b402793a724da03c434e8947140650f425782f70d564e4c5884a03880a00944da82012c19245e0a48003153a34520a4c0032eae4fd4b9881cb085a56440a487db104e00acb38887f064e097c31c842f281e0d1c578487fae1a21fa0a4d3f500062474bab97310396280c091842d00ca05240a084f50d0a245c68a4aa582d6000cb98842d2bd210bc31c8d15114e3a9443fc87f1a892a8e0159670953b000cbab82f127ea5cc2539cecb062529c65998a9d149928de1dc8714946b41f42d1904c945b097c603825894434e6c2e893d4943b09340f14873929e186a321c41726c1108621084271b52190c6d6801f288d1fd6282806e8d9b529c455443f848210fa344c6cd10e500460c7801107722d5a296c7050a5a1fd2271c69109c5117622e977c814351d4050449389261a248824493943a43e424990da943b45ec24790d68d171a2c9b749eda90608f24e4c04f13922d0a183c155060d27264e48212867312f408b4331866212f41db857f296a51e419c850880f3000c03c43458cbe077219cc04113da1bca198c43729b10cae198833919162f841958c7c86731c7c71c8339068a31c22bdc85d30650206040857a9417056c5c7831c884b1a049ea4269884609a421249c19dca40a4756903881c7038c51049a3805e086a4c5c215139200ba49cd6b3099906be50e81ae8fe31fc45e143af8f320bd41d748d5a6962352492c6872a59101e9b493d5080d241679f84e891e704bc51c48e3808a12f49aa42758b6209d2425c0051a3e4cb40a3c023008210dc0a348019226275a3fbc04123411f9e3658e3a8fbb00ac9f9477780ae140c70b80748eeb1b441e9473580560e4a19dc70706766132334c6690fcd1c8e4b196ec8cd34d5cbc24641809e568a2fec6b11355145e65a8517198117a62f4978081074c6c04143638e2257f2077c0ef30dd020e041818f269a113c1b283628b2b1d142ca870d0e1626aa17ecee30fb9020e9a682fd07ea4d3422782fd01061e449a684b324362dac1ae927289671104a734083a492020cacc917f04b609c42fe40838966466492482fd0f2252fc1b28a410bfa0e0404186ad0db21d122fed31b109d020e95382710106360a259d5930f2212cca18928d0e161d12259c791297e1414bca42fd85fa0d94a5f84b30c720bf22cac6ab0e890bf69a6844f05fa0084a5f85652636008c00c87d506c70d8caf7457baf8e09a435642fda6364d3422787910af61ddc17e457b8b2a29042bd45bf8a0e127a2cad4d9297d15ee924934d089e008c98d8801297e159420186230b2a15ec0c64595835a1c8c288c271109d12ce3a694fd08050c3e25182f9061d11d69fd8454861f1444127d3f50b6216ac741824f094616c4017424f894612cc2d985b10b06031c06285bf17fe082401584cd05ee1854604824f061e11d2259c5ab0b621bf425986290c660fd42ca81d50b62161c2df802f018a261c0de8189031a03841b489d30ae208bcb1545bf8b6216ac7414595a7ea12ca298c9872b69) (ReplayFast.packedGroup 6 0x22f42df83570f2625143f8951c810b1e4431980130bfe07ac9a98085131e297a042c711114202120acc49702b23e342488f6882b3123c2548f16811f5d3c0478f8d09224222047c48f09523e0a042d2732a3a005c56d4069a8c617fc0f58069034a021431998030f221104047815907824e7451585f682b3518c2ff81eb263e5db43888a2b0de1023e04286330f3e023c009884e811f518c2ff81eb1c1d02165d7830f302101a6bfb8baf061e15a2009c01300d21f32009c063010a2ebc047804f00d2004c1c2804f0bfe07ac3a08096810b17fc0318cc500d218cc127808524e21322042c06300d2160c047804f0026021410485ff05ee111c6da980f04421dfcace4157809e084a047c06900c617fc662808f240a518c00981eb0192068c0ea8a670c661cec3a08157047215440668017003e009c22283f912721ec43a7847b04322a620abc063011e17fc66292050192068c0b68a66811f023c0b68063263e004c04780fd8e223792047c22b00c701a400985ff04a618dc07e80cd2b6a4abc22283f907ea270ca0780631d5e4e9c16f88cb0986086408b82b5191d018e12980fd019a270c1c495b5281e0fd41fc8445085a069c31b863900d2004c3068063002a011c08b84c3241226644d182110b8e081c11283e880c756d414e83892b6a503c95781a703d6268c10885c72f9656dc6b9808f00c62d12047c207011e08945c1822e81fb01a4009804f01fa279437e40fdaac25644027863704a601a400985ff02ae13c41fb83b7281e03f42238db5124222040509079048e608c7018158848f2204050804f1c2e1c541d183b90c2e1f3a07ec073009e07ac6d9924129c6492c3b187610eca11a407e861682af0824042c04f0df901a6a5a80850c72021403480a7148209cc3198298810b055c03492170bfe004c034838102ae091c1fc80250109091e4ed89a2810b055c034975d2ce6055c0348253010a004c3068445044a259c0539205103e5d740df842d09e6086c81285d5182e547cb0d863f193a290c5ba415780d2029c1c080130bfe07ac027807300e20d540ab83f9018e091c109826703fa0c5c4108cf313ea18dc4da898f148e1be218bc069009e0d54053815707f2091cb1b80c700e201cc015808509e6004c3068d7d062e031c9f7985c862f07ac458861511d21aac4c24247804a0824c0f415786aa013c03480850026055c3b28267148219541098253044a13c4171824724820fdc1db94f10672120c18b881f0a19055e009806906aa029c139820903f2055c129822512ce0e240fe80850c1a0df417183e9903e24ba1bec069010a004c203896725b6140c117c52b103e41120abc06906aa2ebc2d9822f02ae4f52117c1eb2ece0ff4117979b128e5034239846d0a11055e1aa8baf0b6601a4053827303f208240fe807100e600ac1c0808509e6004c0f5860d0d0207d4aea9471272a4b6c4eb898911c2492c0df891302ae0dc414e828b17b614b45f0435580d2004c2ff81eb1402029c31c8a4104e608240278e3a85330e042ff863482db0e0400985ff005e086c10885ab0cf501a6034816d175e27342d983fd0456031c01593ef2c5108ae2ff89db28c6004c4d1416d8532094c0348085002617fc306816d045608f400f80271d960d540d392af043608442e38445040e1bbc73f925286ab0ad42168389009e084c40f8ad50f2e24ba115c29902da094c00985ff03d60df41158355009e084c5da8073018a031c4a3838f17ee173c353832086ab0df42ff81eb043608442d585c7088a2334bb6861a82db03340278299260a56441298085002617fc0b68ecb2a421c8411e416d819a01c4982801305320214066804f04262b543cb95c10d56564412981eb0c6e05b41fb947f257a2ecc19084dd0ba236046ae891882db0ad4066838911020ff456d80a129e2120c1dc850d02da10fa14cc253010a004c123802507ee0fe40669305076e0ce49fa87771b2629b40508159862e0ee454540698c7201a2085d1770b36080415140698c6617fc98f80130e2201a4027946303d613dc6f74069a63e1c444e685ff28c6004c0f580690f1a379408581590b56186c36e8a2b15961114210826882b34c7c00987111bca17fc11c801f28c605620d8c8430e3a3d3c0b98fa682b31c443a083e9042d01a6009810b00d21f9a085c01328c600ba034c6f5139a17fc0f585ab0bce4c7c3888239003e597ca31810b0b160a6456591e3088a01a2085c1eb12ee24d2042c0850c72042c93c931e821706c4042863928c60754009810b0e760d7449a8159009e0bdcae041b1810a029c31c946303aa17fc0f5975d24ea261c0398071233e1f4c2818b0a810b17fc042810b04a6202405395a3014e0e048cf8a1703aa07ac4ae822f27de0da20abcc1d17d62bfc60082ef0925042e04281d50bfe49d4053838103aa07acad18227128e1d9c0ab40858bfe0214a078253263e0d54b1540138bfe07ac2d881b10daa042c009868f074e07f45da940f0daa06c432b85b102160824009868f074e08041c484510bc640920a4c1eb281a51fc0b2410b8b62195c2ff8baf0daa01c402781b103d613c410983f7286e0fe4a1e935728920ba408595610d0a1f340a48e17175213b20a4ca6d120a052451b9078802706c436a82090712195c03880130f5e1142009c6d50bfe07ac2d88013074e))) (q (ReplayFast.packedGroup 6 0xe0431a429d969228ea14cc73d1c990a161298284852b07ac2ef427f843e1f5213ec5831b31093e34d8318848f162c34441098eda0422117c5ad126d05fe2d88d5e82db0bdcc1a4155936e5e9a04fc16d013e000c01581412c51018e0b68003013e00ac0319628814314ec3c381530e0a15143318730813f05b40038c3f00062cac0159629064e0284298836506b25a3467c809f296a5b548cf81d51642341463f8cdb2d1a000c29894b52e62047467d93af039a33e42a68d030f0203d408889732b46019411784f304924e5c4078cff054a05549fe817f11321fa465d422f839a1c1c2b1933d1122223417485e30fb61b2c0a1819726e5047627d855a81430c9c0b680071642000c0159629171a0474682835b18fe336c0a880a12776489c447816d000e2c840e080031a0600acb14863926125b54be9842d0cc6199c066804f22d502860038b8d005605b40019629023a341405096d50a5e14e467f8cfb0e1e18e40a7c6b92f4d04760038b8d02da000c595811d0a7614d429e96d519fe33ecacd96bf2586029405180730ec2251c23680dc823b05b4a5a800702da000c1938b8d023a31fc2798b21038230fcb6a8295111e489c11793ba823b001c0b680031a061e0438f8b21171a07041938c3f165600ac05b87cd2daa091c63f836b188e286467f824f032e053c13e925d0a320e2c448888f0c1e21c445d872f0eae047467d84fb095a00e4451411d82ce052c08e8cfd0492136a13ed2d72e61093e3c093bb11d61f9433188d90e65091e3e68b8d064e000c1178c7f0d421f340018d030f022c845c681c1188e1a949dd88eb19f6489c2169731111e4c14066855f009e01c41248447100108be0a8815319b633fc96a92d707ae5cc442a8cf88283000c0a0825e84573abc9d3414180260952050d30902d9001e0b68003000e028498496c68143001c3c6816d00062cac01596290aae08acb6980a1028214bc31c91fd10825dda115c1d50a620d940c6414182da000c11594410aae072c001833f05e203e443f8661104e20a421687db0fca033475e806527790286003816d000608ac35c94410f165b42003c16d000608ac68880072daa08bc05086a102825b4c29d944127b6209445d88290fca209c3ed82f100061984399842d0cc603345d18065123d05060b68003165614c4a20800304564f6c413880705e20754350818901ea0b02050c007045e05b400196d51a2208ac0e58b2b01420754a2082f127b6091c41385370fb614c40c480f52da21a1498693af085a25ccaed95a30c8213cc03280711d06050408f8bb0848f5a3400191790cc213ec21686852e810286003822f02da000cb6a8d110f0a08ac0e580a104fe2d9c29d824710fe45e433095a1104a13cc27c842d0cc6313445d8c4f2ac24ee4364925918a1091e0b68003048e08aa050c02b02da000cb148007045e5b54688822b16562e8c050824785e25102050c53b000645e433095a109e613e42168d331a764c1406689130142013c038844713ad018e001806304bd08be0b680031a220d04a20406380c60952003c16d000e013cb5f4007800e08bc0b686ed0f9908be0b68003000e5104688822b06820bdc17487851316154c0328125236213cc3e6422b960e09fc59a40078f2e05b4001822b0436084c0388ad50b621124003422b82da000c595802b045658a2003c1ef000e1e5c56a81a71c66141c35f422b92aa1e5c001821b042601c403981ef034e2b5400385070db22e5ca6082070892097c12c8e3301621dbc188847d029249520d3c7970dfe39c453f416d82da069a110c33b24161834102c21d04b107462f6867c834f08845408f2d0c6213cc1178d05150217b4555941d2f0218f43248cf904560814680878327660f5c9718a811e5a50743248cf9187e4dc421684f31556081468081d1045e34142b1888d10a64bfc31e878327660f5c44788bb10f608ac01181a70c8a17b44a48a130f2a0de467f8ea91222091c67d850313521d1c16286f9031e135c36182f706b2145a123ccff0e0a3404b85891a84572a04796822b045e2a045558b8d034e4dc421684f31a0a0ac443680bd0a3108be5408f2d004618bc21d97b116961bb4a9442219e5a2a0401182211a0a18bc5a5422b8fbe3402110c16d040a34040d38f2d1502008c3ca8a130bda4b84a5b86f719760ba4158812101fe33ec35d86b30c62267a102cf2d0fbe2a020b6cf2d150208140d38f2d1502008c3ca8a13044205b41584221834e3cb4540802304422b0c317843b16964f249b882f709e629742168bcf1541088654085ed00463cb45098795034e0d041108949283a4dc4322842d04561984aed853709e61fac55c422b834e0bc41584221950218c4796421985d62a820d3d723152105b67968a8112ca073c178827d00462a04796816d18ae50bc41488950f0a17b432386450c92312c0d382058fbe5c5a0d3d6a309e613ec37b89a9189905b62f6862f08762d2cbc086ed0e8902165e1823881035e0400180230f1e1d1435a899e80d302042828068810329043c8863328c617fc0f58081263e1c4420c40818c6601a4a3181eb02da02142b281a701021c444a7951d040a1fc20d3c16d04421c44040416d8f2218cc2ff81eb0e6e26ba040c069010a1594a3187910bfe1d2440483f90c66020c00981eb131e242c08b8081107e) (q (ReplayFast.packedGroup 6 0x8e2083c12502b24c2401180832c02600c22082112b6e54ac3c886370e72253404191a5002a166c1b383170462069a034c12502b21e4408380690e961c34388823b002e12ec44b91a4820f4c24b008791020e1d2c1fc856d08c70694126410788c64c24b00876d020d118e092930900461e44231874b129a188c4db446382b24c24011894f0b8e118c021821a88c705649848023129e171caa0821a849b29042884125824a120c0ac8791234a006412684e30c724d148fe846289c70934092848302b21e448d280190106580452883f907ee18b4034856d18be06845068c5511e1093604181250906045c047416982d20934ba98f8c88c7020cb0087910cfe2834a94863906cd0ed60fe854e846b008c10a883308c505b6b048212824b08d4092862d02d904963c8823507f2159c279862d010658044508505191e33ec5cd8b2f1a660494b3e42358f221d143a6960101061c441b381592612008c11a870d2a521794bd887ff093d05b6b00930902da127a182c151060905b6283816c85fb169481c41e3889a19d20b4c24d03c63e342478fce82b30ec404181170c661e442da85af216e1bdc98496010b5e18cc2da87910e8a1c44b27874d01060d9c04f952923fa0ed41d88169152613242a9877f05fa158427181588ac3058454a8a972aa6296217ec021132d05a698496010b5e18cc2da87910e8a1c4404f952923fa0ed41d88169035a06cc05788f50aa60bf403a92c882d318cc3c885b50e8a1fc42008565261258042c18711013e1f9ca9490b723fa0ed41d882730ac21dec0b494ad011e24ec05e8ab882d31e448fe80830e8a1c44200856502d2265a3f8c6330f2216d43a2874d0fe25804388808306ce47f471b94e70fce5e423f8d6010c6616d43a687910e8a1c44041825906cd1f9e2d785b50aa61a020acd6010c6616d43c887450e223e342d7964f0762160c98481590fcd1fae138809e8fcf2a4c10a821b26ee1f9c80f415996ca1e44a9491fd02b2154c3bf45618efe15842b28c688fcf2a4ca9896fa82b33e340ac848f017a3b72271cb23051258f4589425786b6089412b437b86f6138a3efc37b0fe11f561bd89a28fa70dec439438d86f60e3217ec37b05f91dd61bd877484eb0dec13a40ad86f602b23e5c37b120917de1bd85f68f630dec4fd402f86f600ba378c37b0de1165e1bd859687a70dec1e941af86f606ba30cc37b0c3119661bd86588e570dec39547af86f6397a058c37b01611e861bd8866853b0dec14e433b86f60cea3c9c37b147d1dfe1bd8ee286730dec19c435586f60d52084c37b02110c5e1bd83168efb0dec51d477b86f627aa0b4c37b02d108be1bd822e8d530dec354477986f62fda3bbc37b15dd14761bd851c8ee30dec6f9460586f618123b7c37b1c0d1d9e1bd8e328ac30dec2b0466f86f619ba3a7c37b143d1cce1bd89908e630dec5a1472386f6298a368c37b0da11c861bd8ab28e3b0dec3d0427986f609e2384c37b0ef1092e1bd824a8df30dec3e946dd86f61ec236ac37b1009196e1bd865a8beb0dec2fa46b586f6310a2bbc37b0aed1ab61bd8bfe80bf0dec02f46a786f626f234ac37b13a516361bd858c8b270dec2c9468986f62e9a342c37b16d919fe1bd8b408cfb0dec59c466b86f62c2a333c37b15f9195e1bd8ad88c830dec34a463786f628f231ac37b142d18be1bd89f48c370dec4af461786f61f2a307c37b12a1179e1bd877c8bbf0dec30d45d986f61dba2e7c37b0cfd16fe1bd86ac837b0dec0de459d957230240468b9a8adf0dac7bc4569a4b21194bb04563a26a3c1488588dd293d157e228814d09ea44ca133c37b04ce26f20a6c59d27da05346b4853b1ac912ee25d931c8ab700ac5e48a6f050230422aac1b3172915466048c0b2aa630322a7d7b912b515161bd85548a6f0a2c7bc410586f61bbc082413f827e3c22297c963259914b60e0959e8a4f27f44bc451786f61e5c4aa85050ff1143600b802709910fae00b83ea8a030d6418e44f780061954adb81570fdd13c61bd8d51142617b465487950c961be451e862103fa084a26ec6b70d62156226dc6ff0bd6367a26bc4f3236113360fc936b044e26321f5c02707d513262ec89b2898714ec2a744ad885a033224bc78d0d720dec36485032f5a1bec027802e852f006414b8c5888fb192cb76447b81f2323a079c0f30a4e2ab2239c37b0b561b8c36b85e516da26dc5774269a7aa2734134446da6d2244c5664469809e0332008c42d002218c4a124449948257bc966809e887f0114a90408586f6021221dc2250add1086281887c863b089418e81ad11a910661128254870326c412c437b87020dec04f406b80d62d5a205c3a1167901ae2058fb71e3a05e47ec4037806e04ec03540398b5200e2205c40b02ee05cc7b6440b9ebe05d489e44078cbe02f45f843a988a60ea2091c1231d31093650e824d095212448b243e980762fc21bfc6c913f90a661bf8298878317b420543078e120c1a1c5c1eb0e4503be05980ee870b0064234427d8b1609f2127c771049d091e2cc824682131d8408440078706001a1bec79123f90de6280866a8393099c5b441c782c630da0e1c1c90aae22ba05ac1c70385016602c80b48027000c0094355a8f23c7a19dc9a704350ce653284cc836b06d444d43198ef6086a18bc5ad13bd0b161c08e0e8563) (ReplayFast.packedGroup 6 0x23f42208001057e12fc1de837903290ef615f854d0a92000425f879f1a0e23f4227844d158e0a246ac42bf91fa110414980d3074a00042a685490a96100c15f80f70f2e045c5e08a29257d0afe47e84410a9a1524692932b022d0a4e47e829308820afc08b82930f2e15342a592bf0a0a348a15fc8fd000215242a384b9097e0f3c15f83bd082e13a4275876b0356149469f43bd91fa000425c84bf079e5f9c15fc54d0a920afc20b8d2506f30de43b183bc857f13a415f84ea879f0f3c0cac8fd0a9a152c0ca43cf8a92152c2a389f907c635c207bc4b90d2203da1e6c1750a82221ca8543bf9c96021c71a43bd8ec215a217dc4912fe106562208d2282072e8469881031929034e71388fd01a600042a685490a96151c2da82fb07e60ef469f8d271a7227fc0ca815d07de25fc0c483c71bc50ef617d81d9031205741d6c54d0a92110469242fb9b7615341fc83f3075a00d46f382fb02ea3b242a98ea0875b0fcc000854b0a8e0eb46c48dfb286e50f402484831c0a368c42643ad87e600041de9437075a36aa1dec001090612d417d81751d663a8432697f0875b05d417dc54d0a92151c5cc8ba12a9e2e7a069ce2726ae000202fc5fb0bcd00066dd88fd01a6000472e82fb00bd0df62a685471a62110469042fb807a16941d682fb106900061de800107e638d2000ce5d00be0efc1de8e7d01a6017c0008e5d0a9a152c74487251c8e221c45a8d9b1cc60f34259837d07c635542328d4e879b19741f1854d0a8e27e42328d4c877f3a04aaa8e88877b034c72e805f0a9a4f1442682fb910e391c72542938a92151cbf380e787c634fa069ce4b1cba129402f8e5d0e4a169471383f30a9a38d401591aa810f01ec2a685492fde05da02fc0011cad002626f8417079e27e4043856500bd000600083d91cba002407382fb1b8e034c6fa8e890092213442487ab107a0a4c740848f300d0a4e48182931cf615342a583bd077e4804745804d1cc208346cb4293a7fe137c149858b0b22160c2cc83cd083617d21ecc0e71cba16a4c048dba85f7039c0008e5d1c4e16a4bff85a71b75039e06980010c3a002472e8dcb1cfa37ec75085490a8e2434252882f106a1e8c4308887300e150474d816b01ce3a442a78d9d0fee13f2073c0e7094a24344178861300e3a6c38f803d11f20a4c17d8e9c85274ffc26f858b08be35f2069c0010c3a002472e85490a8e034c1498e7d0956191a17dc54b0a8e159a149ce5d0012187400080d30a7e168431384a90a7e168406986270ce905de2a485472fe5034e2a685490a8e371c6e584ab23ba376c417883501a620ec44383e107b60f642a08dc100ee17bc0bb823b1b8a0bec18482931b8514fe322867b0cee371c6e58ddd0b5619c48ee8ddb105e20d441d888707c214fc6e0871f175d19de33d85490a8e19dc73e8647a3ba3a8432388348cf712ac254c4a91d1119de33a85a90b4d19d62a4854700923b04744464782ea377a322c8fb11f2240c2d486278956169a000c61d1cba0fe42d988fb11f223fc2a48547009221343d588870c4e000425497f28c4f50e425b8483300e23da30ec3f511f9039e2a48547121a1294baf40099cba039c1fc823f11f60fdc47c861d120201ec02491d1001118762d985490a8e0edc241804911fe21343d58887300e150447b8175096e0002073c0e711f9169e024884729a115e62d49587246220c42bc88a881cf389c6dd80e70b4e397227ec54b0a8e16a401e83ad105e20d441d8879009213f474e45a7807a16a41fa83ad105e20ec0248e3481cf397491f8dc709063a24254848f1bea3a040738903047e0fd473e807b009221443e480092b02365a2b6d1f50779159e6c795868ac314143cb89f68a7f15242a3853e8aa700ac798454f8a9a152cbee44ff8f1a4a9c114939b0cf613fa298cf251dca02f481390290b4e40da288c79b0ced138e1308154897711049724463804a097a12ec6270c3a1c820aac15516510566017821082ab313405380df04ba31340aa81fb03fa029c0ac838301be118c02780730412138c0a084bb06d5138e02780a709ba38ec37e959b28f112ee978822519ae570412c925f1369118e626815503f607e40fe80a702b20e0c06f84630bd6082c4b485910976488c95795b50282138c1b592f1044a09ec32a956d06da4824554850889c719ec73544bb814e17ac4b484dd04ce56d44ea814088c731340ac83830faa1374ada814106d6089492f8e4f04b1055662681590706037c23180a704da0894009980f0ca61db44a0815530a9118e62680a701be09760ea8531020e467a0f1c947244505669fa8cfa824b00aca7541078cd601040644069a612049408380690c72008c2fe86a904b1041e09286b9020e50dc10d4107824a01a49a281590d72469400b8015286e18e43c886ed0ad6069435882f712d2041c4d68214820f1c3439c825c80d31e44034844d024a159c374844d0c5a4c24011981703c6191c322815480d304940ac93092c021e440348107300615ac1fc81a508c61ce436d8a5e88c71d2c3868711049a08ec00b81a78d724692083c1250dda01a609280690e72041c5208592820f041c98496010f22118c2b54107824a4c24083943d0086600c2208075000a01541094107824a01a439c81070b2601a4083812502b24c243c886030e72008c25d8017135e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae067874d014605f40679529283a1d34051802301fa1e340c1818506ba5e1492480830156536425e80270c6a06342e48350831b02cc19d857f287102ae3c6840324e60d7ca9480ab04e105f61c693b481fb17ac2f286df0cb1033e0c680a305b249243168633019e03f455a810f83fa213a07ec0cf0c66028c7a69685156a179410a88770ba5033e067810f0c66188c316818d01460b640be924906ba06140c187410e7606f407e805d0ca103f601193b501fa08544d582f7131e4ea40da40cf8c5a063405182d902fa4924067835d1e7a547412640fd84160b5c4a693a90262166c4c78845012d033e31980a302fa008c041968501fa0fd4a6b842b10ee033c10a892b1bc903f60c6862d01460b640be9249049a0b6407e9766831b543c0be866907f20fdc31680a3010612f425b818d23065a147a687fb09da509401589fd20f1063625b817d0cd212f431683f9031a188c2d980a300460d740c281830e821ceca8e931f037a007c9ca86dd0f961f7c0fc82d314ae1a7c4ad418d8cd2028c924824c82fb05f433480a3249218b402280231c462654427417d81460b64924862d2bdd033e31185c50de102ae95380ab0b9102962f4862a814705f40ea80cf2b4656d405280a3031206343b493571db21f520c6c17d0cd2492423740cf82fa19a406783f9031a07ac981896e831b033c062807100e605f41fc804f031a07544c389cf032a18d485b94d92a1106360ea818c82fb07540be818d843e45fc0c689872b4505f61b2835d019e10b40019249010605f42019273089105f652083270056000c009866f259a0dfc0be896a82e713cc6f640cf83aa56440c481d5019e028c06680732b22186c18993c7032e029c054956102e645fc1b28667033a50fc8cc9120833b4ebc49e9788832f075406780a3014e02a406680732b22186cab08173249219a48bf919f06ba26fc3339199127a065c3b4892301bd065ea8791a52f2e10020cad357031105f657c8bd7180a2fea0b9c08302e505de06680cf01520b8a0b9d68d02bb0b8c06640f785ee0ba401580f7038203ec0ae91cd0a7213ec0cb81210aba29ac447922702fa0c9c5e8875f0f162fbc9238be282bb00ac53a802b000603ec241816b1482045c5ee82f912d60d24c078f7904120dc41b387b10e221b5207bc02b15fe14e4174802b148a000c580878713b222644158af52d520be457b40e78006039c55f8d010506303a073c00301a614ec6098ac305063412069c02b16ad021e0438d47174214f469840879b7a218c69a405f8b5a18dc2cd40498b8a3684562403d949628e2004c9770b5a017c2cd4001810e000407388fd001200f41bc837c807b0654043400991fa0eb4043400181ce012447e8dbb01a615242a38e4b007a00040ba85411106221c430883505f60e541fa804911fa3a5c0048eb6800323f402480f701a600046fc97ed02ba37ac6c48eab02e500f607b800102ee00f40b9c6e91c1500f66dd80d3007a15242a383cc82bb23f40438049082e015c7a040e781a6039c0ae84a7092a3aec759819d1d2a05cc0bb8ec682e7034c0ae84a701ce05cc75d415d81ce03dc0698e091c0a1234700819d1bf205dc0ae8e0a833b3904024417781a6168c6dd803d0ada0eaa0aec00101ee039c3748e0481cf03dc07380d2809303dc0698049033a039e25084991c11012607b8dbb01a600042a4854700923a846fd8e9d02ea129c2a08887106a4adc3748ea2809336ec0008049109a221c073815d0dd2034c6dd85a70b4603dc76381771c1505766dd8049107620bc07b80d302ba05cc70585a3301105ce374800082bb034c00084a702ba1ba4763415d81a6168cc0c40e781ee034c6dd8ebb1c0a129c0bb40878a92151c69f80870a9a23f422197e4810f00ac04388fd0a9a151c2228d26810f039c47e80d3074a00042a5854702ba11541f184030b62075c5ab8c2502e6021c3a1863b0d921e6434241d791fa115406983a507c6100c31c800103ae120c0ce41d79c9e60f43478520833b03dc6dd83bf1bcd021e07b80d3074a36ec73a8f7907f6021c73c417381ee36ec0b981791c1105762a3815d185630041448a7482bb23f40ae83e308a9057607388fd01a60e9400086a10eb61d542a3840325aa18342d8863908aa33dc0ae81d71afe067467a41d7a5aa008c000854b0a8e075c1448a8715a661bc05983c712d21a4404a41d780021a843ad87550a8e337c68e819d8e5a234c4099321043a0afa0aec54714c22efc1448b9281cf03dc47e80010a8e0674222844301ce16c41fa818f0aea0a4c0ae818903ae0afe9538a86852703dc47e819d088611142a485471af22b5c1448d171cb200ac61340e7833a034c1d285490a8e039c201419d8a92151c2a68d5713f203dc06983a5033a119428184c4833b151c2a685491aae057407b818903ae342459d818f064e034c0ce87551a9a0a4c70484991a86326a149c5470a9a353459d8101193503de07b800107b20a4c06983a5175a100a07bc00107b21a441e79281077a0afc14980d3074a15342a3870f080616c407b873d0c46087c368897f1a4d0f6614983bd079e034c1d28001237a1484201868f1c9d0f3e1de82bf052623f406983a50002152c2a384b9097e1484291876b0ec206840d5925913f211142218eb915a635d428e8289136253521dec65d057f) (q (ReplayFast.packedGroup 6 0x177a16bd36904210b56198811685a71bd415fc5ed0f2a192c95982bf0006008c3ca92b305a6187c1e042d385a61e549598003004618a43a7861f012d0b4e3ca92b30c621e549598003004616241e082e90d8e2ba438182a10c96183412e888b05f2039e073802b08950a8616a800300461e549598629012e0b4c4d482a103fa471a16ac7950c3e4aca169c7952566192c15fc61f054b000c011825d021a1e543148723012d0a860d68efc853b00ac579403b807640e41f99437090651241fc8293852640ba01dc6a107f22a241f983f9206e40e47bb903320561c942d291c1116e1f1c7928175007651aa09bc03b02ea04da149cf7701b22a248198f251a3240ac01d813684bb09742f042838db6033c35886b712c509fe4f98d4884a329e41c884548477456c393915c842f07540c7811104fd02062f6862d153e1af4040408d9812023455c41c780264b32082c48f295103b62c5868f12a6081a054c0ed038e100c0e3844501521bd4001876d0ee6041452084f704b1071e22784450eca02a437a8a790006013c43784f32b6a10b42e0863d0baa18342d5801307ea10749b58d732eba06fc0ea81c7148218e42299032838f000c60b961b2a3d02a602780a9005e0db2054c0ed015217e430084028153013c3b289f10b5a17043b989a90152071c083c11703aa041a054c0030152029c2ec41c78b82013c4f885ad0dd61ba4076844f0b361a4434989b713521d9453c876d000656d4957919f0a4a3d2c2af837106d6071c92f82852d8903b62e087650ee6013c00185af27ea56d410b86eb13e24d5c8cf844507f208ec2ec859b0d261fbc12c88f101d908ee327844f046b4fd4031421787f24fd410b844f00c5085e027802f0fde24ca101c87d0d2231a20eec76b0d920f4a0ebc5cd07960e1401841c180a210aa0d7c25f04b20d64c2841a786d630e41b8406b8056097c0c7806a833b04f44d04197865e2a3a0c9c4af0a26064a0cac2b9111104de09b87bf28d5064e14e877d0cfe35cc270851e832302f479a418d80824ed41c68112810b1adc042417d80560504214414f83da1cc406280c713121dea042c0850d261c4417b82a0810b1e3404280b10e95021604281a101621cf439b80130646165c076c1411481021605880030d2605f4042873d0e6e004c0a787a105aa16fc31c8a40810b02c4acc80851c861a4c3bd87111269021604280b10281021634980b1010a0bdc076408583661a4c0be8771010905f637980a70405053e0f6897f015206ba087c251085102c63a186b70e7e1ce4058862b12661a4c1849477004e0e2a058c0830e721d0c0a780b10d264614ad7945d2412103cc11835b0612043caf98b5729d61542087c7390e86053c349873f01624824ad79823021e4a6c27a410f8e721d0c0a792090d2651741ad86b7054600648d2918510ba30241848083086e1eb455c8b9b165e023409d8f10816302c4a1e86ed01bf1ba410d40b181be000c0be873f0e861ce434984052586111420186b70d9618ac37486ed30961f5c30280b12c19037e3a18693021e0d6c152801901bd043e520810f02fb1d0c0c640df8d6e05f4201873f0e721a4c0f6818d01be1b2c31586e90dda18144b18957016226348ef8216831b05f420186930e720a8c207802723a6164a0bec69302fa0634152417d82fa063600c85b5034d05f61ad8a410d260a8c087c73f0e7218aa06fc97f07ca25f2055c26101be258a051c0172ac9020e05580830e8645fc051810f0ee609c405580830e86063c0be810e82ff084c10d8055135905f63b987370e7a1b6c35c85e7291e084c31589ac821f4f2405580830e6e1cf452085be814702ac0418743031e16c439b873d2792028c01185ff021e1a4c8c283a702fe17042e586d32e3e5af2087c0830bfe02ac3a187370e7a4f240518023278e118411d810f0b7e25d479e410f8bfe16c43b9868d076a0e9a041c0ab0d72020a000c0010fd103f6000942c8173000405c40f38002227a067c73f0e7216fa041c0fd283a03f49e480ab0146008c924878d0d6e1ac41b180830e1a253c1da884e81071e341b180ab0d6e03f405180230b7e1b542f3862b03221b1c364821304361a2402a8207019e03f49e480ab0146008cab880831326273c0d2827124e608cc079899a81074f2405580a30106005c00c80431cde51bc8cc8c631ac5033e067948f279202ac07e80a3004649249da86b70dd61b6c10a810f0c2d033e05580fd0146523c01193b5043608442e3831681575e1405180ab2492033c42740ab815603f69e48a4081574f2407e80ab26da07e485b8f4d06ba0f0a07ec0fd0156028c0118109140a19ba084c78d0b2903f69e4874d01fa162c0fe881d04e64644a1540fd9e9a02ac55a85eb1c75033e31680a300463c843c7961c815702ac3169249014602ac31c82f70046213c520878d0c4618cc50285f70cde16fc2c581fd103a042407640ab8146008c07e80a303261b840c6819501561e34011817d046902ae17b878d019e160c150874d064e0654c00818d0cd2064c05582e901464924041802b056e407c0cb842d272a22b20cbc02b09e6077432f96fc832b063433480a324920d7a0c6d78503261b843c680cf0146008c924903506be290432d86170e161c341da417d83fa1962067c7112cc102ae0518023019e42dc05580fd2a11) (ReplayFast.packedGroup 6 0xfc10685ed0b8e07a437480d10dc61b5c1338331165e4a9c4d481d9165a18140d280a708ea102201fc00900ba00ac01f9039205a0fe41f9903720560a4c81982fd011603c44b0403f804208340048f7720723b9481385a900de00fc09a80c323ba270441a80bb114a03540788961286a403206ad033204e3ddc81c91dd106a229441788610b5240bc2658daf138e143c664892505660cda061d02726d2511c2678245205d00fe0049039204e16a47bb80d52156008410690271dca40e47bb803f12c203c481791dd105e20e443087bd138e525c2679445205101be81c90270b523ddc06a80d1165e37f44b090aa80bb10b400480210bda171c103820d004e006402e85af234a228423693d5019a509202ecf77009a4da42678ee5018640e481391dd105e20e443087bd138e01b4817944701a1013693189c1204d00262f58009090600648d2882c801300842d684830b8e081c00c800903d201344b1805d0dd20cc424586e30bce01bc4d2877e80bb16b48d2404d890616b400c8691234a1ba424540098bda01dc0048c8f00ee013410580391eee01740828561024e04c42f5801901d64694ba241278366068c10680c90012068c9f781f914f5041603b804d001206cc0d18127025e14241d7820d03f20412093c1a327de06ac125820d00ee082c01c8f772eba55c419e40778bda083400481b303464fbc08280770bd601341ae803900ba06cc0d181f912d21b1409381b50ec21db43844127886222fa03bc35d03464fbc2f585ed041a0134004805d0366032453d81f912d2049c34e840d084201dc1d98cf2824f1b1410681a3036617ac06485ed00ba082c2e381e9036a1d844a78719261e141c28181e102624ebc0c98d8508fd013600481b30346013410685ed03b2049a082c0c914f501360269433001206cc0d181050bda049e06493ef14f5041602685ad06ba171c1b281fe809b0d740d181ab009a04bc09481ff049501362d6835d0366068c0d5804d049625a434785e7009a0d742d681b30356068c12589690d661ba410581a300ba01343b2921d0356092c09880eb04c217b401c800909160554549404d8b5a06ac2e381e9024e0134082820b034600e400486e9091604b43b2921d0bda07e4592412d80721ba426241058d2212042cd86011ae5013637182dd0b7e171c0f4805f0c0e181443a8039041a011a01cc20d04163b9410580390b8e1ba4aea9465207240a402690270b525f6c79240398072041410680e100ba082c0d981a30356171c118812d0e5604c4298830910fa260434890388463082c1b19038807308c409680388463082c818403980ba0384098820b0356068c106872b020a07a401c80310462002401986a10b8e09346208b85205e1a1c9189026849b082c10687ef034606cc06485ed0012171c298860d061226043ec85ff27de21f436482b108e24bc423385172ace324c0f08c7318fe61c464a42318d42083410581b3034606ac096872b06da09c2096c2db03f25aac04f407791e64da201cc105041a082c792807700563b9481380bd00710416015820d01c2002402e820b03d216bc9ab80451db210e4018848300ee40e47728f25206640bc05e803501261a1c3df87c51076229408294af0ae640dc6c683f72055002610685ed00ba082c0d981a30356171c00482db0ef248241518e43053e1cac098869b0d2e0d74b958225254e5d7409685030a0a045c22a9425048100261a886e906a216b40d185c727de0934004823106cb06cc0d181ab0032009c8d2807f071d0026105835106c6171c0d181b3041a09341b285ed27de03240f4853100121a44359848b093d0d960d193ef01c208c2126c1a306a217b40d9820d27de032452086a704990d8e02e85c7288a31048ea833086a3083402e820b0b8e25840708ee506a23c941ae900d20720d8c81883652052511462097cb099e1b3c817865509121324a2180450f56409c41a956e86cb40e48068961009a5f543d987bd10c220e4ab790270b5e10e4a1c902f0906551a1b1d03912c20384a6c95d5204e40cc25289c086bb082c10683510056068c0d980c914dd0d4677280bd1e490cf60b08b2305121ca2118c09f03ff1ba42d6805d036607e44b4813106621a4443e41d98b5a099c35980ab04e106c62829404807f00fc7744193832617b40d884550aca4fbc69e41b1888232520c9c193036217b42ab84550dea5ea404f85570bda076422a80050352481c05380a907f24bccad1985483b3064c0d8c4451521064e2ab85ed07e616bc05b802308aa06c4c3786550b8a1ba42ef86ef134a064c9cd8681041a140c8d2852b032207fa0d8c5ed09c906a62f681a90362213c37786f524a21bd4b7b836f0352008c52082d8836306a401186ef0dea17b41f985af03625bdc128925106de4e6c953986f0caa07ec18882310ee906c60d486e90dea17b4a3281d903620dc20ecc2b5056d06c6011818f06d2056c16c81890caa076422a41a98dd21bd4a3281a92f5200341b882b501525194c07802b03f22d5c5ea8af52c2606c20d4c0a90bbe1bbc37a85ed28ca0fe42d781a9234a005c19e8a7926060034a7583710a6d06a602786ef0dd21bd44378a790c3229dc15a81a8801b00340c743499df204f477d4331a8ea099c51c432f85f2027a191c8a5295d0c262d5821a85f74f5428a42d98e32))) (q (ReplayFast.packedGroup 6 0x3d403c808100c60a2c1b8904280c7290412e8dd300c61b0429681212bd50206020821b05d2034c08880c10a0e05b404095ee82db00ac1458371144a3b4c5374079948200ac03c829d283a18b415f850715c1034e0608a41005603d40b682e9030e034c08b80830cb61c0c0c9807915ee291457a8afb160650740e786a5068218345d5419385ee00ac5188e5318261e14279802b0682350c0908be481a7061c060815702da045c0c380c10082005410a81930542034a0c9ca41109e0d7c52a85890549061e0b680412b6a01ac017811703aa020ca6086eb067505b6060816d02ef01ac04f416d8082086c06081578bda57ba060ca410182051e3cc890f2d5618ac18687928183010417c821b0422171c2f68a41008a006c00b8015040e17ac3cc96f727de069413897c70d4e03042df868303ba182421582510b0104fe677904c827b0cac4bc41358bca0c5a097c0c5018e055c3bc831513920b6c38e412d84b2097c1b58225013d049e139809e821f097c083c28b06e20012082c7e109e903ee9da821481ef16fc930822f0df503c6365898c81d70be4069c06b2bdd018e015806314d501e601595bb160101ae52081c71e1a603c035807901a603ac9fa802b01062d5c001826115f23c1c6088bfb181e04843c4929502aa12b424b8b3081d74fd4001802b00ca013c1048af91e0e30445fd8c0f220e1e2490a84f312e20dfc6e940d3a61201e205fc771136d022e3c6936903ba0d3cbe6407980562be4a5a80792eba02fc03c81d5095a068c520980f1e1a022a060c2d92782177a045d3f500561114be5808a817f01e4066408b82e63c1c145897880f301e4520980f0412013c9fa8f0d038e00ac0458f07114d01e6520980f0412013c032807927ea07f49668f0d1aa200ac21680c7011600fc4a3891313fa3c1c5fd8789159100fe3ef82330a0600fa045c003182101e6053810704c2055403593f51482603c0fd8f0d038e354401580bf2b7a2d5c07d808b244600ac5ab80fb27ea030403c408b8416022a060c0b700563f7407b8f071eed01e60018c2b180630bc03c84fb2c0502fe9fa80030056013c039820918223c1c7bb88a701f6031c4e78b56811700ac7bb82ef196501ae0158a411e1a2f92031cbe305122fb202ac0031a8900460a893aa800b041400284c101150016035800500aa004409340558022022c02a8105097a10dc03580050f9e111ca02941d08a90156082808b096e12f4035804300e2085c02a83d5034606cc2e740558182041404584bd00aa01ac05f800305d20014008825f0056018c94d89fd226a0d1489b406380aa022c1048765301e030408284bd0f9a018a060c105011601ac038821700060014008804303b6173c062825f169902fe03587cd036d022e008802b031e097c58f8b5680ab01ac002816d0116113c069806b00aa041404584af097a50f400280112eea1d8406080032282564429294e7017e096c60840d380221004227808b820a015425784bd287a01ac0088043043e0b8c06083f300e2059404540c19ef244a47aa83b9224e434c88f91230e4a169415c8d368117041402a84bd031e000c05b8f79002250f43a684af00d60014045840108ba00ec060865f228644bc7ae8195223503068a291311ebe065488e405580d6001400881050dfa498426084b50d723de4069803b031e0fcc2908055016e000ca5a80c1027a2bac045d13d22763d6c88c859f0056022a060d135226e44cc32f845c80ab034c03580050dfa0fcc08284c100763de425a80eb1ce210dcb7c805511b60aac8644055820a01ac00286fd0982034c01d8f79027a010c075807500aa12d441984831ce210dcb7c80c1031e3c9c078817515c503ae035800501a6004477b845481a701ac0028011302241040db94250afa52da045c65f07d101ae045806b00860fcc22280eb00e9022e008810e80d704141d880d30116041403584bd031e0044a1e874d07c6097c01588c12089043e12f8a4081a70414283806b843e010c04583e707ca01aca24840b26ae0044069885904be061c08740d3843e010c035810500ea20cc02886b31aed01ae035812d01a6000c324812e825b004412f40d380d603440088b4c80d70044015825f01a601ac331812d009e3c9c2f691f2825b19e4608408b88020046045801107ee0fe402181f1028201d2045c0110c620fe4082808b114204c2045c3f9208100461fc85b3020a022ca1e84bd025a0044069813126a601a45d781352aee015422d413590b63de40e3818f005621945eb4011825a0014082808b097a0fe4520800301a6222c0158010825b022ca1e85b3025a192442d412d87ee0fe463088330845022e1fb83f90b660414045813f03e2051c096935710b604d20a3c7cd2aed04fe09f808b07f24d4c3e695ee827f022c1fc8131208104d60f88c61276904c61719424825f20cc0a3412d843e034c39a956102ee0b8c03881a5125a10ba045c5ed07f216cc082821f133a0fe404540d3831e0ee40694129b05e0e8a082c1051ef2010c711818f0056097ca754127a24a19e4015825f1821041608b87dd0086581a078cf79204a0aac80740eb80ae070206ad74b04450346022804f1095030e784813f1da102ee2e5841c811717b4223977e80df045c736405da4a61b2c14b8947255d00fe4d486fc801300842e382070012) (q (ReplayFast.packedGroup 6 0x14ba0a3c6b910d1036e25880da805b00b41c241458ece166a09cd0b71d2504d610f8144821b01ac432410b9aa2282206dc1b306f5014e0f587ae8083008c085804105d2083c10493b500a6015c0dd80db01060e344d881350f524cc430f86291552263c0158bf514820e7c086832b085a149a09ad31b072d042e25e8d94817f0ab415c8f74814b3e3481182ab12c101e606d801914e501de1b4808306cd018e10493f51126027a02ec34900ba04ec818405d82720d22026ca9104322aaa01cc8a1022d000600088988033017403180390032011402681af05a61f8a026c04d00c601dc7088078809b018c12c825f0072013400d80170f1e0d6c23e80a4807301dc00c8063008a0094231803900f202fc9cd80631c220064022801b002e0a0c3c68b16817f01e40fc804c80f3027c03bc01905ea013202ec1870033010410d85ed0422171c026801b0072017436580190f2e045c6f8850709b50066031805d0c4a018c00a80170032006c02680410422086c02e83090b8e17b403c82550c1a00e40fc80f5135601dc706814730ae0d849f7841d022e06fcb4580a108a605c45608aa71d9e2972050cd4915860a0462b407783f2006c00c8015021601dc0dc407983f2094c2ff94a10e32042c19080778356494a02ec041043617b401c80a100c6096412f8041043608442e3804d003617ac02e8603045a0a5403c836a80bb010410d804d00c608440fc801704b217b42e3801b141e28b411e8c3b00ba494c08b8a7b14a62a1c03b89a905e204d452d893081430134020821103f20e4404f404d809a018c02289b10082064410a804d01421e5cb0080630036005412f82590632144401c81170a0e027c0fe8e11017e38543a24191809a018c022801b0bda1bac2f585e50dbe009401c8659022e013403180450bda1abc23180250dbe1bac050960100362f7c0d388370e3226ac34f846b080612cc202404d81421e5cb0080630082006c00c8017002a084410d85c70bda17ac103803903c6045c02685071c2218946cf4187808a26c403140c18a721982050c0a1030e018c02282f9018217b41058025013e4e6c22a84048183028403180450702028417c809f002a010418c82150142018c022822504ca064408b807f12ca009423185b701822f7a0c8c0630082005418c89650071061e0318041008a005c00a8003028200bc35786db0dd60c6436a80cf308a0c44ade8bde82e3064477841359dc202f468d82ad1e450286020821b0bda005410885c7040e018c0509367264a089412c816d08aa509429440a18082086c2f680150422171c1038019053e04d421680cd284a0784953821d04ce02844b3413580320a7c020821b0bda005410885c7040e018c09a821d04b24a9c0b684551fe2115480b8aa715420a3c54841358082086c2f680150422171c1038063026a0964953816d08aa400a0b6c0cd0152071a09ac0630082086c2f580150422171c103826512d2099c0608019053e17b401c801b0142097cb7b8967103e326408b904107ea09f409990448143010410d85eb0036018c114898f0422099c06087ef0bda00e42e3804501ea0c9c129836b27de1e640df85bf134a100c1eb816d026a028450a8133069502860508c7d060e32b2050cced18f631e40508c7682db04d45bf8b6f16f204cc183413588a624c2088c121017103fe3c6873901571adc4d7403980c6010402280d30156020401c40d382e249ba055c2f7008208440fc806324de027a040d5bd013d00e600d8017002a1da402280390156020420240ab8106006c00b80150ed2018c020804504be095423185ff06120444055821a8073020c00d8017002a1da40318041008a03fc01c825f04aa118c2ff8309022202ae3f78225026a02ac06989aa807303fc00d8017002a1da40318041008a02040d7803904224e6c22a86f5280900e607f8015008a006c00b87690102018c0d78259030a060c1328039037903fe041801b002e00543b480630082011410d821505d2118c357832706b2060c0c289ed04ca06f437c811f093e06c40e1818702da293455f8ac301fe2a420c3cd051a02320c63f416d90fe0a244138ccf192e2cd41738d448103018c022802504a6020201cc20b0106018c1ac81b306d606140c181bd0082086c2f180388223086c10885c7040d034e4b38c991526006414f804101a6091c29585e3230e43540cb8a8c81a701142849429093502ae0208211002a086c2e382070102099c03182250bd60134131896715260e9c3f780450f2e19042f184928103010410d80150422171c103806304aa0204055826b022e06c437c40ab8f2e010410d80450036006409a85610efa178c249849e81030054020821b0422171c10392a700c609542f5804d008a006c00b8455010204d44da83fd224207dc20782470bbe237a040c76d04d602ac0228017002a4484207871b0fe60dac23886f8809b013404040c184520ac2040c083022d013624180150082086c10885c7040e018c022801b0bd61ae427f927b0102178c026902c81032d8431c889680c7030403185ed2bde018c2f680c100d658aa03cc6cb0bd6185a031c0c10056018c001806b2c51018e02080d302220304520801b00c613cc03c825d2bdd01e6145837100563b9cae58f2680c7010410d82f7042a07bc174802b01a604445ab80c10036) (ReplayFast.packedGroup 6 0x250a012c689014900460a882f1038a0cfc090828f059a0e1c3a8875312520042010c0cf06d5007e012801f008201f200fc04b004a19cc02d8051003e010417c8076803f009401083f500b6020c0208003085a007c98d862905d24cc40c793b5026a00ac4f48971027a056c17282011415007e012805b0c3e012c0208237003e19cc028d195013d007e0258041279600942f681e5003e000c03a971e80970094325804100b6020c001802305d218a498d804b085a008417c82bf09e601440fe839f065600ac4bc40518c9617b4001827301f60e72025d7cf0049010631880248043009401089e903f60cba010c2f9004a17b402b82090006008c00f802100b6187c314808500a2471c318823905ee012c4c788d717ea01043768795012e056c13d83ed0d3a19243368478812f01dc14f82d08097009431886290c3e000c01185ed0f2a263c04b88d70b1a012a042c02507f218c403e405b804a18c402d4075af9e1e5417b89ac80d307f49cd405b804a18b417c805b004a19b42f6888b004a016c336867300d216fc38182e90c1a039a034c069004a000c0118629131d01a630f802480b701f4012404b94820742023d2d525c60d9a012c0ab009616c401280ed234a0054023863907ee01a403a805b010a393c34782f70daa026ca1284272dbd026e025804701da18e4727868f0daa0bdc3738025307a008c2d883f7298202548d280150c4a01a4376807500b602141748023042a0abc4d6826b0f9641dc83d809b029a3d8c9938485032503b603a804b00b60be402380230e9e085405dc1fd013d01d6012804b008e02ac2d883b700860be403a805100fe027a002c81f0009009617c8047004902ae02387a88097011c17c804a8147079c80b408585f2011c4e195ee808f011c017801301460314063807307ea270c07793f50b9e02140f68779128e15c40d58163029e093c1b38de51af9021616888f100ee11bc4c440478146270c07793f50026147408d8743010a0c7c5f9804700e6031c06285cf005604347bc40478026046c04280a3138614743a1831f01de4fd40348bf3043e188c02d844507ea0fe407680ab0d721bb405d9759022e158c02389c509e9046e05189c304e903be05180130106270c1fa8a4f01de09d401740ef80e201cc4c380c50fba274431a85708147004c03180cc80d352d408d80ef02c20514034811b0dda028a0b0c14502361bb4c01414584ea046e08d83f926a6012e02595ee82370be4012c0252bdd03be37689c3302103b628e86d481a72fcc388828a816b02d415d87ec81571cdc05540a381a626c418780a3041603b45d7844881db07a431189070a8a3762051c9b1061e034c05180ed0372027a051c9b1061e028c2f286df14821dba076c1eb0bfe004c5d7971f058a08e2070d82f038e027a069c2f90159030e6078c1315f257b460640ad89464fbc0d297a9004602b42c485910c4a187c4c0855a815b030c02d80ac81871e640ca40ad8f321a0a051c5ed0159017e02796a680b71bac2d685ed037a179436b86e30dd21a143bb82910382098c0a280231356367c02f868f0d22016ca19820d0236028c1fa8db7012a06e4274841d088205b49378a830bc6121a051c20d0bda098c2f281c30146030c90e81a3034a608c13681d5083a5cbc0b640c3841a17b4131836b058e027a051c5ed04c649bc106943323be028c1a1809e814706b4136809e80b717b40de86e30bca1b5c34281450046017c4d586910d1e1ba437585ad0eee07041318291042200f407781c300b649bc05181ab0306030a051c5ed0b5a1bac0de86e90dae1b8c3bb81c1028a179434280231b3e08441488263007a26ac34880ef0d1e070c02d926f00be028c0d1818501870b7c06194250caa170c1fb80d28187030c4768b13161a0a2452440a383121ad4051801902320a6c07080ec80b7008c6cf826302c20dac90e81a1022e14940a6805a82c31c6c0a6811700b7016c0b08f8683870e44a0281c9238503be2f681bd0dae1b8c3428145004626ac34886e905221bac0e085ad04c61ddc108803d09d21a3c2f2805f1b3e0fd404a81c301de115412894050ad607261b581a10649070e1fc841d0882034c0b6c14d09ea422a069c0d3013d05162f685ad0dae1b8c34285e5009e03340b689f1088a05120e0c6d70dc61a142f2821f00be070402780a9019907062f681bd0dc6179436b8685043e017c37486eb0b5a367c3bb82c90522070c269831d038209543f78437031e006408c41c1822e207c0e041c38dd617b40de86e30dae1a142d687770522179410f805f0dd2367c164865504aa07248ef81c3047907262f681bd0dc6179436b8685043e1bac2d682910dd2367c16481c90387352c08b81c283931bac10885ed0b5a06f436b86e30eee087c37485e50d0a367c148825500be195416494a103923cf4929987b0d3207020eac85f05ad070e22881c1867a3de20dec5ed0c721d0c10f84728373224c9cd826f04da11543b28ecc836f0bc4352810127b6209c40382c0836b193c1b68653135106be362869e834f000c2718b24821b04345eb418d886e06320cbc2812abd042e32f8458805b0e84205802d08ce042a05fcef3205902964b080bf014906564c786fe83272c642954191806207ec4d940ab8f1a02aa01cd7e3007100461998010830f0d3426c41719aa2)))) (q (q (ReplayFast.packedGroup 6 0x12dc260807709e607a402285af0b8e028c0c181852af24ebc74286b50062579404180ad0822035c4fe40ad817e5bcc83d40a38b8e16bc25b807703d2011405180e31d09028e26084f303d241ecc08810908a501de279801f00ee4d5c4df80a30bda16cc00f8285015a1122051c5c7003e07a402280ad136a0db4987809f0a1a06bc0fd8312811f0824279820d00ef4d5c37e4071a09a01c403b84f326ae1bf40479357216a26fc8568489137e42b4343801f216601c485890af295e197c2ee408f811e26fc83b8687091202c483f80a326ae29f42de80710cca175c455832320f502c69ab84f300e2007c37e40a380e241f203bd04d00ee023e9ab908080ef413403b89bf003e1a840388045011e028c83c84bd022e04640b58635202e0c6c83e8fe920ee41fc542907b0b7a0e6c2478725113a41ac058850b016a578c2f99002816b02aca7340b18a863952055c41f04d20d6417d408f91c641e203bd04d042601c6234818d042226fc02486eb041e00bc0118045003e51942d785e505f221f4071809f02ae109474280d712820fc42004049a8ca012417c939b013d018e00c8312807f013c4f78158801b167c01a802b080d001601f804f000a4fd400680c52b821faa01fc00d00c500a616693da801b031c9f7817703d6003406380c50c5e251c113809f018e4fba006c005009e00a437e80c5018e01cc03881eb001a273c32b820927ea00a40278921013d003610493f5000a004c062800d2a52049a006c005005200341f9807303d601c40b2844f00260314063804f00061ab40b484c71a66053458a4029801a0fcc03981eb00e211140098005018a031c0278029007e0ec43a389d100ee4fd41048089027204b2044d3f502ed01de027800d00260fcc01f874703d601c403989d10762059400293f50a060424355812f020e06bc2ac809e807f031c0628073088a00a40068013234a160c227850924da4fd40028073018a031c02780030cd6185401f96fd203e197c0478d32807f023c0d3403b90fa0bdc33e400d800a01c403980c5018e013c006402983ea15da006c445002607ac201800d0112539c389851b0e2e05242db8558801b1114201808929ce00c431780dc800b00ec01480050806003403980c5018e01dc335804f007e1bb49f5807113a200a4a6086d927ea00ec32180ab06d6262439880db281a111471840ab818a031c12d8089089e1ccc284400d80e6031406380770cd6013c01f86ed27d601c44e886d927ea00ec014800506e20a2c227800d08063de428494eb1ba21cca03bc04f007e1bb49f586d90dca4fd401d8029000a100c30289a90176084a01fd3f500ee00fc03980c5018e19ac0148005007607ac038809f04c201ac7088155044e278c3078aad0af5015e786809e807f113c03b81eb27ea015c4d4803f128e4bec04f403f815600fc9fa80c5018e2b3c2f14057807e02c422293f5009e530c02b85e2816301dc0f5803b0052001448987b5128d00fe0559031009e60bc03b81eb007601cc06280c704262a2402981fd00fe58dc01f8191122627f2055c209009e248411a4077a7ea013c04f8063305e4b3202bc2f7040204a2029d3f5013d00ee01485b107ea013c00f93eb002601c4039844f088a00ec35f983d0d1e014c372850910d60d52029c04f003e4fd4070403ba7ea16c400986b302e2027a014c029009e007c9f582990d6e1ac4014801302e21cdc027801f0f1a05fa014c0730d724c7435886b727ea031406380830d5a00ec01480d30e7204947bc4029818a01cc35c86b70d624c7401d844500e61ae498e878d27ea020c201874b016201dc01481eb139a182407f402991e21c6c0148988807725a4593400d888a01c406280c707a2015c13c4005800a01cc1fc85b5234a4d5c01d93f500a609640068106807700142229449287a368401d807300e2013c9f580aa807701cc03880c726ae013c9f589cf016a51241f98165287a1a8401d40b587f20e240874005800a01cc2da83f928920fcca1e93570d4201c42c4858f0f96059405a825f00774fd40398071018e273c3e683f907e60314216804f00ca000c193836b13125c3c398894b023e00ec17480d92be2117484540d995ca1c541248375119e130c41388250fb622ec1548cab2a722d1a01dd3f50bc600ea05ac07300e2163c055c0c726ae273c055400580e611149ab8071018e5ab44e7800501574fd4083400580e616d48d2844529865ab4a1e807107a2075c0639357139e0fcc062970f27ea0dac0024057888a530c2e681ab00ae50f4a2484ec80af11142c7805700e616241e285d1009e100c00f821281372e8c52e82891719025e112871a80bf1bac02f8022810b1c342f340759a0610cc555405b81b204da025d64b17365804b258b2f016a2ae402d8d31022e11ec69982f91eee10d45978281189a0b249c0812300ea13e4bd28891111e1f6c9138143064e00ac05e818102f60544025932506ae308203accd305da327a02dd6011a620b2455c8d33086a592c02d835706a601d40428bd929d630842ce9642810b34cc1438ab880eb0a1c5ab405b822e2e6c1938d330d921e6402d82f5144e51448f184f31d5e0a34bd2888d1026338c18287030b7e19541408c4c80b72cbc0258c8f19922cbc07c832700a30bb4088404b98ea32e407c82ed05f23dda020c28f102e) (q (ReplayFast.packedGroup 6 0xce200ac11702063dda007c00f0152071c00f97a9013d003e00f800e801b1954979400b8016003402281bb000a4abc227800b07f20fcc00687470a1251e43dd857f088a27842aa83d12b4647da006c00d0016001400b86f50029005e00583f9000a005cb5380a90b5e00d40d4400d828224240f5800b001a005c05485af0fa6171c01f400d800a3e4c0f5800d002f002c002821b002b1bb43ea400d801602a49fa82d906d5002e002802d006e003400d802d00160fcc1fc8445000a015400b8033008a012400a817d0db64fd405b802114221c7c14180cf2d7a57cc02b40218db6000c0104015805a4fd402486db00aa011400683f9088a113c002800300b20054010cf93042a0964adb86d50622008200ac44f005a003402a804927ea016437386db008a00541f9844514221ce402386dd040613d202cc141145d015eb9d906f238222dc3e394811e650156006802d000a4c74017401b8036161c8d2400d805a001400681e9042a017c017400d801a3cd402a800d076200b49fa800b07e6012437584b50d72015c96a809501aa207c1b585b91ea63d747a28f57073217c42cf81e70d15015e227845280ab001430c400d800a1864006802d27ea0fcc227800500924d5c37586e70d72015c02a871508a605e40ba92d50add015e024802d0dce4fd400686eb0d420ba41f9844f000a10b402b805504921c541b98785068e57a42618823104a22ec39787570eb2016202bc0490d7200b4373800d0dd6113c002837500ab4abc4684049805a00ee002802e801b00b4002800d006f1bac017400d9e660fcc846800b000a41bc0068eee805b5ea401b903107f211142278005085a00b4115819f049200ec44b837500aa113c01b9031088a00b411583f90076225c1ba819f0016000c6a286110092018404f40558986186438a403b889e00dc8188445005a08ac27a402d806e40c41fc844f007600b44b68055006e40c422780570491015602a844f00ba2cca030c1b5259901760e5837300aa00dc1f983f9088a113c002800313fe35146938ccd0f1218fc44b80571a8e34e4361805910465c3430c977880b303f40798ce70e0a4b5469f4055889e0fe401b9031007600b402a896d000a10b402b808100b1015e016803b07e60fe422283b3101e015c12c896e80af21acc1184b50dfa4c3c1b6860b13550156016803720620fcc1fc844f000a092459086c9206213ec4f38cfb0766225c435982324b212dc7548054805b00ec01b903107f2113c00281eb009200b41248b2109f633ec1d988972b6a4abc30c9397304609dc22b816e805b00ec0248057013e00dc81883f9089e00142168261014e568c016897102aa097c19380c115cd00b622780a7000a568c95781eb006e0fe4222842d07660ec40358229044e01641d0802d2f9613ba02cd0310e2a225c261837480af00ec024821d03d600dc818800b07e60fe42278005085a02dc27d809f04c20554ada861900d6089402b8523112e0ea202bd031096e12d4a3390391eee206409d805d16363bfa024c049013d01560ef8f768093113c02a8d01000a029c06481bf2b6a113cad1821d006e0fcc6078ba1044a2e4467392c5065a26e469f403b87f22a2401bc0372f52178a01bd7a9001e02a402b400f800a086a005c00f00160014b75400f87f2002c17480a90b5e0014b53800f006b179408480850be9003e002800b05d25a9c1f995b50b5e17946b9800f07f2113c2299094801f56d430c8ed9233d002e1f983f9000a00ec01a800b0dda0fe4847400b87f23ce400283f91dea4d5c00283f922de0fcc7c580490016003c03d915702ea127401b4049816e04ec03687b70f8600ac0494035a6ae02dc78090e91ea2440c7bb807b006a05d404887c50f821f4438080df20620f7c0ce97e900cd00ee00283f9005e40da01cd5bd1c2100c68268031007212f40228e2320fe00e425e80451c46519483e867904be042a01cd35700721bf401c803b26ae0344108403980764d5c00f8039090612dc820804900b2018485a90b3216242b42d286872302230c46287a7116600ac32f861280c34d5c00f8039090612dc820805900921d3433c806122be14cc8b0406180b241f42de8a7d20ee199434386cd0bad01269ab803b007212dc00f874d041e17b40179079009235ec7f4905d20ee134456181971a9100e60229079137e00e408c983109e901660f9823a807700ec105801f0cf208249ab802f05f2097caf7403ba6ae028c9ab830b096e087c02282c906da4c3c45086fd1bca03442c28469056e326453d81fb1ace0374099907a8063413403880310076519425e82d5043500ee022801f041200c4a3284bd022e536431a8adb0cf2033401d80ab00b100ee00f82592c9657ba018d079006226fc02280e3015a018403b8185275e1ad427982f9007623d404f4077808a13cc03b8031011e26fc05684c10162038c21f820b293636d401782f917be57bc04f8225064902c685b820b1ba501860228031137e02b403080451d9611b2030c5d100c201140478077006226fc05684c109e607a40c293af019629541058679088e0be441095ee815b13cc0f48117291e046479e95790c6a02b42e89831245e2952056c4f3020900c6018935709e6028e02294550df900c60188061096e130427980450dfa11b493d83e7055d00c626084f30dfa) (ReplayFast.packedGroup 6 0x6e1c18d3d2bde001c01181cf051200a401a801b0652009410e8229005e07e417b86cb022a4dfc170800f0426047c004821105e217ac1618d4900ca1a0c3c284d6805f0e0c66782eb005a00bc6a4402d851e0bac1948303285d00961c18d3d006a006c1948289039e001c130802b254e32146948ccf013a0bac14780251746020c6a48707285e509c41388291046319c406885710261d749d69653001e00b4b81403585120e0c69e95ef000e089401a8c85006e0d046a440379d8a0d6c38881a1035a0c749948e430e9100be041802e805300641c18d3d158257bc003802901ca23d42648773006e4ea401a9327067e026a01bc2f7099900a6003802903f20bfa014c3831582001caf78d3d006e00d400d80f5039e333c175828f005205445d180831a9250bc4138807057900de1938329063a33a2014c3831a7a333c1758ac1006a006c01b8031001e35240908028806f0e0c69e8ccf05d62b0485e818d1e8602f477c4035870657bc14481cf000e08941538c85199e00d46a08167012e3b1469e9209051a35241758785070e209c40693991a76108400781b7093d00d61c180350136054c14495ef006e0d6c69e8d490a6a239c00740378706001c20c95ee806b001c1c195ef06b24c9c2808a07015e018ca1540339586020c52e40318106000400f80172bde027cb9382e9005f009404d402daabe009e40184148013000400b8083013634f4af7809f00120ba400f82f72e4e0096007801d8022006c009812118ca32ea00dccdb051233a2008caa11556004455340098036000400b8d3d2bde027c0118211043607e42fe82b5014a0d6c14f85e30011006e00080171a7a57bc04f801d04ae1e34011801b0bd617942fe894f29b5006eb1b821303fa221400d401d8002005c041809b1a7a57bc04f8023003e0bdc21b9727041e003c14f8a3301f23de4141901f2dfa197c6818ce90022333a00dc78d136e009200bc001013e17b432580170f7200ac5eb8bfb013e192c2f6807d2b7210b465482bf003e084c27981f917ca0bac4458978802f18c40008ca9013d00060008017188a0c9c17c964b2c02074c3ce85ed0056006c03e8af9181e2f945ab8be708ee304c5eb842d0c1a1e0c28c88c72b8e030c046814b13f9006e000801705f21e7427886310bda5e040bf4017a7de068c17c960103a631143ce85ed00464b84b5586cb1436005c0958693003a006c1a9862124065e044cf84430d760d5200dca4112f611da000c02f005a006c00096012c962afc666802717420484176801319cd00be0009601192900b6000938105e60e440164027805600b49928c0e80370004b008b32802703e419980b8800300ac0138bd7004e2c3c17c96f727de06fcb25801b0aae5094009895906a632345488c7316e64e0464c809d02a231ac000925c804f0be4b7b964b004e25641a9802f166a293458e8ae726ba2cda017c02700264e0417c96f706a62564b25801b0aae509422a802f17022e8c5cc8b87174a0bb431f8787051e1c1c40890bf177a2e72017c02700264e0417c96f706a6256400d8557284a11540178cd10bb632da017c0f905f24fbc0d2964b02420bb48e68f77009601e403f80be804f4fbc0d281a32c96006c2ab9425005629042ad8c1115f22d5c9c082730f0e2f94be581732b8d006e015801b1482156c5eb8c1115f201a453492a717ca2b7c1c98c0f01d61e1cb25879916ae571c279837f01ed006e0098a6926ce006cb0089dd12b22afc64a8b33033633346738ba1066a014200dc013254e08749b38557004e006c5388b1d13ba25645738221166d009e2ab81e113ba2564733401b80264a9c10e939b03de4d9c534801b15422a9c09082ed051e0b2c4ee89591016297456188152641006e0098a6926ce4e6c0f78027254e08a403486550166008c4ee82f912b2006c44887db101a00bc6688b8126ba32da017c79902420bb449f9703059e4fdc025828f01ee140c672401b8aae490cbd2808708a613cc4d4968b0035009e6678ce92c96256413f8ba28027004c4ac80a08027004cb00802c80270be43c18fc9039a139c937802701f214ecb7b8353002636c42ed968111de0a3433196ab199d00b66a28a9b157d009e52e8ba305022d9a009cce9154e0a0461e400f96422cd41448a4c801700140668005001600c4826823f0086003c00f85b31c460fdc7c084831e5e41ec835902d00b641dca2494f1048210f483c400f800a41fc002907b047e00140058031009e19940028f2f016e3e0447287c911721f043d3804f001e167ca27400f800a41f2005c00b000a01cc02783a5047e004c007801f27ea08241ff97630f4a027a007c23f009e004c1d2821327d6003c2e8802704b2260c01e4027800a00b2009c005074a28d405b8f2f20fa4174a9185bb200613540098664801f00141d2813f001e5f2cb46802700f200f4016c0130809009e00283a5027e0904840907d1f0212ac2bc400fa0fa0f7482e400b819a0016005808927ea003c002803900a500861b5881f1ef1006e4d586fc802f0bdc121400ba7ea027c00584dd0111002e00582e9001e001400b4015988e31fa005c0892f0a002c9fa801501125e140078005085a006c193802f00de576c2798eb48037003c3a64017ad4e042200ac44f010600ec00a800b801e051c3c6800b088a2c5ca9480271d96))) (q (ReplayFast.packedGroup 5 0x32ec555800f0242004404d8d3d0bc6004a008c001000e020c68280191a020044004801b03de005466d87070f2e020c6828781197606c425d8cfd19f2178c1bb40198002001c00a8cdb01063414555800f013e006c0fe81ef001232ecaf78011004610d469e8e9f0bc60a3c020811d2e0633fc24f880b103626a4b2b8815081e430c81189b52ca643147a186a3124d005600095ef013e089400d81fb03fa0024003801d003e178c01080151eee00649da811301ca0c240af4021844a0d640ad93271416062a00ec001013e0074af7401b800257bc04f8021003e006c00ec22504b1006e0088001000e002400d8d3d004200c46828781001e007c174809f273633e431f80751976336c00e828f0e0e2e344088cfd177a0094ac98455219a433a012c0090002027c9cd800700420ba466d80111a7a00c46828781197633e431f8707102233f45de800f003a2e341478075093e1a9408e90231a021bb437392be8043084c00dc001013e57bc4a08023135617ac003939b001232ec69e801b003210ec66d93a9051e00842f1900c8043001c000800919760a3c0088cf90c7e0ba437580312046341435287810e0e127c408880f19f9006e0008d3d013e57bc4a0802313560044003939b19f218fc0048cbb004a0ba43758031001e34143c08021188e040400d849f19b6203c383881119f900860088001000e34143c08d3d013e4e6c67c80752bde3e34352849f101e33f44dd8d012b264fec01081a5044a09b2012c0090002001c01285e3002a3dda012c001013e57bc4a080231356001c9cd80110106006c6828cdb0f021c1c0008d3d0022001c67c863f001232ec00785e31eee20440808cfd101e127a004c0012bde027c01181f907d6250464286cb05ee045451180f1044a4db4b3981ab01d200643f7821313561a4c69e8009056a1a541b5401b844a60acb954011800e000468140078706003c1c18d3d00360094af7800700220894642804d006e2b0ca17882910ae1f94413880d15424d9c013828d0a02025c04d81871579009e5608ab70c7e0a9c13093992e062aec0f7955f04da02640d984130fea5092008c01b004a2b041c18d3d000e09840158aa7065200449538c85156e2a84026863f051e5c3401488271052208c406885710265aec9d6800f02425c0c166955f0332009a012c3830396003a008c01b070634f410e80250022003a014c3831a7a0a3c194801b158200b4b868ac31046020c4098301013500465508aa70706072c008802d0065009600383832bde08a469e801b154e0ca45608789004607e417b86cb022a4dfc170800f0426047c10882f10bd60b0c03284d70d05) (q (ReplayFast.packedGroup 2 0x566c0008007013e01ac00292e700060dac004865514424f5421283c908d2022c9cd4009801600140ae40038016029c0028003001a566c09880cc800f4fd4000c017000e00040048cbb2bde006c0f7801519b60044174801f1a7a003c14780312e06341474f880b102a0814b2940118002001c00a8cdb0012) (ReplayFast.packedGroup 1 0x80030776027c0a0806a800700040028007013e01ac004800304120332004c0a7000a4e6c7dc800880070004003809f014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39141 : (runProg 6 (evenMask 217) (s39141,get4 s39141 0) p39141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R (R Z7194 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R (R Z4576 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z5369,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u113 Z2738 113),Z6147,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R (R Z7277 u18 18) u82 82),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),(R (R Z4803 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2135,(R Z5535 u90 90),Z2135,Z2135⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨Z475,(R (R Z4010 u36 36) u100 100),Z7681,Z475⟩,⟨Z1468,(R Z4949 u76 76),Z1468,Z1468⟩,⟨Z2269,(R (R Z5713 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u124 Z3123 124),Z6827,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨Z697,Z4300,Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5117 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z5883,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R (R Z7046 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7225 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z1046,Z4670,Z1046,Z1046⟩,⟨Z2022,Z5402,Z2022,Z2022⟩,⟨Z2783,(R (R Z6190 u18 18) u82 82),Z2783,Z2783⟩⟩,⟨⟨Z323,Z3771,Z7335,Z323⟩,⟨(R Z1283 u90 90),(R (R Z4828 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2151,(R Z5567 u90 90),Z2151,Z2151⟩,⟨Z2965,(R Z6615 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),(R Z4070 u76 76),Z7713,(R u15 Z518 15)⟩,⟨Z1496,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1496,Z1496⟩,⟨(R Z2342 u110 110),(R (R Z5761 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3183,(R (R (R Z6902 u18 18) u70 70) u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z742 79),(R Z4378 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5153 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6003,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7111,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R (R Z7241 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u24 Z1078 24),Z4728,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2058 102),Z5457,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2815 63),(R (R Z6211 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z369 24),Z3842,Z7573,(R u24 Z369 24)⟩,⟨(R Z1314 u18 18),(R (R Z4865 u36 36) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2182,Z5603,Z2182,Z2182⟩,⟨Z3018,Z6683,Z3018,Z3018⟩⟩,⟨⟨Z586,Z4144,Z7730,Z586⟩,⟨Z1513,(R Z5039 u76 76),Z1513,Z1513⟩,⟨(R Z2370 u38 38),(R (R Z5780 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3218,(R Z6944 u70 70),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z759 15),Z4444,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),Z5189,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6043 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,Z7136,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,(R (R Z7260 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z1129,Z4764,Z1129,Z1129⟩,⟨Z2107,Z5499,Z2107,Z2107⟩,⟨(R u24 Z2874 24),Z6255,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7660,(R u65 Z434 65)⟩,⟨Z1389,(R Z4905 u76 76),Z1389,Z1389⟩,⟨Z2218,Z5662,Z2218,Z2218⟩,⟨(R u124 Z3107 124),(R (R Z6749 u18 18) u82 82),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4260 u90 90),Z7832,(R u79 Z657 79)⟩,⟨Z1541,Z5087,Z1541,Z1541⟩,⟨Z2478,Z5839,Z2478,Z2478⟩,⟨(R u127 Z3248 127),(R Z7008 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4504,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,(R Z5339 u90 90),Z1897,Z1897⟩,⟨(R u124 Z2678 124),(R Z6096 u70 70),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3452,(R (R Z7176 u18 18) u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R (R Z7200 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z4624,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1978,(R (R Z5375 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R Z6155 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3749,(R (R Z7282 u18 18) u82 82),(R u65 Z239 65)⟩,⟨(R u24 Z1202 24),Z4810,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2139,(R Z5539 u90 90),Z2139,Z2139⟩,⟨(R u49 Z2921 49),(R Z6555 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z483,Z4024,Z7690,Z483⟩,⟨Z1478,(R Z4958 u76 76),Z1478,Z1478⟩,⟨(R (R Z2290 u76 76) u100 100),Z5728,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3140 63),Z6864,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4312,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1653 u88 88),Z5134,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2530 113),Z5959,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R (R Z7229 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z1053,Z4678,Z1053,Z1053⟩,⟨Z2028,Z5411,Z2028,Z2028⟩,⟨(R u102 Z2791 102),(R (R Z6196 u18 18) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,Z7356,(R u79 Z335 79)⟩,⟨Z1289,Z4845,Z1289,Z1289⟩,⟨Z2155,(R Z5573 u90 90),Z2155,Z2155⟩,⟨(R Z2988 u60 60),Z6636,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4098 u76 76),Z7717,(R u79 Z551 79)⟩,⟨Z1501,(R Z5009 u76 76),Z1501,Z1501⟩,⟨Z2347,(R (R Z5765 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3196,(R (R (R Z6907 u18 18) u70 70) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),(R Z4398 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5167,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2549 49),Z6012,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z7115,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R (R Z7246 u18 18) u82 82),Z88⟩,⟨Z1086,(R (R Z4737 u76 76) u90 90),Z1086,Z1086⟩,⟨Z2065,Z5463,Z2065,Z2065⟩,⟨(R u127 Z2840 127),(R (R Z6216 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3848,Z7583,(R (R Z400 u70 70) u88 88)⟩,⟨Z1356,Z4880,Z1356,Z1356⟩,⟨Z2186,(R (R Z5610 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6695 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z590,Z4162,Z7753,Z590⟩,⟨Z1517,(R Z5050 u76 76),Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5787 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u110 110),(R Z6971 u70 70),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z763 15),Z4458,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R (R Z5317 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R Z6067 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7153,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3706,(R (R Z7264 u18 18) u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨Z1171,(R Z4785 u90 90),Z1171,Z1171⟩,⟨Z2113,(R Z5510 u90 90),Z2113,Z2113⟩,⟨Z2880,Z6472,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),(R Z3976 u76 76),Z7665,(R u65 Z446 65)⟩,⟨Z1394,(R Z4914 u76 76),Z1394,Z1394⟩,⟨Z2236,(R (R Z5669 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u124 Z3111 124),(R (R Z6754 u18 18) u82 82),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z669,Z4268,(R Z7845 u110 110),Z669⟩,⟨(R Z1548 u90 90),Z5099,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2502 u110 110),Z5846,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7026 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4516 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),Z5346,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u84 Z2686 84),(R (R Z6104 u18 18) u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3460,(R (R Z7181 u18 18) u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R (R Z7217 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4638,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2001,(R (R Z5379 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2768,(R (R Z6170 u18 18) u82 82),Z2768,Z2768⟩⟩,⟨⟨(R Z269 u38 38),Z3760,(R (R Z7286 u18 18) u82 82),(R Z269 u38 38)⟩,⟨Z1259,(R (R (R Z4816 u36 36) u90 90) u100 100),Z1259,Z1259⟩,⟨Z2143,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z503,Z4034,Z7700,Z503⟩,⟨Z1482,(R (R Z4972 u76 76) u90 90),Z1482,Z1482⟩,⟨Z2303,Z5737,Z2303,Z2303⟩,⟨(R u127 Z3154 127),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z4332 u36 36) u100 100),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z1657 u88 88),Z5143,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2534 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7062,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R (R Z7233 u18 18) u82 82),(R u65 Z34 65)⟩,⟨Z1064,Z4692,Z1064,Z1064⟩,⟨Z2039,(R Z5420 u90 90),Z2039,Z2039⟩,⟨(R u102 Z2795 102),(R (R Z6200 u18 18) u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3811,Z7380,(R u79 Z344 79)⟩,⟨Z1295,Z4855,Z1295,Z1295⟩,⟨Z2165,(R Z5583 u90 90),Z2165,Z2165⟩,⟨(R u124 Z2992 124),Z6656,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4120 u76 76),Z7721,(R Z562 u76 76)⟩,⟨Z1505,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1505,Z1505⟩,⟨Z2354,(R (R Z5770 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3201,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z750 79),(R Z4410 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1755 102),Z5174,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2572 113),Z6026,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,Z7121,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R (R Z7252 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z1096,(R Z4747 u76 76),Z1096,Z1096⟩,⟨(R u102 Z2072 102),(R (R Z5468 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2849 127),(R (R Z6223 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3868,Z7622,(R Z404 u88 88)⟩,⟨Z1369,Z4888,Z1369,Z1369⟩,⟨Z2191,(R (R Z5616 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R Z6719 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,(R Z7759 u110 110),(R u15 Z621 15)⟩,⟨Z1526,Z5073,Z1526,Z1526⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5823,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6980 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4474 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R Z5327 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6076 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R Z7159 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3719,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u84 Z173 84)⟩,⟨(R Z1179 u88 88),Z4791,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R Z5521 u90 90),Z2121,Z2121⟩,⟨Z2897,Z6492,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R Z7669 u110 110),(R u65 Z452 65)⟩,⟨Z1406,(R Z4920 u76 76),Z1406,Z1406⟩,⟨Z2241,Z5692,Z2241,Z2241⟩,⟨(R u124 Z3115 124),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z686,(R (R Z4275 u36 36) u100 100),Z686,Z686⟩,⟨(R Z1552 u90 90),(R Z5104 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2509 49),Z5853,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4558 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z5352,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6124,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R (R Z7185 u18 18) u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R (R Z7221 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4652,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2006,Z5397,Z2006,Z2006⟩,⟨(R Z2778 u38 38),(R (R Z6182 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3764,(R (R Z7290 u18 18) u82 82),Z300⟩,⟨Z1274,(R Z4822 u90 90),Z1274,Z1274⟩,⟨Z2147,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2147,Z2147⟩,⟨(R u113 Z2955 113),Z6603,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4046,(R Z7708 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨Z1492,(R Z4987 u76 76),Z1492,Z1492⟩,⟨Z2319,Z5746,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6896 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4360,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5149 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z5992,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7106,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7237 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z1072,Z4708,Z1072,Z1072⟩,⟨(R (R Z2052 u36 36) u38 38),Z5432,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z6206 u18 18) u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u24 Z356 24),Z3817,Z7412,(R u24 Z356 24)⟩,⟨Z1304,(R (R Z4861 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2172,Z5591,Z2172,Z2172⟩,⟨(R u124 Z3003 124),Z6672,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z579,(R Z4136 u90 90),Z7726,Z579⟩,⟨Z1509,(R Z5029 u76 76),Z1509,Z1509⟩,⟨Z2361,(R (R Z5775 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3210,(R (R (R Z6915 u18 18) u70 70) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z754 79),Z4422,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨Z2594,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2594,Z2594⟩,⟨Z3355,Z7127,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R (R Z7256 u18 18) u82 82),(R u65 Z126 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z4754 u90 90),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2084,Z5489,Z2084,Z2084⟩,⟨Z2859,(R (R Z6228 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3878,Z7647,(R u1 Z415 1)⟩,⟨Z1376,Z4897,Z1376,Z1376⟩,⟨Z2209,Z5647,Z2209,Z2209⟩,⟨(R u124 Z3100 124),(R (R Z6731 u18 18) u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z646 79),Z4180,Z7822,(R u79 Z646 79)⟩,⟨Z1534,Z5081,Z1534,Z1534⟩,⟨Z2465,Z5829,Z2465,Z2465⟩,⟨(R u63 Z3238 63),(R Z6987 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4494,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),(R Z5333 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6084 u70 70),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3433,(R Z7168 u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3729,(R (R Z7273 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R u24 Z1185 24),Z4798,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2130,(R Z5528 u90 90),Z2130,Z2130⟩,⟨(R Z2908 u88 88),(R Z6519 u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z471,Z4000,(R Z7674 u110 110),Z471⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨Z2249,(R (R Z5709 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u124 Z3119 124),Z6806,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z691,Z4290,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5110 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z5863,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z4568 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1962 102),Z5362,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2727 113),Z6135,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R (R Z7190 u18 18) u82 82),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R (R Z7195 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u84 Z953 84),(R (R Z4578 u36 36) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5370,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2739 113),Z6148,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3742,(R (R Z7278 u18 18) u82 82),(R u65 Z233 65)⟩,⟨(R u24 Z1196 24),Z4806,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2136,(R Z5536 u90 90),Z2136,Z2136⟩,⟨(R u49 Z2914 49),Z6548,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z478,(R (R Z4012 u36 36) u100 100),(R Z7683 u110 110),Z478⟩,⟨Z1469,(R Z4951 u76 76),Z1469,Z1469⟩,⟨(R u124 Z2271 124),(R (R Z5714 u36 36) u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3124,Z6832,Z3124,Z3124⟩⟩,⟨⟨Z703,Z4302,Z703,Z703⟩,⟨Z1606,Z5120,Z1606,Z1606⟩,⟨(R u113 Z2527 113),Z5902,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z7226 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z1048,Z4672,Z1048,Z1048⟩,⟨Z2024,Z5403,Z2024,Z2024⟩,⟨(R u102 Z2787 102),(R (R Z6192 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,Z7346,(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),Z4834,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2152,(R Z5568 u90 90),Z2152,Z2152⟩,⟨Z2972,Z6619,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z519 15),(R Z4078 u76 76),(R Z7714 u110 110),(R u15 Z519 15)⟩,⟨Z1497,(R Z5005 u76 76),Z1497,Z1497⟩,⟨(R Z2343 u110 110),(R (R Z5762 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3189,(R (R (R Z6904 u18 18) u70 70) u82 82),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5154 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z6004,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7243 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u24 Z1079 24),(R Z4733 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2059 102),Z5458,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2826 63),(R (R Z6212 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z372 24),Z3843,(R Z7574 u110 110),(R u24 Z372 24)⟩,⟨Z1341,(R (R Z4867 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2183 u110 110),Z5604,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u63 Z3037 63),Z6686,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z587,Z4146,Z7731,Z587⟩,⟨Z1514,(R Z5041 u76 76),Z1514,Z1514⟩,⟨(R Z2373 u38 38),(R (R Z5782 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3221,(R Z6959 u70 70),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z760 15),Z4448,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z5191,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6051 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3699,(R (R (R Z7261 u18 18) u82 82) u110 110),Z139⟩,⟨(R u24 Z1130 24),Z4765,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2108,Z5503,Z2108,Z2108⟩,⟨(R u24 Z2875 24),Z6311,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,Z7661,(R u65 Z437 65)⟩,⟨Z1390,(R (R Z4907 u76 76) u90 90),Z1390,Z1390⟩,⟨Z2219,(R (R Z5665 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u124 Z3108 124),(R (R Z6751 u18 18) u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4262,(R Z7833 u110 110),(R u79 Z658 79)⟩,⟨Z1542,(R Z5088 u90 90),Z1542,Z1542⟩,⟨Z2479,Z5842,Z2479,Z2479⟩,⟨(R u127 Z3249 127),(R Z7017 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4510,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z5341,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u84 Z2680 84),(R Z6098 u70 70),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3454,(R (R Z7177 u18 18) u82 82),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R (R Z7201 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u84 Z1005 84),Z4626,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1980,(R (R Z5376 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2750,Z6159,Z2750,Z2750⟩⟩,⟨⟨(R Z244 u70 70),Z3756,(R (R (R Z7283 u18 18) u82 82) u110 110),(R Z244 u70 70)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z4812,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2140,(R Z5541 u90 90),Z2140,Z2140⟩,⟨(R u49 Z2932 49),Z6559,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z4026,Z7692,Z484⟩,⟨Z1479,(R Z4963 u76 76),Z1479,Z1479⟩,⟨Z2295,Z5733,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6865 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4316 u90 90),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1654 u88 88),Z5137,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2531 113),Z5960,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R (R Z7051 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7230 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z1057,Z4680,Z1057,Z1057⟩,⟨Z2029,Z5412,Z2029,Z2029⟩,⟨Z2792,(R (R Z6197 u18 18) u82 82),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z340 79),Z3797,Z7361,(R u79 Z340 79)⟩,⟨Z1291,(R (R Z4849 u36 36) u100 100),Z1291,Z1291⟩,⟨Z2156,(R Z5577 u90 90),Z2156,Z2156⟩,⟨(R Z2989 u60 60),(R Z6639 u110 110),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4100 u76 76),Z7718,(R u79 Z555 79)⟩,⟨Z1502,(R Z5011 u76 76),Z1502,Z1502⟩,⟨Z2349,(R (R Z5767 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3197,(R (R (R Z6908 u18 18) u70 70) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R Z4400 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5168,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),(R Z6015 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,Z7116,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R (R Z7247 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u24 Z1090 24),(R Z4740 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2066,(R (R Z5465 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u127 Z2841 127),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z401 u70 70),Z3854,(R Z7584 u110 110),(R Z401 u70 70)⟩,⟨Z1362,Z4884,Z1362,Z1362⟩,⟨(R Z2187 u110 110),(R (R Z5611 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6700 u110 110),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z591,Z4164,Z7754,Z591⟩,⟨Z1518,(R Z5051 u76 76),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5818,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u110 110),(R Z6975 u70 70),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z764 15),Z4460,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1811,Z5320,Z1811,Z1811⟩,⟨(R u113 Z2633 113),(R Z6071 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3384,(R Z7154 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3708,(R (R Z7265 u18 18) u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨Z1174,Z4786,Z1174,Z1174⟩,⟨Z2115,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2115,Z2115⟩,⟨Z2886,Z6474,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3978,Z7666,(R u65 Z447 65)⟩,⟨Z1395,(R Z4916 u76 76),Z1395,Z1395⟩,⟨Z2237,(R (R Z5671 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u124 Z3112 124),(R (R Z6756 u18 18) u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z671,Z4270,(R Z7849 u110 110),Z671⟩,⟨(R Z1549 u90 90),Z5101,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2503 u110 110),Z5847,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3253 127),(R (R Z7027 u70 70) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4538,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),Z5348,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u124 (R u84 Z2688 84) 124),Z6107,(R u124 (R u84 Z2688 84) 124),(R u124 (R u84 Z2688 84) 124)⟩,⟨Z3462,(R (R Z7182 u18 18) u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7218 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4640,(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2002,(R (R Z5381 u36 36) u100 100),Z2002,Z2002⟩,⟨Z2775,(R (R Z6172 u18 18) u82 82),Z2775,Z2775⟩⟩,⟨⟨(R Z270 u38 38),Z3761,(R (R (R Z7287 u18 18) u82 82) u110 110),(R Z270 u38 38)⟩,⟨Z1260,(R Z4819 u90 90),Z1260,Z1260⟩,⟨Z2144,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2947 113),Z6576,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4036,(R Z7701 u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1483,(R (R Z4976 u76 76) u90 90),Z1483,Z1483⟩,⟨Z2304,Z5739,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R Z6889 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4344,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5144,Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z5980,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7067,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R (R (R Z7234 u18 18) u82 82) u110 110),Z35⟩,⟨Z1065,Z4696,Z1065,Z1065⟩,⟨Z2040,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2796 102),(R (R Z6202 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7381,(R u79 Z346 79)⟩,⟨Z1298,Z4856,Z1298,Z1298⟩,⟨Z2166,(R Z5585 u90 90),Z2166,Z2166⟩,⟨(R u124 Z2994 124),(R Z6659 u110 110),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z568,Z4126,(R Z7723 u110 110),Z568⟩,⟨Z1506,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1506,Z1506⟩,⟨Z2355,(R (R Z5771 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3202,(R (R (R Z6912 u18 18) u70 70) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z751 79),(R Z4412 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1756 102),Z5175,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2573 113),Z6028,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,Z7123,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u65 Z116 65)⟩,⟨Z1111,(R Z4748 u76 76),Z1111,Z1111⟩,⟨Z2076,(R (R Z5469 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2850 127),(R (R Z6224 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3873,Z7636,(R (R Z405 u70 70) u88 88)⟩,⟨Z1370,Z4890,Z1370,Z1370⟩,⟨Z2192,Z5632,Z2192,Z2192⟩,⟨(R u127 Z3062 127),(R Z6720 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,Z7762,(R u15 Z622 15)⟩,⟨Z1528,(R Z5074 u90 90),Z1528,Z1528⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5824,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6984 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4476 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),(R Z5328 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,(R Z6079 u70 70),Z2645,Z2645⟩,⟨Z3418,Z7162,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3725,(R (R Z7270 u18 18) u82 82),(R u84 Z179 84)⟩,⟨(R Z1180 u88 88),Z4792,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2122,Z2122⟩,⟨Z2899,Z6495,Z2899,Z2899⟩⟩,⟨⟨Z455,(R Z3994 u90 90),Z7670,Z455⟩,⟨(R u84 Z1425 84),(R Z4937 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2242,Z5699,Z2242,Z2242⟩,⟨(R u124 Z3116 124),(R (R Z6761 u18 18) u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z688,(R (R Z4276 u36 36) u100 100),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),Z5856,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z4560 u36 36) u100 100),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1951 102),(R (R Z5353 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2707 49),Z6127,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R (R Z7186 u18 18) u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R (R Z7222 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4656,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2009,Z5398,Z2009,Z2009⟩,⟨(R Z2779 u38 38),(R (R Z6184 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3765,(R (R Z7291 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1277,(R Z4823 u90 90),Z1277,Z1277⟩,⟨Z2148,(R Z5562 u90 90),Z2148,Z2148⟩,⟨(R u113 Z2956 113),Z6607,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4048,Z7709,(R Z510 u90 90)⟩,⟨Z1493,(R Z4991 u76 76),Z1493,Z1493⟩,⟨Z2338,Z5747,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R (R Z6897 u70 70) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4368,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5150 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z5994,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),Z7107,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7238 u18 18) u82 82),(R u1 Z40 1)⟩,⟨Z1074,Z4710,Z1074,Z1074⟩,⟨(R (R Z2053 u36 36) u38 38),Z5440,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2801,(R (R Z6207 u18 18) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u24 Z359 24),Z3823,Z7437,(R u24 Z359 24)⟩,⟨Z1307,(R (R Z4862 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2176,(R (R Z5598 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u124 Z3005 124),(R Z6675 u110 110),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z580,Z4138,(R Z7727 u110 110),Z580⟩,⟨Z1510,(R Z5032 u76 76),Z1510,Z1510⟩,⟨Z2364,(R (R Z5776 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3212,(R (R (R Z6916 u18 18) u70 70) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z755 79),Z4426,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,Z5184,Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R (R Z7257 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z4757,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2087,Z5490,Z2087,Z2087⟩,⟨(R u24 Z2869 24),(R (R Z6230 u18 18) u82 82),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R Z7648 u110 110),(R u1 Z421 1)⟩,⟨Z1381,Z4898,Z1381,Z1381⟩,⟨Z2212,(R (R Z5653 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u124 Z3101 124),Z6741,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R Z7828 u110 110),(R u79 Z647 79)⟩,⟨Z1535,Z5083,Z1535,Z1535⟩,⟨Z2475,Z5831,Z2475,Z2475⟩,⟨(R u63 Z3239 63),(R (R Z6988 u70 70) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4496,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),(R Z5335 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R Z6087 u70 70) u110 110),(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3434,(R Z7169 u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3733,(R (R (R Z7274 u18 18) u82 82) u110 110),(R u1 Z201 1)⟩,⟨(R u24 Z1186 24),(R Z4799 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2131,(R Z5529 u90 90),Z2131,Z2131⟩,⟨(R Z2909 u88 88),Z6535,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z472,Z4002,Z7677,Z472⟩,⟨Z1447,(R Z4945 u76 76),Z1447,Z1447⟩,⟨Z2255,(R (R Z5710 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u124 Z3120 124),Z6813,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨Z692,Z4292,Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5111 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),Z5865,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z4570 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5363 u36 36) u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u113 Z2731 113),Z6139,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,(R (R Z7191 u18 18) u82 82),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,(R (R Z7197 u18 18) u82 82),(R u1 Z5 1)⟩,⟨Z961,(R (R Z4580 u36 36) u100 100),Z961,Z961⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z5372,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u113 Z2743 113),Z6151,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3745,(R (R (R Z7279 u18 18) u82 82) u110 110),(R u65 Z237 65)⟩,⟨(R u24 Z1197 24),Z4807,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2137,(R Z5537 u90 90),Z2137,Z2137⟩,⟨(R u49 Z2917 49),Z6551,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z481,Z4018,(R Z7684 u110 110),Z481⟩,⟨Z1470,(R Z4955 u76 76),Z1470,Z1470⟩,⟨(R u124 Z2274 124),(R (R Z5716 u36 36) u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3127 63),Z6834,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,Z4304,Z709,Z709⟩,⟨(R u24 Z1617 24),Z5127,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2528 113),(R Z5955 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R (R Z7048 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R (R Z7227 u18 18) u82 82),(R u65 Z27 65)⟩,⟨Z1051,Z4674,Z1051,Z1051⟩,⟨Z2025,Z5404,Z2025,Z2025⟩,⟨(R u102 Z2789 102),(R (R Z6194 u18 18) u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,Z7348,(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),Z4835,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,(R Z5569 u90 90),Z2153,Z2153⟩,⟨Z2984,Z6631,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7715,(R u15 Z531 15)⟩,⟨Z1499,(R Z5007 u76 76),Z1499,Z1499⟩,⟨(R Z2344 u110 110),(R (R Z5763 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3194,(R (R (R Z6905 u18 18) u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5156 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6008,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7113,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R (R (R Z7244 u18 18) u82 82) u110 110),(R u65 Z70 65)⟩,⟨(R u24 Z1080 24),(R Z4735 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2060 102),Z5460,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2834 127),(R (R Z6214 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z386,Z3845,Z7576,Z386⟩,⟨Z1343,Z4877,Z1343,Z1343⟩,⟨(R Z2184 u110 110),Z5605,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6688,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z588,(R (R Z4150 u36 36) u100 100),Z7732,Z588⟩,⟨Z1515,(R Z5043 u76 76),Z1515,Z1515⟩,⟨Z2401,(R (R Z5783 u36 36) u100 100),Z2401,Z2401⟩,⟨(R Z3224 u110 110),(R Z6960 u70 70),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z761 15),Z4452,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R Z5313 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2623 113),(R Z6059 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3701,(R (R Z7262 u18 18) u82 82),Z141⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨Z2110,Z5505,Z2110,Z2110⟩,⟨(R u24 Z2877 24),Z6404,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7662,(R u65 Z440 65)⟩,⟨Z1392,(R Z4910 u76 76),Z1392,Z1392⟩,⟨Z2224,(R (R Z5666 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u124 Z3109 124),(R (R Z6752 u18 18) u82 82),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4264,Z7836,(R u79 Z659 79)⟩,⟨Z1546,Z5091,Z1546,Z1546⟩,⟨Z2498,Z5843,Z2498,Z2498⟩,⟨(R u127 Z3250 127),(R (R Z7018 u70 70) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4512,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R (R Z5342 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u124 (R u84 Z2682 84) 124),(R (R Z6102 u18 18) u82 82),(R u124 (R u84 Z2682 84) 124),(R u124 (R u84 Z2682 84) 124)⟩,⟨Z3456,(R (R Z7179 u18 18) u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R (R Z7215 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u84 Z1006 84),Z4634,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1981,(R (R Z5377 u36 36) u100 100),Z1981,Z1981⟩,⟨Z2753,Z6163,Z2753,Z2753⟩⟩,⟨⟨Z261,Z3758,(R (R Z7284 u18 18) u82 82),Z261⟩,⟨Z1235,(R Z4814 u90 90),Z1235,Z1235⟩,⟨Z2141,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2940 113),Z6563,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z485,Z4030,(R Z7693 u110 110),Z485⟩,⟨Z1480,(R (R Z4968 u76 76) u90 90),Z1480,Z1480⟩,⟨Z2300,Z5734,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6869,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4320,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1655,(R (R Z5138 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u113 Z2532 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7052 u18 18) u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z7231 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1058,Z4682,Z1058,Z1058⟩,⟨Z2030,Z5414,Z2030,Z2030⟩,⟨(R u102 Z2793 102),(R (R Z6198 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3799,Z7377,(R u79 Z341 79)⟩,⟨Z1292,Z4852,Z1292,Z1292⟩,⟨Z2162,(R Z5580 u90 90),Z2162,Z2162⟩,⟨Z2990,Z6652,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z556 79),(R Z4110 u76 76),(R Z7719 u110 110),(R u79 Z556 79)⟩,⟨Z1503,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1503,Z1503⟩,⟨Z2351,(R (R Z5768 u36 36) u100 100),Z2351,Z2351⟩,⟨Z3199,(R (R (R Z6909 u18 18) u70 70) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z748 79),(R Z4404 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),Z5172,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z6019,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,Z7117,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R (R Z7250 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1091 24),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2070 102),(R (R Z5466 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3861,Z7615,(R (R Z402 u70 70) u88 88)⟩,⟨Z1364,Z4885,Z1364,Z1364⟩,⟨(R Z2188 u110 110),(R (R Z5613 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3056 127),(R Z6713 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4166,(R Z7755 u110 110),Z618⟩,⟨Z1519,(R Z5053 u76 76),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5819,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u110 110),(R Z6977 u70 70),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z765 15),Z4468,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),Z5323,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6072 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7157,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3716,(R (R Z7266 u18 18) u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1176 u88 88),Z4788,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R Z5514 u90 90),Z2116,Z2116⟩,⟨Z2888,Z6476,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z449 65),Z3980,Z7667,(R u65 Z449 65)⟩,⟨Z1397,(R Z4917 u76 76),Z1397,Z1397⟩,⟨Z2238,Z5688,Z2238,Z2238⟩,⟨(R u124 Z3113 124),(R (R Z6757 u18 18) u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z678,(R (R Z4273 u36 36) u100 100),Z678,Z678⟩,⟨Z1550,(R Z5102 u90 90),Z1550,Z1550⟩,⟨(R Z2504 u110 110),Z5849,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3254 127),(R (R Z7032 u70 70) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4542,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1907 102),Z5349,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u124 (R u84 Z2691 84) 124),Z6120,(R u124 (R u84 Z2691 84) 124),(R u124 (R u84 Z2691 84) 124)⟩,⟨Z3463,(R (R Z7183 u18 18) u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z7219 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4648,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2003,Z5393,Z2003,Z2003⟩,⟨(R Z2776 u38 38),(R (R Z6174 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3762,(R (R (R Z7288 u18 18) u82 82) u110 110),(R Z272 u38 38)⟩,⟨Z1261,(R Z4820 u90 90),Z1261,Z1261⟩,⟨Z2145,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6587 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4038,Z7705,(R Z507 u76 76)⟩,⟨Z1490,(R Z4980 u76 76),Z1490,Z1490⟩,⟨Z2314,Z5740,Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R Z6894 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4352,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5145,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z5984,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7097,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R (R Z7235 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z1070,Z4698,Z1070,Z1070⟩,⟨Z2050,(R Z5424 u90 90),Z2050,Z2050⟩,⟨Z2797,(R (R Z6203 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨Z349,Z3814,Z7382,Z349⟩,⟨Z1300,Z4858,Z1300,Z1300⟩,⟨Z2170,Z5587,Z2170,Z2170⟩,⟨Z2997,(R Z6660 u110 110),Z2997,Z2997⟩⟩,⟨⟨Z576,Z4128,Z7724,Z576⟩,⟨Z1507,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1507,Z1507⟩,⟨Z2358,(R (R Z5773 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3203,(R (R (R (R Z6913 u18 18) u70 70) u82 82) u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z752 79),(R Z4418 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1757 102),Z5177,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2575 113),(R Z6031 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z7124 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R (R Z7254 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z4750 u76 76),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2081 u100 100),(R (R Z5470 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z6226 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3874,(R Z7639 u110 110),Z406⟩,⟨Z1371,Z4891,Z1371,Z1371⟩,⟨Z2193,Z5634,Z2193,Z2193⟩,⟨(R u127 Z3063 127),(R Z6726 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4176,(R Z7765 u110 110),(R u15 Z634 15)⟩,⟨Z1529,Z5077,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6985 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4486,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R Z5329 u90 90),Z1817,Z1817⟩,⟨Z2647,(R Z6080 u70 70),Z2647,Z2647⟩,⟨Z3420,(R Z7163 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3726,(R (R Z7271 u18 18) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1181,Z4795,Z1181,Z1181⟩,⟨Z2125,(R Z5525 u90 90),Z2125,Z2125⟩,⟨Z2906,Z6503,Z2906,Z2906⟩⟩,⟨⟨Z459,(R Z3996 u90 90),Z7671,Z459⟩,⟨(R u124 Z1427 124),(R (R Z4938 u76 76) u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2243,Z5702,Z2243,Z2243⟩,⟨(R u124 Z3117 124),(R (R Z6762 u18 18) u82 82),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z689,Z4284,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5107 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z5857,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4562 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1953 102),Z5356,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2717 49),Z6131,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3500,(R (R Z7187 u18 18) u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R (R (R Z7223 u18 18) u82 82) u110 110),(R u65 Z23 65)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨Z2015,Z5399,Z2015,Z2015⟩,⟨Z2781,(R (R Z6186 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z3767,(R (R Z7292 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1280,(R Z4825 u90 90),Z1280,Z1280⟩,⟨Z2149,(R Z5565 u90 90),Z2149,Z2149⟩,⟨(R u113 Z2958 113),Z6611,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4060 u76 76),Z7710,(R (R Z511 u76 76) u90 90)⟩,⟨Z1494,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1494,Z1494⟩,⟨Z2339,Z5749,Z2339,Z2339⟩,⟨Z3175,(R Z6899 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),(R Z4372 u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5151 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z5999,Z2541,Z2541⟩,⟨(R u127 Z3299 127),Z7108,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7239 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1075,Z4712,Z1075,Z1075⟩,⟨(R Z2054 u38 38),(R (R Z5444 u36 36) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2806,(R (R Z6208 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z365 24),Z3829,Z7567,(R u24 Z365 24)⟩,⟨(R Z1309 u18 18),(R (R Z4863 u36 36) u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2177,Z5601,Z2177,Z2177⟩,⟨Z3008,(R Z6676 u110 110),Z3008,Z3008⟩⟩,⟨⟨Z581,Z4140,(R Z7728 u110 110),Z581⟩,⟨Z1511,(R Z5037 u76 76),Z1511,Z1511⟩,⟨Z2367,(R (R Z5778 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3214,(R Z6931 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4430 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5186,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7132,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R (R Z7258 u18 18) u82 82),(R u65 Z128 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z4758 u36 36) u100 100),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2104,Z5491,Z2104,Z2104⟩,⟨Z2871,(R (R Z6231 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z424 1),Z3880,Z7651,(R u1 Z424 1)⟩,⟨Z1387,Z4900,Z1387,Z1387⟩,⟨Z2214,Z5656,Z2214,Z2214⟩,⟨(R u124 Z3105 124),Z6742,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R Z7829 u110 110),(R u79 Z648 79)⟩,⟨Z1536,Z5084,Z1536,Z1536⟩,⟨Z2476,Z5834,Z2476,Z2476⟩,⟨(R u63 Z3241 63),(R Z6989 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4500,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R Z5336 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),(R Z6091 u70 70),(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3437,Z7170,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3735,(R (R Z7275 u18 18) u82 82),(R u1 Z212 1)⟩,⟨(R u24 Z1190 24),Z4800,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2133,(R Z5531 u90 90),Z2133,Z2133⟩,⟨(R Z2910 u88 88),Z6539,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z473,Z4004,(R Z7678 u110 110),Z473⟩,⟨Z1464,(R Z4946 u76 76),Z1464,Z1464⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z5711 u36 36) u100 100),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3121 124),Z6822,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨Z694,Z4294,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5112 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z5867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4572 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5366,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u113 Z2732 113),Z6140,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R (R Z7192 u18 18) u82 82),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7199 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z969,(R (R Z4588 u36 36) u100 100),Z969,Z969⟩,⟨Z1977,(R (R Z5374 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6152,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R (R Z7281 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z1198 24),Z4809,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2138,(R Z5538 u90 90),Z2138,Z2138⟩,⟨(R u49 Z2920 49),Z6552,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z482,Z4022,Z7685,Z482⟩,⟨Z1471,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1471,Z1471⟩,⟨(R u124 Z2280 124),Z5727,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u63 Z3128 63),Z6858,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4310,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1629,(R (R Z5128 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2529 113),(R Z5956 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7228 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z1052,Z4676,Z1052,Z1052⟩,⟨Z2027,Z5408,Z2027,Z2027⟩,⟨Z2790,(R (R Z6195 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z334 79),Z3793,(R Z7349 u110 110),(R u79 Z334 79)⟩,⟨Z1287,(R (R Z4839 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2154,(R Z5571 u90 90),Z2154,Z2154⟩,⟨(R Z2986 u60 60),Z6632,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7716,(R u79 Z550 79)⟩,⟨Z1500,(R Z5008 u76 76),Z1500,Z1500⟩,⟨(R Z2345 u110 110),(R (R Z5764 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3195,(R (R (R Z6906 u18 18) u70 70) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z745 79),(R Z4396 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5165,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z6011,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z7114 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3661,(R (R Z7245 u18 18) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1084,(R Z4736 u76 76),Z1084,Z1084⟩,⟨Z2064,Z5461,Z2064,Z2064⟩,⟨(R u127 Z2837 127),(R (R Z6215 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z397,Z3847,Z7581,Z397⟩,⟨Z1355,Z4878,Z1355,Z1355⟩,⟨(R Z2185 u110 110),(R (R Z5609 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6691 u110 110),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z589,(R (R Z4152 u36 36) u100 100),Z7748,Z589⟩,⟨Z1516,(R Z5047 u76 76),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5785 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R Z6970 u70 70),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),Z4456,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5316,Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R Z6063 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3703,(R (R Z7263 u18 18) u82 82),(R Z162 u20 20)⟩,⟨Z1168,Z4784,Z1168,Z1168⟩,⟨Z2112,Z5507,Z2112,Z2112⟩,⟨(R u24 Z2878 24),Z6448,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3934 u36 36) u100 100),(R Z7663 u110 110),(R u65 Z441 65)⟩,⟨Z1393,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨Z2230,(R (R Z5668 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u124 Z3110 124),(R (R Z6753 u18 18) u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4266,(R Z7839 u110 110),(R u79 Z660 79)⟩,⟨(R Z1547 u90 90),(R (R Z5092 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2501 u110 110),Z5844,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3251 127),(R (R Z7023 u70 70) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4514 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),Z5345,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u124 Z2684 124),(R (R Z6103 u18 18) u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3458,(R (R Z7180 u18 18) u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R (R Z7216 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u84 Z1016 84),Z4636,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1990,(R (R Z5378 u36 36) u100 100),Z1990,Z1990⟩,⟨Z2764,Z6168,Z2764,Z2764⟩⟩,⟨⟨Z268,Z3759,(R (R Z7285 u18 18) u82 82),Z268⟩,⟨Z1236,(R Z4815 u90 90),Z1236,Z1236⟩,⟨Z2142,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,Z4032,Z7696,Z492⟩,⟨Z1481,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1481,Z1481⟩,⟨Z2302,Z5735,Z2302,Z2302⟩,⟨(R u127 Z3153 127),(R Z6870 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z4330 u36 36) u100 100),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z1656 u88 88),Z5141,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2533 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z7058,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R (R Z7232 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1063,Z4690,Z1063,Z1063⟩,⟨Z2038,Z5416,Z2038,Z2038⟩,⟨Z2794,(R (R Z6199 u18 18) u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R Z7379 u110 110),(R u79 Z343 79)⟩,⟨Z1294,Z4853,Z1294,Z1294⟩,⟨Z2164,(R Z5581 u90 90),Z2164,Z2164⟩,⟨(R Z2991 u60 60),Z6655,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4112 u76 76),Z7720,(R u79 Z557 79)⟩,⟨Z1504,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1504,Z1504⟩,⟨Z2352,(R (R Z5769 u36 36) u100 100),Z2352,Z2352⟩,⟨Z3200,(R (R (R Z6910 u18 18) u70 70) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z749 79),(R Z4408 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),Z5173,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2570 113),Z6023,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R (R Z7251 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),(R Z4744 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u102 Z2071 102),(R (R Z5467 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2847 127),(R (R Z6222 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3866,Z7616,(R (R Z403 u70 70) u88 88)⟩,⟨Z1366,Z4886,Z1366,Z1366⟩,⟨Z2189,(R (R Z5614 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4168,Z7758,(R u15 Z620 15)⟩,⟨Z1520,(R Z5055 u76 76),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5822,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u110 110),(R (R Z6978 u70 70) u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z766 15),Z4470,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),Z5324,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),(R Z6075 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3718,(R (R Z7267 u18 18) u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1177 u88 88),(R (R Z4789 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,(R Z5517 u90 90),Z2119,Z2119⟩,⟨Z2896,Z6490,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),Z3986,Z7668,(R u65 Z450 65)⟩,⟨Z1400,(R Z4918 u76 76),Z1400,Z1400⟩,⟨Z2240,Z5689,Z2240,Z2240⟩,⟨(R u124 Z3114 124),(R (R Z6759 u18 18) u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z680,(R (R Z4274 u36 36) u100 100),Z680,Z680⟩,⟨(R Z1551 u90 90),(R Z5103 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2505,Z5851,Z2505,Z2505⟩,⟨(R u127 Z3255 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z917,Z4550,Z917,Z917⟩,⟨Z1911,Z5351,Z1911,Z1911⟩,⟨Z2700,Z6123,Z2700,Z2700⟩,⟨Z3465,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R (R Z7220 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4650,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2004,Z5394,Z2004,Z2004⟩,⟨(R Z2777 u38 38),(R (R Z6176 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3763,(R (R (R Z7289 u18 18) u82 82) u110 110),(R Z273 u38 38)⟩,⟨Z1273,(R Z4821 u90 90),Z1273,Z1273⟩,⟨Z2146,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2953 113),Z6595,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4040,Z7707,(R (R Z508 u76 76) u90 90)⟩,⟨Z1491,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1491,Z1491⟩,⟨Z2318,Z5743,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6895 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4356,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z5991,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7101,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R (R Z7236 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z1071,Z4706,Z1071,Z1071⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5428 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z6204 u18 18) u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z353,Z3816,Z7387,Z353⟩,⟨Z1301,(R (R Z4860 u36 36) u100 100),Z1301,Z1301⟩,⟨Z2171,(R (R Z5588 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u124 Z3002 124),Z6667,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z577,Z4132,Z7725,Z577⟩,⟨Z1508,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1508,Z1508⟩,⟨Z2360,(R (R Z5774 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3208,(R (R (R Z6914 u18 18) u70 70) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z753 79),(R Z4420 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1762 u100 100),Z5179,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2593 u82 82),(R Z6032 u70 70),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3353,Z7126,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R (R Z7255 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4753,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2083,(R (R Z5472 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2855,(R (R Z6227 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7646,(R u1 Z414 1)⟩,⟨Z1375,Z4894,Z1375,Z1375⟩,⟨Z2203,Z5639,Z2203,Z2203⟩,⟨(R u124 Z3099 124),(R (R Z6727 u70 70) u110 110),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z645 79),Z4178,(R Z7813 u110 110),(R u79 Z645 79)⟩,⟨Z1530,(R (R Z5078 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R Z6986 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4490,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1871,Z1871⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z6083 u70 70),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3432,Z7166,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3727,(R (R Z7272 u18 18) u82 82),Z194⟩,⟨(R u24 Z1184 24),Z4796,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2128,(R Z5527 u90 90),Z2128,Z2128⟩,⟨(R Z2907 u88 88),(R Z6518 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z463,Z3998,Z7673,Z463⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z4941 u76 76),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2246,Z5704,Z2246,Z2246⟩,⟨(R u124 Z3118 124),(R (R Z6763 u18 18) u82 82),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z690,Z4286,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5108 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z5859,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4564 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1956 102),Z5360,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2719 49),Z6132,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,(R (R Z7189 u18 18) u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,(R (R Z7224 u18 18) u82 82),(R u65 Z24 65)⟩,⟨Z1025,Z4662,Z1025,Z1025⟩,⟨Z2016,Z5400,Z2016,Z2016⟩,⟨(R u102 Z2782 102),(R (R Z6188 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3769,Z7321,(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),Z4827,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2150,(R Z5566 u90 90),Z2150,Z2150⟩,⟨Z2961,Z6612,Z2961,Z2961⟩⟩,⟨⟨Z512,(R (R Z4068 u76 76) u90 90),Z7712,Z512⟩,⟨Z1495,(R Z4998 u76 76),Z1495,Z1495⟩,⟨Z2340,Z5751,Z2340,Z2340⟩,⟨Z3177,(R (R (R Z6901 u18 18) u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),(R Z4376 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5152 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6000,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),Z7109,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7240 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1076,Z4726,Z1076,Z1076⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5454 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6210 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3830,Z7571,Z366⟩,⟨Z1311,(R (R Z4864 u36 36) u100 100),Z1311,Z1311⟩,⟨Z2178,Z5602,Z2178,Z2178⟩,⟨(R Z3016 u90 90),Z6679,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z585,Z4142,(R Z7729 u110 110),Z585⟩,⟨Z1512,(R Z5038 u76 76),Z1512,Z1512⟩,⟨(R Z2369 u38 38),(R (R Z5779 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3216,(R Z6939 u70 70),Z3216,Z3216⟩⟩,⟨⟨Z758,(R (R Z4432 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1787 u36 36),Z5187,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6042 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z7133 u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R (R Z7259 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z4761,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2105,Z5496,Z2105,Z2105⟩,⟨(R u24 Z2872 24),(R (R Z6232 u18 18) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7652,(R u1 Z426 1)⟩,⟨Z1388,Z4902,Z1388,Z1388⟩,⟨Z2217,Z5659,Z2217,Z2217⟩,⟨(R u124 Z3106 124),(R Z6744 u110 110),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4258 u90 90),Z7831,(R u79 Z656 79)⟩,⟨Z1540,Z5085,Z1540,Z1540⟩,⟨Z2477,Z5838,Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R Z6990 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4502,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R Z5337 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),(R Z6095 u70 70),(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3451,(R (R Z7173 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3739,(R (R Z7276 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1191 24),Z4802,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2134,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2134,Z2134⟩,⟨(R Z2911 u88 88),Z6543,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z474,Z4006,Z7680,Z474⟩,⟨Z1465,(R Z4948 u76 76),Z1465,Z1465⟩,⟨(R Z2265 u60 60),(R (R Z5712 u36 36) u100 100),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3122 124),(R Z6825 u110 110),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨Z695,Z4296,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5114 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z5870,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R (R Z7045 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4574 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5368,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u113 Z2733 113),Z6143,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R (R Z7193 u18 18) u82 82),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39141 ok39141)
