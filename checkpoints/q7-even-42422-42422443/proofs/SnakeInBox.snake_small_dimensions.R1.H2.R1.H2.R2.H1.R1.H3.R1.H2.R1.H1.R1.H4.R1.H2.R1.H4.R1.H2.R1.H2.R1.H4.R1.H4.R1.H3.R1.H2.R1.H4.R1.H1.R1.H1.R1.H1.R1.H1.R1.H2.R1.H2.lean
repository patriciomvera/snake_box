import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s13280 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 93466273546282) (lf 155655) (lf 155655)) (lf 62128917192721) (lf 3506497) (lf 117661435084844)) (node (lf 1286173) (lf 7852564549) (lf 8264825971336519286800) (lf 1117015866312949856)) (node (lf 11142328850567594852390) (lf 1675407239156768868) (lf 927853683625541656) (lf 103361341259784)) (node (lf 7010609527555859234970) (lf 8658034753) (lf 1135009369000722472) (lf 97863783038996))) (node (node (node (lf 2885804043) (lf 97862441009202) (lf 2885804043) (lf 2885804043)) (lf 1549304248956297302) (lf 3211609) (lf 1135043453861691436)) (node (lf 1564827) (lf 16644964582) (lf 702645107438092312) (lf 122607894986760)) (node (lf 11289920815357025861650) (lf 66528305946681) (lf 1080949679992406044) (lf 5905743884)) (node (lf 11658900736126696767516) (lf 3260681) (lf 117661435084840) (lf 7785185300))) (node (node (node (lf 10738606222) (lf 101160975990840) (lf 10738606222) (lf 10738606222)) (lf 2072781) (lf 3342701) (lf 1008918479200059450)) (node (lf 6510092321) (lf 68727060930605) (lf 1116976278524985368) (lf 97859890413576)) (node (lf 9076653869361651925142) (lf 16846119099) (lf 112160655540252) (lf 97864319909900)) (node (lf 96718788228421268288241696) (lf 3440925) (lf 1135043453861691432) (lf 828753596807315494))) (node (node (node (lf 31337759285257) (lf 111057922768964) (lf 31337759285257) (lf 31337759285257)) (lf 106390194929471083827036192) (lf 3539321) (lf 1135024762163740736)) (node (lf 15436464295) (lf 16040911023) (lf 918834389742698520) (lf 828755793682972680)) (node (lf 12416639129) (lf 2105567) (lf 4295327784) (lf 7248478220)) (node (lf 126458200178887) (lf 3309875) (lf 13422297132) (lf 801734196724121642)))) (node (node (node (node (lf 2617319431) (lf 828760192534904882) (lf 2617319431) (lf 2617319431)) (lf 1990871) (lf 3195205) (lf 136353133035564)) (node (lf 10478020867438799962124) (lf 1958119) (lf 79169132494864) (lf 1008923977966157910)) (node (lf 11745452175) (lf 7986798647) (lf 1117004867975446552) (lf 7785185288)) (node (lf 9224227823600260169882) (lf 17249050873) (lf 117653516058664) (lf 101160438923284))) (node (node (node (lf 1206988891270258698) (lf 97863783350322) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1794251) (lf 3490139) (lf 963870381587300406)) (node (lf 1826967) (lf 1925227) (lf 900805697581842456) (lf 103358321360916)) (node (lf 133053390700723) (lf 140754200477880) (lf 112160655376412) (lf 846767993437601804)) (node (lf 139100906021021) (lf 3293453) (lf 138552156323880) (lf 7248412692))) (node (node (node (lf 3422773267) (lf 101162855268408) (lf 3422773267) (lf 3422773267)) (lf 794719) (lf 3457393) (lf 9298239979323086733370)) (node (lf 15100813465) (lf 13429788191944845590572) (lf 837753097467297816) (lf 5905678344)) (node (lf 35737953558569) (lf 70926889558125) (lf 1116978477548437532) (lf 101160975794188)) (node (lf 581699) (lf 3490079) (lf 1116988373152940076) (lf 846767995316830246))) (node (node (node (lf 84628054252200188107210760) (lf 7248478276) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 827459) (lf 3391869) (lf 1135039055815114816)) (node (lf 1400875) (lf 1657395039200723052) (lf 109961363849240) (lf 97861098684424)) (node (lf 136351858475160) (lf 2056415) (lf 117653515894824) (lf 91264028819476)) (node (lf 119860593524939) (lf 3326265) (lf 123151745286188) (lf 828755795293700138)))) (node (node (node (node (lf 9740061028098951421958) (lf 846774591044419634) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 12618104422856315822102) (lf 3342661) (lf 1135020364117164076)) (node (lf 86441664369572614215221262) (lf 16040911047) (lf 1008885487810969616) (lf 1080987069562355808)) (node (lf 16174669969) (lf 16712130743) (lf 85764860084252) (lf 7248478216)) (node (lf 68723839311931) (lf 17248952545) (lf 138546787123240) (lf 909830483788398612))) (node (node (node (lf 11745239183) (lf 7453331383668640809016) (lf 11745239183) (lf 11745239183)) (lf 1843419) (lf 3440993) (lf 963880283634581558)) (node (lf 1318945) (lf 16040943819) (lf 819738698689347608) (lf 122607895085112)) (node (lf 1548473) (lf 8255135803) (lf 837755296893321244) (lf 93463857414156)) (node (lf 516155) (lf 3195157) (lf 1080981565829988392) (lf 7785512980))) (node (node (node (lf 151734483877909) (lf 103361878196284) (lf 151734483877909) (lf 151734483877909)) (lf 1843423) (lf 3195253) (lf 113263388508224)) (node (lf 417827) (lf 7449731119) (lf 927825091356885016) (lf 101158828015624)) (node (lf 66524279136297) (lf 16980598973) (lf 8855401011470265925660) (lf 103359462211596)) (node (lf 178127595151426) (lf 3457321) (lf 1008906378532012076) (lf 91267250290726))) (node (node (node (lf 101165808427158) (lf 7785349200) (lf 101165808427158) (lf 101165808427158)) (lf 876611) (lf 3359103) (lf 131955087179888)) (node (lf 12483674283) (lf 1990771) (lf 1134990677303099416) (lf 846777889042399240)) (node (lf 32439015923739) (lf 9445859000902036996286) (lf 138546786959400) (lf 828755793682972692)) (node (lf 1695823) (lf 3506491) (lf 13691846700) (lf 846770192997908522)))) (node (node (node (node (lf 1188972293469110281) (lf 846774593728774194) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 66526963769431) (lf 3244369) (lf 1135024762163740716)) (node (lf 1564833) (lf 16712081639) (lf 112159850070032) (lf 9298140915524447191126)) (node (lf 1966224) (lf 16577781943) (lf 112160655343644) (lf 97859890479116)) (node (lf 35738221912093) (lf 3285391) (lf 131954818023464) (lf 103361878130708))) (node (node (node (lf 9346855575561) (lf 101160975892536) (lf 9346855575561) (lf 9346855575561)) (lf 1843405) (lf 3539297) (lf 1080966172667019322)) (node (lf 4362346521) (lf 15772246187) (lf 927825091356852248) (lf 103360469073980)) (node (lf 93696104730989123407757334) (lf 16846315739) (lf 8855274910680699322396) (lf 97861098684428)) (node (lf 1564855) (lf 3375385) (lf 1080987063388209192) (lf 6936777503711955402790))) (node (node (node (lf 14429659287) (lf 103361341489212) (lf 14429659287) (lf 14429659287)) (lf 1843297) (lf 3252619) (lf 136353133035584)) (node (lf 56628540153895) (lf 16175194287) (lf 1116976278525018136) (lf 5905743880)) (node (lf 66524816023577) (lf 115457138689183988937637950) (lf 9298239962830412316700) (lf 5906137100)) (node (lf 118211393167559) (lf 3359023) (lf 112162668757036) (lf 91267250454566))) (node (node (lf 6107144219) (lf 1990891) (lf 79169333854224) (lf 1080981571735781462)) (node (lf 59927477723179) (lf 2056435) (lf 1008916277895102488) (lf 101162317971464)) (node (lf 94905178124557991190806554) (lf 8658067553) (lf 1080963973643681832) (lf 93466273333268)) (node (lf 1071978770998050958) (lf 3375425) (lf 131954818023468) (lf 846770196219133994))))) (node (node (node (node (node (lf 155659) (lf 93464394596394) (lf 155659) (lf 155659)) (lf 1513271052884099088) (lf 3522881) (lf 119860458373164)) (node (lf 15944730714125) (lf 1892455) (lf 702640709391581200) (lf 1135030264822464608)) (node (lf 11142328850567594852366) (lf 2023543) (lf 963882480644571160) (lf 103361878130696)) (node (lf 9224227824150620029098) (lf 8657969249) (lf 13422297128) (lf 97864319909908))) (node (node (node (lf 24740957888523) (lf 97863783186482) (lf 24740957888523) (lf 24740957888523)) (lf 1549304248486510616) (lf 3277145) (lf 112163609231406)) (node (lf 1826971) (lf 16108011720) (lf 702645107706527768) (lf 103358321360904)) (node (lf 12550856883) (lf 13872528070710259286072) (lf 1134992876326158364) (lf 7247921164)) (node (lf 11658900734477227884572) (lf 3326217) (lf 123158993305640) (lf 108858899480596))) (node (node (node (lf 1812111379) (lf 101162318168120) (lf 1812111379) (lf 1812111379)) (lf 1679517) (lf 3285391) (lf 1135019268766662714)) (node (lf 10805813401) (lf 13429788193594314408036) (lf 1134990677302902808) (lf 101158827950088)) (node (lf 9076653869361651826838) (lf 9298289549712696230074) (lf 981870486714056732) (lf 846777889042399244)) (node (lf 11806492703664705601568) (lf 3490077) (lf 109962840096812) (lf 828753598149492774))) (node (node (node (lf 48929945329673) (lf 111058459639876) (lf 48929945329673) (lf 48929945329673)) (lf 140752589668512) (lf 3187075) (lf 1008926169741606976)) (node (lf 15436529831) (lf 16040714415) (lf 9150404799263056248856) (lf 846770192460890120)) (node (lf 16711622839) (lf 2105535) (lf 13422133288) (lf 7785349132)) (node (lf 1646790) (lf 3359031) (lf 13690732588) (lf 801734198066298922)))) (node (node (node (node (lf 4764803079) (lf 828760193877082162) (lf 4764803079) (lf 4764803079)) (lf 1990875) (lf 3227973) (lf 138552156323884)) (node (lf 103364831715482) (lf 2023655) (lf 112159850037264) (lf 1080981572004216918)) (node (lf 16040452267) (lf 16712130803) (lf 8265123213309972791320) (lf 5906235400)) (node (lf 1548349) (lf 17249050865) (lf 123151745286184) (lf 101162317971476))) (node (node (node (lf 1206988891270283277) (lf 97864320221234) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 2056411) (lf 3539291) (lf 1008906378532094006)) (node (lf 1564815) (lf 7449976939) (lf 8264843990133075312664) (lf 105015977410580)) (node (lf 12685090995) (lf 2056315) (lf 963856087935975452) (lf 91265370996748)) (node (lf 16980091037) (lf 3326221) (lf 963883575726948392) (lf 7785283604))) (node (node (node (lf 1243008891927830546) (lf 103359462277180) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 778331) (lf 3482023) (lf 13691846720)) (node (lf 15100813457) (lf 7584211051) (lf 83567179038744) (lf 7247855624)) (node (lf 35737953558553) (lf 68727329366077) (lf 1134992876326354972) (lf 101162317971468)) (node (lf 614467) (lf 3522847) (lf 100059853537324) (lf 846767996659007526))) (node (node (node (lf 101165808427158) (lf 7785349188) (lf 101165808427158) (lf 101165808427158)) (lf 876647) (lf 3416479) (lf 113263389507662)) (node (lf 90068884478223274941366282) (lf 1657395039200723024) (lf 112160387104792) (lf 97862440861704)) (node (lf 1531963) (lf 2023663) (lf 123151745122344) (lf 91265370996756)) (node (lf 128657491853515) (lf 3359035) (lf 131948912050220) (lf 828755795830571050)))) (node (node (node (node (lf 1188963496839159814) (lf 7305757427780161077298) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 103367511432038939215052822) (lf 3162439) (lf 981902372551442476)) (node (lf 1319067) (lf 16040911015) (lf 1080943082922639376) (lf 1117015866581385312)) (node (lf 1425552) (lf 16577880279) (lf 837755296490520604) (lf 7785349128)) (node (lf 33539064438813) (lf 1157563659344281824) (lf 13691846696) (lf 103359462211604))) (node (node (node (lf 13892722831) (lf 846777890921480248) (lf 13892722831) (lf 13892722831)) (lf 1794253) (lf 3473761) (lf 109963645550650)) (node (lf 2214830105) (lf 16040943787) (lf 83567179005976) (lf 105015709204536)) (node (lf 12617973938) (lf 16980599027) (lf 900822190524940316) (lf 93464394285068)) (node (lf 516151) (lf 3227925) (lf 1135024762163740712) (lf 6789167522324991524902))) (node (node (node (lf 3691192343) (lf 103359999246396) (lf 3691192343) (lf 3691192343)) (lf 1827035) (lf 3228021) (lf 117661435084864)) (node (lf 1368103) (lf 16175194347) (lf 963853888912719896) (lf 103358119706632)) (node (lf 66524279136281) (lf 140754468946108) (lf 9298122869240100470812) (lf 103359999082508)) (node (lf 178127595151426) (lf 3506473) (lf 1116992771199516716) (lf 91266713518118))) (node (node (node (lf 12349341849) (lf 7785513040) (lf 12349341849) (lf 12349341849)) (lf 106994141370981130044981282) (lf 3383707) (lf 136353133691000)) (node (lf 15704899755) (lf 8255348851) (lf 112163609051160) (lf 101159633616904)) (node (lf 67623924949035) (lf 2105473) (lf 100059853537320) (lf 846770192460890132)) (node (lf 100949364644900102929432590) (lf 3178813) (lf 113263120072748) (lf 846770193803214890)))) (node (node (node (node (lf 1006739467) (lf 846774594265645106) (lf 1006739467) (lf 1006739467)) (lf 53332287348761) (lf 3359063) (lf 1008926169741606956)) (node (lf 1826977) (lf 16175128777) (lf 112159850233872) (lf 8855446081551400173658)) (node (lf 1466419) (lf 16577650871) (lf 927827290380107804) (lf 101158828015628)) (node (lf 68723839311917) (lf 3350935) (lf 136352864600104) (lf 5369266196))) (node (node (node (lf 18143082815497) (lf 101162318069816) (lf 18143082815497) (lf 18143082815497)) (lf 2072801) (lf 3162467) (lf 1116994970222854202)) (node (lf 6509830169) (lf 1126030764498567338) (lf 981868287690604568) (lf 103361341284412)) (node (lf 101717107957927) (lf 16846315707) (lf 9150422815860589019164) (lf 891810587452260364)) (node (lf 1564847) (lf 3490073) (lf 1135030259721961512) (lf 801731997700866086))) (node (node (node (lf 14429905047) (lf 103361878360124) (lf 14429905047) (lf 14429905047)) (lf 70925010280529) (lf 3375481) (lf 138552156323904)) (node (lf 56628540137479) (lf 16040943823) (lf 1134990677302935576) (lf 7247921160)) (node (lf 66524279021593) (lf 2105595) (lf 95660598984744) (lf 7248314380)) (node (lf 127008023060679) (lf 3457327) (lf 927843783054671916) (lf 91267250618406))) (node (node (lf 6107389979) (lf 16242262246) (lf 684626310882066448) (lf 1117010368754810966)) (node (lf 59926403964941) (lf 1990835) (lf 1080973871933161496) (lf 101162854842376)) (node (lf 103916399583387) (lf 8658067521) (lf 1116992771199516712) (lf 846774590507466772)) (node (lf 1071978770998018190) (lf 3408193) (lf 136352864600108) (lf 93463857627178))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 93465736773674) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1513271053890756624) (lf 3547567) (lf 123158993305644)) (node (lf 33537050976269) (lf 7449927719) (lf 900805697044971536) (lf 963883583645859918)) (node (lf 11142328850567594819598) (lf 8121147479) (lf 1008918476918358040) (lf 5906137096)) (node (lf 9224227824150620029082) (lf 8657969217) (lf 13690732584) (lf 846777889042399252))) (node (node (node (lf 24740957921293) (lf 97864320057394) (lf 24740957921293) (lf 24740957921293)) (lf 1558297154224209946) (lf 3342681) (lf 109963377115190)) (node (lf 1237135) (lf 16644882632) (lf 6862891440528599253016) (lf 103360468844552)) (node (lf 16308953267) (lf 16712130745) (lf 85766202294300) (lf 7784792076)) (node (lf 12685107357) (lf 3178765) (lf 131955086458920) (lf 111058459639828))) (node (node (node (lf 3422724115) (lf 101162318233656) (lf 3422724115) (lf 3422724115)) (lf 2072733) (lf 3375473) (lf 8855419042361449857082)) (node (lf 10805813393) (lf 110016824881924623630630956) (lf 783709901133545496) (lf 103358119641096)) (node (lf 9076653868811560468630) (lf 2072701) (lf 1008892084880932892) (lf 101159633616908)) (node (lf 11806492703664705568800) (lf 3522845) (lf 112161863352364) (lf 846767993974652966))) (node (node (node (lf 48932092846101) (lf 7248412740) (lf 48932092846101) (lf 48932092846101)) (lf 843877) (lf 3219847) (lf 1080987063388209216)) (node (lf 31338833174537) (lf 1974385) (lf 837753097870065688) (lf 93464394285064)) (node (lf 136901614297241) (lf 2056439) (lf 13690568744) (lf 828753594659684372)) (node (lf 1663051) (lf 3424567) (lf 113254932676652) (lf 6936804527508742930474)))) (node (node (node (node (lf 4765048839) (lf 828760195219259442) (lf 4765048839) (lf 4765048839)) (lf 16242131158) (lf 3260741) (lf 1008919572671741996)) (node (lf 270351) (lf 1892551) (lf 963849490866176016) (lf 1117010369023246422)) (node (lf 16040452263) (lf 16712130791) (lf 8855446045267516456984) (lf 7248412680)) (node (lf 35738222026797) (lf 17249018097) (lf 131948912050216) (lf 101162854842388))) (node (node (node (lf 3154239495) (lf 97864320385074) (lf 3154239495) (lf 3154239495)) (lf 16846119115) (lf 3318163) (lf 1116992771199598646)) (node (lf 1826959) (lf 7315742795) (lf 9297861658262689251352) (lf 103360468844564)) (node (lf 1515699) (lf 8389615707) (lf 1008892084880769052) (lf 828755793682972684)) (node (lf 138551150198940) (lf 3457297) (lf 981897974504865832) (lf 7248478228))) (node (node (node (lf 151734215417874) (lf 103359999148092) (lf 151734215417874) (lf 151734215417874)) (lf 778327) (lf 3539313) (lf 136352864600128)) (node (lf 319523) (lf 7584211047) (lf 109961363685400) (lf 7784726536)) (node (lf 66524816023607) (lf 14020102025499227619388) (lf 1135017067730141212) (lf 101162854842380)) (node (lf 21743837250) (lf 3162407) (lf 109963377033260) (lf 91265371242534))) (node (node (node (lf 10738671766) (lf 7785513028) (lf 10738671766) (lf 10738671766)) (lf 942183) (lf 3506557) (lf 117661436018774)) (node (lf 90068884532266470469812234) (lf 1974511) (lf 1008889885857677336) (lf 97863783038984)) (node (lf 33539064487979) (lf 2023647) (lf 131948911886376) (lf 91266713174036)) (node (lf 128657491869899) (lf 3391803) (lf 136347495432236) (lf 828755797172748330)))) (node (node (node (node (lf 1188972292932182022) (lf 846774591849726002) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 16577650887) (lf 3359055) (lf 1008923970718318636)) (node (lf 1319063) (lf 16577781959) (lf 1134986279256391696) (lf 1135030265090900064)) (node (lf 1966254) (lf 16577880247) (lf 85766202261532) (lf 7785512968)) (node (lf 68723570860077) (lf 3162371) (lf 117661166649384) (lf 103359999082516))) (node (node (node (lf 13892968591) (lf 846777892263657528) (lf 13892968591) (lf 13892968591)) (lf 2072795) (lf 3490145) (lf 112162668806202)) (node (lf 4362346525) (lf 16846250187) (lf 109961363652632) (lf 122607895248952)) (node (lf 1499191) (lf 16980599019) (lf 918836589034422300) (lf 828760191729549324)) (node (lf 516143) (lf 3293461) (lf 1008926169741606952) (lf 6936741474914936373286))) (node (node (node (lf 5838675991) (lf 103361341423676) (lf 5838675991) (lf 5838675991)) (lf 1827031) (lf 3277173) (lf 123158993305664)) (node (lf 30239724216359) (lf 16175194343) (lf 1008889885857513496) (lf 4563566600)) (node (lf 35737953443865) (lf 1007735) (lf 8855446047466539712540) (lf 103361878130700)) (node (lf 1630279) (lf 3162411) (lf 102258876825644) (lf 91267250389030))) (node (node (node (lf 1269787) (lf 7785513048) (lf 1269787) (lf 1269787)) (lf 1925351) (lf 3408255) (lf 138552156946556)) (node (lf 15704998059) (lf 7852679219) (lf 963880281621315608) (lf 101160438923272)) (node (lf 94905178124558541550665754) (lf 8658067577) (lf 109963377033256) (lf 93463052107796)) (node (lf 131405532717255) (lf 3326269) (lf 117661166649388) (lf 846770194340085802)))) (node (node (node (node (lf 2885787659) (lf 909824986230325298) (lf 2885787659) (lf 2885787659)) (lf 66526426882073) (lf 3408215) (lf 1117015860944044076)) (node (lf 1269911) (lf 16711999689) (lf 1008918476381487120) (lf 9298167939321234718810)) (node (lf 11289920815357227327522) (lf 9150697582724241866934) (lf 963856087935942684) (lf 103358119706636)) (node (lf 68723839311901) (lf 3178761) (lf 138551887888424) (lf 5906137108))) (node (node (node (lf 44531361882121) (lf 101162854940728) (lf 44531361882121) (lf 44531361882121)) (lf 1843357) (lf 3244397) (lf 1135009369000771642)) (node (lf 4362346513) (lf 68726792478765) (lf 1008889885857480728) (lf 103361341546556)) (node (lf 7010591510958326464662) (lf 16846250203) (lf 9297996768450533867548) (lf 97862440861708)) (node (lf 11806208975238779568160) (lf 3375389) (lf 1117024657037197352) (lf 801731999043043366))) (node (node (node (lf 13745439023113) (lf 103361878523964) (lf 13745439023113) (lf 13745439023113)) (lf 12987084341976450662432) (lf 3424633) (lf 1008919572671742016)) (node (lf 88859811084653856798556166) (lf 16040943791) (lf 819738699360550936) (lf 7784792072)) (node (lf 11511308769138242404392) (lf 2105591) (lf 100059182366760) (lf 7785185292)) (node (lf 127008023109831) (lf 3522863) (lf 1008908577555300396) (lf 6789203553321033809962))) (node (node (lf 12550643867) (lf 7852630117) (lf 684626311150501904) (lf 1135024767264325718)) (node (lf 59927477723149) (lf 1675405039932162148) (lf 1117002668952191000) (lf 103358656905224)) (node (lf 138001394393259) (lf 8658034801) (lf 102258876825640) (lf 97861098684436)) (node (lf 62128917192783) (lf 3440961) (lf 138551887888428) (lf 93464394498090))))) (node (node (node (node (node (lf 1006706695) (lf 93465736839210) (lf 1006706695) (lf 1006706695)) (lf 1794263) (lf 3178821) (lf 131955086458924)) (node (lf 10478020867438799962132) (lf 6912794663) (lf 79167790317584) (lf 1117005970976735310)) (node (lf 11745452199) (lf 8121147447) (lf 1080976070956417048) (lf 7248314376)) (node (lf 9224227824150619963546) (lf 8657838145) (lf 113254932676648) (lf 101159633616916))) (node (node (node (lf 1206988890464952330) (lf 97862441107506) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1558312547588464666) (lf 3391835) (lf 112162400370742)) (node (lf 1564823) (lf 16644964552) (lf 702645109048705048) (lf 122607894986772)) (node (lf 16308986035) (lf 17249018041) (lf 109961632120860) (lf 828753594659684364)) (node (lf 16980091067) (lf 3244301) (lf 136353133035560) (lf 5906235412))) (node (node (node (lf 3422740499) (lf 101162855104568) (lf 3422740499) (lf 3422740499)) (lf 1135030266031079580) (lf 3408241) (lf 9298167921729048674362)) (node (lf 10805780625) (lf 13429734148749317144620) (lf 819738698689380376) (lf 4563501064)) (node (lf 1515577) (lf 68727732084845) (lf 1080949679992602652) (lf 101160438923276)) (node (lf 565315) (lf 3408159) (lf 1008901980485435436) (lf 846767994779959334))) (node (node (node (lf 48932092846089) (lf 7785283652) (lf 48932092846089) (lf 48932092846089)) (lf 876645) (lf 3375485) (lf 1135030259721961536)) (node (lf 162731479343142) (lf 13577380161132323242064) (lf 9297996766251510611992) (lf 846774590507466760)) (node (lf 16711622809) (lf 2056431) (lf 113254932512808) (lf 846767993437601812)) (node (lf 129206509478091) (lf 3473719) (lf 117653516058668) (lf 828755794488393770)))) (node (node (node (node (lf 22541666230281) (lf 828760195756130354) (lf 22541666230281) (lf 22541666230281)) (lf 1761367) (lf 3293509) (lf 1117005965339246636)) (node (lf 221199) (lf 1892519) (lf 981863889644093456) (lf 1008926176989413466)) (node (lf 8781505959233624260750) (lf 16712130775) (lf 9298167903037351002136) (lf 7785283592)) (node (lf 35738222026781) (lf 17249018081) (lf 136347495432232) (lf 103358656905236))) (node (node (node (lf 5301985295) (lf 846777889579302968) (lf 5301985295) (lf 5301985295)) (lf 14698504347) (lf 3408225) (lf 112163609296950)) (node (lf 8191210140627507527822) (lf 7315742763) (lf 83565836828696) (lf 1004403883919212594)) (node (lf 1548467) (lf 8389615675) (lf 1116978477548273692) (lf 93463052107788)) (node (lf 532543) (lf 3178773) (lf 1135020364117164072) (lf 7785349140))) (node (node (node (lf 151734483853330) (lf 103361341325372) (lf 151734483853330) (lf 151734483853330)) (lf 778319) (lf 3178869) (lf 138551887888448)) (node (lf 352291) (lf 7584211023) (lf 112160386940952) (lf 93461307097096)) (node (lf 31339772715033) (lf 14020102025499227553852) (lf 1008918477186793500) (lf 103358656905228)) (node (lf 178127595151426) (lf 3424553) (lf 112162400288812) (lf 91266713419814))) (node (node (node (lf 12349284502) (lf 7248478288) (lf 12349284502) (lf 12349284502)) (lf 942187) (lf 3539325) (lf 123158994157664)) (node (lf 129205167055019) (lf 2105585) (lf 1116976278525181976) (lf 97864319909896)) (node (lf 33539064422427) (lf 2023615) (lf 136347495268392) (lf 91267250044948)) (node (lf 1679562) (lf 3440955) (lf 138546787123244) (lf 828755797709619242)))) (node (node (node (node (lf 1188972293469052934) (lf 846774592386596914) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1108007568553853078) (lf 3211601) (lf 1117010363385823276)) (node (lf 1319055) (lf 15503777959) (lf 109960826814480) (lf 8855419057754612645974)) (node (lf 16107552912) (lf 16577781975) (lf 109961632088092) (lf 93461307097100)) (node (lf 68723570860061) (lf 3187075) (lf 123158724870184) (lf 103361341259796))) (node (node (node (lf 1187857) (lf 101160439021624) (lf 1187857) (lf 1187857)) (lf 1794205) (lf 3514795) (lf 1008908577555349562)) (node (lf 6509830173) (lf 16846250155) (lf 112160386908184) (lf 122607895478328)) (node (lf 31339772796967) (lf 16980598971) (lf 8264979100320919928860) (lf 846774590507466764)) (node (lf 1564859) (lf 3326229) (lf 1080983764853276712) (lf 765703202024013862))) (node (node (node (lf 12282175639) (lf 103361878294588) (lf 12282175639) (lf 12282175639)) (lf 1827023) (lf 3309941) (lf 131955086458944)) (node (lf 30239321546759) (lf 16175194319) (lf 1080947480969183256) (lf 5368872968)) (node (lf 66524816023593) (lf 1007727) (lf 9298167905236374257692) (lf 5369266188)) (node (lf 12027736550504384708614) (lf 3244331) (lf 109963645501484) (lf 91266713583654))) (node (node (lf 3959660571) (lf 1990887) (lf 3506559) (lf 1008923977697722454)) (node (lf 33538124898317) (lf 2023667) (lf 981894680130830360) (lf 101160975794184)) (node (lf 94905178124558541550600218) (lf 8658067569) (lf 1008906378532012072) (lf 93464394285076)) (node (lf 1071978770998051014) (lf 3350935) (lf 123158724870188) (lf 846770195682263082)))) (node (node (node (node (lf 5033271307) (lf 97861904138290) (lf 5033271307) (lf 5033271307)) (lf 66526963769369) (lf 3424599) (lf 1135030259721961516)) (node (lf 1269903) (lf 16712081609) (lf 1117004867438575632) (lf 9298240000213807661152)) (node (lf 11289920813158002606098) (lf 2039929) (lf 1008892084880736284) (lf 4563566604)) (node (lf 68723570745373) (lf 3211529) (lf 113263388508200) (lf 7248314388))) (node (node (node (lf 10035389081661512728588) (lf 909828285704781880) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 16980385949) (lf 3309933) (lf 1135017069743407162)) (node (lf 6509830161) (lf 62129722662957) (lf 1080947480969150488) (lf 1342275592)) (node (lf 9076653869361651925158) (lf 16846250171) (lf 109961632284700) (lf 97863783038988)) (node (lf 11806492703664705601592) (lf 3391773) (lf 1135039055815114792) (lf 6936804525309719674918))) (node (node (node (lf 18143619751945) (lf 108858899480644) (lf 18143619751945) (lf 18143619751945)) (lf 12987084341976450596896) (lf 3449251) (lf 1080981565829988416)) (node (lf 126456052433063) (lf 16040911055) (lf 900819991233216536) (lf 91267250044936)) (node (lf 11511308769138242289688) (lf 2105583) (lf 102258474057768) (lf 7248412684)) (node (lf 126457663258823) (lf 3162419) (lf 1116994970222805036) (lf 6936777505910978658346))) (node (node (lf 14698373275) (lf 7315693637) (lf 918817896531165200) (lf 1080987069293920352)) (node (lf 1433647) (lf 1675407238955417700) (lf 1135017067461705752) (lf 103359999082504)) (node (lf 102816351084699) (lf 8658034785) (lf 1080966172666970152) (lf 97862440861716)) (node (lf 53331750412305) (lf 3473729) (lf 113263388508204) (lf 93465736675370))))))
set_option maxRecDepth 524288 in
private def p13280 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x238644c81cc91bf0e24194438f871e0ca246ac38f10f9084602a83050421231e0fe84d09147130c16084be88df065c23746818df2018c3c5467b82a6014c18381388cef228c34844f989f21a0433b44f5918e19ec10f84f4918f086410d84fc9183087c3464645865e0cb432248b580fa069404548b385c600d40fd48b182ee0fb41fd43e983520fa223ac0c108e922b615b80f491430cb41a7489d80b6085a237c077065e11bc04443bf877e021a349c02707561042238c47103a50d5e1ab834e811f023c0e244738196098a220c69301120f0e1e18400877701dc0cb83ba87d301f446343c787561102081c2d102050eee1978176875b1a4c1a7842707f502fe0608472811f0eec034403f816e080401280bf07d210cc04783ad007d0efe1df83c688df0d3c1e2c3c508dd225604b80a500d9222602b814290ef0a3c070457b813e0102271c3f708d90fa605b83e889bb07640fd836b042d11de05a83850d2511d61c3869287d302fc1f4808888e70e1c349889b04911136201844c88e3001420343bb87761002235c2d1020911a6196822680e30294038439581220e52232c2d703f5118e14088d488bf030c036445983b2085a22ac3eb02e9112e0e38888889303444564443838e22820d7c1af11390bae0a982ea83e707f40f94437837615ea216c0fb11810cd619a8894885313742714405835e22d212fc0fb116107160d781c4820706d408140ed819e03b2075c0cf01d50926124825e83af07240eb4139836604e206ec0cd01b904160da8104820306d4080412181a2048208ec0d10239092e0d78876838306bc0e041bf835e06fa0dec1af037908961258224836310140d84403880a100a1eec40507b9024621b8090878710dc1e143f7886e10a21ddc43707750fd61fb83f487570fdc1d543a387ee0e8a1d4c42d075110ee225844887b7112c1ed43d188960f4220fc45f083d109e2358468884711ac21343ed88d60fb2139c47304e5106e239841a87d711cc1f543e388e60f8a210c44308a910662218422882f116420c43a788b20e9a1e5c46508410f262328416849b118c126400588c600121acc47506b10e5623b835884e711c41ac424d887609ca048c3c9012106c61e58090800b0e540024179836205e20bac1b102e905de0d88176844f092c1134211849a0842109c24d04250976124825c8aeb03042ba462d836e18b2131c25104c502fe05f88b290ff0e1c43f48dd85f60832440c1c711010a1e0e4828690f306dc43c410f8376043a0fbc25703ed07ee12b81fa827f06e409f41438372050a0a2c1b9028906260db8188830706dc0c14181836e060210bc255042d04f60dc813c828306e40a048858372221246dc045023e22ac02743c7878e024246cc04f11af22dc0e943cf88be0f3a1f2c45f07c9235617e88d383a6103c22b48d1808a0742467c10901e523361da84568c4b0a5c0f0457584920e1c12e44df8c4a137c25a814b0ae9137e0aa84de8c4b13a4312814f0b05232e14780e28c77021c1e2c4050789177e06085de8c5b0cdc0c1457b81de060a130c24904c10b5614782a485a70b54169827a8ae710c422ec45f08b9137626e857309660534258457382b2054c2b944dd82b605440ab84dc8a930a3c15044ef87be101a0e8c1c7009a22dc0e844e389de138a29dc57b0a9214ec0c6852e8bbf09241c3825d11361a4a2c7c2b904f515ee31d85ed031e177a0c2c1b7030913be2778155029615ea277c58f029e18b2035c09b015201aa271c4e309820524277411f81a2047a464c0c300d518ee0c981990c7522561c5889489bf137c0a484e881bf0a3c06f4187836e061a463c1b7066e061a462c2b901e9230e067801d01d9098e1c882628d03087410d86808e431c8403380630e351c863a480610e41230615780cf003a22c407688bf87aa0e9245ec6e10ee2018c3f5440f885a103a1dac42d076922ee17782ed06e122e60ad82fc916f10441dbc3f7076d111e14b80e286f311a4235844683870de40d780c10336070a45ac37b038122ce12483830402097a0e7c1c704fe073a458c01d111d22be13e834b059122b617a8045009a047c455c3df075d22a603380630f0d229e192832706e12296031804c87bf118c1ef48a38c0a0b0434a487380660102039c07310ca0a04439407384fa09fc433406f80de025403948a1839e227e0098899873e102243fc1af113110be1fc83d988e60f6220ac099015601021f4c42f077f11ac1df42eb843e21fa0f9c38304920b3c0f982eb07d21052199c335066609ea0fcc257006a07e244ec2490182226412f889b880210d621b8434913303040e24897836e0cfc44ac2d306e1224e022804e8c4f05540a78626850f0a1c00681d6873f11941cf4891855a20fa441c74911061faa1dcc41b08e60ee2447c03d004d223615682c683a7071c0e9488b855e03ec1634889839e0b24443c40b087b116421e43998732115417f48858636016c0a0488381f62112440c28103a521fe0d98053060e04e419183e308e6116a43ec25104c521ee3cc81310f1921e619f818283f30b8c0fc444580ae0584035441384ae07e21f4c47308890e5e1cb841287ab118c1ea439b87360fa21e6c46307990f5e22c83d6875b112c1d6446787d611cc2334693835e070a346c5090d26086c34641cd838e073243bc0c10381) (ReplayFast.packedGroup 6 0x1762240c19b031a190a16cc275054106ee0dd839105b20dc2055c311028102660558099037601040894459810a00a205ec0b9017a12021afc2af0591033e067801d00090d0634981d285c306ec170837085bf016422f407f80fe0d040c241dd85be07740fd435d86be0d7422c497382ce01ba19ec2d705110ce619c833d04f525c616b841292df00cc0fd496d820e03824b5c1d908c925a60dc831106e10c5e14c827a842f0c5c10b48ad82fa22b228bc275054912a628b800f0951259e17c82f706e11ad61028417882e102a235c02f08d51ace35a86b3015d2596186830b04f52226182821d064505960b2888892c70c3c22cc1d908b202940fd421380aa08741094961853a0cca49bc15910fd230606280408cb30c3c10b4647852a0dc230bc29b0665164614c83328a270644289457d8a2a16440cb857c8ab306442ac45858c8e2302196c31506590a5e18d893681c30a5c070457582aa178a269c5750c2e134a284c58512c2142432c496182ae056c275425d86fe0972284c1550a11181e2ff860503fa181a4afc3cf07f9254e2f189530a51246e0ec889c91a7173406a85c28b3f167c2b646538502234c180436785da0d9a2fcc12d0289113622683da8b3713ac10d865285cf160c2cd8159096909261c182e704910f162fc891b0bed0d9e1b38855078925562b084af02b215ba47cc0cf003a00240e38045050211c21b3c36706be04c41a948bf8a6e16922cfc8f90acd14de2d181fd0b3d097e12f88bf124513b629b84ec889b11344aa44b180c204dc258495d850207422d0c5a1043612da2c2c4b70b4e05642c2495b82ae05442e54293852603824acc1430851255e00081d0929f192c0aa84f291eb253c339485586be0dac19448058cf6074a31bc13711e913b631b8544816b02d427646378c6e064c2f446398c12087c26744ed8c7213b23afc75f10aa03dc4024953831e06642ec489b832618d221cc07908710f6e1c281c4820304e41ed810084c303041c38261113611d229bc9530a6e06342964955870a0ba23c2c0630f09254e0cc818f0bb90e8621083a08c5b03cc3164951812a0294020494f843e13ca4a6c5f7043e133205ac639017202d425546478c8e06440ce85368c8f191c0c785569297081c12343f3841209ea1f3c3f307750f6e1ed83e6929303041304947846608322a3c70b0a8e2102460c5450c6e065c3334533832214ca3d3c29103c107061c081c08cd309fc4604639818202dc05d84a68a8f01843d344f98cd2151c0cb863889eb13d427c463180aa014c31844ed89da02cc2a249458cae19540fe8650928709fc34643b98772122a159c2b301e5250602d834d0289119e04f818887e7119c19743e987d2157a144c2890545068e1f981a2927f048c0c243c585120a8216dc2df05b50d3617d827a865b04940a0414d829a10ea064c0c904c5021e1968079069a0f14043493d833a14b249dc1231109249602d8144877309644924069877201a2125c19d0495084e182821292730c1c0a98322926f016c0a146178c2e15d2202c0b5033a1012211c42307f523e60fe856a8af312fc2c6814b0af12266160865a8ceb0b0433a467b913200622d4c2c10b510d3e1c080b9069d07060e088f906450e5618380530729134e26a821909a5185e10f821d0c2915d626c861d0436185a1a7c67b069e0702125c5751136092a21dc307064510ce2f481fd0bc90b9e219843b05cd24d630585d90322178a1e6c3cd009d24ce2888931818a022a497c2f508c524b646281ee925716fc0cd858c92530bd40228120924f011408f444b920a101a127c27f089500460728010836b06d412748eb81f223aa01fc19f007d0bae1bf82ea924703ec4914437867e10da125c387049511960198464924b167c0ff85a29247007415780ea83d708a40f5489d86362272490c28905160dc2481c28f1205247e15881ec85b70b6c13d41af870e06ba48ec0c510e510e605b8086880710e4201887e823f0bd408f491b83fa17ca48cc41b08b524161ef80d1049a04841548904922f102c21e82c2922b03041c381c5113615d2489c0bb0ae70dfc12e85730645244634a82450a9d0e661cc840c921f09e410648ff91fe1042486c2b903d9141e0fe85069217095412988dc92130134466c8cd05fd040e01781028d0b07f434249078012110a47ec2f5008a074c2038411081a0f7c1db88fc89cb06740cb84e4875b0dec19683ac915709fc478457b808a0bd402688ab0241024e049857a91ab032c46a490582d603d2071c28f01c5240e08380e083bf0a340ef4901857207aa461c01f004d04ee15780fb1185038e09d80e291ff0edc02648fd88420484449819705fd110605a844091f7000c09048f9880611821f9c3df07e523de0cd853091eb011402688ab023d0f3600283ae81bb0f3406e48f3855e0b1a478c1d3110e0b1a460c0090d190046004806100211a360e9889900291a260a981590b95140e34686891182140a346c20f0d1a086410e8504849f093c0178090802f019c00b48ef803e00a245cc2fb02510bf617a804505fa047c1f083df076a113c45c804c85fb053c0a8804d119a0bf2476c01d005123ae0b682af118523a600581d691cf108417e43e385ea0bf2053c0a7013201b2108c21d04210d3e1f183f8865f0cbc1a748e580b201b2471c009002e)) (q (ReplayFast.packedGroup 6 0xdc08f88fb09be1b0a0c0c0ab022221dc0368011053e25441bc81ef019a077c325862309e6164c23986590cde19b443f821b07fa220c1e7816301ce03543174143856a0d0a08fc36d056a15cc18b410189e6086c33640f192ca0ca2066c1ef0046164a055c011053e0bbc176811101d205941bc80f103de254435080ab120625cc181830f09e619ac2c986230c5e008c31881008047192c4a78149023e18ba008c2ef02220b943f68951012621dc0368745026a0044098812d030224c40a2836506a6064c27780230fee1c0442787cb0f2e206447c885c8047227c07d87730f6a1fc43ef87f9019a002413f80450ce2008c17540118126254401b8143027a0d9418a812f02460d4c15489310022064c41a8701109e1f2c3cb885d01ca018414088048327064c29e8531032a152a008c731082e00443a782c381f21cba008c27f039e104420583a3087a0b0c0088193032a23da008c743113e1c740088728882f18f407d80fd0f6a1fc43718417001209fc05447318fce03f407c8730913f1b8c07d86c48fcf1d4407d87f28e8b044443b87ed006e10a40b486c38d861c9e41d874501f61f9a361c8830d861c9c3c587c30f67018c0e68009113d1c9e0e7841107461ecc07d87270d7e242a3d9c7b3117a242e00480128dc31fa43a380fb10851b0e37086f901f61b0a47fc4f511cf225c15248e191c2004a3f6c11101e20bbc07983690a2e09d40b283790fd9235e091813d026206123f6c1e3042a0782036c0c700d919ce0c280f08203035416881008b2b165c25a821b0b29196e18d805b028604b43f7463d8c7a03f407b87ec8c7b20d407d87e4828304bc0988140818318bc2c9866f0ce6188c06084f28c6b0a2c18e453d831a066c29e44ad894a12b2240c4810c6a065432d41938332067c0c9863c8f0b0e2c1a946bf8d7e1e12466c3031225232646481ac8b1312cc10d85888417082c123433f867e0cec215437d86fa0c8a1bbc2c106ed225e1468216836f06dc1b08369112d22ee1b288ba919304ac0c448bb85760c5245bc1890359229e0a1812b028922861c4854c89e313c43334897867609ea278c4f104361982328c1ff0ca1224e34686db00ca1c4235fc7210d7e01943644795845224323c2c7210d850c5618c831504f51d5615a836086670ccc1ce46f1919a013a277c71d0e9e1d5439b892709de220235bc38b0c2e0d4a359c07d127d1a3603380610f5919ee37f80610f29125e37887851065105e37180610ee50e761c4835284cb09fc20b81d2802b002400a40dd80c619ec0e64015802a1a341ce826501b90e4e19c86ae86df0dbc24b417d836e069c0be839309c91ac64af81bc86df17cc0ff85f686c70dbc1b183288d5f0ad40f646a7826e1122350c1b70da20d8233ac5fb0bea08642fb4071812e01c2271c161119111a62c781ee86ef01e41bb819f1142138c2344671912622dc44042918be219d4338406b80d60a422c8c06b0b210b8603582e08ae701ac4b3454d80d625a2272c06b12410dc603588ba866b01ac19a436d80d6229a1b4c06b112d0d860358370815f01ac057427780d6259c10640278006009a12bc0430106013a128c26f05fd02b613b82a2815300f422140a381760c142b9409b83c60a34150406b84a201ac35b80ad0152026c051890b0d4e1abc35986b109ca095614088d080d70db41288361065201ac054895904a20db41b0832905aa095412b862503c501ae128806a84a701142a6425182620da41b0825104aa026c051825304ae022c1a98247128e09e40f681ee8c8f018c0e841539102101c1ef804505ea249c140888112ba10340a988e68c7723fc0e6454f851a07822a6c8d7009d14fe01e83408a670bfc13788ae894f129c2a644e580c601943504475805e0b4423a41a980f201ec2a781a90c81129e299853e894b13942528191094d15662ac847181c22272076c2f504fa0d2c15782ff089e0f541ef80ec88570a7413d40c381860274045441380f2067423484050856019431d440580f211a4211840487bb000402642f987ba1182148c2910c8d08ae17c822b04190e56187832885d7071c23840c181aa0baa055c163015502f606080bc837709440dd41b383660e521a7c14b069d05361c0814c80db254403640338066104a23ac475085e0412174c37705d1098e131824685d30ba44504941806e046216ec2dd021d16462c888ba92770dfc21d4919911224641094925820e0452368c33b067e0c5a201c00f0da10e1e1c3840291f70c440a144038806252246bc8b7039904fe188813e8f4f09fc324c0fb11e10d6e1b2835b065102ae09180aa8c73058c49d43e7832e0f9a20bc4170405156618d89408a730c4446f44f989f2156429c819d0c9115660c785588b4f18e430243a58b4612dc10f85a6852b0a5418781e083b7076c1f94267843e12fa076c16d11f603b2075c01d004e0e941d583d5082203ac13381d280d3087402a806904250b5e16b87a686f300cc4b842e986f20ba2028c8d700a122c62b18497001e13323f7c31b12491d360ec896e8bb321242ec874c802f0024072801682cb0ae4079411f8622059206dc3df019a0bd4022824d000a036c08f469384ee0a9226ec03312a213720d8c1b300a606c2283c5050a0e140223bc18f08ee01dc458464381ca0c8a2ecc0fb0fdd1206240860b0322) (q (ReplayFast.packedGroup 6 0x1640a1802f018e016c0088111029a145c0388105123a11140ef89150b8e18742e880d50c1904160c585f7122a077c0ab853b024618b2038c05b00220414038414d829a016c0c586b6829b01640a1805b0022041410982d102ae245202cc143005e00440a6867500b2239a0a6c05b03161adc017801100b6062c0368143018e084c168821911ca05d206ac0d5029a0be423542d18a5e0674310414392e600ba082c02f00b6030e0c5806d8186117a017c47300b6062c008802f00da17bc35b85e080db004401785e905de0bb402d806d0a4a065c2ea85e109960a7c14d815b0bda06dc047c21f119901b6168802f80b6062c008802f00da04140478143082e245427681c1866e1e120a1c18b014504160ad80a385320cca047c24500db00bc02d801100e2016c0c5801100da056c0aa8149062e131c36886b280db00bc00885f700da00bc20b891480db00bc00885f705de0bb402d8011122a0e4c18785fd0d42028a017c05b03161adc008829f00b600bc1098105053e00440ad802f00b6084c1928075068604440e0806c805f004414f815b0606023c0178243028500be14d829f05de0bb402d8011005e187c0b48191063606dc2ee4143828602e40e28401086a182410f825c811f004414f815b011d0c0e1a18011053e056c14d82ef05da016c08884d5062e0c0c0db84d3063601b21a1c011053e056c176874d011f023c192c4fd12290c0e48a84d485a3004412185e2820b00440ad8914805f00440ad81110c3a171c26a808f070202e44b581c50c1a0fe4168802f07b2041406980d5052e1742036c87f07f20f64181821f00da1312181c5c90ba60354181431789b606442644213927a187a0e0c471024613b410f853a82eb14ac0ce861882b3024c045414387020dec310408f89fa0444008861d0b8e135430a808f070202e418281c507fa0fe420f845d07b2084c32181d508d61194306408f8c3a135430a83810172015404740a38322175a03ac4db033a128a038c5fd033a149a036c4d108ea131a02dc05b00da00440a1815880b7016c0638147002201b42b081430ade0d0c1fe845d08e615ac038893b02c21572038c0710add016e0368147002215840a1856f06860fe41ec835107d60ff422e8381014612bc0b4888901be15a4191805b06361fbc1aa83170236157c0ba807500ee24ca0a1c01100da0702038c21911ca15a2036c06d00e2050c03680a302220044172815b106a20bc13f81cf081610f4479888d0fca0594418414380da050c038c0c700e201020a1c29f00da028c008811112a221dc47d814311a61efa0a1c5e102aa1332036c06d02860c940a3811100220d4c06980e108ca0de21a9c3250286145c0b48951062a0d4a20bc01108e606aa0a1c14303c50d0e1c081be82870a6c17782ed064a028c08882e5006e038420a806d02d2050c32d885310b20d0c426414388e60444070801102d2134c10385590636016c18b83350286024c0f78931048d0de62fd85e10b8617cc1c0846b085e06fa192c473053e04440088163064a17842e185cd0bee105c2f943258532028c199853d064a0bb41c68379082a050a1c9c4cd0bee086c2fa4351802204441c9855a81bf004410f80de83830a7c2b140df88e615aa051c0a301be0704008815985da056403784ae82b300442b78561070205640df83fd07f211741ec83510ac50e4e06980e108d611942b34351802215bc2b08159070222242b481110ab611cc3a6856b0ace087c235893b01a60a5c2ae41c181be028c00881c100de056a0e0c0df0382028c037801108e606ac00884730b15077e4ad85ed0292174a0e0c0a30382044443b812f12a204f20e0c0a300de070412080df0382028c17683510e9a0a6c0f783930486077a1a8c01102b60a6c172803709fa078c4208839108a0d0e13281f103c1070608880df0146004403781c082b7056c2f6815509b1056e0ab815b09950c0e2e4846b0c1d077e088809303de05940ef41c18b8a178c30485cf0686133a0d5c94d0bf5037e051838d05da037c095c35b0a99037e23980a3025601bc06f412b871a0e5206fc11101be0a7c0518011025506662b084af02961572095c5630b8617dc2e685f5099a137c06a821b0f81028e03681ab08e602d40cc838b028e0044088854b02d20d9c09581b908e213f41a883610606028c0e089150c39152e008829f048217c20d5c1ab033114d61888590833301b429a82390022152c0b4812b0332051c088847109fa162a2a5c5770a95162e2f089150bed15de12185348a9706b429ec38d05da0c943504535833200442f8414386c215cc116814288e311c43f744fd802211cc26944f3899e180410d8604867318d419c837083330a6c0f18199018e239427941998222078c070829b02560a7c0b487ef022203840f0837902ca05a40498951123a229c1b288c88147134c2f485e70bda028c2654069899e178c3008609017201a2055c0ab09d2055c27e40cb819601020c6c18d033214d2298c4bd0b16052c2bb44f390e6078223ac0d508d5105e06a8474879f1c0c37e892f0dcd0d4e2fc8168869f09d4079434381aa0d3a0c4c1ad0246062218bc12302890bae35a81d283bf04bc45b41958e5a03e43a14181845e07b208fc57304f502ae0ad81550c9900460c080ab022221dc0368011053e10544a882ef05da) (ReplayFast.packedGroup 6 0x1414121823309560ddc285408780f60904282407b807e01ec04380b702aa199405b81550cce01940338200816f19fc34082c10d05021e46f830d054501ee01f807b016e021c06e81550cc9037612185550d3e08cc34d84050cc902de03d82410d2101ee01f807b0a7202dc0aa814f0c5502de14e807b04821a041a28333046a24440c581a70d1e190432a81a9066211dc1c280fb088101ee03d80878cee224c33b868080f7215418f803f048601ec1078233044210641e5840d08a2258c04381550cce19742a2866305820b3c0cf82e8810f021c42488811075021e16082bf0602074c41e407b807e0234160807b02aa199a03dc243011a0b042ab80b304661a7427883db080207bc1fb81e500f100fe03d811b037e070c0d784c10642099c26183a505820e0c38a8243046621b425084bb016e00fc0cf80dd010d070e03d81af00f606fc08d826709860b0437c883b11c615243e141bf80f6046c133821f037e019c03281af040217020dfc11b043e01ec133832d035f09041d2411b80f612f41d282410b7216ec160808d91261a0203dc1af047e01ec04684b5035e08fc03d808d0b2a0c3c46f82b30b3901ee25f821b0b620c3c46f85bf0af216344958639040e22140e1857f0c8a16dc08d83f900f61152046c08d064a237a046c08d0b5206bc16384b6811b08fc0df82d109860b040f1820303aa12e40f981fd059e023412442d1837e08fc0d780bb0436019c03286d706ce13742d9820185821b6a0dfc23f035e06fc10084c3007e090c25042018402019c03286d6847f08fc2d142c780ca019c36d423f835e16e411f82410b7508fe1608893097906be0d7823f096a02ec2ca8599061e0e0c46f859d0b06096e0cd8318847f06bc2cb41bf86ae12420d7c941037e078c2d2823f061e0d4c46f81ae837f0b1c1ab81bf097e080c25c81fd0dea20dc06e87888407247425082410466130c1bb84ba837f0d5c05d821b037e018c37a86f3039a10241e486bf0406090c1b38241046614842df85b7080a1632101c25b03e2137448e82030a3a09040428589063216ca0dfc21b01761e2412d833704860d8c1b385b10a420b4411985bf0b6e067c21c858d078606fa1b3c363048607f42d5851b05a208cc2d785ad0582067c1d68586866f13742d88241066e16ca1abc49308f602ec10d848d061e090c46f823309061254247819f05820eb424442c7928216e416385a286ab21544b7435383b214dc42142c7863e0b1c37982430df6147c119865306ee16d2163c4bd00c612440f189510d7e22a41638765119625b418888bd028203dc24b42c7858e00521a8c84105ca07c41328838868707640f1433b83fa078c0ec84d0866f0b043c5432d865a1702133c2670b790ace16088928217042c159432d85821a02192c30f048208fa18cc87f07f6109c160835708990b7601882dc85b70b6c01942c781fe044a0d7c5a90b4904562cd81af058e141a089c11502250c5e46281f8862b251c0f5430383de08b611686ae85f308ac1b842e7824606dc1b2831501de119c16e42d1861e0d9c1c4896106c10b1e10d86850d150b162b9842a822b004408a4225855209ea03cc07904490ad60a7862885630dac45d425d8d12053c2e941eb83d608a4487425385620ad41b682d881d71d1c41b80eb0fd1092e158875482030404337423f8b42168a11dc96511bd066626785750ac906060c08198842717ac26b81550ad9077e13a82a283830bec4a341b590da1e7c3e7882300ca1a9a0cec32d0855063e283894502aa22fa0c1c31906360c540f381e0830300bc2e5814f099505d63ca81ee80e30674319405980b201c20b7c2db03f5056e425875101d61fca055c0ab05cd055e118820c829b021412940b9867602e20a5c2af0f4d05260a481ff0d0e087c280414988fe087c24f41438936194432a41118772168a082c6050932178c2ff81ff070d040e0ad895481e321d441482550f59037e11b820c81ab06040f740c783de08cc0f640758c4e01d2061c8870589022e0458891108901660aa84a500b102e60938182811720e43a48845107e09fc16383c7118501f61c680f080eb13ac0a484e080e301d4038405982aa016427340758afa06740c7858080e3148c289851480db09e415b863506c1016e0c7863e80b3063c256405789aa132c26d824b0945015603a84ca805f05540a484c68023004402d818b005e158402c8055018e15c402b807080ab0044017856100b6062c257807d0ae201c4008802f0ac201f42b8823f0ad601640dc8055126e14d42b74055805e004403e8571047e15ac2b080b900b210041fc843507b20d4403680550ad20a5c0b1856f01be097203ec011005e158402d818b033a0644288855f018a01f40454059805e004402d856100b2031c2b8818b00e2016c0618058818f031c0ce81910a2222d42af4059805e004402c80d5047615c206ac011005e158402d819d047a1442038c511031e07042af406d80220444017855b00b624742b38103036a03a40b783e880b30044017856b0aba12bc2b0814b0ac6245406f829f0add00be2398059002201c406a85e9005e016c0c585ed06fe031c0368525028610c422e84450209050e05b825c80af015c27141058bda077c21d85ca81ab004402c85e9005e031c03885ed043223942f340718022016414f85e080b3)))) (q (q (ReplayFast.packedGroup 6 0x19e26a88c709ad01960cc806192a2079c0ce4059895e15bc08189188083008c020805907260a8c146814f042d01660f180610082008c02c84f310aa0d6c1878209040e076446f842b03d2252c15d811902260424460405980c221541ad831f0082008c0f78241048608cc0f28059038204cc0d68119022605f405a817b12a2240c46b8181032a06a4032861f0bd2186c202852c80cb086c03c852b0c26104c2f34059848621541ad829d00460c3c10481d9065210ac2c783730232044c0be80b7016a00dc04980ff030e034c0358213010e019c03286d30dae0164219408789aa015419d815a80d703ac2cf80e707a20ffc0e284330bd5018604d80418046026417782ed008206ac14d857304f606ac0f184d30b4e07bc10a824a80830a7c1ca83928047018448180870082008c44180bf119604bc0c5831106b6215446f809d01be19dc2ef819e80c3021c18f8041004602ac035812f027e037c04680610e0a1b6438981530dd5018603087cd0f3a12c44104061831609fc0e98411073601842ef853080c3057c0ae80610ed604dc3bf408d811e039438286d90e260234375408f8f9a1dac3ec87bd011b09fc17e406b811a01ac04788591126130c0cd84b2811f023c45140ab908a20e413f874901fa074c419840d025e108442383e31015023e35f80fd0cf5021e020811a80d701ac04380fd0e2203943eb40878dfe03943e4406b8d920394395403585c600d2020c06b071a0bb4020812b11950106035802300820a7c05580ad011e039404384b4815701f413c8299053e163c06640878e421a3403080fb0eed01ae011809905de0bb40358903051e232c16a8877015a078c043862503f202ac28480c183ce047a055c8410e92211401e835080d7008c03580ab008101ae011804100d6023c05680e5001202fc09780c101ba037e434889301e1037607d88030ffa00f44a140c18eb21afc47140bf817e030440380f710b1030607e80fb0fe902fe399876101f21d4a056c7110d9203ec372408f8f6e1f5c07d872a80d7008c020829b05da0bbc08984290a120b9c496404185ca026437b87c110821d244228839001200f407e80fb039e09fc05482eb10661fac206812f115a1084423880b06e2023c1f14035806a043a011c0410046026417782ed00d60a3c46582d5120621dc0f180870c4a15cc0fc827b0496060c281408785aa221418d891b025e0dc405d83030a1101ae01182ed05de0264020806b09ea0a6c2b9827b010e08ac18a82ba810f13d414d84690a0501ae0118099008201ac14b82ed010e145c15288ff014a077408780c70181021e17682ef0ae6004414d81e3068609ec10a8371066a0da418188b912960e9404084290bb21b8406e8727029219c424e84030a0901ae04c806b054a01d40f1407b84f20c4c0db80f480eb0bb4177857304f6085415b837080d70bbc04c829b051a13941a788b3060623d4337404180460e34194829f06160c3c4a38100807f0d84035831c8047046c03a808710aa0694020813302260464011803f03be03d409184de807f0a740f7858f024e2312011c03f0082008c020807502662154046807b053a0bec056827b05b603bc0c78129052e037c0c980bf0b35021e0208075051e0a8c43b810d1206021c465808d063e0d6c099812504f6046415d8115015b08a418a874d03d101d603a812f0312010403d803f124a04fc26f8119006e04fc18f829d03de163c46282f1061605ac194817506ba02b40bf81a7035e118c37786df0c6e1b720d7c6d50dd215ec38441a781ca069c13f846308861dbc000c0010c75069e3dd87690af61f420bfc17f0369062603a835b10aa05f60d2809d91960c444508141048602740c44075825e00fc0be8925027e01d4020417d82fa21540d2c113023200c4087417f88c61f6c072871482fb232c1888141029f254408c4115826609e44a38243041e088c2128419076e0e8c20681cd016e046446580370246064c37e878f07ba004a043c06700ca021c35f40ad8436055415a4041815a02ec099804100f6045415381df05460d6c046896501ea03cc170817f06e6046449880b509d213ec12d84fe822b026c05680bb120604cc03d829d05f60d342c782fb0226046407782db11720a5c4a38114816f044c16e8118815b0104097814f015a0b6405b82a0815b0104097814f02fa069c097831f0082053c0ef80f502d602b40ca81a504fe0a444a381d3041e103420c8222834f0104097814f02fa0c7c0ca81130352069c07a41a9863e05ac077842b05e2069413f84630f1a234440741a5907a1e1c2bd8808832b2124406892f1075053e39385d901ba09543c5877101f61c6a06ec80d0fba03ec39a40bb8c7a06543a5408d873a0d9446f404180820b6406e82a080831afc04680fb117a03f424b807b043605f405d81df0546053c4678897012a010408c40bb80f61afc04680fd092e03ec45e817d043602ec0d480f50856069410581ef046608240f280790582197c2a884130d2d01e62a986990cc201e4211887e83531afc04680fd092e03ec45e817d034f044c08c810901de23040d6419f9132195a0bec1a711be08ec08c88c50616077c16d829503c5053e33e82c10cf101ee03d811b81360a9a06ec6bf011a03f407d8497117a02de0be80f4810f1b3c07b86d280f7021c03d850f0a1a) (ReplayFast.packedGroup 6 0xeac0908003008e009c0248029007200ec1df4015802e04c4096802f015a1dec48187670f1e1b4c38e810b016203d4079816b01fe1e4c17a81c701a209f401e81cf002a101c1ef811d01b2093415e805481631aac13a82b706da02be1528025054102b607e871f01fa005c09680ad05ea1c62056c01701570d2c02ac27d05fe015422b402f826200bc07c80fd0e2d025602282f5121100ae13f89570885005e056876f0f421ebc36e87b104fe1c940e984110746005c3c6802b01fa02c2015c0ad0ede1b743d787a10f6209fc0e984110746005c43d80ad0ede1b743d787a10f6209fc39281d308220e8c00b878d025a027404a87790756101c0e3802b04d609bc4828003111e1eaa015c0ad0ede1b743d787a10f6209fc39281d308220e8c00b878d025a027404a87790756101c1ef80ab049e2504461802700561e940cb82b902ca08a409081ed05e222cc146858e815b02bc00740958f621e8413f872501f6025405840ab81561de439287b1055e1e8417287a681571e8405587b10dba1eac48187250ede00f433440ab8f421ec436e80b50f1a03943b782e504fe02ac05640b58f561ec436e801105ca1c94098803d0f3203f405a877908f21e84096827f0a7e22ac0e7809d000609ac137844a816b1c943d881310f3203f417282af11561e82057c113015e041c3bc80e3013a05b4058c1310f3102be08981070ef21c9436e87b1085a1eaa056c9030ef102ae15786490e4902960318906810302043cf409583a60254205409d813a003a000c00111c1027641287830262206c3a08085105a1bbc13f882b012f018c0284095803a0f5c1d3843d027600a40cb835e811f23b41e3835e804b0044012408d85ea0114378408b818a0562040c0850eb501f61388269059101e6157806a806b0c5c01a404190f20102035c27d0592221c440406592c20e72030c281073101661b682a6808302e413d403f8742004a012c025007e08dc05381e305be016201fc0250082078c10a80a7007e0a6c1f981ef05de092a020c025007e07bc053831504560bdc1b8403f804a032401f8207048e185c04c8371042a078a01fc025053605840648167014e078c020838b0c2e0bb401f404184160ce41234025853e078c0128243047a091403081db02620a7c0b4891b0102051c09684710fde10dc069804100f204440a180e7017a1ac2030c23702d206e402cc2d705de09da012c131053e05a40dc81e3004a07bc0c1805912360c0c1b84059804a078c14f816903de060c0dc82f8804b04b414f8169037204d40f182e5028e01ac103831b08e2076c32d8437066a252c069806504c609640dd84ef01620cac15b807d011600bc0308059039a039c208840907a60f441db83c907ee0ffc12b8205044e06f4012854280fb182c29485e3080a180a035c54f03d608ac035897103f201f404f867280f320543c9807910ad022e398875e810f0b0c3ad407d8562051405289710a9d01ee3ff801d0eb501e6338884a807f15cc01f407581f203b2038c2cb059a0932032c06512a501ae0fc80e100d501be3c780630df901b619f818480d70a4c0fb405b894e016c038816b032e129a02dc05b0c9d01a601e884a806b22cc223803480cf18442f281910bb501960c6889b0a81018628c8025091501663f880fb109d01062408934806709fc48b81ce806309fc06181d280470abc455400f801e00cc01182390be1003e02080330046078c037811303aa0a34081803102320b9411c8499099e159400786f30df201a44558209044900ce019802311aa046403e8279071e0c3c0ab4041853e008c46a81188067008c089803300620462019c02302260264019839105da21f404b804105aa0a9408788ad09c90106011839110fa025c04a82ed022600cc0208059021e232c0a088bb063607aa02cc1e3006604bc14d8023072221f404a82ed02260264083813d023e01d403640418472008a019c06f0066008c08980318062032a019c1190132008c1c88231047221f404a813311ba225c15281e300ea142405d402f8ee61c7407d8796804701bc0178023054e0104019806100b20d52030c02f0046010401981171166016614682a280470104011802f002222c4388801111621bdc172870504fe040c03e82a911e1015e21f8055881e073a019c055004600cc008854700460f1202ac023099900ce458836f0e1500be011804103c60a3402c82a100aa215401785470d7e046401b8033022603fc02b80650301015e37b88451072097c13f81d306821fac2038003118a163c1ef816b024e0bc4090880a805f078c14680590542008c02a88550082026425784cf00f6090c0f783890232132c02b8061005d01560f1828d00b20a84020802301320a5446f832906e6046408980370126254407f8031015e02c406280550a8e181c0638175016e034c0358213086605542cf405589aa019c265805504c101660f1828d03aa010404c802305de0bb414f807903b201ec2a380870ade15ac2b4837f00b1021e0f882e502061bdc4228839001e099203dc4cf018207ba03cc29f05da0bbc00881e3051a010401181e100f601e42b584af090e159c0ff854680f7004404c831b06e2040c181810480f30044172802300f21afc12e86f7108a20e4007814b01161fac03d858e80f3135426c847d09a2131c0ff81511081)) (q (ReplayFast.packedGroup 6 0x4b4040875b003200e448188610f9e072c00f8009079900663ff816d005203dc0434015802e00140018007050223f2006c007002e0bd4002834b002a000c0038011002e09f4002834b005e09f43ac834b0019005e00b886b0006004400c8017000a001c0008131025a018c022875d010a03f402583af07660f541d388eb100200e44778862803321b400bc0030022001c0228017009221d200bc003000e0044002827f008a23640e8808500c61d8a002c0110006001c0228131000a2174428827f0c8e216a002c1310006001c00880170036001417a8045003a213446d804f00c60ec41cf8069003100760988003000e004400d8005003a009a00cc135003100760988003000e004400b801b000a0074022803d009a11241d88135073e006600c801301ae232c3e2401d8262000c003801100360014031884c8037004400380030262213c0e386bb0d7a011c17a80451102257446c840700be0174231801507be0dd40198928802f04c40018011002e018c3a940178262000c00382550e9d001612a800500c61ae2002c2f5002a22042318349068e101c20883b70009004600180070262051c00b80110e061a9435180470dfa007407486c5038e0bd40228055039e257446c8349068e101c20680b301060f7c210892712520f8c02983bb060e0fbc1f883ed07ca02441ac813900360aac06d401d8262004437e80170e06000c00382f5038e011c35186a5008a03440a386e3055e22044ae88d9080e103420580b307aa0f7c1268421087a249c49482ff07c6014c0b981710692007404480cf1116248c01680710365007618483c1077a0f941398285027100460088017800e000c09887150e021c1c33880850d950046003800300220bd413e834b002a003436340118006001c02286cd010a1c2413f88d8801b02140464007825a001c09886e70022027400b86e8800f00340018011025a027400081311022001c0428738801b000c096809d002209f409881d3081a1064010800d003a0a3440b806304460c7c057401d84fa074c203839710260a1c47487b904da118c18f81e305a90036096809d002209f40e984070042102c21e840d08420e5c1a5801504da0074474800d0e750076096809d00220d2c329831f04fa074c2068421051a0a84172801c804304b40988021004a1cdc09681310006008400880630056009401e8814804b083c096809d002200041a58653002a0864178820d046208d434a4021825a000c0108025010a1cf2012c12d0262205a010c003002204b404e8131028e205c13e88d9008601440e9841107ea0d2c3298015060a084413782f3083a106c1f6845b06fa0c8c018838101f205e40d04011825a20a40968823025a02741408003025a1bb40988011012d005e1a58061002d001e1a5827d0e7203f404780250fc200e440e40058ce2095405983df125201dc493804501a2071c452803502ee01ac0038021000900d61f7845d127100ce03b832f08de0f9c23680cf000e0242017c063012900a60d18928804b03f4156801f115e0f1c22c401d84a200ca008c819010a1cfa006c0fd00390006008828d004a0a940b18001001a14f40ba803502250036098824300220a3401282a50002028c0b3831f000604b40a3804100190096012800180220a340018131025a0a84151831f02c601942238119006e022c0f78093000201b401788c5005100be46a84f90b0a064c0fe832703de105412982c503ea019a000c057079e011c000884d10221f1403783e3001200fa000c46300020bd40318816805301cc014803b00b200bc1e7884b014a1f1a02cc7d510ce1ecc387402f869600bc32987fa80771c3443280a50fa500be1a580f900ea01e440f402990e2200c413886f00ea214a011c03b0ea500460968131000600a4017801103c61a4c16981e3054a0a2c349802302d222744a34023814e22541b881ef03f608b2008c14702ce0044051829f063e090c006c1ef118a0b9402d800d00fa213442c80bf004500463688184801b004402d83cf001a018c27f84e90466101427b402f8132046401781e306060a2402c402f805e25ba03ec7e30ffa1ccc0a687f480d706c4230893880c31b0407e86ec80af0274381885110b60114024c0630c75011e13e8281109d00ee3b1834b0ec100a604f802904f203540fd802f83c60cf2014c0a103de08bc04f816f123e0c0c1b680d504ea0a940128252804f1d5c042884a803b0d2c13e8532802f0154137806a802b0184440400d89521212001c003002e04b43c082f50f3e003418f8462801b000c00a87a3003a0b543b6800d054a0a0c3d6879f002e0a04096878105ea1ea439181d308c6101c1cb81d7043a02a436d4015803a005c001812d0f020bd41468015054900760128017000604b43c082f50136005618f84630f3d000e00a8029002e02ac00140158e3e1b54014801700060d2c00a827d025a00bc3cd803d003a0bfc227845708a60ea421e802700fa0b2413589048073240403f88c4805f04b43be4029802e000c1a5801504fa04b413782f50592015c3be401d8efa03b43ba400382621e3c098871d00061dcc3698017002a007413e8028800704c438e86d3002e005413e80030f1e23143c8801f005314fc3c94003826205ac3c781310e3a1b4c00b812d0ef60bd435486ad002a073c203841107be) (q (ReplayFast.packedGroup 2 0x640008085032e24a41f083b5114a008a000c015001a005c0018011000e0114000885f10d2018c4528449076204d41cf84470eb61f3c0048865007a004a000c0110016072400a800d0006001c02280d1000204c409683cd0eb601ec00f803910c1006600a800d002e00140018011000e011406880010262) (ReplayFast.packedGroup 0 0x3c0988003000e01140088005002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13280 : (runProg 6 (evenMask 217) (s13280,get4 s13280 0) p13280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u105 := (R (R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108) u122 122)
  have u110 := (R (R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108) u122 122)
  have u46 := (R u110 Z2348 110)
  have u41 := (R u105 Z2083 105)
  have good : Claims4 f s13280 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7452 u98 98) u122 122),(R u1 Z9 1),(R u1 Z9 1)⟩,Z2050,Z3618,(R (R Z5384 u38 38) u86 86)⟩,⟨Z671,(R u49 Z2549 49),Z4747,(R Z5784 u36 36)⟩,⟨(R Z1151 u24 24),(R (R Z2991 u26 26) u42 42),(R Z5021 u38 38),(R (R Z6837 u68 68) u118 118)⟩,⟨Z1494,(R u63 Z3271 63),(R Z5257 u84 84),(R (R Z7105 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7592 u98 98) u108 108),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z2263 u36 36) u42 42),Z3726,(R Z5417 u86 86)⟩,⟨(R u79 Z749 79),(R u116 (R (R Z2695 u84 84) u114 114) 116),(R Z4904 u84 84),(R Z5984 u68 68)⟩,⟨(R Z1260 u26 26),Z3087,(R Z5070 u84 84),(R (R (R Z6896 u70 70) u74 74) u108 108)⟩,⟨(R Z1523 u26 26),Z3355,(R (R Z5279 u38 38) u84 84),(R (R (R Z7136 u74 74) u98 98) u122 122)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R Z7668 u104 104) u108 108),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,(R u110 (R u106 Z2391 106) 110),Z3817,(R Z5676 u38 38)⟩,⟨(R u15 Z768 15),Z2768,(R Z4935 u84 84),(R (R Z6718 u68 68) u70 70)⟩,⟨Z1390,(R u127 Z3166 127),(R (R Z5139 u38 38) u96 96),(R (R Z6970 u70 70) u122 122)⟩,⟨Z1629,Z3454,(R Z5312 u84 84),(R Z7338 u108 108)⟩⟩,⟨⟨⟨Z579,(R (R Z7746 u98 98) u118 118),Z579,Z579⟩,Z2479,Z3864,(R Z5742 u96 96)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u127 Z2850 127),(R Z4982 u38 38),(R Z6781 u68 68)⟩,⟨(R u90 Z1423 90),(R u127 Z3251 127),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R (R Z7029 u70 70) u108 108) u118 118)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3560,(R (R (R Z5363 u36 36) u86 86) u96 96),(R Z7413 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7568 u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u106 (R u105 Z2112 105) 106),Z3633,(R (R Z5388 u38 38) u86 86)⟩,⟨(R Z695 u46 46),(R u116 (R u113 Z2621 113) 116),(R (R Z4773 u84 84) u96 96),(R Z5803 u38 38)⟩,⟨(R u88 Z1158 88),(R u63 Z3036 63),(R Z5027 u38 38),(R (R (R Z6847 u68 68) u98 98) u122 122)⟩,⟨Z1499,(R u127 Z3291 127),(R (R Z5262 u84 84) u96 96),(R (R Z7111 u74 74) u104 104)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z7625 u108 108) u118 118),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R u110 (R u105 Z2326 105) 110),Z3739,(R Z5602 u96 96)⟩,⟨(R u79 Z753 79),Z2700,(R Z4911 u36 36),(R Z6125 u74 74)⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z3120 u108 108) u122 122),(R (R Z5079 u38 38) u86 86),(R Z6921 u70 70)⟩,⟨Z1536,Z3378,(R (R Z5284 u38 38) u84 84),(R (R (R Z7156 u74 74) u104 104) u118 118)⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z7687 u118 118) u122 122),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u63 (R u15 Z2411 15) 63),Z3829,Z5706⟩,⟨(R u79 Z791 79),(R Z2778 u38 38),(R Z4940 u86 86),(R (R (R Z6726 u68 68) u70 70) u108 108)⟩,⟨Z1399,Z3188,(R Z5146 u96 96),(R (R Z6977 u70 70) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3465,(R Z5325 u86 86),(R Z7348 u108 108)⟩⟩,⟨⟨⟨Z590,(R (R (R Z7761 u98 98) u108 108) u118 118),Z590,Z590⟩,(R u49 Z2512 49),Z3874,(R Z5751 u96 96)⟩,⟨Z1023,(R (R Z2881 u24 24) u52 52),(R (R Z5002 u36 36) u96 96),(R (R Z6808 u68 68) u98 98)⟩,⟨(R (R Z1445 u84 84) u96 96),(R u127 Z3255 127),(R (R Z5202 u84 84) u86 86),(R (R Z7058 u74 74) u98 98)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3587,(R (R Z5369 u86 86) u96 96),(R Z7427 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R Z7578 u98 98),(R Z162 u2 2),(R Z162 u2 2)⟩,(R Z2212 u41 41),Z3641,(R Z5396 u86 86)⟩,⟨(R u15 Z741 15),(R u113 Z2632 113),(R Z4780 u84 84),(R Z5811 u38 38)⟩,⟨(R u88 Z1218 88),(R u127 Z3051 127),(R (R Z5057 u84 84) u86 86),(R (R (R Z6876 u68 68) u108 108) u118 118)⟩,⟨Z1504,(R u127 Z3298 127),(R (R Z5267 u84 84) u96 96),(R Z7120 u74 74)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z7635,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u110 (R u106 Z2375 106) 110),Z3760,(R Z5611 u36 36)⟩,⟨Z758,(R u113 Z2738 113),(R Z4924 u84 84),(R Z6456 u98 98)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u63 Z3140 63),(R Z5127 u96 96),(R (R Z6939 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3413,(R Z5300 u84 84),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩⟩,⟨⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R (R Z7696 u98 98) u122 122),(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,(R u127 (R u79 Z2437 79) 127),Z3843,(R (R Z5717 u38 38) u96 96)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 Z2826 63),(R Z4944 u86 86),(R (R Z6736 u68 68) u74 74)⟩,⟨Z1403,(R u110 Z3213 110),Z5180,(R (R Z6985 u70 70) u104 104)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),Z3512,(R Z5348 u86 86),(R (R Z7361 u98 98) u122 122)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u108 108),(R (R (R Z7826 u104 104) u108 108) u122 122),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,(R u49 Z2519 49),Z3880,(R (R Z5758 u36 36) u38 38)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2912,(R Z5011 u96 96),(R Z6818 u68 68)⟩,⟨Z1464,(R u127 Z3263 127),(R (R Z5207 u84 84) u86 86),(R Z7070 u74 74)⟩,⟨Z1977,Z3595,(R (R (R Z5373 u36 36) u38 38) u86 86),(R Z7434 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z167 u2 2) u36 36),(R Z7586 u118 118),(R (R Z167 u2 2) u36 36),(R (R Z167 u2 2) u36 36)⟩,Z2248,Z3691,(R Z5407 u86 86)⟩,⟨(R u79 Z745 79),(R u116 Z2678 116),(R (R Z4790 u38 38) u86 86),Z5856⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R u127 Z3062 127),(R (R Z5064 u38 38) u84 84),(R (R Z6888 u70 70) u74 74)⟩,⟨Z1514,Z3324,(R (R Z5274 u36 36) u84 84),(R (R Z7127 u74 74) u122 122)⟩⟩,⟨⟨⟨Z354,(R (R Z7647 u98 98) u108 108),Z354,Z354⟩,(R u110 (R u106 Z2385 106) 110),Z3764,(R Z5660 u96 96)⟩,⟨(R u15 Z764 15),(R u113 Z2745 113),(R Z4929 u84 84),(R Z6515 u108 108)⟩,⟨Z1366,(R u127 Z3162 127),Z5135,(R (R Z6961 u70 70) u98 98)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3432,(R Z5307 u84 84),Z7321⟩⟩,⟨⟨⟨(R u79 Z545 79),(R (R Z7725 u108 108) u118 118),(R u79 Z545 79),(R u79 Z545 79)⟩,Z2454,Z3854,(R (R Z5723 u38 38) u96 96)⟩,⟨Z926,(R u127 Z2841 127),(R Z4950 u86 86),(R (R (R Z6743 u68 68) u74 74) u108 108)⟩,⟨Z1413,(R u63 Z3247 63),Z5191,(R (R (R Z6996 u70 70) u98 98) u108 108)⟩,⟨Z1796,Z3536,(R (R Z5354 u38 38) u86 86),(R (R Z7391 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),(R u113 Z2534 113),(R Z3987 u86 86),(R Z5776 u36 36)⟩,⟨Z1085,(R u113 (R u105 Z2955 105) 113),(R Z5017 u36 36),(R (R Z6827 u68 68) u118 118)⟩,⟨Z1473,(R u63 Z3267 63),(R Z5244 u84 84),(R (R Z7081 u74 74) u122 122)⟩,⟨(R Z2027 u104 104),Z3614,(R (R Z5379 u36 36) u86 86),(R Z7443 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7469 u104 104) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z2053 u36 36) u38 38),Z3619,(R (R Z5385 u38 38) u86 86)⟩,⟨Z676,Z2594,(R Z4751 u84 84),(R Z5785 u36 36)⟩,⟨(R Z1153 u24 24),Z3018,(R Z5023 u38 38),(R (R Z6838 u68 68) u122 122)⟩,⟨Z1495,(R u63 Z3272 63),(R (R (R Z5258 u36 36) u84 84) u96 96),(R (R Z7106 u74 74) u122 122)⟩⟩,⟨⟨⟨Z255,(R (R Z7595 u98 98) u118 118),Z255,Z255⟩,(R (R Z2266 u36 36) u42 42),Z3729,(R (R Z5464 u36 36) u38 38)⟩,⟨(R u79 Z750 79),(R u116 (R (R Z2696 u84 84) u114 114) 116),(R Z4905 u86 86),(R Z5985 u68 68)⟩,⟨(R u90 Z1262 90),(R Z3096 u52 52),(R Z5072 u84 84),(R (R (R Z6899 u70 70) u74 74) u118 118)⟩,⟨(R Z1525 u26 26),Z3359,(R (R Z5281 u38 38) u84 84),(R (R Z7143 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7671 u104 104) u118 118),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u110 (R u106 Z2392 106) 110),Z3823,(R Z5679 u38 38)⟩,⟨(R u79 Z785 79),(R Z2774 u38 38),(R Z4936 u84 84),(R (R Z6719 u68 68) u70 70)⟩,⟨Z1392,Z3175,(R Z5143 u96 96),(R Z6971 u70 70)⟩,⟨(R Z1630 u24 24),Z3456,(R (R Z5317 u36 36) u86 86),(R Z7341 u118 118)⟩⟩,⟨⟨⟨Z580,(R (R Z7747 u98 98) u122 122),Z580,Z580⟩,(R (R Z2505 u104 104) u108 108),Z3866,(R Z5743 u96 96)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u127 Z2852 127),Z4989,(R Z6782 u68 68)⟩,⟨(R u90 Z1424 90),(R u127 Z3252 127),(R (R (R Z5198 u36 36) u84 84) u86 86),(R (R (R Z7030 u70 70) u108 108) u122 122)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z3572,(R (R (R Z5364 u38 38) u86 86) u96 96),(R Z7418 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z7573 u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u106 (R u105 Z2115 105) 106),Z3635,(R (R Z5389 u38 38) u86 86)⟩,⟨(R (R Z718 u70 70) u74 74),(R u116 (R u113 Z2622 113) 116),(R (R Z4775 u38 38) u84 84),(R Z5804 u38 38)⟩,⟨(R u88 Z1159 88),(R u127 Z3045 127),Z5047,(R (R (R Z6864 u68 68) u104 104) u108 108)⟩,⟨Z1500,(R u127 Z3292 127),(R (R Z5264 u84 84) u96 96),(R (R Z7116 u74 74) u118 118)⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u38 38),(R (R Z7626 u108 108) u122 122),(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,(R u110 (R u105 Z2327 105) 110),Z3741,(R Z5604 u96 96)⟩,⟨(R u79 Z754 79),(R u49 Z2701 49),Z4917,(R Z6126 u74 74)⟩,⟨(R u90 Z1315 90),Z3124,(R Z5082 u86 86),(R (R Z6927 u70 70) u108 108)⟩,⟨(R u90 Z1545 90),Z3380,(R Z5286 u84 84),(R (R (R Z7157 u74 74) u104 104) u122 122)⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u26 26),(R (R Z7690 u98 98) u104 104),(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,(R u63 (R u15 Z2417 15) 63),Z3830,(R (R (R Z5708 u36 36) u38 38) u96 96)⟩,⟨(R u79 Z793 79),(R u63 Z2808 63),(R (R Z4941 u86 86) u96 96),(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨Z1400,Z3195,(R Z5147 u96 96),(R (R Z6980 u70 70) u118 118)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3467,(R (R Z5341 u86 86) u96 96),(R Z7351 u118 118)⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u74 74),(R (R (R Z7762 u98 98) u108 108) u122 122),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R u49 Z2514 49),Z3875,(R (R Z5753 u36 36) u38 38)⟩,⟨Z1046,(R (R Z2884 u24 24) u52 52),(R (R Z5003 u38 38) u96 96),(R (R Z6813 u68 68) u108 108)⟩,⟨Z1447,(R u127 Z3257 127),(R (R Z5204 u84 84) u86 86),(R (R Z7063 u74 74) u108 108)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3589,(R (R Z5370 u86 86) u96 96),(R Z7429 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u36 36),Z7579,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,Z2214,Z3642,(R Z5403 u86 86)⟩,⟨(R u79 Z742 79),(R u113 Z2633 113),(R Z4781 u84 84),(R Z5812 u38 38)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R u127 Z3056 127),(R Z5061 u84 84),(R (R (R Z6877 u68 68) u108 108) u122 122)⟩,⟨Z1508,(R Z3316 u96 96),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R Z7121 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z7638 u108 108),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u110 (R u106 Z2379 106) 110),Z3761,(R (R Z5653 u36 36) u96 96)⟩,⟨(R u15 Z759 15),(R u113 Z2739 113),(R (R Z4926 u84 84) u96 96),(R Z6474 u108 108)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R u127 Z3151 127),(R Z5128 u36 36),(R (R Z6941 u70 70) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3415,(R Z5302 u84 84),Z7295⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z7713 u104 104) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3845,(R (R Z5719 u38 38) u96 96)⟩,⟨Z917,(R u127 Z2834 127),(R Z4946 u86 86),(R (R Z6737 u68 68) u74 74)⟩,⟨Z1404,(R (R Z3225 u118 118) u122 122),Z5182,(R (R Z6987 u70 70) u108 108)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),Z3514,(R Z5350 u86 86),(R (R Z7381 u104 104) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z7832 u104 104) u118 118) u122 122),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,(R u49 Z2524 49),Z3881,(R (R Z5759 u36 36) u38 38)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u49 Z2917 49),(R (R Z5012 u36 36) u38 38),(R (R Z6819 u68 68) u98 98)⟩,⟨Z1465,Z3264,(R (R Z5236 u84 84) u96 96),(R Z7071 u74 74)⟩,⟨Z2002,Z3598,(R (R Z5374 u36 36) u86 86),(R Z7437 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R Z7587 u122 122),(R u1 Z195 1),(R u1 Z195 1)⟩,Z2249,Z3716,(R Z5408 u86 86)⟩,⟨(R u79 Z746 79),(R u116 Z2679 116),(R (R Z4850 u38 38) u96 96),Z5863⟩,⟨Z1235,(R u127 Z3063 127),(R Z5065 u84 84),(R (R Z6889 u70 70) u74 74)⟩,⟨Z1515,Z3328,(R (R Z5275 u36 36) u84 84),(R (R (R Z7130 u74 74) u98 98) u104 104)⟩⟩,⟨⟨⟨Z364,(R (R Z7650 u98 98) u118 118),Z364,Z364⟩,(R u110 (R u106 Z2386 106) 110),Z3765,(R Z5661 u96 96)⟩,⟨(R u15 Z765 15),(R Z2750 u118 118),(R Z4932 u84 84),(R Z6525 u118 118)⟩,⟨Z1369,(R u127 Z3163 127),Z5136,(R Z6962 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3437,(R Z5309 u84 84),(R Z7322 u98 98)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R Z7726 u108 108) u122 122),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2471,Z3858,(R (R Z5724 u38 38) u96 96)⟩,⟨Z937,(R u127 Z2846 127),(R Z4951 u86 86),(R (R (R Z6746 u68 68) u74 74) u118 118)⟩,⟨Z1414,(R u127 Z3248 127),(R (R Z5193 u84 84) u86 86),(R (R (R Z6999 u70 70) u98 98) u118 118)⟩,⟨Z1799,Z3540,(R Z5355 u86 86),(R (R Z7397 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R Z4734 u84 84),(R Z5777 u36 36)⟩,⟨Z1086,(R u113 (R u105 Z2958 105) 113),(R Z5018 u36 36),(R (R Z6828 u68 68) u122 122)⟩,⟨Z1481,(R u63 Z3268 63),(R Z5245 u84 84),(R Z7096 u74 74)⟩,⟨(R Z2028 u104 104),Z3615,(R (R Z5380 u36 36) u86 86),(R (R Z7446 u98 98) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z7472 u104 104) u118 118),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z2056 u36 36) u38 38),Z3620,(R (R Z5386 u38 38) u86 86)⟩,⟨Z688,(R u49 Z2607 49),(R Z4758 u36 36),(R Z5790 u38 38)⟩,⟨(R Z1154 u24 24),(R u63 Z3024 63),(R Z5025 u38 38),(R (R (R Z6843 u68 68) u98 98) u108 108)⟩,⟨Z1496,(R u63 Z3273 63),(R (R (R Z5259 u38 38) u84 84) u96 96),(R Z7107 u74 74)⟩⟩,⟨⟨⟨Z261,(R (R Z7596 u98 98) u122 122),Z261,Z261⟩,(R (R Z2317 u41 41) u46 46),Z3732,(R (R Z5598 u36 36) u96 96)⟩,⟨(R u79 Z751 79),(R u116 (R (R Z2697 u84 84) u114 114) 116),Z4909,(R Z5987 u68 68)⟩,⟨(R u90 Z1265 90),(R u116 Z3106 116),(R (R Z5077 u86 86) u96 96),(R (R (R Z6900 u70 70) u74 74) u122 122)⟩,⟨(R u90 Z1532 90),Z3372,(R (R Z5282 u38 38) u84 84),(R (R Z7151 u74 74) u122 122)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z7680 u108 108) u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u110 (R u106 Z2393 106) 110),Z3826,Z5699⟩,⟨(R u79 Z786 79),Z2775,(R Z4937 u86 86),(R (R Z6720 u68 68) u70 70)⟩,⟨Z1393,Z3177,(R Z5144 u96 96),(R (R Z6972 u70 70) u98 98)⟩,⟨(R Z1631 u24 24),Z3458,(R (R Z5318 u38 38) u86 86),(R Z7343 u98 98)⟩⟩,⟨⟨⟨Z581,(R (R (R Z7752 u98 98) u104 104) u118 118),Z581,Z581⟩,(R u49 Z2509 49),Z3868,(R Z5747 u96 96)⟩,⟨Z978,Z2859,(R Z4991 u96 96),(R (R Z6788 u68 68) u108 108)⟩,⟨Z1430,(R u127 Z3253 127),(R (R (R Z5199 u38 38) u84 84) u86 86),(R Z7056 u74 74)⟩,⟨Z1871,Z3575,(R (R Z5365 u86 86) u96 96),Z7423⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z7576 u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u105 (R (R Z2135 u73 73) u97 97) 105),Z3637,(R Z5393 u86 86)⟩,⟨(R u15 Z728 15),(R u116 (R u113 Z2623 113) 116),(R Z4778 u84 84),(R Z5805 u38 38)⟩,⟨(R u88 Z1162 88),(R u127 Z3049 127),Z5051,(R (R (R Z6867 u68 68) u104 104) u118 118)⟩,⟨Z1502,(R u127 Z3295 127),(R (R Z5265 u84 84) u96 96),(R (R Z7117 u74 74) u122 122)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z7632 u118 118) u122 122),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u110 Z2329 110),Z3756,(R Z5606 u96 96)⟩,⟨(R u79 Z755 79),(R u49 Z2706 49),Z4920,(R Z6127 u74 74)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u63 Z3127 63),(R Z5084 u86 86),(R Z6934 u70 70)⟩,⟨(R (R Z1550 u86 86) u96 96),Z3395,(R Z5287 u84 84),(R (R (R Z7165 u74 74) u108 108) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R (R Z7692 u98 98) u108 108),(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,(R u63 (R u15 Z2420 15) 63),Z3832,(R (R Z5715 u36 36) u96 96)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u63 Z2811 63),(R (R Z4942 u36 36) u86 86),(R (R (R Z6730 u68 68) u70 70) u122 122)⟩,⟨Z1401,(R Z3200 u46 46),(R Z5156 u36 36),(R (R Z6981 u70 70) u122 122)⟩,⟨(R (R (R (R Z1734 u2 2) u36 36) u38 38) u42 42),Z3498,(R (R Z5342 u36 36) u86 86),(R (R Z7357 u98 98) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z7768 u98 98) u118 118) u122 122),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,(R u49 Z2515 49),Z3878,(R (R Z5755 u36 36) u38 38)⟩,⟨Z1048,(R u116 (R u88 Z2892 88) 116),(R Z5008 u96 96),(R (R Z6816 u68 68) u118 118)⟩,⟨Z1452,(R u127 Z3258 127),(R (R Z5205 u84 84) u86 86),(R (R Z7066 u74 74) u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3591,(R (R Z5371 u86 86) u96 96),(R Z7432 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),(R Z7581 u104 104),(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,(R u105 Z2229 105),Z3680,(R Z5404 u86 86)⟩,⟨(R u79 Z743 79),(R u113 Z2634 113),(R Z4783 u84 84),(R Z5813 u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R u127 Z3057 127),(R (R Z5062 u84 84) u96 96),(R (R (R Z6883 u68 68) u118 118) u122 122)⟩,⟨Z1509,Z3317,(R (R Z5271 u36 36) u84 84),(R (R Z7123 u74 74) u108 108)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z7641 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u110 (R u106 Z2380 106) 110),Z3762,(R (R Z5654 u38 38) u96 96)⟩,⟨(R u15 Z761 15),(R u113 Z2743 113),(R (R Z4927 u36 36) u84 84),(R Z6476 u108 108)⟩,⟨Z1341,(R u127 Z3152 127),(R Z5129 u38 38),(R Z6959 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3418,(R Z5303 u84 84),Z7296⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z7716 u104 104) u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3847,(R (R Z5721 u38 38) u96 96)⟩,⟨Z922,(R u127 Z2837 127),(R Z4948 u86 86),(R (R (R Z6738 u68 68) u74 74) u98 98)⟩,⟨Z1411,(R u63 Z3237 63),Z5187,(R (R Z6991 u70 70) u122 122)⟩,⟨Z1765,Z3517,(R (R Z5352 u86 86) u96 96),(R (R Z7382 u104 104) u122 122)⟩⟩,⟨⟨⟨Z618,(R (R (R Z7848 u108 108) u118 118) u122 122),Z618,Z618⟩,(R u113 Z2530 113),Z3882,(R (R Z5760 u36 36) u38 38)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u49 Z2921 49),(R Z5015 u36 36),(R (R Z6822 u68 68) u104 104)⟩,⟨Z1470,(R u63 Z3265 63),(R (R Z5237 u36 36) u84 84),(R (R Z7072 u74 74) u98 98)⟩,⟨Z2015,Z3604,(R (R Z5376 u36 36) u86 86),(R Z7439 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z7589 u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2252,Z3718,(R Z5413 u86 86)⟩,⟨(R u79 Z747 79),(R u116 Z2681 116),(R Z4872 u38 38),Z5865⟩,⟨(R Z1257 u26 26),Z3068,(R Z5067 u84 84),(R (R Z6890 u70 70) u74 74)⟩,⟨Z1516,Z3351,(R (R Z5276 u36 36) u84 84),(R (R (R Z7132 u74 74) u98 98) u108 108)⟩⟩,⟨⟨⟨Z366,(R (R Z7651 u98 98) u122 122),Z366,Z366⟩,(R u110 (R u106 Z2387 106) 110),Z3813,(R Z5662 u96 96)⟩,⟨(R u15 Z766 15),Z2762,(R Z4933 u84 84),(R Z6527 u118 118)⟩,⟨Z1388,(R u127 Z3164 127),Z5137,(R (R Z6966 u70 70) u108 108)⟩,⟨(R Z1627 u24 24),Z3451,(R Z5310 u84 84),(R Z7327 u108 108)⟩⟩,⟨⟨⟨Z567,(R (R Z7732 u118 118) u122 122),Z567,Z567⟩,(R Z2477 u46 46),Z3860,(R Z5728 u96 96)⟩,⟨Z940,(R u127 Z2847 127),(R Z4980 u96 96),(R (R (R Z6747 u68 68) u74 74) u122 122)⟩,⟨(R Z1416 u26 26),(R u127 Z3249 127),(R (R Z5195 u84 84) u86 86),(R (R (R Z7000 u70 70) u98 98) u122 122)⟩,⟨Z1808,Z3543,(R Z5359 u86 86),Z7411⟩⟩,⟨⟨(R u79 Z647 79),(R u49 Z2546 49),(R Z4735 u86 86),(R Z5778 u36 36)⟩,⟨Z1096,(R (R Z2989 u26 26) u42 42),(R Z5019 u36 36),(R (R Z6829 u68 68) u98 98)⟩,⟨Z1482,(R u63 Z3269 63),(R (R Z5247 u84 84) u96 96),(R (R Z7097 u74 74) u98 98)⟩,⟨Z2038,Z3616,(R (R Z5381 u36 36) u86 86),(R (R Z7448 u98 98) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7481 u108 108) u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u106 (R u105 Z2110 105) 106),Z3632,(R (R Z5387 u38 38) u86 86)⟩,⟨(R Z694 u46 46),(R u49 Z2610 49),(R (R Z4768 u84 84) u86 86),(R Z5794 u38 38)⟩,⟨(R u88 Z1156 88),(R u63 Z3025 63),(R Z5026 u38 38),(R (R (R Z6846 u68 68) u98 98) u118 118)⟩,⟨Z1497,(R u63 Z3274 63),(R (R Z5260 u84 84) u96 96),(R (R Z7108 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R Z7613 u104 104) u108 108),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,(R (R Z2318 u41 41) u46 46),Z3735,(R (R Z5599 u38 38) u96 96)⟩,⟨(R u79 Z752 79),(R u116 (R (R Z2699 u84 84) u114 114) 116),(R Z4910 u96 96),(R Z6124 u74 74)⟩,⟨(R u90 Z1268 90),(R u116 Z3115 116),(R (R Z5078 u36 36) u86 86),(R Z6920 u70 70)⟩,⟨(R u90 Z1533 90),Z3375,(R (R Z5283 u38 38) u84 84),(R (R (R Z7153 u74 74) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z7681 u108 108) u122 122),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u110 Z2398 110),Z3827,Z5704⟩,⟨(R u79 Z789 79),(R Z2776 u38 38),(R Z4939 u86 86),(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨Z1394,Z3182,(R Z5145 u96 96),(R (R Z6975 u70 70) u104 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3462,(R Z5323 u86 86),(R Z7346 u104 104)⟩⟩,⟨⟨⟨Z585,(R (R (R Z7753 u98 98) u104 104) u122 122),Z585,Z585⟩,(R u49 Z2510 49),Z3873,(R Z5749 u96 96)⟩,⟨(R (R (R Z992 u18 18) u24 24) u52 52),(R Z2880 u52 52),Z5001,(R Z6807 u68 68)⟩,⟨(R u90 Z1436 90),(R u127 Z3254 127),(R (R Z5200 u84 84) u86 86),(R Z7057 u74 74)⟩,⟨Z1900,Z3577,(R (R Z5367 u86 86) u96 96),(R Z7424 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7577 u122 122),Z158,Z158⟩,Z2189,Z3639,(R Z5395 u86 86)⟩,⟨(R u15 Z732 15),(R u116 (R u113 Z2624 113) 116),(R Z4779 u84 84),(R Z5807 u38 38)⟩,⟨Z1181,(R u127 Z3050 127),Z5053,(R (R (R Z6868 u68 68) u104 104) u122 122)⟩,⟨Z1503,(R u127 Z3296 127),(R (R Z5266 u84 84) u96 96),(R (R Z7118 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z7633 u98 98),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u110 Z2330 110),Z3759,(R (R Z5608 u36 36) u38 38)⟩,⟨(R u79 Z757 79),(R u49 Z2707 49),(R (R Z4921 u84 84) u86 86),Z6404⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u63 Z3128 63),(R Z5086 u86 86),(R (R Z6936 u70 70) u98 98)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3412,(R Z5291 u84 84),(R (R (R Z7166 u74 74) u108 108) u122 122)⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R (R Z7695 u98 98) u118 118),(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,(R u63 (R u15 Z2421 15) 63),Z3842,(R (R Z5716 u36 36) u96 96)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z2814 63),(R (R Z4943 u38 38) u86 86),(R (R Z6733 u68 68) u74 74)⟩,⟨Z1402,(R Z3201 u46 46),(R Z5161 u38 38),(R (R Z6982 u70 70) u98 98)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z3510,(R (R Z5343 u38 38) u86 86),(R (R Z7360 u98 98) u118 118)⟩⟩,⟨⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z7825 u104 104) u108 108) u118 118),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,(R u49 Z2518 49),Z3879,(R (R Z5757 u36 36) u38 38)⟩,⟨Z1064,(R u116 (R u88 Z2903 88) 116),(R Z5010 u96 96),(R (R Z6817 u68 68) u122 122)⟩,⟨Z1455,(R u127 Z3259 127),(R (R Z5206 u84 84) u86 86),(R (R Z7067 u74 74) u122 122)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z3593,(R (R Z5372 u86 86) u96 96),(R Z7433 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),(R Z7583 u108 108),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,(R Z2240 u108 108),Z3690,(R Z5406 u86 86)⟩,⟨(R u79 Z744 79),(R u113 Z2636 113),(R (R Z4789 u36 36) u86 86),Z5854⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u127 Z3061 127),(R (R Z5063 u36 36) u84 84),(R (R Z6886 u70 70) u74 74)⟩,⟨Z1510,Z3318,(R (R Z5273 u36 36) u84 84),(R (R Z7126 u74 74) u118 118)⟩⟩,⟨⟨⟨Z353,(R (R Z7645 u98 98) u104 104),Z353,Z353⟩,(R u110 (R u106 Z2381 106) 110),Z3763,(R Z5659 u96 96)⟩,⟨(R u15 Z762 15),(R u113 Z2744 113),(R (R Z4928 u38 38) u84 84),(R Z6492 u122 122)⟩,⟨Z1343,(R u127 Z3154 127),Z5134,(R Z6960 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3420,(R Z5304 u84 84),(R Z7302 u108 108)⟩⟩,⟨⟨⟨(R u79 Z544 79),(R (R Z7717 u104 104) u122 122),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3848,(R (R Z5722 u38 38) u96 96)⟩,⟨Z925,(R u127 Z2840 127),(R Z4949 u86 86),(R (R (R Z6741 u68 68) u74 74) u104 104)⟩,⟨Z1412,(R u63 Z3238 63),Z5189,(R (R (R Z6994 u70 70) u98 98) u104 104)⟩,⟨(R Z1789 u36 36),Z3521,(R (R Z5353 u36 36) u86 86),(R (R Z7390 u108 108) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R u113 Z2531 113),Z3885,(R Z5775 u36 36)⟩,⟨Z1084,(R u113 (R u105 Z2952 105) 113),(R Z5016 u36 36),(R (R Z6824 u68 68) u108 108)⟩,⟨Z1471,(R u63 Z3266 63),(R Z5243 u84 84),(R (R Z7077 u74 74) u108 108)⟩,⟨(R Z2024 u104 104),Z3613,(R (R Z5378 u36 36) u86 86),(R Z7442 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R Z7590 u98 98) u104 104),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2261,Z3719,(R Z5414 u86 86)⟩,⟨(R u79 Z748 79),(R u116 Z2690 116),(R Z4874 u38 38),Z5870⟩,⟨(R Z1259 u26 26),Z3071,(R Z5069 u84 84),(R (R (R Z6891 u70 70) u74 74) u98 98)⟩,⟨Z1520,Z3352,(R (R Z5277 u38 38) u84 84),(R (R (R Z7135 u74 74) u98 98) u118 118)⟩⟩,⟨⟨⟨(R Z377 u24 24),(R Z7662 u108 108),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u110 Z2390 110),Z3816,(R Z5671 u36 36)⟩,⟨(R u15 Z767 15),Z2766,(R Z4934 u84 84),(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨Z1389,(R u127 Z3165 127),(R (R Z5138 u36 36) u96 96),(R (R Z6969 u70 70) u118 118)⟩,⟨(R Z1628 u24 24),Z3452,(R Z5311 u84 84),Z7332⟩⟩,⟨⟨⟨Z576,(R (R Z7739 u98 98) u118 118),Z576,Z576⟩,(R Z2478 u46 46),Z3861,(R Z5740 u96 96)⟩,⟨(R (R Z965 u81 81) u84 84),(R u127 Z2849 127),(R Z4981 u36 36),(R (R Z6778 u68 68) u122 122)⟩,⟨(R Z1420 u26 26),(R u127 Z3250 127),(R (R Z5196 u84 84) u86 86),(R (R (R Z7020 u70 70) u104 104) u118 118)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3553,(R Z5361 u86 86),Z7412⟩⟩,⟨⟨(R u79 Z660 79),(R u49 Z2547 49),(R Z4742 u38 38),(R Z5783 u36 36)⟩,⟨Z1129,(R (R Z2990 u26 26) u42 42),(R Z5020 u36 36),(R (R Z6834 u68 68) u108 108)⟩,⟨Z1490,(R u63 Z3270 63),(R Z5255 u84 84),(R (R Z7102 u74 74) u108 108)⟩,⟨Z2039,Z3617,(R (R Z5382 u38 38) u86 86),(R (R Z7451 u98 98) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13280 ok13280)
