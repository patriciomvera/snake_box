import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24823 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 516129) (lf 15033172008) (lf 516129) (lf 516129)) (node (lf 99740291233317385788735498) (lf 16375513183) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 990883183661121574) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 13825065036) (lf 57727112241161) (lf 57727112241161)) (node (lf 134154513055892) (lf 9002812823478508863496) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 810727101253877776) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 1080987063388209224) (lf 64325255864357) (lf 64325255864357)) (node (lf 778331) (lf 9395732492) (lf 778331) (lf 778331)) (lf 1007727)) (node (node (lf 10330320810210796666888) (lf 7896134288639582126104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126002723126591642) (lf 14966489108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781927) (lf 11140382756) (lf 16577781927) (lf 16577781927)) (lf 3375389))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 1826967) (lf 123151745351720) (lf 1826967) (lf 1826967)) (node (lf 59928551661581) (lf 666607514057605128) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974505) (lf 8560090984400371990570) (lf 1974505) (lf 1974505))) (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 136354072559706) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626206978131) (lf 9002893888271801679880) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956185273) (lf 1098989367538040892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 927820693310603280) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 1135043453861691468) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 127552744914956) (lf 942181) (lf 942181)) (lf 8658067569)) (node (node (lf 828750302635278472) (lf 10469605404) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 614467) (lf 11140849702) (lf 614467) (lf 614467)) (node (lf 136355549880550) (lf 101159096746020) (lf 136355549880550) (lf 136355549880550)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 15100813457) (lf 123156980039726) (lf 15100813457) (lf 15100813457)) (node (lf 15101190289) (lf 801715503818375176) (lf 15101190289) (lf 15101190289)) (node (lf 68727329415221) (lf 1062947375842558002) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887797112474236461060) (lf 10939334696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1974447) (lf 1080962874132201524) (lf 1974447) (lf 1974447)) (node (lf 8191345281055680184474) (lf 9003056017858387312648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 8560235113882099269700) (lf 16846315707) (lf 16846315707))) (node (node (lf 86321931657363) (lf 702645109854011416) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813353) (lf 666607515869544456) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925283) (lf 7231871355800711905300) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 14698373275) (lf 981870486714122268) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 120952655151164) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 1044942872669356068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 113261912113206) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430134419) (lf 91268592222216) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 129754318340146) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301985295) (lf 15033720928) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 119852807848008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839366271999406604316) (lf 1062926485121433612) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139105067180253) (lf 9003074068540780544074) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691175955) (lf 136349643374616) (lf 3691175955) (lf 3691175955)) (node (lf 16711622837) (lf 891789698409218060) (lf 16711622837) (lf 16711622837)) (node (lf 15638241477) (lf 8560172037099036901396) (lf 15638241477) (lf 15638241477)) (lf 3293453)) (node (node (lf 86322065875085) (lf 8265123215508996046876) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 13556768842) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211051) (lf 765703200144965670) (lf 7584211051) (lf 7584211051)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 188431) (lf 810743593928343592) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 5460866824533992112136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200706664) (lf 7305793449980110340134) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 16107044940) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248672278) (lf 8707691939896383438856) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 990899676335603772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956873) (lf 98965710602256) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299797) (lf 1008919572671742028) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827035) (lf 7453367388276404027404) (lf 1827035) (lf 1827035)) (lf 115457138689183988937637950)) (node (node (lf 10330428900450345582600) (lf 9150666008041444212760) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570810909) (lf 93464864047140) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 1098969576328445988) (lf 66528037642313) (lf 66528037642313)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3277149) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 119852807847976) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285601103884) (lf 6789068426640514777096) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7718199347) (lf 1044928579018129450) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 10939990040) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 138553498501216) (lf 61026049810447) (lf 61026049810447)) (node (lf 104576584825608357357895706) (lf 7748542312855034740744) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933496) (lf 16375513148) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 981863889644388368) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855419053356566134862) (lf 101717107957927) (lf 101717107957927)) (node (lf 942115) (lf 9003001976861882023948) (lf 942115) (lf 942115)) (lf 8657969249)) (node (node (lf 3959660571) (lf 123155772080156) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 909820589593149482) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1062950674377408548) (lf 7315742795) (lf 7315742795)) (lf 3375401))) (node (node (node (lf 882786900221427845) (lf 3178861) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 352291) (lf 102266661453876) (lf 352291) (lf 352291)) (node (lf 15034073232) (lf 891787497707962376) (lf 15034073232) (lf 15034073232)) (node (lf 13724936101522781798452) (lf 8707746006181656166450) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 79174300680324) (lf 12080930868) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 8265123228703135580212) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 134153572876356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657349) (lf 83567984312344) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136297) (lf 801715506838388744) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 9002812830075578630164) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 33537051025421) (lf 1134992876326420508) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 1004413780731969604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 990902974870536228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 138550679928886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443482323) (lf 9002758780282980319240) (lf 16443482323) (lf 16443482323)) (node (lf 8121147495) (lf 9003056040948131495986) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 837769597188259894) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 138546787221576) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103322218715) (lf 7231871351402665394188) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 129757136912476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 9150368770466037219352) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 990868890211549196) (lf 33539064487979) (lf 33539064487979)) (node (lf 1099008067021611204) (lf 8560181044298291658772) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3457297)) (node (node (lf 121506840682645) (lf 9150666010240467468316) (lf 121506840682645) (lf 121506840682645)) (node (lf 1477237857281671176) (lf 1062960569982378058) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449927727) (lf 7231925408891845099558) (lf 7449927727) (lf 7449927727)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1335429) (lf 1335429)) (node (lf 1319067) (lf 98961147199528) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 630578718649188360) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 9002893904764476096550) (lf 16175194345) (lf 16175194345))) (node (node (lf 83572548509828) (lf 3441023) (lf 83572548509828) (lf 83572548509828)) (node (lf 58827831894059) (lf 123159127523406) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211661586583) (lf 9127297032) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 13288128572) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805715085) (lf 113259361976336) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573461) (lf 1135024762163740748) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585337444088922204) (lf 8707745985290935238668) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105567)) (node (node (lf 88520954912905) (lf 85767007567900) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 111057050353700) (lf 516155) (lf 516155)) (node (lf 108807456308923179341512744) (lf 97860561813540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 10805813401) (lf 1008923970718318632) (lf 10805813401) (lf 10805813401)) (node (lf 13893198023) (lf 7453151213295266594824) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 828760191998033970) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 6715425586424339398702) (lf 11745452199) (lf 11745452199)) (node (lf 138003542139083) (lf 8707809033486695284744) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1062977062656868412) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 8265105194513416765456) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 8855446081551400173658) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 828743699055018004) (lf 1990885) (lf 1990885)) (lf 2105597)) (node (node (lf 10537361555) (lf 783712102170083356) (lf 10537361555) (lf 10537361555)) (node (lf 97926681079912863791333380) (lf 14966734898) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846266603) (lf 491556) (lf 16846266603) (lf 16846266603)) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 117659824472116) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 1044909887320260616) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 9002902918560800620594) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 589859) (lf 1171471) (lf 1171471)) (node (lf 63225878454323) (lf 8265123229802647207990) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718605901) (lf 747674506507878412) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 9003074065242245660740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312389) (lf 100065759117336) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119897) (lf 9127321608) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852630117) (lf 882786895388966932) (lf 7852630117) (lf 7852630117)) (lf 3416479)) (node (node (lf 51129237020685) (lf 1008892084881031196) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 990899676537126980) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 15838576676) (lf 139104396091621) (lf 139104396091621)) (lf 3277117))) (node (node (node (lf 22541129293829) (lf 3424633) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035923583015338118) (lf 622664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16443400341) (lf 8707628889501600137224) (lf 16443400341) (lf 16443400341)) (node (lf 7986798647) (lf 107764488110136) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 83572547584016) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 1117005965339246664) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103053766813) (lf 801717703512834060) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054703836) (lf 134156257230956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642899) (lf 8855247886883911794712) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 747678908379611156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 129752305074196) (lf 6912794663) (lf 6912794663)) (lf 3277077)) (node (node (lf 8117288054694580748428) (lf 12080021544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50032947060747) (lf 990907373118521426) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194319) (lf 828753594928267302) (lf 16175194319) (lf 16175194319)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 1269911) (lf 1135006070465789992) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 76974940848136) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177961) (lf 8560280133385698639910) (lf 16175177961) (lf 16175177961))) (node (node (lf 2885902347) (lf 1335363) (lf 2885902347) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 131955757547606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553853078) (lf 7453367386077380771848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 13556596796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319057) (lf 136349106503696) (lf 1319057) (lf 1319057)) (node (lf 134152566751380) (lf 1135026961187029068) (lf 134152566751380) (lf 134152566751380)) (node (lf 1585337444088922144) (lf 8117477196528920117260) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2023663)) (node (node (lf 6789122479188201341064) (lf 98966515908636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2105529) (lf 120952655151140) (lf 2105529) (lf 2105529)) (node (lf 1117024664621465828) (lf 11945787428) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 10805780625) (lf 98967723868206) (lf 10805780625) (lf 10805780625)) (node (lf 13893165199) (lf 8559955857719852957704) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 909824986230259762) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 327715) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 963865983540854830) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 129751499767816) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 111063828348996) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 8855419019271705673744) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 9298276025712291807322) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990887) (lf 1044916484390027284) (lf 1990887) (lf 1990887)) (lf 17248952545)) (node (node (lf 12550627475) (lf 837755297698627612) (lf 12550627475) (lf 12550627475)) (node (lf 125357547602052) (lf 107758515421244) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 134148203708452) (lf 16040943787) (lf 16040943787)) (lf 3440943))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 136351522422836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12470512451469747699730) (lf 6567788562548890320904) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028021) (lf 115460666966066) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5301739535) (lf 1335372) (lf 5301739535) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 1116994970222952506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555702301) (lf 882782497342259212) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658288700) (lf 129755928952906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 113259898847256) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 76972189581324) (lf 12416639129) (lf 12416639129)) (node (lf 7852564517) (lf 1098959680723976212) (lf 7852564517) (lf 7852564517)) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 8043744272225569259548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 945864779774967878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554573168874) (lf 1098999263142838308) (lf 138554573168874) (lf 138554573168874)) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 15033172040) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443285653) (lf 97865662087176) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 115461069619256) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 8043465042451602014224) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286629) (lf 1135024762163740744) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980353181) (lf 101164465455116) (lf 16980353181) (lf 16980353181)) (lf 1056879)) (node (node (lf 7896026202252887867526) (lf 1116976278525247512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816283967642) (lf 891794096455729172) (lf 102816283967642) (lf 102816283967642)) (node (lf 15638257831) (lf 801731996492808228) (lf 15638257831) (lf 15638257831)) (lf 3408153)) (node (node (lf 990879889489035404) (lf 622632) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291233317385855918146) (lf 14967079004) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 8707691956389057855526) (lf 16040714415) (lf 16040714415)) (lf 3260747))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 778273) (lf 16107044904) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 16376389748) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 1044926379994873894) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 14362001484) (lf 31338833158153) (lf 31338833158153)) (node (lf 134155184144532) (lf 101164197019656) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577650871) (lf 8707908139066776682552) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971768328) (lf 79169669365776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 1135030259721961544) (lf 64325255864341) (lf 64325255864341)) (node (lf 778327) (lf 1044912086343712780) (lf 778327) (lf 778327)) (lf 974959)) (node (node (lf 10330428900450345598996) (lf 8043708241229526974488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 990873288258060308) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503777959) (lf 990883183660941348) (lf 15503777959) (lf 15503777959)) (lf 3391773))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 999887088542466190) (lf 131948912115752) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 59929625468941) (lf 6124985639985762959368) (lf 59929625468941) (lf 59929625468941)) (node (lf 2105585) (lf 828755793951522858) (lf 2105585) (lf 2105585))) (node (node (lf 13624254603) (lf 810737552788455440) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 7453376393276635529224) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284712) (lf 14093533244) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 981863889644355600) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 8855401038958056620110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183)) (lf 8658067553)) (node (node (lf 828750302635262088) (lf 113260167282716) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 680003) (lf 14966636582) (lf 680003) (lf 680003)) (node (lf 136355549880548) (lf 882806686598234148) (lf 136355549880548) (lf 136355549880548)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3342691) (lf 10000375941) (lf 10000375941)) (node (lf 1843361) (lf 131953073193006) (lf 1843361) (lf 1843361)) (node (lf 16174932113) (lf 828737101985251336) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867061) (lf 1098976173398392882) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720907) (lf 136350381572136) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174669969) (lf 981883680853688372) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675162) (lf 9003074032256896827400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 120959433146436) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876947) (lf 8043483061248158040088) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 666607518017028104) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990819) (lf 8560036929110215540756) (lf 1990819) (lf 1990819)) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 1008892084880998428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 127550328922172) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 1062957271447273508) (lf 1941613) (lf 1941613)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698569875) (lf 8117315064743311228936) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 134152364916786) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956875) (lf 16107462768) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 123151745384520) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 6567788564747913576460) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 127557442535506) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5838659591) (lf 138548666662936) (lf 5838659591) (lf 5838659591)) (node (lf 16711622809) (lf 909804096918732812) (lf 16711622809) (lf 16711622809)) (node (lf 16443613413) (lf 8707745989688981749780) (lf 16443613413) (lf 16443613413)) (lf 3326221)) (node (node (lf 121506572230805) (lf 8855419025868775440412) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259970569) (lf 14966931530) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 7231889380094826070054) (lf 7584211047) (lf 7584211047)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 778263) (lf 95662343831592) (lf 778263) (lf 778263)) (node (lf 1053955576127045770) (lf 630578717038575624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107241) (lf 7453367402570055188518) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940896786378440712) (lf 16643981388) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12618104422856248573974) (lf 882780298319200264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 1044942872669356092) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187983) (lf 100065222246416) (lf 1187983) (lf 1187983)) (node (lf 64324987297813) (lf 981902372551442508) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827031) (lf 107761535320076) (lf 1827031) (lf 1827031)) (lf 2105595)) (node (node (lf 84122774184073) (lf 10469310492) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423171021246464028) (lf 101161445556260) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 66528037642281) (lf 93462515236900) (lf 66528037642281) (lf 66528037642281)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3342685) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 136347495530536) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 666607515668217864) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8560172049193664806954) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 13087473688) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 136355548954736) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510733439179) (lf 111059801817096) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186360) (lf 1044956066809086012) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 1008885487811264528) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8265123247394833252438) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 8707908114877520871436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050873)) (node (node (lf 6107144219) (lf 131951865233436) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1044928579018416170) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1098979471933243428) (lf 7315742763) (lf 7315742763)) (lf 3424553))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 12080185396) (lf 417827) (lf 417827)) (node (lf 16107815056) (lf 909801896485879816) (lf 16107815056) (lf 16107815056)) (node (lf 13724936103172250566708) (lf 9002893911361545863218) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 85771571798154) (lf 12080144436) (lf 85771571798154) (lf 85771571798154)) (node (lf 32439284441139) (lf 9298167918430513791028) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555817037) (lf 7453151215494289850380) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 8560280149878373056580) (lf 2072701) (lf 2072701))) (node (node (lf 10537345173) (lf 1134990677302902808) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 882780300131205128) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 828743699323617300) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 18143888187405) (lf 927827290380402716) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 945863680263340100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429734148749317144652) (lf 1062960569982205988) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 12482838586) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832787605) (lf 7231889363602151653384) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 12348522552) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 1116992774085738550) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 963883575726948424) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890977949) (lf 7453232280287582666764) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975724) (lf 134155183489116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282175639) (lf 810731500642664472) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232299) (lf 1062926485121916940) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892455) (lf 8707773011286746021908) (lf 1892455) (lf 1892455)) (lf 3490065)) (node (node (lf 121506840682637) (lf 9298239962830412316700) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663051) (lf 1062972121162809418) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 97867675353126) (lf 7449731119) (lf 7449731119)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 1319063) (lf 963869282075574312) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 7231754255613330292744) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 8560181054193896308774) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 10994520702000933650442) (lf 131955220676686) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1108007568553951430) (lf 990866690986704904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710125199416) (lf 990900775847247932) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1187981) (lf 117657408552976) (lf 1187981) (lf 1187981)) (node (lf 134702591025301) (lf 1008926169741606988) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585320401457348640) (lf 9002893890470824935436) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 2056439)) (node (node (lf 101715631349909) (lf 1080949679992406044) (lf 101715631349909) (lf 101715631349909)) (node (lf 516151) (lf 115455096930340) (lf 516151) (lf 516151)) (node (lf 108807751456828358694338600) (lf 882803388063301668) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 10805813393) (lf 1117010363385823272) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 7748299118475156291592) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 101167015591986) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 10940022812) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452175) (lf 9150404811357684154414) (lf 11745452175) (lf 11745452175)) (node (lf 121510733373595) (lf 9002956938666584981512) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 1099005860212703292) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 8855401004873196158992) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 9150593986731289870426) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876163) (lf 81367887282196) (lf 1876163) (lf 1876163)) (lf 17249018097)) (node (node (lf 10537361547) (lf 810733699934355484) (lf 10537361547) (lf 10537361547)) (node (lf 11953940559313576148996) (lf 12348547128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 120952453562404) (lf 15906726091) (lf 15906726091)) (lf 3244331))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 29139809902597) (lf 119858847760436) (lf 29139809902597) (lf 29139809902597)) (node (lf 50033618214931) (lf 1062924286098178056) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664576181) (lf 111062620389426) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973579) (lf 1335368) (lf 1140973579) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 9150666024534118629430) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398229021) (lf 801717702841630732) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 127556637229126) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147990677) (lf 102264782405656) (lf 12147990677) (lf 12147990677)) (node (lf 66524279021593) (lf 9127583752) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 909808493555843092) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 51131384569877) (lf 1116978477548535836) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 1062957271447494724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135039063399416036) (lf 16375513124) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (node (lf 1035927981061849222) (lf 13825065032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443482309) (lf 801715504489578504) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 8560172056890246201400) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 6641512492847125954576) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 1135020364117164104) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980386013) (lf 7231925394598193938444) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204256988) (lf 8707908158857985982556) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12282159239) (lf 8855256894083166552088) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 765693306889125908) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 134150351650836) (lf 16040927463) (lf 16040927463)) (lf 3293461)) (node (node (lf 990879889489084564) (lf 12214255656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979639883) (lf 1044950569250971730) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 7231952430489609371686) (lf 16175194287) (lf 16175194287)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 1269903) (lf 5100863528) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 8117197971152999383048) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 8707908129171172032550) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033517067) (lf 734170311808974864) (lf 5033517067) (lf 5033517067)) (node (lf 837765199679471754) (lf 138552827412566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 990902974870536252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 138548129792016) (lf 1204243) (lf 1204243)) (node (lf 134152768102548) (lf 1080987063388209228) (lf 134152768102548) (lf 134152768102548)) (node (lf 17248821469) (lf 8707773006888699510796) (lf 17248821469) (lf 17248821469)) (lf 1958111)) (node (node (lf 720660063086346376) (lf 100066027552796) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17181376672) (lf 127550328922148) (lf 17181376672) (lf 17181376672)) (node (lf 1117024664621465828) (lf 990889780730806308) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 1319065) (lf 100067235512366) (lf 1319065) (lf 1319065)) (node (lf 16040714383) (lf 8707529810309797806088) (lf 16040714383) (lf 16040714383)) (node (lf 16309182643) (lf 11945869362) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797105876965343236) (lf 1335336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 8855256909476329340980) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855771) (lf 134149546344456) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 8117477227315245695044) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 9298140877041540218896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685179542) (lf 9298240000213807661152) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892547) (lf 1098959680723779604) (lf 1892547) (lf 1892547)) (lf 2105585)) (node (node (lf 14698111123) (lf 85767007830044) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 111057050353724) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 909834881834975268) (lf 16846250187) (lf 16846250187)) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414891845003001860) (lf 138550545711156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12470512453668770955282) (lf 6789149491433807593480) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114405) (lf 8560235103986494619698) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301723147) (lf 13825761358) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273753084066) (lf 1135009369000869946) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057693) (lf 909804095509135372) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 8560280153176907939914) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910023) (lf 117657945423896) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 765688908842614796) (lf 16711622839) (lf 16711622839)) (node (lf 6778560549) (lf 7305793440084505690132) (lf 6778560549) (lf 6778560549)) (lf 3178765)) (node (node (lf 85837127663781805736280076) (lf 8265105201110486532124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 13288333382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371817700) (lf 1062977062656868388) (lf 138554371817700) (lf 138554371817700)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 16107044936) (lf 57727112241189) (lf 57727112241189)) (node (lf 134155184259268) (lf 8117369107938839773192) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130743) (lf 120958627840056) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 85771570872336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 1008926169741606984) (lf 33538930286613) (lf 33538930286613)) (node (lf 1135030266232520860) (lf 8560117989505461846028) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1056863)) (node (node (lf 1253401) (lf 981868287690899480) (lf 1253401) (lf 1253401)) (node (lf 137451504287914) (lf 909808494965243924) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040911047) (lf 828753594659684388) (lf 16040911047) (lf 16040911047)) (lf 3424537)) (node (node (lf 270363) (lf 13825065000) (lf 270363) (lf 270363)) (node (lf 99739700883462732043010058) (lf 15570108511) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 882796790993616934) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 286725) (lf 286725)) (node (lf 221207) (lf 16643981352) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 1062970465587028060) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723052) (lf 1062940778772791334) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999397) (lf 14630469708) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 8117396129536604045320) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 909834881834975292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 1008885487810969616) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 963883575726948428) (lf 33538661720085) (lf 33538661720085)) (node (lf 778319) (lf 1062926485121630220) (lf 778319) (lf 778319)) (lf 974943)) (node (node (lf 10330428896601853558792) (lf 8265123213309972791320) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1044916484390510612) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 1044926379994693668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 136347495497768) (lf 2214830105) (lf 2214830105)) (node (lf 12249052438445024641036) (lf 6272559592575707807752) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852679251) (lf 101166478721066) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 131956428636256) (lf 25841409253391) (lf 25841409253391)) (node (lf 104575551798932480008470554) (lf 108860778528776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360888) (lf 14764703804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 1116971880478736400) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 9298122896727891165262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 8560280119092047478796) (lf 942187) (lf 942187)) (lf 8658034801)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1044926379995160614) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 12348489764) (lf 1925227) (lf 1925227)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 138550143057966) (lf 303139) (lf 303139)) (node (lf 16175079569) (lf 74770817515528) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681396) (lf 107764085456946) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 702640716170477700) (lf 11678277678) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1974417) (lf 1008905279020564532) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029609626) (lf 666609713080860684) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 127556503011396) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 10200875032) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 1004384089891045384) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 801722101559345172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 1286173) (lf 1080949679992668188) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768226848834) (lf 129749620613180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792478797) (lf 1098986069003108388) (lf 68726792478797) (lf 68726792478797)) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 56628003266567) (lf 131953610063926) (lf 56628003266567) (lf 56628003266567)) (node (lf 8929206034056095482002) (lf 8560036922513145774088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513076) (lf 9003001997752602951730) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956871) (lf 16644333688) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 131948912148552) (lf 33538930286643) (lf 33538930286643)) (node (lf 105181121531399715726917660) (lf 6789149493632830849036) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224653533) (lf 129756465823826) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838921751) (lf 6641611576436974796824) (lf 5838921751) (lf 5838921751)) (node (lf 1116994424628740248) (lf 1004413776973873164) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15906676933) (lf 9002893894868871446548) (lf 15906676933) (lf 15906676933)) (lf 3375377)) (node (node (lf 121506572230797) (lf 9150593952646429409308) (lf 121506572230797) (lf 121506572230797)) (node (lf 1477237857281687620) (lf 990902975072010314) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211023) (lf 8560054953404329705510) (lf 7584211023) (lf 7584211023)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 1138821) (lf 1138821)) (node (lf 778255) (lf 927837185984806952) (lf 778255) (lf 778255)) (node (lf 1053962173196812426) (lf 6124949611188743929864) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 8560172046994641551398) (lf 16175194349) (lf 16175194349))) (node (node (lf 83572078723204) (lf 3383707) (lf 83572078723204) (lf 83572078723204)) (node (lf 10920940896786378424328) (lf 16912449612) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 103367511432038389123694614) (lf 909801896486076424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710259515448) (lf 1062957271447273532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731940489) (lf 9664266256) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 1008923970718318668) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827023) (lf 8117450174931155845132) (lf 1827023) (lf 1827023)) (lf 2105591)) (node (node (lf 101715094462613) (lf 810733698323644444) (lf 101715094462613) (lf 101715094462613)) (node (lf 1423205656064114740) (lf 6375833636) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 62129453998121) (lf 1044928579017981988) (lf 62129453998121) (lf 62129453998121)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 6509830169) (lf 138546787221544) (lf 6509830169) (lf 6509830169)) (node (lf 12322920488879339945998) (lf 7231790284410349322248) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 8707746001783609655338) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 837759151089598488) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 138554572243056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 8560199052099731406856) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410180968632) (lf 1062970465587003452) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 1134986279256686608) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 8855446079352376918102) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 9003074034455920082956) (lf 1892581) (lf 1892581)) (lf 17249050865)) (node (node (lf 3959644179) (lf 136349911810076) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 882803389875388466) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 107756703416356) (lf 7181262891) (lf 7181262891)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3260781) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 12080218164) (lf 1368227) (lf 1368227)) (node (lf 131956429406352) (lf 9127100424) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104933028083) (lf 108863597101106) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771370446980) (lf 12215148598) (lf 85771370446980) (lf 85771370446980)) (node (lf 30240126951443) (lf 100060658991158) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725987057755) (lf 81373255860236) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 8707854102468317904964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876933) (lf 95667712540696) (lf 10268876933) (lf 10268876933)) (node (lf 31339638497305) (lf 909801897895477256) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258181) (lf 101165002326036) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 33537319477269) (lf 963856087936237596) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 13154115652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590604) (lf 14764703780) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 12482871354) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16443400389) (lf 93467615510536) (lf 16443400389) (lf 16443400389)) (node (lf 8121147447) (lf 1044936275599523896) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 1116994973108994106) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834789) (lf 981897974504865864) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980353243) (lf 8560036924712169029644) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 129757942218856) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429659287) (lf 810731500911099928) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949035) (lf 1062972117002059788) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 120956211920916) (lf 7047274567) (lf 7047274567)) (lf 3522833)) (node (node (lf 121506572181645) (lf 9298275991627431346204) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 14093639762) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 8560090982201348735014) (lf 16175194347) (lf 16175194347)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1138823) (lf 1138823)) (node (lf 1319055) (lf 1008905279020367912) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974511) (lf 8707773021182350671910) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380318601250) (lf 136353267253326) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999917328870719638) (lf 1044909887320457224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 1062958370958917692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715081) (lf 123154966773776) (lf 10805715081) (lf 10805715081)) (node (lf 101167217918100) (lf 1080983764853276748) (lf 101167217918100) (lf 101167217918100)) (node (lf 12987084341976450695200) (lf 108861046964236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 101715094446217) (lf 1116978477548240924) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 778276) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 891810587452260388) (lf 136905372803303) (lf 136905372803303)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 1319069) (lf 1080987063388209192) (lf 1319069) (lf 1319069)) (node (lf 13893197967) (lf 81372987424776) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 9002839868166017318962) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143932939) (lf 10469531676) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040452267) (lf 95662612480046) (lf 16040452267) (lf 16040452267)) (node (lf 138003542139035) (lf 120955406614536) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 1099008059235991612) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 9298122862643030704144) (lf 14161436819) (lf 14161436819)) (node (lf 828762948696850582) (lf 9298167939321234718810) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1876131) (lf 882786895388770324) (lf 1876131) (lf 1876131)) (lf 17249018081)) (node (node (lf 12550643867) (lf 8043591149838238384156) (lf 12550643867) (lf 12550643867)) (node (lf 11953940561512599404548) (lf 12348809272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 127550328635428) (lf 15906726059) (lf 15906726059)) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 55528894308389) (lf 123157382692916) (lf 55528894308389) (lf 55528894308389)) (node (lf 12470512453668972421186) (lf 1098953083654012936) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 139104933028069) (lf 8117477217419641045042) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 589891) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 102259682246714) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605853) (lf 828739301008506892) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 120959835799626) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147925125) (lf 10201137176) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 14966390792) (lf 12416639157) (lf 12416639157)) (node (lf 7315693605) (lf 9932603412) (lf 7315693605) (lf 7315693605)) (lf 3457287)) (node (node (lf 51131384569869) (lf 1134992876326453276) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583311200390) (lf 1062972120760156228) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1135039063399416036) (lf 1044956066809085988) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 14362001480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832672917) (lf 7231925392399170682888) (lf 14832672917) (lf 14832672917)) (node (lf 16712130803) (lf 108863999754296) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 684626313029550096) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 1080981565829988424) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101304989) (lf 8560090967907697573900) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 9003056064037875679324) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 927825091357114392) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 828743701672427540) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 8707854076080038838292) (lf 16577798375) (lf 16577798375)) (lf 3326229)) (node (node (lf 990879889489084556) (lf 12482723880) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 50033081278475) (lf 1062964968028889170) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 101166210285606) (lf 16040943823) (lf 16040943823)) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1826971) (lf 113254932742184) (lf 1826971) (lf 1826971)) (node (lf 59929625468997) (lf 8559919828922833928200) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952557) (lf 9003056034351061729318) (lf 17248952557) (lf 17248952557))) (node (node (lf 9597722763) (lf 734172510832263184) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 123159932829786) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1794139) (lf 8560172030501967134728) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1044946171204288572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 810727102596153360) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1117015860944044108) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 9002920912068589207564) (lf 15101304993) (lf 15101304993)) (lf 1153058960071049438)) (node (node (lf 828750302635278484) (lf 102265050841116) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 565315) (lf 882796792805621798) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 1044932977064558628) (lf 131957033582820) (lf 131957033582820)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 15100813465) (lf 11677532206) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092016033906830) (lf 747672307484622856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 990889780730888242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474236461066) (lf 548904) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071952929991475342) (lf 98961147363380) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003407790235) (lf 8560280116893024223240) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 8707773037675025088580) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836929063844724740) (lf 9298167898639304491024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986125593821334) (lf 9298276029010826690656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 6567788569145960087572) (lf 1892515) (lf 1892515)) (lf 2105569)) (node (node (lf 12550627467) (lf 927827290380369948) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 115455096930364) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 13153894436) (lf 16846250155) (lf 16846250155)) (lf 3506479))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 10773348927598900822020) (lf 12214403126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698602707) (lf 747672308961034248) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 120958225186866) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239495) (lf 14362632278) (lf 3154239495) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 113254932774984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718491165) (lf 990868890009763852) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 8707854105766852788298) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 123155503644696) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 882782499154460684) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906709733) (lf 7453367392674450538516) (lf 15906709733) (lf 15906709733)) (lf 3195149)) (node (node (lf 85837127663780156267462668) (lf 8855401011470265925660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259987013) (lf 14966898758) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554573168868) (lf 1099005860212703268) (lf 138554573168868) (lf 138554573168868)) (lf 3260741))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 16643981384) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960373522580) (lf 8560090965708674318344) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577880279) (lf 127555697705016) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 702640711807500304) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 1080983764853276744) (lf 64325524332597) (lf 64325524332597)) (node (lf 1826911) (lf 882782497342455820) (lf 1826911) (lf 1826911)) (lf 1056831)) (node (node (lf 31337759285257) (lf 1116976278525280280) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451504287898) (lf 945837291984273428) (lf 137451504287898) (lf 137451504287898)) (node (lf 16040911015) (lf 91263491948580) (lf 16040911015) (lf 16040911015)) (lf 3473689)) (node (node (lf 270359) (lf 14362001448) (lf 270359) (lf 270359)) (node (lf 99740291179273090748661770) (lf 15571083368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 909818389160493094) (lf 1974385) (lf 1974385)) (lf 3391821))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 221199) (lf 16912449576) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 1062977062656868447) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 1098969576328626214) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 684626317392527492) (lf 3506557) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 15033172044) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426780905495) (lf 8560117987306438590472) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 13153894460) (lf 2039929) (lf 2039929))) (node (node (lf 9731956873) (lf 95667175669776) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299813) (lf 981897974504865868) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843423) (lf 1098955282677465100) (lf 1843423) (lf 1843423)) (lf 909407)) (node (node (lf 10330428900450345598984) (lf 8855419023669752184856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 1062930883168428052) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 1062940778772611108) (lf 1908841) (lf 1908841)) (lf 3473693))) (node (node (node (lf 1089541) (lf 3244381) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 138546787188776) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285601153036) (lf 6567707497755597504520) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679219) (lf 11408998442) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 89619861930000) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 136354475212896) (lf 61026049810471) (lf 61026049810471)) (node (lf 104576584825608357357961242) (lf 8707754990291166740488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284664) (lf 15570108476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 963849490866470928) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 8265123242996786741326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942147) (lf 8707854071681992327180) (lf 942147) (lf 942147)) (lf 8658034785)) (node (node (lf 1946378251) (lf 119857237147676) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 882798991828877354) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 1044936275599491108) (lf 8255283307) (lf 8255283307)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 100067638165556) (lf 319523) (lf 319523)) (node (lf 16107962574) (lf 882780298319003656) (lf 16107962574) (lf 16107962574)) (node (lf 13724918087124272316468) (lf 8560172053591711318066) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 702640716170477700) (lf 12080021539) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107552912) (lf 1135006070465986612) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956382669815962) (lf 666609714691473420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 129755526299716) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925139) (lf 810731499300388888) (lf 12147925139) (lf 12147925139)) (node (lf 31339772715033) (lf 747672311309844488) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876069) (lf 97866467393556) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 15944730714125) (lf 1116978477548503068) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 909834883244310596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930637) (lf 13288128548) (lf 68727060930637) (lf 68727060930637)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 136351656640566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832787653) (lf 8707610875103090622472) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 8707908135768241799218) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 16912769148) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 136347495530568) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101305051) (lf 747674507984289804) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527069) (lf 127558113624156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10268893331) (lf 6715398552731947221016) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 9396019212) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 108861583835156) (lf 16443547845) (lf 16443547845)) (lf 3440913)) (node (node (lf 88521223348365) (lf 9298167905236374257692) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281687560) (lf 1044946171204460618) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584210991) (lf 801731997163995174) (lf 7584210991) (lf 7584210991)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 98960878764072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 6567671468958578475016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 8707745999584586399782) (lf 16175194349) (lf 16175194349))) (node (node (lf 83572548509830) (lf 3408255) (lf 83572548509830) (lf 83572548509830)) (node (lf 32438747488267) (lf 119860592590926) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116164807) (lf 945830694041911304) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 1098986069003108412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731940489) (lf 9664299024) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 1080981565829988428) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843297) (lf 8560172032700990390284) (lf 1843297) (lf 1843297)) (lf 2105583)) (node (node (lf 101715094462601) (lf 85766739132444) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423205656064065564) (lf 107758515421220) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 66527500509225) (lf 828760191729549348) (lf 66527500509225) (lf 66527500509225)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 6509830161) (lf 1117005965339246632) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 7305577260705321746440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 127554758180906) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 1116982327987077144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 138555109113976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439131) (lf 8707773004689676255240) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 1098999263142838332) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 7896134284241535614992) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9298167937122211463254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 747678904554389524) (lf 1925349) (lf 1925349)) (lf 17249050849)) (node (node (lf 6107389979) (lf 138548935098396) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512800755778) (lf 11946156082) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040960235) (lf 111055640952868) (lf 16040960235) (lf 16040960235)) (lf 3522857))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 113261777895476) (lf 1400995) (lf 1400995)) (node (lf 16107962512) (lf 990866690986508296) (lf 16107962512) (lf 16107962512)) (node (lf 16712114419) (lf 8117459203021131530290) (lf 16712114419) (lf 16712114419))) (node (node (lf 85771571798148) (lf 12483584058) (lf 85771571798148) (lf 85771571798148)) (node (lf 32439150206995) (lf 1116992771199664182) (lf 32439150206995) (lf 32439150206995)) (node (lf 53332555816989) (lf 8707529812508821061644) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 8707908145663846449220) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147957909) (lf 98966247473176) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119913) (lf 945830694914506760) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258149) (lf 9002839851673342902292) (lf 7047258149) (lf 7047258149)) (lf 3326211)) (node (node (lf 33537050976269) (lf 981870486714155036) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 14966882372) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091627) (lf 15570108452) (lf 139104396091627) (lf 139104396091627)) (lf 3244349))) (node (node (node (lf 13745036271621) (lf 3408249) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981531652258) (lf 131953878499386) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14161584277) (lf 8560054936911655288840) (lf 14161584277) (lf 14161584277)) (node (lf 7986798679) (lf 1098979471933276216) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222791) (lf 123156241842252) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 1008919572671742024) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832853149) (lf 8707610877302113878028) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606910172) (lf 134155988795496) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159251) (lf 7896017195049270280216) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 81370236092436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 127553281785876) (lf 7047274535) (lf 7047274535)) (lf 3178773)) (node (node (lf 720662262378037388) (lf 11677319208) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 14966997074) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194343) (lf 9002812839971183280166) (lf 16175194343) (lf 16175194343)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1826977) (lf 1080962874132037672) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 7748263089678137262088) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177961) (lf 127554489745446) (lf 16175177961) (lf 16175177961))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 119861129461846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951382) (lf 1098953083654209544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 1098987168514752572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187977) (lf 131951059927056) (lf 1187977) (lf 1187977)) (node (lf 134152768102578) (lf 1117012562409111628) (lf 134152768102578) (lf 134152768102578)) (node (lf 12987084341976450695200) (lf 111060070252556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056415)) (node (node (lf 101715631349897) (lf 95667980976156) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515681) (lf 1826852) (lf 1515681) (lf 1515681)) (node (lf 136905372803301) (lf 909824986230177828) (lf 136905372803301) (lf 136905372803301)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 15100813469) (lf 1135043453861691432) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 8117233999950018412552) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 882803388063383602) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 89620667236380) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 927837185985019950) (lf 11745419407) (lf 11745419407)) (node (lf 138003407855819) (lf 127552476479496) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 108864805060676) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 8265123208911926280208) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 9298239996915272777818) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1925351) (lf 9932406804) (lf 1925351) (lf 1925351)) (lf 2105593)) (node (node (lf 14698127515) (lf 8264952078723155656732) (lf 14698127515) (lf 14698127515)) (node (lf 15369543813) (lf 14966784056) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 129749620326436) (lf 16040943819) (lf 16040943819)) (lf 3359023))) (node (node (node (lf 79187223900077411688054791) (lf 3408241) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10773348927599102173218) (lf 131953475846196) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12470404365078690807826) (lf 6272640657369000624136) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980582645) (lf 9002920932959310135346) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 1597512) (lf 3154255887) (lf 3154255887)) (node (lf 102816619602099) (lf 1008908577555447866) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057741) (lf 76969840771084) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419772) (lf 127556905664586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6641530511650192507012) (lf 10201169944) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136901614297269) (lf 990866691188293640) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564549) (lf 1062930883168141332) (lf 7852564549) (lf 7852564549)) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 7896134290838605381660) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 909835982755938374) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957302051044) (lf 1062970465587003428) (lf 131957302051044) (lf 131957302051044)) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 14630469704) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443482261) (lf 7748434226463977652232) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 111063023042616) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 684626313297985552) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1117010363385823304) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218653) (lf 9002812825677532119052) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 9003074085033454960744) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 981868287690866712) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 882786897200971796) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 765703198936973348) (lf 15638257863) (lf 15638257863)) (lf 3375385)) (node (node (lf 990878240020267148) (lf 589864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979607051) (lf 14764728412) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911055) (lf 8560118003799113007142) (lf 16040911055) (lf 16040911055)) (lf 3244363)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1237135) (lf 119852807815208) (lf 1237135) (lf 1237135)) (node (lf 51132458639373) (lf 8707493781512778776584) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974509) (lf 801734196187250730) (lf 1974509) (lf 1974509))) (node (node (lf 10403029131) (lf 89619861667856) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 131956025983066) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398278219) (lf 8707745983091911983112) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 1062960569982206012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570207763) (lf 79169938063376) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 1135030259721961548) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 120955675049996) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658067577)) (node (node (lf 828746454143238280) (lf 10469572636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 909818390569893926) (lf 581699) (lf 581699)) (node (lf 136355080093924) (lf 1098976173398310948) (lf 136355080093924) (lf 136355080093924)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 1319057) (lf 11677564974) (lf 1319057) (lf 1319057)) (node (lf 16175079631) (lf 765686706262540296) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 1044932977064640562) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474035109892) (lf 102265520603176) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1433745) (lf 927840484519903284) (lf 1433745) (lf 1433745)) (node (lf 9224371956933029675210) (lf 8707908112678497615880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 9002920942854914785348) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 85772107743256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 630578720997998600) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 747678906030800916) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 14698111115) (lf 963856087936204828) (lf 14698111115) (lf 14698111115)) (node (lf 56630151028807) (lf 1826876) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772246187) (lf 990899676335603748) (lf 15772246187) (lf 15772246187)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 12214435894) (lf 1368103) (lf 1368103)) (node (lf 16309215443) (lf 7231871349203642138632) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 127555295051826) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 14631067738) (lf 5301723143) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 117653516157000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839492374438441861196) (lf 1044912086343516172) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 139105067245805) (lf 8707908148962381332554) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838675991) (lf 131951596797976) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 1004410478438940684) (lf 12416622745) (lf 12416622745)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 9298122869240100470812) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 945866978798223434) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1099008059235991588) (lf 1957999) (lf 1957999)) (lf 3293509))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 16912449608) (lf 57728185999399) (lf 57728185999399)) (node (lf 134155184259220) (lf 8707664918298619166728) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 9664004112) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 1135026961187029064) (lf 31339638464533) (lf 31339638464533)) (node (lf 794719) (lf 909804095509331980) (lf 794719) (lf 794719)) (lf 1007735)) (node (node (lf 84626873552489231146975240) (lf 1134990677303197720) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 137451504222362) (lf 9932890132) (lf 137451504222362) (lf 137451504222362)) (node (lf 16577781959) (lf 882796790993436708) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 270351) (lf 14630469672) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 15838576735) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 11140562982) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p24823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b4012811b1ede35341d9813d07ba05ec73a808907ae043c2188f8b99f2105473b4f6f82361e7c3a687df0f2e1d04405839d1e3e3a042a38129025638cc73c862708b20ecc2428f6e9f13369401d82450a8e09727b8c03d1ee13e1e6d2803b1e3e3a042a38f7f0fbe1d343cf803b1f0b39ac7c1c2451f030c1c12e4f7f873a0ed27bec5ab0b953dbe299852d07ba0f6473a40059ede3db473f80051cd53db62b28da5007639c2002cf6d1c4a3dbc02f8e750ada01746fa804b002e36942d58001048e3c7c74085470a6a14c413d830704ae1e5c3a087a30f621efc1348299000a0c741b382e11c653db602e8df5048e3c7c74085471b4a09ec1838f6d04ad3dee06281e103ce088a048c10d01213dce3678e6a9edf3dbc7b98da49ef31f6c7bbc86b10953dd615180f70bfa0b1a7b9c05d1bea091c78f8e810a8e09ec320c64104b5096612385471b4a09ec12c4f6f9b4a005c025805f1cea3dbc73885651cfe1e5c3a0883d0f621e8c02e8df5048e15b41cf800b1e3e3a042a385350a6209ec134831d1eda38942d5852b0c4e38cc17083670532025467c8f71821a03227b7c79f0e9a1f7c1cf854707ba0eca7b6c52f0a6a017c73a856d00ba37d43cb87410f46012c123827b04ce0a8c14e4f6b860e3d7e36786489e3f158c73f8f5f1e3e36942b38e71007609142a385350a5a2edc12e82e704f60a1c6fa8c8300ba09c415b81151a9a0c147354f5b9eb61ec208ac5350a6600fc0128125032204540434f598a6a14b413d8f589e3f36942b38e7100760e742b18e7f0a8e3da478f802107613c7e6d285631cfe024c00a85671ce200ec12285470a6a14b43eb87df0e821d343d8879f05ce09ec6fa827105620a8c78f8e249ed3104c2108f659cee028c67c4f61885610c473a856d00a20f227afc79f0e9a1f7c6d285671ce200ec1ce85471ebe39dc20983b49ebf36942b38e7100760e742af8e7d0a8e14cc29683b307ba0f8c73a8c830862017c1eb4f15902221947a786490d9a39ea3fac2450a8e0974320c3071cd50efe3418177067100860108e771ebe1f7c3a6879f0fb61d1c3af80a319f23d942a380931e2a02ea010cf65073a151c2968093004200547b087d70fb61f7c3a087470e9a1fd441e884b0f3e3da473e855d0abe369473f8e81048a16a42e6825d07fa1904215852b07ae0efc73a4f69802a00341f18c831ecf045c0454f65976e00d401c802f19f235346418f63813e056a7b0c39d0a8e0ed27afc39d0a8e028c67c803507693d763fa8f5b90f21f5a7accdf51eaf0ac41384f15814633e401a80ad1c4a092478a82591b493cae21883d69e2b03dc00a800d00f2022c641478185be38ca3a9c5651cfe369404987531a9a1e0467c841b0aca39fc2d483a10ace3a042a3847508de39ec73c86cd093e3cac78a83fe8f0336943a98d4d0aca39fc2d483a1048a158473e854701262edc04f815b190600b4143847508de096473d8e790f2e105c24f87410fea0ffa3a9c5651cfe16a41d085671d02151c049824517662ed401b830b0ea633e40508e251ea61e5c3cd879d0e821d1c3a4873f0f621fd4425877110ca0a643c084171cf6119c7a58e790352189408f86490d9e01323c0c5a907420ff42e5842b0bfa044c22547538aca39fc2d480931e851d4601a82490ab609620adc015001a02740878089027f06440c58222809b04fc09e8009044a056c0ed87810f061d4c3a8878d0ef2083c02681869eab047c09f4f538ab20c2c12e4f518d0605dc24b4f4f893a12ac73c8f4d8746189408f845a9e97091423984671d0239e4185811f04ba3d2609f8f478f3a214c3b84f438aaa00cc12283a108363d0c740830b04ba1e5c3cd87410e8e1fd43af884b07fa02ec7a2c5cb085603dc2fe844a9e870e8423684731cf239ec24f81d108320ffc05f87f510f21d6a7a0c6950d361c7279fc04507713cf60af866b1e77061c79cc6911e6f1dfc41c88769e6b0e4c0ae866d064e3cce34887c1111a21b2798c6bb0985024605080c4811f0244005808e9e530ea47944f2f8af20cbc03282729e5b0494111818d02ad3cae2d484170b993ca62df80ad0815049e362837a824b049c09282229e4f0e942b283b880e701cc03889f68de714342fc843c8de31bc438586f29dfb09441888efc8fd720b43f54f25911a2152791c8790fe93c5e3a087e2800b001400182f11e2d3c8643c87b09e3f16ac14b4f1d8e92204278dc745108d3c662b08f129e2f0da431382d48fcb1d143f24f0f805e00b401480271e1e3c4c66c4f158fea21e442447a590f61e92789c3a507713c46310859c9e1f33642b08cde9e1b21e43d147b390d61eca785c8350ed321743b445dd82e205d401245d98bba14bc2ec416f82e605bc0124f0982d2059c0124f078d7606dc2614f0581ae0402781c06904e53c061868eff82520b7277ec1290c620b7271ac213043207d2718c1b3036e10326cfc4211d09363e10a821b03e933c61ee83e319490b9e122825885cb0b941738e3085d733c466b82f51a0d0b9e1758db905ce390a172cd8f05fa0b9417c8d9e85d70bac1808d909c6338c46c7ce3505e20c1c6c74e359b560bb471a4e319b4238c417a8e6e9df701840328222998b3bec77e8029005a331277ecefb184200cc6044efb805600c401b8c0a9df33be4691841f1dd13be6210841d1a3d) (q (ReplayFast.packedGroup 6 0x6823a0c6b5035e0dba362c6c50d5b17b438e46a98a0e13d428f43b9808e0ee2320c6570dd907e631d813505b907de0fb821103f1151e2b88055079514a6173852780fe0ebe3cc811590f61d62026c10f011500162a380051cfa15842af8da51ce23a0401d8f851cd61e7c3a687df0f3a1d2443280051cfa1584738839d1b4a00ec2a383b5000a39f42af8e810ac239c42ae8e7f1b4a151c299852f08263da420e8e771cf610347b584ab0c4a39e2002c5470a6a14c478f8e81000a320c1d781151cee0e846d28245050e01346fa856f009e190473883e30a521d043d18269063a149c12d82e306160bd46a68eff1c65149e1f187990e8a1d6442385268c830014641804d1bea013c2b78da5050e09141d781151cee3c7c74085470a6a14c42b28e7f05ce1e5c3cd8e6b0e821d1c36783070f4620f43e782691f120c743138f571c660b841b3838c809b001464183af022a39dc3548e250136369414385470c82159473f82e70f3a1d243b8879b0e8e212c3cb874110161cfc2d48f1f1d020edc3a9804d0b9a106c67c8113019101362d4824507422ecc5da86cd0d9e39ec23384751cf23534312811f1e963d0c185804d0356116a354c00519060ebc32081151cee14d429782b10ea60a72320c005190639c41f183af022a39dc1d085470c821e7c3a687df076519060028c831b4a0a1c12283af1e3e3a042a386408a531f5c1d94527848e15bc140804f04ce01fc7ba85908a471af438e44918d5a1c3435443af805a369208ac1150a6614bc1d7839f1cea10c420543af822a001464185470a6614bc6d2828708160b9c3cb87410fc63d8421883e11ce9095e7bb879a822b00146418547014633e401481151ce20e741f183b3000a320c0518cf90052151c3ef874d0f3e36940adc28705cd04560028c83014633e401480ad1c4a092400a8f1f1d02151c299852d0aca369473f82870b560b9c3cb879b0e821d1c41e884b004239ec2338e7907461894295856d0229008636684230b99001678f8e810a6a14cc298852d000a005400e809304ae148c29285290c4a189c73c8e33004239c42b28da51cfe056c73b80ad0146389467c80330fea1e5c3a087a30f620a6478a83671bea0b8413d831d04d2015473a83d90922123c19d415b800a00843a98e7080433c7c74082570a4e00142a3815b1cf63d3c01083af0fb61f7c3a3874d10961e7c3a88f6d0f01056e78f8e8104ae189473c8005003a14cc298815b1cee028c2558cf908ca00d42428f1f1d02189473c84ab0a4e148c2a385330a5e101c21584311cea0f741d983c504b33c5c3eb415b9e3e3a0412b86271c6614a42928005012600742a385350a622edc12c8cf9013e02847128f2b082639fc7b68da51cd63e0c3cb87410f620a641b382df02b60c6a795c0051e3e3a0412b86251cf2151c0108f2b0fbe1d343cf846b1a9a00e43c0cf851b491d4678f8e8104ae149473f85470ea109661d68f1f0b0e105412c85688ea33dcc2e64257800a095c73f85651ce21d443c08e25014202b47c54f4f883e10447b247818ea2095c73f8da5048a15947388f6d000a024c00e800d1e3e3a042a385350a6239ac7c187970f3e1d043a687b10fbe3d3c67c80a3021a39dc06784110b5a39ec14c81ed06ce0da418d87809e9f1d4412b8e7f0aca39c41ce8f6d0a8e105473b861f022e0ecc1ee844b086239d23a8c2571cfe15947388da51eda001478f8e810a8e008479587df0e9a1e7c7c242598a8e3c7c74080050aca39c40108f2b0fbe1d343cf87db0e8e1d7c6d28f6d002a3d3c73b82591c4a3d6417342598fbe1d343cf87d70e821ec46d282450aca39c404980150a6a14b43a885ad04f60a5c12c8df49e9f0914049801d001a2edc05580a7017e3d4c12e81c51a9a0b8c09f815684af095c6d24f2b873a0eba12bc5c3000a3c7c2c385690ea63c7c0028e811cee028c67c803304ae37d478a87b10e821e5c3fa4f15800a39dc0568e250b56091404980150a6a14b414b8259854609c212bc005014633e401980ad1c4a16ac12280150a8e14cc296856f04f60b9c3cb8741107a14ac1cf81159e5639d2002cf1f1d02151c29a85330a5e00146d282451ede3d3c7388565008239fc01281151a9a00dc7ab82571bea15bc12c87970f3a1d043a4883d1e2a3e261d085a90a55095e78f8e81000a14d42998da51ede3d3c7388041004a3d5c08a8d4d006e159473f82450a8e14bc29682571eb209c471282a30b5609743cb879d0e821d243d8829701363c5678a8e769eaf18943138e79026a38ca12bcda5022a353401b8f1f1d0200147b782450a8e096c3cb8741107a1ec43ce87490a6a14cc7a78e71008200942b28e7f0a5a2edc12b8e250b563d5c73b83a1013614ac14b856d054639d413a83d908c23d427abc5470a6614bc78acf150819095e00285350a5a3d5a08acf1f1d0200146d28f6f0a6a14cc7a78e71008200940948e330c4e151c2b28e7f022a3e241228256822b369400285350a5a2edc13d8df504e20adc08a4f8d848a00cc12e4f898f3a1d2443286490d9a11d473d4f878b52172a7b7c5350a660c2c17a8d4d1c6600fc09480249e9f3e1c78f8e810a6614bc7c487970e82202c7b7803d007e33e46a68415083e39dc73d8f4f08193dbe7c4879f0e9a1f7c3ce87490ee23e1c6d2803b073a00142a385350a66) (ReplayFast.packedGroup 6 0x20b61228f46876b0e741da48238b5a3c523b8c5010ee11f5601b8f528c8315647c1404d807a0132200c72b0c810ab61ca82ac852b092414a429984920a6214bc249052d0ff61d08400878b0e7c1e243cb873e0f2a193c393064d09a6123826884cf091c13342af872a0aba191c3a107f90b561c9832285570e54155425b848a096a149c24905250976122825c8497092c16a43b1873a0ec222cc3a308b10f1e1cf83c687930e7c1e443cd873e0f3222ac3a308a9115e1d18456894b140425244a98a0212a2216c5050859128e28084a28f1b1f543c647c98faa1f223d7c7d50f5d1db63ea876c841f20e4107478990721e22403c839100d1f4e41c88228ed720e43b5477f90721dfa004c7d300111e863e987a08ec71f4c3b1474b905a1d2a3b0c82d0ec1204e416881280af217402b485b90ba216a402c85d10091fce42e87f28f7721743dd47ad90ba1eb240cc87310311fc643987f090cb220443f481f9102207a3fec8810ff91f3644087cc907b223441e474f911a1d3a40ec88d1039205e44688168fff22343ff47cb911a1f2a3e0c88d0f81214e42988649053214c41447d190a61f42413c86b104d1fde43587f68ebf21ac3af479590f21e5239fc8790e7d202e43c880a8e13224c384488b912e1c22421c88f0e11210644a8708907f2244384483d91161c22295c83f0a551e5641e852a8f27210c2954791908214aa107c793041d1e3e3c8820e8f1b1e5410747558f1e083a3a7c78d041d015e3aa805680131d3c004474b8e9600223a1c74300111cfe39f80089f0309142a88f8086df0e441b7437187220dc2253c501094d12262818488891b140c246448b8a06122a217c505085d0fee1d083fa87ff0e841ff43f987420fe222dc3a308b5145627f85148a2313fc288451389fe144a7e0c24f1f813cc62848f309f4b141c7d24f9f849a3e7a7bac50b1ee93f561af8f249dff160c77f4fd3845e145a719c3a91c6539e61d48e788fb318ec3ec475187521d427c6c5551f191aa611b86a88e830e443a047cf87521f3a2a3c39f0a8d0ee61d283b89e7f0e9479f4f0789e23c1a21ec50d08790a6e127829a853b093c14e44bf8a1212fa204c3a90811101e1d484069e0309447804273849a09ca137c24d04dd09d61268274853f093c14f42d984a20b6216ec25105b911961d5846484db093413643d9874e0f6224dc50b093512662858498892f142c24b42e184a20b8216dc25105b50b7e12882de8543093c15043d7874e0f5a1e9c3a707a50f561d383d488170ea4205440d87521032249c50b0925125628584948a3f141c28f44c78a12131a261c5090985130628484c0898b14242624e31875238c21edc3a707b53e261278f889ea3142c7a841f984a207e27e8c0451e313cbe1268f2e9f9f00fc7d081569f9b060c7e5c8330ef721cc3bd4fc98296066a7e3c03907653f1629c86648f5721cc3d54fa782da3e9c0cd481b9072206a3e1c8730f853f0e0da81ee9f830acc052829c9f7f2ed43d44fbd8b9e17442a243db80d2160c1ed40ef84a21af435b82e081d703bc075802487670e741d94fbb89e6147a7dcc6bb09e21bb27dbc55d0b3d3ed6114883b03b21e2e3ea878a9f671af41bd451989fe14627d8c5790b3d3ebe6488c19039e30d27d6c5ef0bda151219ac16b066930de419887190e621c260dcc95183a073c61c4c119822306c0e981d51811306e61b81cf183530466158c1103a2324a7d5c05d1f5300fc0434d1d8826108468e4f69873a00e409e8f6907653e9e28587b11f3e19fc24c497992f201d44924fa5847a147a7d1cc5d1846073c6064fa1802e021a7cfc05d04e53e762c0857d0e390b4e12582d29f3708c40cc4f998d7a0df2356c72d0d593e5e398839a9f2b08e40d04f93849a15e41374f2584760e6a3dbcf250f6d3e4606b82ae9f1f1af41bf4f8b836a07d27c4c5bf015a0a7a75bc71f0c861b6268cc249012a0a62686cd0d1d8a0f8475b4d0d87c60f7c7694d099a12346468684131a4d34666848d190822344268dc3e30a9a0eca68cc4171a11103e219840e9a13346c68c841d1a113e16389870b0d553dd60b684969d9b106420a8ecc9ee700d41da4f6f842208640cd43b58aa60ed23efc82d0fbd3db6108821903413d1e08f803706163d4c7a3813c8ee720b43b948118ab20914408880b10a621e43ce886304b60d4c3234f698fc21dd63e987749ecb14dc29c86c88f63160c3d84f618e7a090c1cd4f598e621bba7abc5e7072a035c156451789fe1ca428b4f4f8aa200b47c14f4b8aa21b3c2e64f438aaa16ac12480951f1a0a5c79087969e571efc3b746a18d321a8438e4f1f857a029c079840a9e2b026c14b47bf90f21efa781ca870b8e2aa20d1c1a30ab2155476841a39b8615446e2419f833e084c0d147d9826a1192192c3930649045608a87d89dff0ca43d84e7981461022719c1b7036610225dbc50b0bba00940d88222976b22343db4bb389fe145c0eb887b90621e0e4408782909708ec423c16d034120de33687488feb3c943ff47e38d721adc2a240cf899e2a12065c0cb001a033a138c24d04e11f3e051840a8f63093478147a38abe1a7c2cd4781840e03fa3b8c1ab09511d662f386068ea7179c13082ae8ea3028c206474d907220da3a4c39304c2179c1578209064d1d1e021812500491d160b5823b06b2))) (q (q (ReplayFast.packedGroup 6 0xec2330c6610dd544ae05580ad06fd428634190a0a25314bc296843107ae0054205512780760972892c033005a304a891cfc91efd448602f804ca23f1efc3cb511d8226032a88dc1230c52116a003c007049544660878f46a22f3c341335115801e00740645113802a0322888c1c50195443e007801d018d3de67bf8f790b95443628184589ebf18947af510b801e007408980c6804316ac01043ff893e0ffa12bc2570b95442629f82a0822b04541d947918fd61e4205ac0b50e7d1d563e18754a20f14dc2e951058a5a14dc2eb510382be3aec79bcf370305440629f86648b8b17143ca50ff85b60b6429c801704e943f601d905705cd43ee29b840aa06f40dc3e350f99e3a1fa21d7c3af05cd43de2d98750a1eb15941dc50f3802a031a878cf7f21aa1f82877c621088d0f162b683c4a1db18642ec50eb8ace439a09ac1350c760b82874c5b30ba5439e0208f12a1cb3ddc2e450e3a1ba02ea870c095017d437e2d58d18a1bb1d7c3cd43cb87c215b402883caa1b7214c3ce50d980823c6286bc5590c4e191c43490d58f420972869c05d04d943462f38604a19f0e44359883ca19b406417346358c7218d2865c6b30db543262b38f3ea18f08f40b6851f0e1a126281ec0e1207943160b6819aa0f741ec36a5083845e03648418518a18708b4860c1830ef620cc28c50bf83821b1c26150bd8e56195c35350bb8e6a1a9a071c0e301ca009285cc4f5216f1cd47f750b5835242ce359836e8d031a0419e5059845e4162858c22f0a3142be3398165064d12260af866b091142b63d08792a1570b2431f83189f4f3e9c36e47c98f9220ea854c5e50c091d1e050824f0e8d429e7818aa4a14b0d2c0ae866d064d28d62c48a34999b074c0ea8ccc903719ac75d88770e9a206c28c81fd0911428e8518aa3099e26ba851c4cd09b6269a7f3c58b1fcd42860bb849a9dbb08b40c34ebb8cd61a320d8c1b103dd04ce68488731d76108476e412f826604bc111509f9db2348c20a8ec6a13b171c55743e78b1a0f9a84dc45d092542662e38eec9df33be476150978e4e4076116901ca12b06d41115093836a0dfa828c07720a141de0b29076a01b02847e0c5b505391e2635a900c898b0704262837e8b47086c7e0837e8b43168429685a28f03089c3b587890f01346e05b82271a36424678580fea11f0594339820f0f8e0c92846c143029a00923c7c78f01fd405611790150201422e22e8496a113013c134508780ee061a842c2291a352c7635886da8eff061c3bf87c693cb42144f284dd1639421626d84d713a5420e2168805900a20d2840c12905b141fe0bb8498a0fb05b424c488b8f92222a83dcfa70a2941e61048100a0ef19cc1925075802e055a838d071030d409e8138802a0e71e2c0ed50718ef61d52837c271067541b622e8f50a0d71eac1455069807e3e0c01250679f06021a832c4790de1418e0db84eb03e9131614e829b0b7e1312830c819106540c6818842ca0bf216c301502d9e1640b240fc81f106141761ac8f60a0b708ac03a8100a0b3036407f5057a0320eca82ac817105e1462829c1b103660092828c15d030d413e0db81f4a09b163403c86031ea6040a3c7c7690f1d200640f8800a097163403c8fd8a093406c08050478462052c7b781eea08b06c40a281f2a0871c3438986ee90a31d8c4284fb99f7211c40f950418cfa1c7281fc3ed207b17ac21646358c6a1c7281dc2351f1540e678d8798a06f1d3428c50358d7613a43774ffd8e5e3ff2819c72f10f140c67ef80fea05f1fc41f34371844e346c1c38370a05b035c07f502b8e320af2814c7230a29052641a885b0ed220bc5da80d70bce1d6441c8281020105060a481410049409e40c848aa04b01dc080475d9e361d72811c14b033d40867f88604a03f08bc03b901d8a323f2c0c3501b8ef61d9a80cc7a10fc1405e03b8103202b3c2c28c50138d6a0fb4254501181c210ba807cf5301fd131e36384c6912b1da407f43718d6606a41c884db0e4608a427f882f10621f2c3c1886506e20dbc0ec81db0db61b6444a80950b56189c08e80b70b96212479087bf0f2a0a5c16986710bd220f27fcc5e51ff1222602180c6898b0704262478b8f1622227ebc1db1fae03fa806c1af0951402e10a821f033540260b5833aa00f057c0c35005836e1312801c5e50859400635884a89fff08c40a581f08c13070436384c48c07182437c86029ffb090c43c4ffb89ee3fba7fcc0d908593fde3b481009feb076c43d85149fe7090428f4ff19fc614627f7c2370a3d3fb61de83e69fd73e0c0454fe989ea07c27f3c5e50c0d3f9628a8fe38e9a217a7f0cf5302013f7e3ff87649fbb045c0474fdb8b1a1d62430c5eb055d1ebe3d788609fb304047a986069faf1da43c34fc99e3a1f727ddc21f03413e9e43288309f233c2c0804f8380b2016c1114f7b8e961e427b9c55d0b351e063c081da9083083c4204f6b81fe18147a9c76d10c13d1e01e80c51e6b00540434f1f84623f2278ac6b10ee13b3606c81009a371c8c5d9c4db0a29225e09a863b05bd225636c85510db5224e0218f7a881f0ea42074891849a3e9a408c3011021223e1148bb2911b0ea478f4837869220da440c34b1e6921fe2ac8f6a8043154401048798a0e3eea439c41b1d9921ae2108f7290bb00bc68d46ad8d721ab241cc3951f21) (ReplayFast.packedGroup 6 0x14628b5c1b506f945a62ff869122cf21c442c4cff90b617fa67eccff082633f28b2d1651b76106c66c51658842104c66d4ee1882a3412768c0a1019134b67688ee1082a34b28b1c38514d9458609682dca2bf057c80e42d380be0f5a08ec11d05a5457600a829c9e9300cc7a4508f8a06423a80bc22b202d103e2db840ea0a308ac828514b8262452a744c2291d11329e2a78ca6a2b700cc1734843806a210a7d5c54d1f5544f6018913ca07f038481f5013835e404a3a9c3950ea545662ad915882b700b40ad51258076449285ac3872169418e11b9062908f08f4423486b873a21aa42ec39d10b9208e12488228fab09143ea4fd58e623f52783c5091e0d456601d83b0a1e3156c8784297812a16ac14b507f8d0641fa2bac5730aea1c728abc66d0649455628a8805085d454e0db84c2a2a301ec1a38edc87ab019c1ea514f8af60f5a8a6c06304450bbe1778d4705da34da177c30505de3662709c3e307be384a8a5c21d1d3718d416f4e89899e1452742ce85083a104c74d4e859d12105c7424c79989a31e41768c90a29317d42a2514781b21794217513f84861cf428f5135815612cc20650f1807643c2893c72b0d45446e11a839aa19b19742485055845207627fdc7271d750b4e31382d29f6f1c9c116905509113eae1ee8fc69617127c20c89ce93b3142c2848b0a939b141c2858509139a276426589da92ff13344bf4fa1861e0b727b4c11d05e63da2585c4d9099e2c2a7bcc359033918be28585090c5e11927a2c6310cc93cae40b886c8cdf045c3374d19806e44d2048c03d0121329e143825a994b00540664b3781420a724f5cb3713d52ce62658b38994715bc2b683da967700740ab4b37966e133c59d415b8a9e056a5eec54f05cd2e8e06c901487b7142c2868ba307b62f72646c12905bd31c62fe844c98933f8c3024c35893e446a615c63102520c4416f4c298ab6449a612c00f1f412d46438883e968b1b9c27d4b41821e1122562c22d0e4e1454561cc370d2126ce0af822d0e463f3428a486986a63cf2433cac51366133c5614843882a3dfa416c4770dd5037e31882de81b7036c06f873e9027133c4bd47d9807643347bf47cd8e2e1c443c9c6630dd91dce08984488e13142c2848b0b099a2c4236dc2290bd21452337c5070a1a1122334c5070a1a111a323c7291fa617a67f186068b4b0f8c1f08bcf17ba0f541e9852b801614b4789452387561f621ffc1171f55092e2d9840683971cbc7fd41c78d8e07041bf413d8aa63de2090c7330d550376396852280af047431382f7027a3cac12540539026015c8a480dd07fe014c18586250082009c0068f8d0f2e202c22d849d081a0c2c7c687971e4609140908caa80a7009c06e91490ab20ffc89a830b048a189402083a30faa20b43cb879f0f3a202c3b9885308b611647aa86490c8e14040af81cb038e074438f86b10cd61b6c441888710321f4c24584a9012e1d2c0298b51041d0ffe023804118690376023804100ae047c8a4852b008e010408f85590c4a0edc013825d0ab21e7442986490d9603742ed8c3a81bb21fc61540578082011c02b811f1869015e8a480570c4a01040238027001603746108c31048a156404b83ff0f2e0974295c30718550ffe29b85a50746202c3ca873f08b212141e1913e81bb03748a441638c3e176206ec04101ba058c40983ff0f421f521ffc8130ab20c2c02080dd02c6015c2d28625004e0e8c40a88690f261164323868707fe15b41e187d50a6e1e5c39f8097195e3edc65643ff801614dc24283d900823292132c09708320ffa0b1c2450492314c2da8c3e81bb0104013855110ce03741228c4481bb15442d286250746058c06e879482c7009c2a8886700821e5c3ea8c4481bb009c2a8886700ae14dc312804100160e8c791880b08b212141ec80dd0e7e0f0c6248ca3024315443ea879f0f361d847a240dd812e323202bc041008e009c2d980571842314c2a888671889015e06e82c90016003c013804700820edc29585bf0b66169431283a3048a156402b825d023e04843cb879d16862d0461d8c251e421e54429887f1e86346432486470bd21acc38f866910861f341b740dd8082011c40980570246047c61340578ab2002c0078027008e01041db852b0c4a16cc2df825d0f3a214c32386490e3e09142d283a30f2e1e54405853708b6116428084850d620f645a28c6d0cde091404a8f430e7e0e542f4816301ba09941e180570e112d166388ca7012a0f0c39f481380823132295c52b10260bd417b8c209027309c1858c408a570b8c2df85b30a7e14dc31283a305be0b741b3852b1842314c61f811f0606092404a90df18861ed419488130e9630f422c8055090a0f64624452b8b7e16ec2db85b30a6e1694122830b0ab20c045a28c3b184a30a486f83290f66308c295856f228e30e28a4c0411975451e350859e9e8b3ddc7a251458aee0f5a8a1c53f053d3d267a48f8ca2833d5422d880b0edd44fe1ec8c2ea1f343e422a513d8612073c7aa513b8d7612fa89cc5b50bad3f061588fc0a26f187c2eb5135860a073c7a4825ca26716fc2064f458b52106c1918f45012e106c05d4323812e16a41914f5f8ada0f8402883c890cf0c247af81cf10ce1dcc7aa5131865209ca897c6bd0dd51e962b683e10b251d0e3d287428647106c191512d8842)) (q (ReplayFast.packedGroup 6 0x361666f828119a1360e6ea82811b0530a6614855b0076415a6bdcd870502376a62dcc2920324562621c54f1ded30f66bd8c5b18a230f413f8c4298b7316c142827718c9316e62d8c869af735ec144827d050636126bdcdf71af60a046d34df7850e09e46fb52278aa615346ed52258a9e15542ad8ece98b709ec62d52238c4e1922637cc6f04f6315a910c6250c9131769108c95188a09ec62e5221a44236d41408d7ca44309e41438e029bcb15cc6c6c55d0b39194e6418da504f237d20c4c7150e1e1bac0c486531f5935de6c68281050e35da6c6cd8d04f2379290fc5550a92373a293cd3702fa369212dc02d0a4e096a90ecf090341486e01b8c2ca433154c0d151fd8e2a1c3c3774f3786963cda810c729045a4082066c011003e03322f4d19d0b1217a28b6c5890c0d455e38c857b0c7647f282ac1ab099e41523ddcfe30c050aae19387bb05553fee39490209feb196435243af8e320eba75ec72722da3fea1b7d157040a0dba684c4ed0dd121ce1178ff48267342409988730846107c75e4ff5816e13647fa426980aa09a290bc15303ed2ece38f8bb2a42b0d444c4521389ce44fa3e2c2130a3d1eee3dd87c48f170e243c54f0b9e161452908c7270cd62b0a907c4e90dd147b616b91ed06f90f3602a83cca41b00f404451558e4645526ebc22f1bad482e1e8806aa0e71c9c03b901f041241ca1d7c43720f902061d78080a41304ac23d52079a2a0f846904b399672279459e4b3993ca2c844f28b3885ab057416a4d63882a358a902c63105b914a6016852888c3118424b520395a6373a900cec905ea39128ffcea71d0e0f8c64851fd8af60f4a8fdc52d23f50eae31883aaa3f714bc2fd51f989ba135458951f78b6e102a04fc09f013a088a8fac00b001a03d2031c06307ad40de33583bd206e122a8f9c5b9053947c61659076a3df02a411151ed84320ce2652c00b19490eae1d58480a3d70f8c60c51e98e3e135c28a478b8d6213540d5878aa383190c39391c095630d2c5585167a2ce1a3a8f3c4d9111d42be46b88d30a89254e1658952900b09848574519877a201428c51e58ae61672402c8052021471e11e85ef0be21c3c38c907d238e147a8f1c5390a7e17ea8f0ca4f07da294a3c5c1d90f163ada79bc15d0cda3cda0b9c339066e05cc13849898e4604ec26d898888bf117c24b51df8cd6433a8eec2191e61476e0218156a3b316bc2ea51d7986e1a3a4c4c2250a2a20cc418877b0f0626240c151c1a38214528eac5af0bad45262fb91489f973f2c0c04ee19d3e3b8474651d39cfe39c42108cf8a2eb0574116834322e918ee24b849302ea0f5a1d5c251075618ec2a248ab915222ac2a2435d82d60d747ca51d18612374a8e7c2f71b31473635a81af094d472e2c4858f14051a4e22f8f748d1f1a4c37b868ea39319ac34851c78e320b4c1e98f7508d64312288c72309ae14428e2ca4b0b1e27c28e1c66d22ef1c9c8bb51c1906620c443888650d1a1bfc75b51bf814a0a728a8d0131003200481f502782ba45420b2c0e102ca409a36cc6b103561b643c581d8a04f0ef43399026a37b384c70651bb82ba1c8c80e51b98b1e0fa2330c70f0e321982802c4f120093cde79b868ca36f1c9c28c51b5816e267a8d3c01d002e03d27e6cfcd0a25430609d83510e4e469c860487b845604ec05b887aa36705dc19e51b182760e2484284db106620c43bd87830302081482a487b871221ea7d3c7270c86136c84283891f4d46be38787190d453ed67da8514a35b0d6c3524905845a08ac48251ab8422130a813d027085d45a627984829d67190c7594d678e4a45a26afcd5f1ace0f746b751a982ba40728d0c15f2341469e102888ea34b086419e51a382ba455a686c7271a1946861de919f8cd6122a437c86510dd34361168d0ca33b1ca428c519b8e5214428ccc3ed14ed465e3e18326a06f08242174d0da06e429264dcd0d1935465601d8f7ea32704940bc51918cda0d2c348518f8e5240723f9c7f307d132b665f8cad083630721e6c5710799463620983b4867705dc19d5117a22e1e5a872d0e50f3541ce11785191e173c2c07d4f339e6642ba76fc7c1064d2c7676f8d2b082a3b3a569cd6f05e6397a55dceed1a42108476246618cb61a8a000c0330002437417341fb835641cc58e41df827605fa0eec1dd03f6077a0c4c7150e1e19820c2c18903fa06124c4c20503b125ce18590f090f7136c842887b03bd25c64b98a5915760d2c4b8497393120d441a2897293132b4c1a18988a3170194139518986c6023a6e5c897067933866e18ce1082a372a6ebc727158502f605e8dcb1b8610446eb518780d209c2817c065205d3ce63368f3920a133c63218eba993732dc6788c9aa30b08b4336815d0e4e1464419877b0f8621c48ab818305ee1a328c1c71f0c861a32046c00d002a02328c0c05d00b60cf28bfc72721e708b428c47eb801643ca3d3c35113e1151e3d387eb0a8d40be19782729e6b003479a4dc7a05e200a40bcc4d1b7a0f7c6e347ef877a3fb424588170fdd45f60158c468fe71fcc43a517b86960d4c4f9517994b6171c526517784522b0a8bac13b218145ce09482dca2e304940ab516f89f2032a7dbcfb714a104be097846495872b0c28c40c18cda1a4205ec0bd1b7e105c6dd40bd882610746e440018182000405e516d986e) (ReplayFast.packedGroup 6 0x36566cb886d1b29118e02884631cc5046e2b38e630846046c72c849d88ce397208dc3a5076e14d408d80250096118e6cc80b5823e0e8c018824506161f547a480b50f2d046e2b3841b0846118c729811b081a12746cc8e630faa1e5c405929f1cb1118e2338463081a39526a2c2f5060e0c2c6a24d499a920bcc1828e429a9335641768d489e4b19ac926475582ba1d548d146dd8712190c36e41db83520e1c0ed41fb89aa07ea40fc7371e49145e11484cf0a2e207c25352c788e607ca962c09703aa106405f52c38a7214c42cf50418a1641028a0c63505c107fe29885d28207047c68c83050a42450207ec0fd03fe040a254c515103e12a2960c27d05021a4295fc6bd1eb14576137826d0a6e45723ddc7bb1fa50dbe1c2836ea5271cdc94952bd836e401427881f3250207d28f7c29b014a47ba95dc35506751c6e38a871b0e1e15d43d152b986c2196424852b786b64ad633d86aaa5671c7c958c26124854abe9578a5906a62842957c34d06a228aa956c58b0515464e2d9840ca1bb464c11140b98066097486e80b8a13b427455552ab8a7a14d42cd52a98a8214d42e952a78a5a0f62952c5370a5e1662927c24f249d3b7e83f918706751d0e82981ee84cf1d0c1334ac38062073c05f42578aaa095c8ad486d8862102a0b2c5eb02c90306393858f069209840608ac310da07f476f45cd8b56173202ac24700a94a8e0068f12a543157430c85d4a53f189422d51838aca43a288bc2c1089540e62a7828702b640e43d244bba22e0b9a25ac4bb096a11f21b7c345059619b4359836f10da460a1b7c7c10f960dba300c6d70e02180294ec1b7046e13ac0f9529b8cf2124a0dfc65b0c9e15120ddc1bf037549ce01e9272a533029c20552978b122fea94ac5630ba54a4e1ad911a8e0b163c382529186aa3d82945c1c10d8e0df2792c3631e490ea61d48563251506ee0dd80249e730d2c79c5259a4b21512263c1c1098d1afe35f86c30a894a3e22e8b128e0b01ec1a987049f93155c7e44f3b8f42456a382c7050406082c37d8f3aa51b0fec0e887f910521382945c5b30a89183e22e8b0687fb183c38e409b8a0a140404d85ad07f906b61fc81ad24e14a26399925ea50f1cd492f528581463dc2941cf4f177149be9378796a503028c93fc043019149f605180c8a4f70c2c65343fb8a0a14041fd527988d62fb293bc2a3058d3f261d98fc924eb1894280850308a949c628084ff24e149be31285010a0649ba939c0a3004949be4058454876b1404281862524de0ed2938c6cd09bd49be7e4845487f3141428085a907f10f16282850307890fee04b83faa4db074427052378a02140c08f8456a2670fec0d6cf23104902667908099053206b439f4f9581063e52830c43100d13bee8ce906109153456070923690d319ec38e4787845601d44344583815a44ca034c0690b05165e2cb85950a8909d6008801f0191077677d827481f708ac09d80b703ba1e143c3877b0ed205fc10480fa9617342c68a83dd1a4125ae0e88b0a928f240403b8946923b25ac03a891c8b07160c1eb48f380f601e4479526b8a6e14bc2cf46378c6a0b6a319c6370c661c72934c57904e523de112822711ed21be4378eb68c5718b4315871c90c3038443052678cee19d42a2526589d63e92931c73706c2446a930c7331f7a19d432686a4a4bf19e4351519f82be467a7f8cff10eb1421e1159086a4bb1ca4858525b8e561ba23dbc58b0e4a035c3ac87b70ea5211e33c824306c605b483e8847033a00fc9235259803e1032893c64d224d495e33c84988aff15fc38e52558aea1662929cf6f03e1494639a851e942f162450b524f849a0af28b3c58922ce45b2157c5e7055e1edc8b646058bce18143db82aea2db1c948b652378bd640f491b82aea06f179439285890c0e216442f8819206d06660b58198a06f201c81b524d8b121a42925c14b03e549261ea819aa20f14b4883524780be022a922c5bb080d490e2c78880a4830d7c88d523f8cae13e437845e98e4a17a26e5c17720fe3d448c38dcaa47b198c378523b8cae449a91cc5970b2a1f8a91bc8070f7948d62bb859c8db71ca436d45ff87da179439085c709a21ac42ff885f0fa6201c2549233840e10b2918c58d0c05369e3068da6a44f156c91352198b86486222fc67d08bd468e1a591a290f308f443c50118bd64042653c02d194d456e2aa915aa00b1aec80246938cfa1a4a19dc6830675461e2c19186a29f10dc8a74de58c16379257ec58b0b1e2c0457e84cf138948be3938514a45b3b0c68f84151da93f2e1168fca8ae715cc2b0859c9d6338146db827b1d6117ee2b985faa4573a9c6ff827b1b6148a610c84c29d17209c3ed4d419b06073c6a04c6398c6335a70ccdfb1b5a09ec7454d419a6a350413d8d609b0733a466c827b1a1d31263948c492335313e6278d83050e09e470c4fe580f63e8a2bec57d04dd32263948fe50c09319e6338da92452314a633cc89245209dc6334c89991209e46fc5229850609f46c35159996e318413d8c4c98db3d0c6364d7b9af6386c6ed8279197d35ee6bd8c5304f6319a6bdc2871af5415e2bd84370bf53f361168fcca033385c13c8dce997b01ec0c34c639b5a10546d74c4f98c6313c13d8cbc9def337c13c8cec9bef08fc7cb4da78aca475202ac0551ef53036606827b1839)))) (q (q (ReplayFast.packedGroup 6 0x22ca451c8bb01ce1cf41ca825100320934127801111ae09d441e9063252249046568087119e228446f88cd1152239406b8501035e098403a822b1d061d523a9c2610ea63efc145489d84a2093c45183850712229446b889c9d070da462b4e098b16380a462c35b0b35039e46282bf01cd37e62c586069b53093462e4d8584a2427a656c25106c232b2420c8c9119e0e0c459483d9192239c1c288ce81cf2314073883d08910c860b69256863f0db418f8321108132b632e8316981b37e4741827b1b51226e6fa827b1cf921f62a185350a8214f4857448780f201ec44d4381a0be21d2073c8c511b20b0407342c39b0a303460540e781ce150441e801f081614d413a85d70586238c1c081cb114222cc41e80b7044e236c46f85e501b20fb481843818e5e13a435d8133097e11b437442c391c632b441e85430a6a150429e88a111b6239c06c85050bca1c84854885f10aa1dac403914720060eec1f688df0702233c86786670e7a22ec82d88ab1f4a499483e84c91166121c46e40e78a8220f400f840b0586039c927811310f932b62e388e690fb150429a85d7003214f40088117229e3c4c2ce88bb19c2150c29a8541049a14f447190af0b1a32b413c8e08907b03cc2fc924e890f06a41c882270a0a1acc39090cb110e21f4403820f107a121c8a34d0384f6340a71eceaf1b660bd471e52ed8e7a1aa2975c21307354ba639d839aa5cf08ac03a817ea5cb021c03a8c44a01b4aac2c58db4870307041c04fe9846e3fa27c7c235036a3e2c35e8f8f201a3d62926c3552235468e389870d249a0df2346c66d02ba1dec3e188710306468c34690ab826e42aa971c37d06f216f459b4f2ba3923cac8cf52e183da4b7e051888896072c0c4e184d515f546f6020808aa10f031c444803d21890e06128824f0d8e0e02785c22909b202dc7854103839e040a709c729218538268de8e1307c23822824d08700ee412296ec0d108794b6e39b8ff5847e0e6a7bdc72b1fe93afe39b911a9d3f1c543764d2d84763e5a68ec7130dd9344e6968d1d1d7e106c6894e859d0a3a7c74684111d59114e39285891e710f061e084531ef54b6609d90549baf163c1a48dd683b30e0c26781d89d131c9c74452d7869a0d4c52c51e9845a47a296ac5e70bd114662f58518a5a708a490852338e76446a3e9c8070fa60fb49199000a5a31c2c1cd480586822012916c23103de08640ce40e981d210f2891c3bd202142b620a8ea0a13f053c1af83149e2b03647fb4f1186be3d82748c30519c1395e1f68f149c9719ec3534cf79cae33dc20a8e4a9a2f087438e4c358076156c208912318690cde33d833690873c8c3eb884291af06d41bc47d99d220f74753475b8ab6210a1d2c2450aaa16a4856825c84cb156c3ec401b8eb63c8c1324013874a045c1d2801b0026022a2e5c307060a35ca299d09f0a663ae420d8d0a8a7748b429d8eb90832342a299c4130a6514ee208841f1a2d14ce2108d16874f16a420985ca874b14cc1d2853b074e235c7888c9aa59f0a1c1408d80a59b156c17352cb8e261c2c35342698ae209a2964c4cb22a1424611780fe9a9308bc84885149a8b35146a45225a44a07ba7ecc72501b217942c58fd8a56f0cc4139529f845e322277bc23b06b23e5a6c2cd85050e3bda926c2110735489e6bd8c4f0da63172912c1b505c1485611a8f96a36f1dac08047878e4a162c3c341db816e076a8dac16d0929432e1c390ca90f31cbc43c51b38432084c0f94d99842a0af2379c0f30de51d061838d9883b306a411487271d1220cc417883110e21f2c3c1874103b20ba417b8ebaa2cb171c6444ce1a2ca338275ac5630bad36de6ab8db706163ad2897c6e50dc21c726e3cdc720210cd61ac8334818319b40604fb58452133c7da45af8b5e16c438e4edd82ba0d2c76e51298712485287ec55b21f944066b98d479a6e0bd46a350f986020be475450618cf642f26e1c52f2201118633c84608d571c6438786aa8cab48949138dc30a923702326c64d0caa15127f8c737256d2ace1a18ab29e9319e434183649cb71cc48974299812e02ea003c369000e0a6272cc6e72529145e0d585169c9f15e472743e7a33a20cc3f883e69cab1634729c7291fe1394611791b69c9f05ac8c54e4d9c9a393c47f807b11e1393e03c8077128939364fb890d00ea2552722c6832365066611d81989c8743e41e54d9384f2364a6f5d1b5121912c62dd84b10819365e05685bf053931de053843508111716258924488c718842d040b58842391405a84231a8e11d472e411ba25210c4789800b001a43ec1eb40b58836046c00680b51e26394c8948e4c816b366463b846308ce0e7c08d800d048a0c2c3ea87970f3a202c4298d971bd6047c31280b50b8a0f0c22c4deb9e32396a6cbc39f0ada39642e2c5510c4a17149104c7788c611cc731449d8ace3c4a08dc423093a396463b811b00a2108c72e8d9908e602d4731411b9c9a046c211841b1c8631dc6f58d969c8714bc29b8e431e26002c1eb84311ca5390e72784731ca1365e29785371e26365c0058d9588620f5a63bc423023614bc6ca846708e6439c63b80531e2536568738c7a8237046c23184671cb121b6310844e88c7108c72e411b88463974239811b1e26014c231841b1b2a37ac72b886d1ca137ae20d80b5009e37ac72990611c99) (q (ReplayFast.packedGroup 6 0x38a0a0c01302811906009908c8bbb004c3a34545802641a22a0c0131f7914f60098fac8a6b004c5db44f780261f8a0b7c01302dd121e0098f08888b004c2ee402580260092221c0130a890eae26885e50b8e1c8435887d3110e1b521c9c0131e8216f40df436d82ba4b9a1b5c41b0842382a19acd7718de30fa18fcce504f633ea13ac53104e90b462688e56859f19b46eb42ad8e4a3c92154c22d1ca90a9e35d8d08854b00ec9664291806619020ccc35903310a3e0b48f9481d719d489340e780260a8c07380ea84eb14e41d5426389aa1b62129c2292361083e11690c083930e244c440c58726423a043c727103501561128bb280470d2c828401f86a2461200cc8bb00aa007c2218019041d007e01180c50a82007c205900500aa072407388d911b6237c96488e1046e13dc222861f04ea021a02ac05511c6072400c80e704a2093412788bb04c237846f3836d05962324656888b0e4a239202ac8e30046031490a833f0e62072400c80e704a209344668e4525260cd492692ab054a0a4414788bb1132237447288a911921c942c58e031b6a38fc795826304aa094c16882cf00a90a9600c824f1c4d006646c85410a6a0a9c2fe85d70046031400c823305520a92155ce49016a33ca154c11300310a9e4538018854b13e4043c1f703ea38c483281328033228445d80c500460ab43968235257a48540e482a9054a039c1308251049a239446f8501035e006492088c9059635e4182814b1a79006607380d7072a00640088087054e22a2152c0e701ae0cfc1ca8251049a237c4668501035e391419a88dd054a22a2154c0c503920064008881f195a4a4c04388cd01ce09441268261119222a4165807518b10a9e115875506d20a9a152c15f045601d483840f9a2fe03361a5868d1065031645980c5019a0b1407c844111b503e646c8251049e008c7d988cf01ce14d42a085d701f2237c2699150819b228407b80cd1149083e45186211b510726128824f00463ecc46740f98e5e40d2066c02304a2093c7d98841018a3d8419f822701ce035c07b8251049e008c7d98395003209340089291195a3f5404380cd11d222fc47688ad0cda098403a815d064e2d1c3e3876b041e072407c40cd81ee006400880c500463f540438cad2522089c0738251049a06a406688eb118622bc1308075054e0da462c40cd818a4a4446680f7003200440118fd5010e03341b482a511760a9e073824d049e098403a8c56854b008c7ea85430a6a150429e88aa819b03dc00c8011010e150c29a85410a7a22ac07380d7072a09443aa8b4900ea01dc46040c58556238406284ff116608a4128824f00463ecc46781a901ce0e54420836906d63f5465688a911ca1c9c066833f06aa2334336868d0eaa0aa441f40cd8046094444f40c591c213fc459822904a2093c0118fb3119e06a415580e7072a09340628d7d1b220a9c15280cd11c61ca418f88cd066e22ec80688e4819b09346be80190022033446682c5066a228445d92e51151033624380e6818b004c47088b30452150c29a8541049a14f406287bd058a23147008ba5019a23642eb925919ce381420d8dfc974b13b401148c591c622ec011824d0a7a132426788df0d763d642008f731c12239243ec4cf0ee11ef6073887d04a2093472288dd058a238c3948335066e22ec45488e504ee09e413d8f3c818b23844598229018a039c3de887d890e23323dec251049a391446e8335066e22ec45488e504ee09e413d87271e790316008801f018a2284459824d19ce02dc46c42ada4ee039a155c0e705560b1445988e11176228406b887d118a1ef415686f91e162362462c8bb058a228443e80e701ae22cc11491b690fb094412780231f66150c29a85410a7a21f403a88411faa22aa155c8bb04a2093c0118fb301ce0a8c12682c711c608fc2f38f97055621046f088c504c22332155c33f0046039c7ea8cad06aa22a447282ab1199239e17a90d6855709840ae866d0555227e3318316907b1ce435446b39a06335a2cfc2312495121e13088ba8047039c1288023049a093c0088487058a37bc44f88bb11ce098439086b311ae0dec45986af0e16222c2cf88c902f60e2409d81571a7d1ace6f7848711ce1c84073889f117609841628251049a233c359888b107a23241658de69117039c45d82610bce0e541268cad1b0a4aac47288a90b1619b48528ba51115227e6c5889f1199362e46680e71bde179c1ca8251049a391419a88bb11ce22a446788dd0e421acc281833711ca19ac41f88710b160d4c8e4433784a2093419b48c58a6a093429e824f1bc2362c13d82771c5223147114def890e229e16288e2913f0944126824f06f60de438991a4913b08d4827433786b60cda19ac251049a0cd243ec24d049e378413c8d8a8b3f039c2a182510a6a1504126853d11ce22ac11d881f1b0a0e6c472866511920d6432188cd04c237bc70382ed1b11121e2a185350a8214f4473887d090e22ec03c90ae890f004400c808b0a6a14f444f88a7090e207c6c2859f113a36a243ec87d11c2239c39180e71142035c80a487d91ce21f4452c8a3114a36a445d48a581ce0a8c31082c691470064008808a90fb228c45288bb01ce3d84128824d049e233c459837b06f20e24389821911920cf4656835f119a239445482610e3e490c43e48a5870e) (ReplayFast.packedGroup 6 0x2efe7e590f2976f14fc3424b018e4a1c9c580469d8d2e1a742c84bb3989a373c1f18dbc976318d478046899cd63a9c3448ea8974b34848f58d0a917f16bc45f85da96db2db43898f7a972f0284971829a9703160495b4b6d8cb22d9639586ea83d7086c10a81f283cb07ac0f2822296bf39bc1858d4a96ab15948734b518dc618aa5a4c5650bad2d1e0cb818f013d2d060cb818f04452c661858d06962f0c0c6dc4acb813e0322558c1290049259652c8ab112c92b260dd84c293b31afc25f49d3825a05e24e7c44509290a66019829891fb19b447e49cd860e0c2c6a949cb86163aa24dbc63505b925064a0890885430ddc15049b18d76070a1edc09707b5182644b86090a45265608b91bc9323136c26689c0931306f40dc80248283010c0c58191013e050406381e10f3125fe055840c9283295452382cf149523f613083491e6523b60b5822287cf08b403d83e68c3b0b5c30e41418032027c0218141018d13a639784e90a3d23ae11e816d033923a62ad919481cf039c15e48e58562365a032c06500c2088a471c55b1ed123862ab8fc6823b0bdc08e48df807e231246ec6bd0dd9236e054822291b319ec8d648cf8b160d4c34748cd846a3f0a464ca7b14e2171c53f483f84461d1c46245278a4e3132043c087107d16b604385ac8af7021c2bd43fd810e0ff21c9c087072518de0438636918b021c8b845af810e16ba45fc087225d22b604390dc9157021c8f748a5810e4502451c0871d35224e0439254813f021c04f4633810e18ca315c0870c55077604381dc90d3021c7f54813810e21a209fc087027d15d6043857481bb021c06e4635810e18d23e6c0872129177604385dc8a8b021c2a24799810e3e0a38ec08711251ab604386ac8e23021c7ce46a1810e1a82384c0871e811b1604386c48cdf021c7b145a5810e3cb2092c08702491646043871c8447021c111412f810e18cc097450d810e07848b8450b810e20fc1eb424b822e092a283c2611a2902e60e780b887b73e3401990e2810f19bc043425b8a7214c42ce40878a162d545cb85070a1a1c2404385070a1a328c1ed8287194e153c12d879901ee3c6c63885908a172d54285850d0e2216945fe477383563ed238bc5310b351c46283850d21dd1c268778bfc8c93257c00f8a64810f2e5c324808717f211dc5df8305170119263248c028cd30a1c87e4649977e0c1c5cb462f801641d2284c03f02ad1356186832906c9127e34f846284430884529424b832a023a110ca55099a296a10ec55905ea488a100c6490a4a3d2a067c5890b1a2652043c5070ee62a1c06784d50a121dcc33488a3010e087410088ad0992088438b87110a12092c30f86e8849718fc32b88bf162d08862848773019e19a426a88a3010e087410088ad02be132438b8711099e0b1430f88fd13221ba403a834d0cae425c4e94201819e080426a421d90262502067c711019e0cfc88d4217867e4852100c4c90f99033e06787730a1222aa067c0cf0ee6132438b8711042e0874284850d0dde1bb40f9824b08e2100458b8be3093e2fba067c5090ee6021c06782010992085c10e822103e513f649684cd125108863b987090e4e04dc25040cf8cd2132438b8711042e0874284850d058a0b047ac81f50dda07cc88a8f8f049618bc23c8c2b09f9021e1108087019e19a43b988a50bd60b044d840878442021a461c10d007a444c0454221899208747ff814b0442141c10b850d1682066a460c0150115021e06787730992135446089d30e4e135426487170e22021a460c7170801033e3b98509019d13f65cb8bcf17622fbc61a8be28943057c861420192fe25ea043c6ed0a121dcc4e788a309aa13f431f86630cae22b44e9866b1182021c75e8ebb094208045a848c1869e264245fc22d06a23af226ac7730a0e142445f8b1f162613544e848bf915e275426689ce915f133c26d8b18915b1dcc283850910cd22ae54284cd1519229e29f85310bad22963b985070a1214345838b09099e272a3b9c7730cd10f6e027805107b51dce2868509114a101c283861f0ee6229a44fc89f1595229630f88a49153002c88948a5914a229c45488ab17d610445ea48ab883a105c5e448a98a5e3cfa453c8a716da10645f548a78846105c5b248a58a5e14242868e7908124a8c4528bd508462d7a452c41d083e2db2451c9d913992286391901e8a23404c40e882f0a2118761aa91a323da0ce438592ea87fb18741fe47bf86c237da2d6c03d20cd006e2d6801b2589001e31385510d9e16ac32488631e421efc00346c781da03c4320437d83821b1c0e3837d1b2e07e4263489f936e135456448998e42171c868488b8cf21a9a26ec2270f15076e11384dd03b5200622e849485a320041684841890e066a41fc06722991e0605b87808f271cc43c942e585be0b9240dc3310d091f8e11a8731036e3c1c2788fb88b3f13bc0db859e8f23117484584ed23b912a60d5822909510f263c883c888b7047c22d46a58e321c3c35247d389ce147c109908a8f7b135c8b2464d845601dc7f0916c8a8f151c134457f8af216722bdc57b0afd004e009864c837f004c0df4755802649ca35fc0130d7d06ee00981ba8e87004c3a147478026414a36cc01324711b5600992608d63004c93345978026165a346c0132439062600981888ceb004c8a440e38026))) (q (q (ReplayFast.packedGroup 6 0x64e486870002001473d8c831b4a39f472683e3005a056c81c80f71ce21e7c73a811b1e7e1d8473b8cf9012e106405d4001939200041628d6c8003039434a869b0abe27242ce85790ca615dc2bc89f11402251450187291cf6320c6d28df51cea15d4016807707be17547388e7f1fa2155467c82e708461e5c0008f0d22ea09a24e4c0e5187a09f613e89c91c9a31341428621196d2726162827d84fa27241418285189232da13ecc4d051209f46e78d811893157c2bf4c3d93e22d7e96d8e4d189a0be46484a19800a2c0c7d8865292e3393450289f7058a472c2d08e7c92cb32ec1808c4c8f4f1e9c96b8961069e253a1a1c343069a0d044a84343928a0d0c4f94609929e27c41a38a468a5743e46d882fd1ba511fe5af8da0823b369473583071d010396072811d0196446c39d844e876f04b416f4173a5b63afc065411d8226039665a92db196a0b142d0823f1f2e17640728b0319f239ec73f842313f1039665a82c5057e08fc7cb85d907361c2c3868df31ba214ac18e8edf023a14b40b9821f01ca41ba08ec5d91e260ee4006847f076e2ff408e84c5a2f2295a1dbc523098a225a0b9cedf0a5a14c41db8173025a0b7c7c588c508fe148c0e3c6091b2e071a295cdf30b4225c44b2852b0bce30f450c8a010b8e135c6244dd18b4214ec55d8bef088e10c464d4cb59ada3744163873b2236393460c8cb5197632440ea82fd13313746160844e9adb39346414d2f99a2073c69744b9897211fa179ce5d1ada0bcc6e64dbd9c460f626b8d2011b7904767788d711ba2398408e87d48d234ab42c587ad10ea1a42711cf650af512960d584a493d708644f544af890612bc2404e0b8b6644d2704c52d1f890936126832f107d357639a92b492934abc4a44bef93ee29f42c58a7a97d72fac5f7841b084235722eac5630b5e1b7c2ea4e058b6e101a560d205025b04c40968222942f296450b8a0f0b162b0250bc58f142d12be25784649c0716dc20647a7940a1e9c4a24d638e62358a5e4c657252916de2db8bc888fb12dc23e4c2f902630ba700ca71150e2a244ab82a9147d37ce52689f9069a255a6f8c5d90e56175c3514def9b92340a169c43121f60b4a6f0c7350d45375e68f81cf1ad9372e1b9910905c1372629b852f0b3936fe389870b0d4527a61548a64823b447c08e47178a721c5a4c9c5e72041033e06789e90b1e264a2ebc5630dc616bc2eb41ff8a7e07fa6ddc4830902139c2324cdd951227e42c58a8a99b7336c66e8dbf0832336266ec411082a337266dccdb1b76107c6e44db99332296c1c38a4893d7084c0f747438a1e27aa05cc305017112a626784a8800f0bc400342bb80321d0a0eec2bb03b922be26c88ae84eb14fc13a48dd8c623e82230c73111b90dee31c837a82e305c423042678b021642123c24704cd092608b8d608133092404c4db58e4a3f9a081c03702051b7638f86dc9a9f1a0c6e542318462494a0c4c019031128b618283071a9d170600c85c09457120424184ef08c9230600688c0942328ac5088a2c994708946514d9b860e0bc46cd4db3802a09c2294ce751906014473f8e711906369473a855507be14a24bfc97f044536a603d8c829b4700640714ad5957a2b9c56a8ae906de2b326cfc2ef1aaa36c41798e3a9b23197c29e4233846613bc0fa45c18a7a17021edc41b07b532be15381c2982b32bc60a8413183d32be2108415195d1746391907a8a831744396854109ee41026c5d0e71905300e60185908d631ac491d4d858e5a1bba6bfc0ab081135de03282709ad7295452c8fb7129d2aa6553895d14c62aa453c92b3148135a61308a4681d70064075865724761c4c33b85411565358e35d859096db258c26b89568dab1b545b64d61a2b24b3c80c4d5b801a464a630cc611b4235f413f8db498c3356c14282771c052c0e6d28e7d050e320a57fd0e504b92726141827718c11b5636a86771ef50e961d083a493232c0c4c889c9099e2bfa6adcdf104f639b26a9c01903ea07dc01f8746992736cc64982871d550dee1ba813105c106e61bf81b9136e0dea4bfc1bb12fd352e912831899f737cc6d1827b1ce5335613f82851afd0c7e18f8cd499cf0dec0e146b38d66339a346ccfb0d1934fe19981789a7b06fc3514cfd99fa106c6cf43d380d20f4c1ea86809a133914034907e943328644a58351146d0c5e6e7828918990c5618a8479062d14ae137852b04d92ace39686ea92d318ac31a831892cf087c10a819c92cb25944b383511565259e4b389688b8317042214d038aba175a67dc043033d1a46392869099e7155c2ad92191bbd3396051843c8c6718ac31984809997104476c49eb93d6136c26689e299931c6438786a6985b16443628c2c828f051c012467d8e5a19f42c84967868a259a656c12d136d329e2b18dc30ba919f62bd83d90cfa1502651c13b0f1528463218a1091b31cdc46c4c71810e0f62637c06504d93166218844683bb08548df853703b9315e320819a84c7098c51443578cf60d5c7bd4c3f8e56204a61ad10b23b530be3888272985b1b042214c03a08219fc2214bfda20235148e78dd297f3481c60c451189ae1442352c0130d492fbe6b18d6a97d73324667841319952f8e2bd83d697ab2f546b08c3907be35a25eacbd507c60f746174bd5985a0f846ad4bcf837e46ba5e4c5bb0b21) (ReplayFast.packedGroup 6 0x362416c4d31816e27e266dc1b11a952c5e4848a4d1b262662516cd6113e111fe6318b3519b50c0627c85d885fb11fc18082fd162e34ca17ec2fd05f634ea23fc47f145a36ac1848d3086030bfc17c83011ab11f1638687c49a6f04b416c49cb9396172c8e88d3689a747e4269443b887631726a9c0d9018902be0d980ae936b3a9477583071b99219e4da8866939735544e58db0936b132c26c89b480c31ec437980609aa3356c8ec47d98fb23a1a044c1950c5e00fc0ca80889a8f08d46a94cf79aa20c2c7474b35860e0bb467b47558032443c3aa446588f6341c2324b1f86c61682269cb1f09a62cd268ec2d90c720dfa449c6df0dc6224a683d209090532263808c8895b7289c5128a0f14423e9c4c740f9845a03e24dccadb13710bde6a3830905ee38ea62bcd6309da34721b4c23d18ad0a4e1b48292875300bc01c8c2083ff07fc88385630752476421e4215865243fa0f7c21b042a07ba1bac32b065a0dd468b822298d331a468343818e4a162c1c0868a9af30c2469c4d07860e330666082791c3931a61838c23850e09ec634443b9b5210ec1788c411af20a046ce481b81ca206a4eac27b184501868c3826d0afa018421e49b993aa0e144dc4c6398c60bac6cd84151a0e0bd471c4bd585da397a05cc0b917a92b6e1c4838315b516be2d790570b21322e6fd82791915356e3878e9e8d0344942ac825d21b60872135c01903ee38d46c781510d0209ac41f497f9ab625fa68ec70d1a3928362f385e5141936a662e843b18a925c689a897096072c0c24b4d07a15a341a6c9c0b7058507a60f481e30445359618283071ac9327663a8d931bd1317e62f827b193923f639288fc9b4309e46354d9b9b5a38dc17a8e8e9b3342047808d898c72424a1bac22306ea0eda21dc2ed060e32041438e6885b70b6431b82db025a10ec8f14d818e1a2c0a6b6c58b0c05339e7658d25082a3b6a672c6bd0c6d32866e28ca104f23842664cf0105ba059c0cd4c2d985a38f265ac26f18de0dec3884c5598aa37741408d88988331541788c40990b02dc07e4c719a720c246ee4c4998920b6c8f1863698930dfc0dc821b23c60a0a24cc49910021c4c673438f8fa20e3a61ec48103f22ff2616cd9b1bb20bb47324b5f96be1d0661682f10e8130b673182ed1ba52d7e7548e3b05ea36c2581c7130e32300a4bfc5b3086a25fa533c58b1d8128660a58f9a936309bc38886bd04de09b46378711002a005c4d848d3845e234a46dc915016e26a244ac4f70dd503b604382230a1603b401240a5814a236a1a0c895068229641a48a469113027c44449c98252228a4becdeb14e114f6162853c92e310d411146a5803217b42f786a492db05744504965933e0e1c53549498b6e1d42078c17501e1241604e8ce4827b108409e40f181e2482a09ec0350279234e8168e5090974abc4a4896d069e25f23b0c58518591c7638985848db7443c8ed468d89e648f2329c09f018d15d62c68aaa8ae311742478e048a7b42e4065415b9406056c503452b921e27e403a8956897711cc89f40019ec200021aed0330bb10a0e09682dc815b13cc3784001815a0004147823b1f2e1762056c001204602b208ec52b023902b6000881f09760d74056828300023db411d839b1f2e1c2c1bf8a05131627dc50389f523960e1c75344bb8002006429e835d015a0a0c11d874510963e5c0d0859b02b228045028a03131627cc4fe89f7140e472c114866d09b632dc6e78eed1c2e1b6c77d8f0f00a2487c2b885e7097514f63b0819f0e3a028411c868c86bb0004147c23b25d1093e1628448815b02b43108463000243bc127835d051e49a429e424f8ec20b1c11d85f90342393c15e40ad80023db4436823911a6194c31084630aea1d84147819f049e43bc21e80ad0c810e4e127839291a7212c000471d849e010c05084870e39225650289f3068a27c2409c5f908991d8610a8fba8a7b15d429e46538aee31c22baccc90abe47921a0c34f0682299a000c0010aea4334329857500020a0c50089451406281427f872913ee16248798e7d196e20bc8bd8e4d0c3a37dc15f89f5140e27bc76f85e723be27f2141c5750505194e0008575219a194a35fc0d71f21194e39d911b05820b142ba82831402251447f8905140a27bc4c580d7058a23fc8bf89f9106a02dc44a45758c4221b496d85a0888715d4221464b8b6a2d22322d13923aa0af22dcc5f90b710c5e2098ed485072c0c18b8285050516e607982bc8b370ac48ae453d8e6e4b6c1cd8d99058d01f6017807c8a53157c2cd44cd8b7216f4384434382a64472170c12d05c10b9e32585210c89051e0aa814685070a0c65b427d8e2a1baa134c2b523e5056e2e389f881770afc4f785e70f7a27e2000c15b000202ec4f88b5f13ee251464180051c9a01dc1628269259612442ce87370ae909a664189f704d239f41f184731ce109a600291e50b3a1a5434d84730e1215dc2ea8528817702ec4a78a4b1b5209f41a392cb19921cdc4098a46817702ec1628e4d190609f44b240bb817609f41a187371c9502ee00280bb16050006000815b8f4e320c50c897081cb3d443d88493092a16048c54001939200044fb8b0301ca000453c88d31392157c0ad82c50b2a3934642864f0cae14f453f8709099a1afc53b415b81ca157c00089f7139202ee2ce85790ca5)) (q (ReplayFast.packedGroup 6 0x2a468b85bd0541033e067898f138e162c4e2445f966e2e5c29f8282834733cc0d1438193e235644c542f3a3f6479215dc0ab0815099625e840c8473396c657423181520dcc8a183b6825b360424d40f1825a03c2030c1170226411c03041bb988a045662082ed060e320203ec07d005e04520b4c41d19950186089806081e30a0c8f189b680c3045c03080008127024c2a140c184ee3832049cbef239615d2041c9971316267c4d489ad0182266a030c11706c6024c0a1814d031a053c0418239058a018489f90332426110423b846b0b42006407185d90b4a12cc11880f102d2338459a8a1714ae294c52785ff14b505a62d082f313f22934072843a81e347fc05c8a7080c30b1458f8093029e0d8c1ac818d067e0b14030845f1e0203c423b846b1eea039433381690876296450b8a5522ee26620b4ca6d13e103c61ac8093031a018422f8f0102d2170c0a6814f0472050c041801901c616941cc82bf06c60cfc1628447220a176413780f1037625fc132863f0bae199c29d89f915160e045444265858a17642e182bf08f6114415d826508fe285c4338ce684cb26c413282c3087624ec627426593e209944fb42bba3fe0aec4c88c9315b50aee4d886ed18ba1abc510898f1446145c50f406182d2024c0a6814f0472050c00c80e30b4a0d6416282bb08ee382c22388a700c23c045af8a2c857705a40498083029e0d8c1ac82c5114e176415d846507b7356c62b41698126053c0a6814302d206341ac8363057e00641cc823901c6169422f8f0107b611ac072847714da09244f843db8286020c16283db0266365c0558c59093113461c18c5c87b7053400c814f010608e416280f7088e337453891ff09a6175423880f11eea46d432081bb020e10c40de84d113720f6a269c6f108f611742688ef3185a3bd43678ac682d3024c0a6814f0472050c04181370032038c2d28399057e0d8c1ac833f058a1a040b484770b0a420426944b3896635fa269c6ef09a5161672d837d09f5134e8ff80b9096619d20b4c08304720b1422381691df22aec2c284d28d030d8c19f86808ddf1d040b44681858a33745418a8713424b4c545458580321bc44d885848b5f123c2d74675933e29f453c8a7716021dca132cd7104ca2eca1eac2f50d0109d605c8d13060e3382083c70d0e2620b482140b999fa3b82049c35f0472020c13a819b02d63dbc15f8c6f06c6012400c88410126431419f82c501ee168408385d90dde195433a844107aa02e44648d7b13ed02e640b80b9174909d60cd816b04ea3322083c2c506c608e40cd82bf02d6431419f8083206619d413a81068ddf31748ff89f68ceb367c0b445d584de26c470445858ca2197c82186ef0cea1aec35e84f70b0a10c409989e48577329c45389ec82d3285c52c816914ae294452388fd147105a650a898d25a6284a0b2c7130e161752042ca4f14a2291c0b28a388107045c00088ed021a23b4042808302d2052c11c82ba91db044c8238168915f3bbc1838dce8fe71fcc6ed85511bb91fce2a7854b0a92377a177cc7f18a60bd4661423184720b141ac82bf07320bba0b4c16908ea44fc118816908ea05340a7846f0fe5227e35085a087b70f6c69244d38a862fbc2c784d28d8742fc7c4829f0d8612fa3f9cf270de21fcc5af89b509a242fc64685311e251fce3788a5b1a763ba477586cf1d490f6e6ea8ef307b63b6a3a1cc691af23152177c2ef06f6312236ace2f1dde001c72f462d9a3a33220b4c2c5163e18b411c8117033605a48058f6f11da0afc347c26d1ac118b61af82310c5919965fe89f08c5b272c4f84543940a472c4fb42f395062a2c5388a89206e2a02177c223025a1b52118c4790462045c0cf423188e611e417790eb04610bbe1b1835f05de11cc236847909760b142b38e090b32199431685431e8a0cfc31f83ad0fe601b4041808515920bcc4c88b390d1e227c9018afd14691a3e34787428fe7159c332862d1e8a0b147b784c309a20bca118d0c904610bce2d082f3142e3b9a177c2ef08e611b423c85671e62439c7b742ef8ca2198c32b847308da11e4177410786b208e46648239020e0a0a347c5890fe61a3a177c56704720b1479f90e71e26402c8628f6f0016003400788ed11ba168439882bf13da09b48218e03115e0bbc51649e593ca2a2a495c43b1255225e6b1898a838f148c0e38896827b16ac09e471d8dd61c7444a4b3d9c5a02546884b2198fe107463d4ab1993e326420d8c12803f2a2c5438957003e297a536cb5f1e02272a4f6d1050d0a175a4a9c95312a1279e5b6895c90cf219c52a496b92d6255a4f2ca83150a2a1c53681d9134125ae5458a5f1a1a2a1a49ec09d01e924ee0ea8998925727d450389f306de2812269c9e512d62c82057cd8f015d134626990a313a2279c26889e084cf09bc2be8f6504cd13f627e8937127a24aa27ec93b09f924f6268893c92d727944f684d9167924ee26b84cb1275128639484a0915f07dc7528d011d463a644b58d548eab1fac3aa44d3915e134a36ac0a91b9508ce0db823287831ca47ed41dd84360772128c25115610e8e1d183c08793089c7eb439f873e0f22286c2110a19178e00c86d48bc317842f187949ac70e245034d59870627d26a5c74703e934ee52d899909b6295259dc00d167502be0578151028a0092699c12922e6) (ReplayFast.packedGroup 6 0x17c44d180d90be6265c117899f0bbe1c8c8aa851907760c844d2416189ce26844d785ff134d01be4d48215135a099c4d5816100de23ea133c9a9058a17c4133421593520e544d585f1042a268a1cac22d0bbe0e521a2c9a30bf2265c06b893f068a103c4d443458bf2265c2f889ab0bbe1c641d7899f134a45b4157885904be21c4156833f2012266c1a28f111331103e4d185f11356177c11783958bd2267a0fac22f072a3b3404181f5127d0ede41c89968107020c4d043958ed220d472842678a1e11220b0c2c513561ca411685df0e32467441a885b0c0e161c91d8149935e02663de89a080df08b439485df116a22c492e8ffb105e20d441d8bb50ffe1da442d86070a92052404c89970bf2268c5d19083228e4164037841b012e1e943ae80be8133152411684ff072a035c41c8f5721220404027856f0b5600a404a80770b262114786873f013242240b0878c829320d43b4807502923b34119c9970bf2268a10ac2c511f61c9c5d181f580ea262a041c6870a1e08ec0fa89ab0e76020c1cd41f580c2071c4d781f51315020e1608359010507d603088fb1a5a0d644cd82cf133d07a60368000838f23ec26b8723045e145441a885b0b8e1ef430187010b0e174431f898b1ada26b440f88d9127e266c03a8347235106ce4d582c511f505be3938723155d051e2d98eb4826744fc01f823f00c2042c01288c481c701841628e00804b00fc00c814501c6051c09b823f067e018401280150366352c41f88ad099211dc27c832b16be0852012c233028a04ac0a38399057e011c01f833f058a0094099898f02de40ec23d88a3038e0d6c2d080931b9e397c1768ea6838f01841b2869f0cae099c124416f828a00640f4847702de32b45af4133828a04dc03082c508ea11e481d88a316be294452a894f0942295a012c715057e47cc8498719003200fc0a2802501c608cc0a38137047e0cfc0308133076e071c23a84791ab62d7c5288a5b044207d20e3c12b028e04dc19f8061038e11ec5af84c909f208565288a5b03eb29544d9894e838f0afc02382c50e36045c6b091870afa0d6c26a4133828a04ac15f8047038e11e423b8e350265071e15f8047058a18f4840821506b61c5c915898f012622ba099c53900c20b1423d87a301be193c1b29181067a461c26a412b828e0e6415f8019007e08fc162812b08e2038c0a9846f08d608cc2328d4b038e04bc29880151aa2103c0998b5f1499051e01f8019028a038c1cc82bf047e111400a80c3036607d411181770a6a0d8433c846b092611dc0a386a28a6b05dc030815306c9111601f8019028a038c15f823f088a1f3429a815300c2353c1b24535847e00fc00c814501c6111429a8399058a1aa492b83d1088d011e02389f687ab033491742d180c207b461a4047857e011c23a913f026e0cfc03082c5128a280c4f78a0102a208b42f3835b0bd22812023c03f047e018416280470b420d84168810b11890b4619f8137058a011c2d0835b05a1011e15f833f058a045c8ff804706b60d545d98a0313e228144f783070ddd011e01f811702160afc09b823f067e01840238361118a0b4685c815180c20b144a28a0313e628040ae8e12808f04dc19f806106ca0c340a991ff022601841628945140627cc4c58a05012627bc11287250cda3cdc72f85e71766359c36783d4807f00fc15f8137067e01841628945140627bc4fb85e7008e28041168e130bd20574502835b13e5011e01f82bf13de110489f89fb13f2054427984e71316281c16889fe807f00fc15f8047230e0b1434785a11ac11a3e1ad8361057e011c8c3800b0492051e162914504b61a7c22089b4808f0e6415f800f00160184162868f008e0d841ad8179253619e40a3825b0d3e11ac89f89b4828f11c43514047807e011c008800d001601840a3468f8d1e00fc22080470022003400580611372051e231814693730afc1b0835b04da0924162825b0d3e26d2347c2bf058a1a3c2d0825b06c20d6c34f92571e022d7c04249b594da263a347c03f008e0044006800b00c21a3c0a3c14706aa135603082c5012635847538dcf193613545ea8a4a8d1f00fc15f800b06b61a3a0a3c14706c9263e03082c5131d264651c8d6913e10396072902b0925263e4a789f1149628e452b82a914a9263611692d48feb1fd481e497f811e00024b5c5771b291f4e273845d0fa6147c38991aa865b16441968636810300b4040493b8c2e37ba045c00f002e022a47ec35f011d23b602c80f490cf18cc6dd48418bb2072c227482d866209ba1aec61f089e090c30f835c902f1ec4637821924ad03e64f98a05128a03e450047f38126020c50289f3238628023a0c4151c1d1c7652f896b04c228fa36acea70daa3bb2333c47f050e33822dec7270ccd0a6e14e829b0b7a45aa377c5e722cd1bb62de829c8d03331c58c8cd68ceb19d46668dd68ceb355468081d11d49199e3948aaa8c83105c75c45d78e5609f46728b6488bf34dc14181b50d82117c1bf45d5a54e3c4a2c2cdaf139a3a822bdccf71b5915d619482828a8727ac45589eb0f9908c619582308a2f39140bb82318462088a042c08514950dbe5258a7f14ba0dbc53544d3981e02d463f44bd84fa1c720f4cda303d109f6387827c89371bfc34544998af60f6223fcc1515610a862aa87f284cb02ac1328d168153))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc1808365068a0c841388d77002e12ba190c55d0ac608cc085811902560bbc1904345a0fe16bc7a84321939628b2180c12b046615742b182670c3e1764372810b02320bbc15f8531235e3fc46f881b30cf22ff44da844101090bbe030803f1189099e11985630aca044c09984828467045c000412b8466187c08983010255093e9268cda825708cc2b28563022e00040fb812b08f508ce30f8840838f44fc22741b386ea0a0a0b0c1f70cea004a0a4c72d0abe1b7c2e7860b16a2110a04cc6171a05020e011883d0895008e12784468027004c49f8023103e26b2011c687002624fc4c5899f0b1e008c4d488792426269c4d0899f1316020c009893f013210fc16089a3132e0fb46e38507077a266c4d283591dbd02664d089af135616842ec90988107267c009893f00c2052447d4023802624fc01180831359008e009881f127d004e0b089ab004626a400989af0132071c4d04099857e265c0b089ab002626bc01189a9045a179c04c406f8e4601bc4504161804626a400989af0e46267c87988350ed20b1447d8077045a0b040b04013804626a4116898b133e01ec0d982c511f6004c4d6872706a645fc80e81f5906a08247fb401383661cb400988b30cae07d44d2867924be1b642c841f59166004c0d980231352262c32b8241133608cc4cf822d03ea1ddc3bd87c11066144c2648461133a47c44cc83610f261b642f14241987e1b6446c42338366262c00988b3069a0d1c4cc899b06ae1b6461f41b39316267c01189a9045a26ac8ce88330ef6409c4cd81b3135a0d6c83041b3804626a4116898b233a267c419877b204e266c1f383bb036641fc4d241b393160d4c01189a90e4e08b4908915f0b1601d40d94215a12e01be10490148047008c03788fa804705ec07b802301a30cfc4bf4023933e03444cb80d70456008c4d2815f209101be4cf898b01a2265c16289ab0bce008c4d2807b0b1a110403789a283eb057c65e40d183ea0b044d580d1135a008c4d2878713150346160817b01a2268c07982bf12fe262c47d80751356090c0bd835b06c226644cf808f0b1a32dc1198dc91a061a7c2eb8c7881a3262c16089ab01a207d615f88fa81a3090c115807501b204043b2876b0ffe217c7fc89a107da269c27489af0e42171c8544023933e03444d58023135a07d447d84411346262c2c682bf00f6262c4cb80e1042a266c1a38752842b0d6c76f41f582f6008c4d680d100ee07d44d080f71356090c10a80f31316023c4bf858d06b60d847fe8233933226844d589af0bb2171c65f825b0d3e0a0c177421580ee03444d5822b132e035c080876b10be22647fe89ae83eb03dc22540d1804626b433c873502f60b1447d822b133e01dc0fa80d1227d07d6009859081a30b1406589a1087e004c33c87350b8a034431d852d0b2a22fc6f08473011e11fa068c6af09920b1447d843f1346268422884ad134e0fb42518f151041008e4cf802301a2090c0fa89ab0582265c2f5843f134507d647d80770e061a1c0bd85fd0b12114c2f385e51336265c4d180f31316023c2d083530d22321c12f83550a2e16e2068c2c51356179c15f89968047008c47d82c5135645b442c877b0f5621c416289ab0e4a16248c8899b131601ec1a992ad051a233c0c2825f0429008e03b822b01a2266c229802313561df4160876902c33c144cb40d18e7a090c0b089a3002607d412f833b1c8a4aec31a837501a2193421f89aa83eb01dc34381f501ae265c16089ab1316024c8b683530f5e0a2a0fac22b00ee193408089ab0eca0b045da83b682c308ac03b80d91d9a1d9c3b2877b0ffe008c21781fd1335004e4cf8013135a05844d582c50be217cc47d89a3132e07d449f807704563b343b387650ef620643ff8023234240444cd89a503fb0eec83f41f582c226ac2f989970be2268c16288fb002626b44cf81f5135208cc4d2866b077a448c401880910321db424581fd02923b32119c161238e26aa0fac161135617c44d182c511f6004c0fa89ac82c3004c4d6899f0bbe1c648b6885f100e058447d8233127e0d1481b8267228d08ce0b088fb002626b42ef899f22da217c3b580770456193476680d7046505860b08013135a177c4cf916d10b221c42c4872500c224fc8c8899b0f561dec4c5807b06a60a3495682ad030a097c4d2821586164aec4cc4161802626b42ef899f22da21644388061127e233c4c540138c2a004c030844b002617e40308615058d052603c898a80df057c7f687ef0fe21bdc42c8606802701bc2c386151356004c4d4870f029209042208ff3206605844d1414980de24fc30a899f11f6023c03b844b019615cc6f2843308fe2682037c6151356004c4d4870f0e3201bc2fa89a30d4618fc91d814880df01bc2fb89a30a5a18544d5801313521c3c38c88b30d4618fc3588149935e44fc27389a707562682037c70f0e3222cc69e4013933e22cc287806f127e018447d822f042a13240a489ab0be217b42f985ef1346265c00989af0e4614645e789a50d26165a009c5ef0bda1c5438c801307fa496a0a4c719064242f40a443218a1e01bc1b1893e8293143c037893f0bbe018447d822f02910856287806f127e018447d899f0bbe08544d586470b1a262a10ac50f00de24fc10a89af06c6184c3524267934a0eec83e42158a1e01bc49f806111f6) (q (ReplayFast.packedGroup 6 0xb14071810b06b603c421782c5049205441ad80e3057e0aa45398a7b14fe28f452e80e10e42098446486048553054434f835b022e0b1415f823f0e6e038c08580f11ac2461c40b8c9b010a11e46cf428d949a0e2454642498cae05420c2c1331fe905461e083ab0552045c23182bf00c2054416d894c82a30f041d582a9051a118c071811700c2179c0a88a9512b21c9424292b100f60d4c42c8a610dde321c3bd8355030a32541848a4e82a30f041d582a9051a044c08b815108c6018416282490ffe21549188db515163ff484e424984922a2c81f92131541092680883bb224640f40708db5055e2164130824912a241fc4ad42498fe201ec1248c1d082a46e21e0c3ab05520a3407182bf01ee2834502851713f627bc392916d206e216442f89fd10e2201c8c8901103fa27ca1d5c2c501250aa61628093051a045c23180e3057e0f041d582a8878329c41d083eb14fa29cc4fb8a3d0fea36d2154c28d01c60afc301885910be21543e18871100e2ed45388a7d14e627dc51e8725239220dc81f8a7514ba41b453b428d858a29ec1628aab051a0184162895e851b118c14682c514050a3608b858f05b5092643887ab0fe21dec2c4807b06a6233c1f4828d12e606120a8c02301c70b1407182491192110415f81508493038c22082bf049201841628a7912aa29ec51e8093045a394a124c23f1f2e038c162836106b609248828d8d114e37c4525869714d9092632b823f1f2e0d6c1b0873108820afc37586b71369054603082c514f2255453d8993147903a61b092da81c7110408b8061058a0544231809301c6280416d895c81c7054415f82c501ee038c28b89ef1406263450240e3858a0544049846301d2038c2208113022e0afc12482a905b701ec65b4249857e018416284c909ae1364265801305b6485412489e685b707dc44e8133247a2a8a0a8c0e901c6110408982bf02a208cc19f835b06c20f0416d84c909b204cc22943c180c20b145528a4112ba298c2c6807b09361ea43d58bb50f82216422c42db858a0aa4116851310661dec81389e914750aa603082c512be25348cd8fe30781092652282a91559054615f82c505b6056c3df898f25b603dc28b833f06b6054409d923f002503a615f84410b860b6c12480e885b70b1407b8517140227bc4c98a0281d30b148828d8d022e326c1628da7081e03a2124c2bf230e0b148828d8d0491038e15f844101c627e2012c4f5004904161718399057e08fc1ad90b90d3e04140898024820b0b8c1628bfd020a3f0c16d4105820a117a24dc34704c20a2a242c7251bf111663a486f70eb10fc637a849a87b3010425143c390a621fa1d2c55521aa20521d0ced708263b142b683a108ea35ba1d0c56d08e63bbc1d084671dc50e866e78ed70aba0fc4312811f061600dc12283a10faa0e943cb856b10161cfc22c804b090a0f0c1ec8ed28adb3b5c20b8ee68a6b043c0a0856c82db05b404f85348adf1854227456d9f523d1c0a980be8abb3d3440a87a10fa90e9e2a983a684cf0d7c133450d843614322a7c061108d13a639784e8895b0b14256426ba42e09aa2a5c2e3187914e62c0881a83ff4aa40ff453580c2421a28cc0191129145e4a2806111fd100635e84f9080113c6273925089d31aec90744d5840e21ca266c23d09ce147a1bcc1b503e617741bc40a5814a0a72263c07520f2425a257c0131a6223fa256c119227103060608dc0890f2bd456f85c715f107960518019007a1d5422d848703c9128e02e8f6689431a84000448b85820d64869447b807a49f21cfc61f073d1196420897c88c30f3c94d445ba41a3d1c02c805b03c901ae035898888a707dc009436f86de29f20a4c5630292224a1cac19f072a48b2224d093033e23341cac06107290de60da8d3306f1111e66a8cfa872718842668393086e0ad42fd44459b42378a221cd2f1af910be023842d9b3e27c20d9c6350365103e2d98b4887fb0bf452c402b94b229540158a5087ef1c4c386871110590fd604f80a1065636621f9c73706b6392a1f3c28f058d0f6e7c286ab185d0ede6c08492875f073c00943ab867e00021d1c117248d0e7e089884122390d5e1ab8f70872b00f4768438780ba0132040c54f050e0f84028808086eb15e430c8d8c86af2d1c79a4345822e23f205fc62f00b2002c28681e70f31025604a87b30ebe3ddc86f80bf070e1732190ccbb1d920f8c7774317948e292c52d8a55121225b44a74301862e3ba217ad1d722fd069e6b2857a809f013c13c808081b73a2c7bf407f89e20f6a015c94f045a1c9c28786871196231c242866b02be0bd452b830122fe35ac77d8ebd22be4844861882f0ada152c31283e100a2162c015811f0ffe207406d87570ede218c03f8f552442136c1908f5f073e1fb43f480091e3a069c22d83f720010c8622884ff118e179484190cf07d629242638a5307ea0fcc1d140db823e00ac2b68f17101617843ca8f5f08b60fcc06d842c86031a1c3d342f58d0e1e9c1628909129e1c9c8af807513e10a0e4848a4b00f227c2138c5971b7d099e1ac823b0505046608c835c8257381c6be82f51bcd046608b81190256187c2ae852d00020d841aa82bf067e09bc133844104921fca133c61f047e176481980228233045c2b182670c3e176437282330dc2018409585650a6214b40858119057e) (ReplayFast.packedGroup 6 0x1f52019c249046616c4600803317be49d440a880f0f42209c2d78be508ea2dec3ea8b90806709242d88c010a0613fc08d8565006606042438b0d08462fdc28184ff09de13b41d2448797da1254249857104321c4c261847516fd060608d81810417426c38687d28303014c27485b1180214142808203041608342818487160a2c9457584230b8e139c5918bf117320b14242855d125e06044c044878a0610fc22084870a4616d449389350b8e24ca2dac7070406083437d85030b6a2c4458786cd09ce412c5f88b9924de456a2dac0b713be171c4ee452389d608dc8a9870b0a3d00ce2808503152e046c28285010a4600cc2da91b5130516d6280811b0a4616d4058843f0882173c23a8495236a08644bd88f91fd202dc4a145cf8e0e1404101820d0df62fc48638b9924ea261c47c8977102a412c79d45b58992108c863897a80672fb43129275092a124c109870d0cfe147c23a857116de2de40198811053e2dd48178b708ae349d440a87a10faa2e522b2c7ed0fd21e8478e882924ea16bc2b28bf10faa11d45be4523a142140427f8afb15a24a6c59991b5130a1c145ed85230fda1fa43d08f1d22b649d45c945238696080c10586fb0a060a7c44090a507961dfa1d2cb2f13b6171c05b8b2d058a24c2181c3cd0b0613a422e8b10849308cc5e385b118022e3c181842317a20e945e5824909562e9c2da87971e42437c1b385cf175a04d4291907f0862008c28d85708b9f30045c785b104662f1c18183a51796108c5e885b50f3a214c25585050a0213fc10e85c70b9e2cc4594851b0d5211044f180b71271173e25585ce8b6b1f542358b76874b00cc93a83a5060e2ee2181c303179649d42da881486070c0c5e89271105616d63d0829117710c0e38385010406083437d84ff09560c0c5898ae1088210fc4948b15209628a2119cc010b62106c28283230ff220a4938823317a23c7493a8bcb0836149e28083cd09ce2a121e6c5010a0613fc9478b0c8467141419187f91e3a49d43fd87a1046611d429387d516fd08ce20d850506461fe441492711e3a49d45f8846f170608cc5e0429f8a0a140c1e64097812e1414280829e8b63014c5ff429f883244cc14f45af884649c22b2cb990a4f119c5c943038a0a1404281860f1609026e5d3809b178d026608b8b3e80a730042d7805306062f3404c8b66875718348ea430387562f8214fc50109fe106493640998aae0f12029cc0100a60eac14f81370aca140c6d390e70b6a2e6c30b809921da4a942d886a10e56222c0cf852717160c6c181896e8b6b0c2c3ea861f0f3a214c3cb8f230aca2d242ec91390d960b9c34392a517ce026c5d5429f8aca0ee449d8b8480a743d45bf8c010b5e0eac7938011001a002c2b290e71b4e140427f8053053e176c2da8b910bae2e622edc50109fe2d345ab85d788324a322dad27b17c21e5c79183fb08322fda14fc50516c62d6459f927b0f2e3c5c7918f5f01362d845ad85b522720a7c2ed86bd0cf9014e2d78f270aca439c2338b671802014c5f685011e9a20543ba87a1227a49ec5c645cf8a0a140427f8a8f087e2a72029c053169d0f1620a884307f5096612c83c48b9b1e8441545af8226187c2d780b10b8644742ec87070a02080c10686fb09fe072c8028b311ed624da2d7c61f21ee176403f80ca8b2b008c2e2851b17c5164e28084ff15390f1e01a855322590146282850300a20f7c1e343f988260fe21f4c62107d105a60b486411d8d0c061808ec2830301dc24d901b0301021604288388b0313bc8a9457b995232cc6588c33182e08cc647456d8ea214dc3a88bb71291111e350926a84ef09dc060418780ee08ac41988350ef61da40c3820909350c7e00c814884ff04ec6aa40c199f6111c0604277863e09dc2b684211bb609fc6c3456d99be09fc668431f981a108418f427784ee0a1467684211c3515ae08b8fce8a870b048c344b9a1161174914449b845640921a3c9f912ae39345438a5f068e46ea242c7390999117e02090e7118221a42978567081a44d425c44598e8e4b1a229c6e721d910be3108356881f022c16e43e98ac248d21e0c95714e201ec4fc43ab8232042a1abcfdd103e16821a8c025058d0c261f886d685e70d4467842ef808a194a16dc5f310250abe1ad826c840308046ab8ccf03aa35d2119c41b04650aa621887ce849312ac2c1423f964231d2119c5a9012e3d2c4288ac2840308040e981cf1a4d080668281d11d5907be0e78d270d9e34a20c2c6cf0aa208020a8c0611fb9042e2d99136820b160c9458f8881e304341ab40e9865e31ba071c1ef0a8503861c48012810b465c3dc40478cce0e82012c02501d20542012c23302a21cdc0858113004a011c07082bf047e054439b82c501c6042c1ad80f117fa0214943898e808f044c08581510e6e009415f823f058a038c1ad80f101c204147c98249008e045c0308185002626447f2894e830b044c08581510e6e009416280e3057e0bcc44f8dc904b623340fb802309d6072c3644025847e0bbc0128184820b08fc082424981c20afc11f81510e6e0b14071810b06b603c41248a4b020b2ff408282ee8493011c07082bf047e054439b82c501c6042c1ad80f1022e09241fb86a2849310ec5254047808e038415f823f02a21cdc16280e302160d6c078866481c30afc11f81510e6e))) (q (q (ReplayFast.packedGroup 6 0x51c04b41ad91b62a1a0a4c0db16ce2e1c0e88c048237036c0fb84ef0b2504460088b670a0213fc589842117fd036e08d811101b6008428184ff08ee11c408184bf09821c4c10c908b1619046e08880db0042140427f847702062c4a088c02108ee44fa081c01116ce105420f8be481b7036c08180970042140427f84710222046c0a4843109261254389821909862c4a0a4c0db0206025c01084710222046c28284ff1611046e2828501023610c458381238fa61c340ff411b89261f1424a4111a27e140c27f8b0c8207036c01085630b66040c23881110032046c58183b7042610c428f8022823700445b3850309fe046c586841f17ed046e1628b670a0a140c21f8fef035904460a380208207158c371861b0ba5025e0088b670842107c60240319732025c5c8401180222f340888b670042159c23990e708f22dfc5a98bf717f6025c1f08be102362f6a00dc50109fe2c4c59989e1016e24dc1629297166100460108bcd0ace140c27f801b006243642368f19001a0044231869f0d361a5432786570b6e06fc2cb840b0afe11840818b2f165a28c463385c71619040e25d8020806316cc78c86190022460c5e48148803700845e6847916ce436401884730c42006c5c38be9012e301200dc021179a11cc23c8b670a023314236864b0246006c5bd8bbb1722040c5ef41238a022e645c18bc102062fc200dc09716e6355400d8b7c80632f340888b670042159c23c847303ca18842bf802116f62f945dd8b9f0062074c2118123104a20ac78b8763053e43845eb8ba90aee0e4c2cc41e5883607945b78097173107fe38584b883e310c402f859483cb14141918f2310921fec3d087630e0e080c10686fb0aaa456c14c904b1f0d06b64eb8b05016e24ba0a2c4eb036e08dc0f84111828a06b45bb8b6700421414280850309fe07940ff8bd103a226f44e189c1116e26ec220843f0832108c5e38bd30806158c87486e30d7604420ffc1e516ce07fc282850109ce27045768ae1088202dc49141ff83ca05140d68b7716ce13fc4e181cf1771079628084ff03ca13d42778afa83cb06b45b3850509fe2f440f281ff15de10c45e3841915c507fe0d68bd1028a2d9c2828501046e07c40db8aed08622b8420c8bc683cb06b45e8814516ce0084282850103ca072c11b81f1043606dc576843f15c207fc2118bd283cb051428084ff15f606dc11a81f0835b0514010847303ee2d9c010856708e63c4c2368011035a07945c181d51aa907960e88bf6835b008423985670a0a140428184ff137a270c4df89c104160f3c08d89d8828b008423b802116ce11e45e8814517a6108c53841458a0a13fc53c8a73088210fc23241238a0213fc0ea86d309c90446227844b039610cc60189be81b711dc01040998c52048c88640538b660c7c950403387ba09647d5402180422d9c01980531802036c233814517fe2fdc0d68be101324a145a940998066046c5ed809916fe30042828f5f02221fb20a2c0331fa22fea06dc0331fa2036c5fd809918022dfc5f69275102a04463d0927b1729036e4618b52813300cc29a8fd100a6300404c8b5301b6301c5cd9275102a1e847a78bc2818f031c0c68193013d036e29a809916a6300431285010a06036c7218bda81b700cc0298c01023611d45f08bf7035a2ffa04cc03301323c5c23780330a6a3f440298c010a062d3c5fa8bf307962f6408d847517be06b45f840998a6a014c600879701322d3c5fa8b931e9e2ef204cc46f0067051404c803300a63004119802f0222079414880db25022fa42088248852300cc1198145005e044404c81e50086014c602818124fa2f92124cc010aae3dfc3ee882900a6140427f80db09be1b445e2423380422d74600805317a600cc5e886cd0132140427f82332222138a119cc0100a62f4c0a2882b0f4209220f2c0330905051604c80330042014c600814516ba2f4c5e88b4b035a11ec5e341ad882e06b20a2c1e5013200640198053046630145ab829117062e6401d818117ca028c96f81e103ce05142a2429180a600cc60280990072060423d8be4846708cc01d8b948467014c60080db17fd07960198021022200ec5ac409983ca044c010809883cb00cc01081e5046509269418b8e81b7155c06d41e5805e0792119c11316b9079608981119802155c010805316d62da406dc41d01b649c2019c0331799026e05180a1013500ce0198c0103ca2d4c017811116fe08cc1248fc911c22fb43eb84ab1e2e39e4028843117b509261ef83e317b609245fd411196a600bc0298bff074a0f7c1f18bdb17f615dc0c08be125c210c40888290874b30047e49278860700bc01c8b42852312cc2854249886225ac25980230a3a021a0f2c033021e116c0a081e50467014c5ff8b7f17c200e40c041e5821e1d540f292ed086a008a0c0c3f91eba4632019cb67004330042d88021006a10841da8bed004230042d88033030211ac5bf4181806a15442108f7f0fba20a42d787e10f422e641488bc0806730042d88021006a15442108f7f0fba20a42d787e10f421f545cc85b1004210842934021806609242d88c0108ce11bc0108b6f170616bc41587a105223552010cc010b6208cc124803308ce11bc0c08bf70b62014c60085030d9a108c2d7882b10521e8442687d500420c0c5c4418197222f945bd85af0b9a) (ReplayFast.packedGroup 6 0x1b1c09f814f032a12443448a59029206f40e08989081a04420cecfdd21ce159c86c820b00b601040ff819700c2117a02dd0e70be210cc3878b550082159c2b08f67022e023c02d856f1f4a13d428e866108ea1fac0ce8ea719ba08cc1af8a16846736dc340841b0b09082e18d868909220ff2101c0611ec20a3c22741ff9ece044602f811083d305ac8b041e5847600c44b38ac0814b06340c980a4824302dc009404d8c063d4c642400583d2320c0f2805d132a07a464181e500ba0134090800503d2320c0f2811704060b1c1588e25054639fc2bf8e7d1ce236942ad803b19f207fc14b87b51e421f7c3cb884907622f742c68f7c824307940f48c83000a080c7388da5022e042c090839f058e39dc7128cf90546208c3da87df0eb5080e30f81e91906079402e82030c42188c73e83db041600f40ff820d94e2163c545420b83ca07a42518c828407369410181e919060e1c0f242039cfe17f40f28cf903fe095c2d585a91c4a239473b41e583ca00140f48d8a83cb36940f48c83022e10bc44d82031cfe39c4152879f0fbe07944358cf883cb36940f48c83022e10bc44d8e71054a1e7c3ef803b040639fc01e927d03c9080e30f8f61089d07fe0f48c83000a439c8e941e5a31a39da0e8cfdd000100e601d83a8806f00e401b917c835b3504009418b847a4312091c4e70245060639582a682eb118c31085610afe0fa4789800d21ce15cc6e48351094205d420684b1096e1b0c446417586a21bcc0b9c025089505a64798946821b04342d6401185c6004417e4165a30e313a0a4c2e305c9051e24b849302ea45120a0c0d702023f7c81e412d8fbe23a2090c4ad1f820ac41f38f34806b098441c8703064d00be01a802f0076302a08dc14f0061037e39080df10e20c2434588850e0633fa06fc72110b2220c30040c9867e3d82018c23b02d63de2010c621024214f408d803100460b1448280c90086011488a80cb0e6618cc01092891455008616289050192010c02288a9009a0004399865b0d2e1a7401082af0de612c423e8e0280430b14454804d00021a5c48280c900861ccc88a80190ec2037c0104121803217b42f78611179d046e3108361219900ce1aa8d4e8063188439982c5028200c4096811b0d4604841898477018e079c0f090b7004610e4111818d006500c600c86770061046e00c8fd11e7e11e429686a30063046c01887ea8283188439982c51152046c351865d222a150c8908ff1240a0082096c5b70551046e38986790931044602c843c818f010c06386da805b00b490d410f886a23b2081ca79002629ac1b88a7e81db242452a8a39045e1afc72840db8e4e01d41a98214817f0b141a840bd802e2292057c4f90c6208d4398839b257e0c3c82282de8137158c30f91390dce0e7c0fb84710cae072c0a58147017a026c71a81cb015e125205ec479028e04dc373863f0a762a2c5448a83150e255c392822d2206198c42540af87a2008a04dc1f7003202ba04cc18d03160002001c0030f1d025e001874e80cf4784526405380ca09ca019c0230872187c39982c51152453c06580330cae05cc1cb92930a860cfc0d98379012e292c029806722c62ba204bd1ff00ce0d1c5464067817a393418b82ed047d014e7428c5d143500866b0842c803705a4180401183662ff2001c003002215dc010855f0b3a1884008c01b00222fec5ca83e30cd100465a980110007000c5ed4011a2420042028c23b218900ce02f920c8063019c00b804303c2079c07640038062000c0108bed08e22dfa018c01b006200cc5fd401b80362f32018c021006218642af83ab220a05943848f7280632ffc0018bed006200441c3802108d20144029841d17ed014e0108469227e0f32028c01100362e7414f87e70fee026c7b840318b0e006c5e680310aa6014420e805280a300c40018021012e0c0c1d987d71e2e01445a7846916ad025e010847708e22fc2029c01101621c1c2828203041a1bec27f8ae315ba10fc2208ae5123e403c303403180362f341ef8b528007004401090c900062f3200dc01121920082001c0030fae3c5c00d40038a02140c01892370132115c22a80030a420ecc1ef801100422dfc5a98baf021e010c3378311028202fc1284031901a1f9400dc051053e00445a98387174100465b3801101b6006c5ed803116fe48dc019880d1e3a2fec3f287dd053e21ac5d0837517fd00c6010805308d22fb200dc03100a6006c28e851b086212cc2e28087810e2f8a029d13f003500c65b380530206025c1fd8f230fae036c00888e900622dba04bc0530206036c0088b670a0213fc5f28b7b03a2138441487dd11d22e42029cb67002200d40108be103020f145ff854d08a62fea00dc50109fe025c57d801116ce2c4c20f801b029204b200dc50109fe141404b8b270862140c595811b16ce00845fb84692536006c02981108293025c08d80210a0213fc5898b45020504b60888097812e13fc543409782362d9c27f8097058a236a04bc50509fe2a445b380110842025c010812d080639645ff412d96ce004420a8be0812f025c5b3811b058a13fc0d640978a0a13fc04b8b0909fe025c58d811b13a2008409683cd097e44ec0b28f03029104b627f80970236274401084030862051c0a490a70a0613fc58688ef00420f3432f8f31043204b204bc0210206)) (q (ReplayFast.packedGroup 6 0x1f0c43880bb06aa03f205dc05f155a2a94009803f019a2aac02a882f0f9620cc43887c30ef61c8c05d80fd94ca42943368edd2582280a05dc0bb077d033633c865d0e6e0d84353403f954a004c02f8aad02f6295c1c4813b22522aac0b88139019a35540ab803f122e21ec54440cd9a9a1424000405f80be295c066872b0cb20d8444540cd82922aac07e805f14ae004c2de80cd14ca45fc417881d0c3a060c5378a9f03521ad426784a708a23d42066c2250f222a7c0668e8881fb1a0c53286790e26017c52b801301fa05267fe8aa481fb2aac11285bd0f2613241ea405f804a04e43988ffd05c6004c0bd80fd070629bc35e814902d21a0c02f4169922e04e47fe8aa50e62004c07e838314de1af40a48aab027608943c88a9f099e3a2407f8168829319e432b8b65247637942c84139869a280a07ec917154a04ec17180fd153e1dcc96c85bd0f0a19e485e877b06b6280c1b68a6481fb05ec0a4845d1ea2017a05dc2c905ae42d45374071a0ee1f249174057951208bc02b881f12be00141ad8a0314ca01d40ae8c852036077a02bc0bb155a08bc26482e3155616f4107851512be20cc41a8ef70ed2280c53280fd212219b403882070412015a07dc81f1406257c03a80fa82270d3c1a68aab103e257a05dc389017503fe0908a8880af01e403a84c909f2295c4e288710f8601b44af87450002299419f836301ee0c9455585bd05961a2c02b888e81ef0a24140832681bb06fc52640d599823152069d09d1515030e10390b280e708d40db80731139028e086800080e7006c0f94003800613b405188ff00262804503807313e20e244fc80bb8e46135468d4073802628045039085106a1da4418878310661f0c39180a311fe000c45e89f9095e346c0ed8c85040e082406a80d701a601cc4fa806d23ce1874945813713e60b2405d894502fa04e419282d50ce2091a05dc35f033d028e0018013140208a41628a0309da02ec5034003817e03dc27d801313fe280411484c913f212bc06580a30dea1bf43938729140a280c32b80030ee220744178512800706ac1f689fb0be208144f980a10006057440f89448143035c05040a3940227e407b89ff035608a445c88bd0992223c28a8833105e20c441a87f1103220743fe876901fe03f482c820901aa035c069807313f627bc2fc80a307d61bcc061842901ba047c00487e110ba1eec1608a0281bb0eec45d84a7239a1bfc38089f5091a4a7c4fe8a03079e03742a0848f1dc9030e1dd89f907de1b2c26485c30826030c25386af089e2acc2398d0a818722e445e811f0e96213c22785fd0b9227dc2a483e4814708a428a88310ffa20bc40e81ab111e1b2c25484a5084a109c35787010b4e047c2a985c30e9600240c3884f0fc228142e485e90765028616089ee813f01840c9818d1111010e6718cf504f6334a00dc11324fe010c231801a8087079c04f801b1e5e030c05081ed216e0084021844c813b2d7c01540438b720d4200dc1ed049e030c0f3809f0146027400a81e10296043402181530106082c1b2913f049a05dc227856f120a35844f8861f0baa31e400d852a849f030c85b8021089d092e75d8c37245d09264618bea843311cc0fb41878cae2d92087c019030d0426084810e81d3086407441818b6e099204dc657030100ee04d80ae805b00ec01642418086143211fc0252311045e1628116847308d41274237803212f2119c7310471082e0f383f4823b29b408e4205866e09020ffc227209907ee030844e83af0b8418c41c9824224620dfc121121106f621f861f1a560e84922912b081105b6690816d0ad90676257873d033a3e9426684c9140e281438f88ff002627fc0de83891e2227c20dec1ab044e07ec1e4815b01b210fc4fd419d928a05ec04780cb183205ec726418784fa19446c841838d7613b43c94169906620c43bd8783030608140eb415182d2247450741498cf21e42042c2610109021e21880230966171428e851b010d050e72d8efd1f3100be0c68193044500a60179125188e00a466c413fa35e17d42fb81be823317cc2f785f11b6647da08bc5f30be2469a088c723022207240098117004a042c47f811906b62464321858f05e904660bd8e4d0e46042c47f81190676097c919891721e616348358832823305ec726872322be244a08bc02502221c8c085890b022205ec72691ba82230d3408880bf822e02fc47f4117857e23fa088c34d0e4601dc858901704a620bc41a80b100261f2c3b4849b040e08245df813705d20bec46690b313e9042e0c390b080cf04ec009405f954a2aac3248a5680bb3ca42df8970804f017402d80f1004e1f6470c8eb10d661084538402781e2045c460805d00b60b4c92380b91c32195475886b3004e3dfc3eb87db1e463ddc02f85fd074e36bc6fe827b1d39017e7ee81170896207c2158cdd06463a7202ec1170c3e0b1c08c810b0896191421c86f280b7010424e805d0496054402d802300ba3f740cb8041132a016402d8f13089614c430a8623090a0044133831920ba0b0452780671322345451c405da1b20174875849080bb2d54088847508f21bc402d90d90d1211bc0208019132a005402f805d139e31845178a37146628941de8e971d2a1b347494111a1b2010478985670415016e020801900b64364873852f0a62159c7ee819d0286) (ReplayFast.packedGroup 6 0xf4020800f0c3e025c976843f08c618548fa80110111025e2a5802794b225044f8400f8c3e0d8c231836306b20d7c02480610582065400788dd004e21e405d402781c608ec1b1835906be1cec0248061001a0b04005826d032a00f4020800f11ba009c066861501da10fc05c920301f6025c12440fb841a27e2076c35f06c63824007835911ba0104030803d031e0654005800d047647d41eb8b4101da3f0c07d8d9f149503ee0098b0b0fb2073c6af40ed8c5603b43428591096a1b22076d1b5100211a46a381c281c708ec1b1835906be0124030800d0582002c1368195007a010400788dd004e033400682c10092065401e8109168244d40b040cd8a6e14bc29f8dc30d7217043568d8503e211a48da8684804f0b040718d970dda0a749358dc31ffa361400180b9004e480c1068e910491032652c89f114962644141858f18c901fe50a890111a62822024c049008a08ec0a690c505820d64005800f001a1cec1af836300c2032c2cf80c911ba0a6c46b807f1b7a188464d836e8193018402480cb008a08ec0a690c505820d64005826d001e0d7c1b1854b145627c49618d608093053416083590e760d7c1b18061009221e430f800f021e26dc05dcd9f0173296414180ec80930d8c231814d009208ec1608359001609b439d835f06c6018405c80bb2016411c0648615033a004458b40c9801609b4061cd61000502ee0a68160817311cc0b0409799c20c1405c408981ba293451c8991148e293c4f88d8319de104c283407f89f23c7c0a591b280f70b0439d83590476122c0748f1f136101c61a2808880a7225c4f84047940225144f88a07022227da01fc63705b2045c69b403181923d849768061227e032c2799213007e1884160843f0c2a067401888c111da014a018d2ed00c244fc065873d09e6484c018823b1ede066c0288c6f02ce219c6e18407008e35ea029c23b0c2a1cf40d9862125da01840bd8b410916022c4608d7f004e070c5f58ce1060a06b452c80dd008606f42c788e2807f4bb4030913f01961cf42799213006208ec1a8803f00e2014c44882bd00bf160c299405386a2014c02f407180c217e488b403f86a24bb4030900b01e631dc0368beb01723384009803f060a073452c89f1149e3f64484405f8c660af4097858309022fac05c8dc31c1214a43428ce10b220c1436489f1098a0ddc5a08d7a80a70adc15c812f090238247cf8f6f00a5015e2aa8c4280ab015401f833f019a3d845524055807e0cfc96d805512be015c555403f80e201544af805f044a2a2401f8a99200e1df43b48025190a245a038ca0300aa257c03d8a7a80bf2a24009805f155608d49318a5700e22ab40e5865700fe48545528a9f06b6132c27c8401208a0b64616407180e2004c02f8aab24c6295c02a895f007e2a6485c8aa5045a40a4419877b0f86025c002900706b6280c5328075100a245c15f8a42812f004c02f8aab24c602ec52b407180be2aac0098a8909ae42e4552405f8026017c9768aa480bf00fc54c866b0d0e2a2402a895f00be2ab410b87e3153e132c0498ac480bf1c9c02a895f045a00fc54c8a8902be47a426b883310e20bcc52b805f14ca0d2c0388fcd2156092a02fc05512be2a248f4803f15321c9c419887105e6295c40c919f077620bc40e84d7045a057c30e924d14de1c3c1c8805f153e14443c481af15260fac96e809680bf00fc54c805512be1c9c54491e9106621c41798a57249a1c2c40c848908a2160202bc3531405015602b8aab00c2245c02a92ed002621e4556823d0e7a484c0658a8901fe176454f80fb0062348c04985a102da0e8202bc05506c63d8202ac13901fa295c7ea8aad06be08ec02a805700c2245c552822f1ca220bc41a87cb0ed20e6c386805f14ca05ac0cc861d067201b453782c90186040202fc0fd14ae0d7c02f800481fb015c5528061122e03f455585bd02260d64532811d02921f1a08ecaa5007e2a6448b811d10ee05263a68e50823b0cfc83b82c905ee3aea089c0fd05c6015c0188341000903f61b180fc80ab015c40f8aab00aa295c1af8031000a017c53240558476015c02a8f9707362ab43858389070a004c2248a6e80ab2a9440f8aab00c2245c1ac80551405015e5528061122e052c0a7801314ae08ec0898389103e2ab47cb8ef70682015a089c14f14ae052c0098aa502262ab426d811d01f904e640f8aaa823b018448b822f067e0d8c8e08aaa8227053c52b814b00c2245c696833f00af027c0098a8901fe136402b8d1e81fb001405dc113140500fe05d8aa502462a7c01f895f10f22ab49768013047a018448b80cb01fe153c55580fb11d600c4448835f0b42280c52b83890d6503ee0308917044e04dc0a7878b14ad0336287844e817700fc4af850f03f5017e1a48a0280ab29941678a7a807f009448b803f15560154552822d22fe20d43b48a0306a6131a01fc05f00aa2a9453d803f0e6e498c52b8111155a195c92f405f80aa2a9401f8a7b24c6295c0888aad242a195c1ad825b02390156976803f81760cfc009805f155a015452b8389007e0334555913f004a132448b80fb1511033602a8a57007e017c55680131946048c54f40bb9ec200fa02ac03f1ec2017c556835506c22994555871f004a245c53d80931e7100fe02f8aad00262a94391803f019a2aac02a88330ef6)))) (q (q (ReplayFast.packedGroup 6 0x7540b240af8cbe027c00c861f09f202bc6c2826b09ed030e32b802a815b198c015c621005502764fa8a0513fe28044f881d913f900ae0b3809d00560c6c015861f1cb60b04559872d0312027418c86350de2027c162839706aa025c11c80ef184a469c21f80c280570274160861f1cb6006455986b70d7209c406683650066187c55986b900321adc13889cb015a00aa066c2c512fd027604e861f0199030e4d880c2813b187c1608615013a1bc40aa92b90d1a054c04f872d0ad2000c07183ff074608da071c61f00020cfc1aa81610e3a021c299409d8c3e396c39689c9027a03ac05682c100020d94019809c813f027c162916e81974464000409f81b20b14065801b03d646cc30f86f10076072c8fe80211b0a1aec04f87512086198c16080d1067a461c21e802281b3051c00040d180160d9200bc02501a21ce421f801705823d84121833f06aa0d6c0718921143a2bc455f897501b208ac03a81010ece1dec8038aeb0d5240cc83689bd15e6328c57640e381a23d8419f82c1004a005c07189570a56247c55a822b1d9a1d9c3b2877b0ffe401c80881fd15bd038e068801712aa009448680d11ec20cfc1608017087e0c7406c80e31416040c083c0251c99040e11581010ece1d943bd8bb50ffe401c08340e38456034421f82c101b23d841aa833f002e01d408087670eca1dec5da87ff0c42038c12f806910c2401c83f8ab881c73d841608025011e187c6bd8025011e10fc071810908360b0a071c025087e445407180cb253a466408440d1804a057c19f80d1029a207c4fb8a7d069e292c7ea861d0205034601280d102bd05860b08a7882bf057c40f815f06b607420afc15f14f1059e005828e82bf057c0b0c025121a255453e8e4d0e4e08520afc00b0009055e012890c829b05ac0a38a188213042451e40498c6200941ac8049240905261aa8c6e826700940994147851e04f6162808e82730e641af8359136d04ce4878a7100f227e205ccf8101721e7429283c2826308b411788f4815303a4054822281b3035c06c8ab6825f04845fc40578ab2015a081c5fd05c623544688103121902e636780b8824f32242e8411d86562b0208bc957151a04445434087810e326a033c06712ad044e2c4858d1409043e6ae867b017642ea084d03d14e5041e808854710c103fe0ba8473250d03f633380fb87422c72045c0770115033623a86f0817b0ca405e9130818f0ca41cb8399196901860c880612066113a014c0c706b600a405d81750a960d6c1b08029017605d440f806b1fba00940a8833f0e6e291c4a7815d0c4201548c78a5522d21aa406e84c50196307a064c02d04b900a601480c7903e0742014c0cd06c200a400d82d1018d00a606680bb07e60094310881f1fba1a641b0806b067e11ac0ba873706a203f435484e71676380c01482c91762420406485f9034a051c00980ff08fe243c52f8a83150223dc6a9402980d61a1c07f802908fe03ec52640ff82a209d429540fd8c4203b207dc115037631cc4738c96819b18840668361103e02ec0ba8d0701c604cc0e340ed804a113a071c01b23b503367b092db10d903260949173136e18e4134837e818b313465c8c6d183102ee217849f000102e62aa8afe814b00640228458806f00dc69a409fa0861ab204bc35503ad022e11790f303ea2efa044c6f50e02181a03dc01b013e30d2035c02506b9014e0d99202807f0e2413f40318436084409281310631005e7b0800b8c3e003c0a5823b00c20634444819506be0d641b18017001600c42318efd08f2004c16085fd019200fc7d9805313ee13445354053974a2ecc8ff838105da35ec19a813d193900fe23c801308ee00fc5d291ff03aa313c029403f93ee489c53f403185820d7c1ac836304de01ec704400b86be08ec160873b06b20d8c01e803f001632d45af91c514b1002e1af800b001e08ec030818d002e00f41b183590e760b040ca8031003203245af8f01210204a45d881f90d82168c31685f122ae01aa01fc35f001e052c030819505821cec1ac83630112032401f8e5b21022d7a044c3590e760b0400b823b196a1b5201fc0c9007e10ec30a8bb0807f28140298eb3140d00c629b852f0a7e09bc28c8f010192049c4954017801e08ec030818d032a0d7c160873b06b20d8c2cd80a5115614fc93586c51e02041c6e18b5f0191003e007863f05820d7c1ac8363067e018400b8a5913e2292c4848a391322291c141858f051619b43d487ad176a21d441c86f90d15005e007803f002e0d7c1b184bb08c6187c901803101f5005e1ac80610032237400e801702ce022c1b4403f801e0d7c1ac823b00c200fc46e86310093022c664403f86be0d8c1ac80611b3e009a007c00f06be002c1ac83630476018404b80271e262ff4298840f1991003e03092ed0196003a01ec36308c5003e976835f05821cec1ac836304760cfc030817b0026003c01e8bfd059200fc65a837d0092022428b89f3014227fc11381ab018a01444fe408998ba0b0c3a18c69039e110c1408c2080930d7c1ac8bfd06c6006496182dd03d2007400b8368807b29644f88a4b13220a0c2c78fa31f26306a007d2ed06be002c160873b06b20d8c11d8061091621a410d84630c2a004452c89f11496264406e858f19d9002e160873b06be0d641b1823b00c2002c1368049032a) (q (ReplayFast.packedGroup 6 0x2e06c800b003a006c41e8012803b255c056801f003a2a1a00fc02b1519007606c833f00de29c200dc01b12ae03641ad836113f202b400f8a4c80370714310801b008a0f0460c8cb7032206642c78170802f006c30f805c801f33ac677841319d1003606c800f06c200342f8800f086a1ccc21f833f008a006c30f835b0056002c1608397008e041c0c38d970366324400e811709a60094011813d1482298c1158016804704440118148804b254c4b188d701c1008e037810b148a29a437b86f902ba021200eca7902ae29744aa8a3d004a005e0ae8034801f005c1d6800d0c4210fc19f8045001e002c083802b196e0074553858f140100760b7801d0206042c4b0401d803a163c05f401da162042c41989450fe246e2007c00d087e003a00bc00d0c4210fc21880451936003e19f800b02c1003606c83eb001a04cc007800b12ad003e0568a81045605040aa8a3e801b036403f83eb001a055c07180bf003a03ac283835501dd0036006801714e500360118739008a0364031800d002a18840078083080e49142978be31e26326a007c023008a006c0078069025d020e083801d00c602ac011804501b201fc1f5801b011e418c0098121044e0b0c046406380461ce406c807f0816102429b853f0b6e0d841aa81230d0900760118739008a0364794801b0be6007420584090a6e14bc2dd8063088e326c1dc8145099a139c041401d8be60a8c0118739008a036403f82e31e52006c30f800d002a00740738b811c0a133404bc1070189005e1f589f7002e29742838155147901fe03f80d8811b02fc4fd814113dd01fe03f83eb072e002c160809d0c2a002c015873b011a1c4c7a4809f01ae025c10d8d7f038238cc8a5801111be041c050c115192102764a78a39149e051c0a8822b0281025e015808d0e26002c7a4809f01ae1cec794837f065a025c20480a1030603d404e862f17fa36e40a88c908143002c7a4802b0e76088c19980a7013a18bc05040a78446006c0bc88ad0362028600889911b7237fa04fc40b0576025e00a801d014e34fc111408d80161cec00d8e050b6e16440c0840b0b8a0034053808d113a1694041c013020e304203fc1190e760e5c16083f701d216dc0c080c280e7002c083404582ce3f7200dc0d901e2006a010c969012d006e310800100420b0400d80d100e610fc0228169099209b4050401b85821cec0008021003602c41aa801700f6326c2a18615072e05a403f8083032606ca03fc43f087206cc6cf8d6100fd020e68483d280e7020c88e404582d20b04000835504da44740928021067e027c058861f00e605840228c4f244e279c0be8aa920e62aba022ca05140e1c7c07c401b8002447400d8045046a05ac8d984f5223a000400d8045046a05ac8d984c9058203a401080a19ac2027c0588a01017e02840b78d48824b0004007911c81f732441438ea681e7302c20d8c4a81af1a746e14069805e08f40c5924880c701a403182bc81370a5c09687b4807f080c0e8401f82f60b8c1a6813b007e007c1c1809b02622a340d583651a9a3e5c108814315ae036c56c409b82f63d841b281ab1519007e01f801f1ffa2a3200fc01f02ba297a00fca8700ea04ec1a6803f045605fc3bc878320aa2a34098817b003e026c542403f87120b8c0e2807502f600fc2b58c90806f1c7c2c580370e061c04437868a806f1c7c303885910ae21c4432803681530a1c706405d9956306420d8cb8805f00bc23a913e805f04040a7807b0152002c1ac913f0e7a05cc079818d047a4bb402e80d7086a10cc2dd84050806049401781b9038503ce1b1800b007a01ac04980fa81af44d44b880c3a532088a054c14f10f2030c0db81af25da004c08080d7047a293401e913f0e7a337423a847702e606b40af8321086e06cc50891ff07120bc4054807918f9030e08081b7035e4bb4009813700aa030c573835914362b340b987b7156a03cc0178879157a06840e08ad4836f0d8c08041af801604020d6c4631935068657480c315ce13745704101847a035c04c81a081af06547b0403581ae04043b387650f862ed401a41ab8cae01ac5b280291b7d067e24f8357033d06a60a58394834b170c15040e9842603a20cec1d303dd01be03b806e801f052c007406180c23f720ccc13f151504c630f80ec8073223c1038d48806f0fc475b402d807200b401b407f80fe2812012c02502610546012815080e30094038407f804a01fa013c025004d04fe01281c88033006409f40dd804a03720c9c0251279064601284ae831f009416d4189804a0bba041c0250105061e012831683070094476417d804a13f20bbc0251bd505c6012897c82db0094444416b804a2b2a0b4c02511510596012897882bf00643634155804a445a0a6c02510d103d601280f48293009448d4147804a242209ec0251229042601288f08207009448c40ef804a242a075c025120d038e0128910819b009448140c3804a247a057c025124902b6012890e81530094496409d89de01ca047c397029100ce15883f706aa0e5c1cc81dd0afa02a2015c02b00020b140158d2d011d00ae1cb800b058a393404780ad01860344015809f015e004c01984771f5d00ce015800b015a030c0688397058a027c30f86210582023c7268017015e004c95f8d8518221aec23c8ba5006647fc64d9033013a) (ReplayFast.packedGroup 6 0x332202dc00501f5011e002805a805b00f4035865500460a8c00282e3061e0c3406487971e420e5c1cc835f06aa0d84001802b005a00cc15b82b900220144614800500420a1c0234061856608c202ec05d04f202a202ec00518bd016e02e828713a901060028c9118ba000c87e817b008101660028c9f04f2383a029c005191500b600281a301921e743e88853005a31746bd801b002e0e341b38135185202e4173922114cd01060278dfa807b001400040219826327c14b8c6a801f002c87e81a6800b001401f8fdd13ee0d8c015400d801a003a002cfdd047600141718041032a0d8c01e802100930124022920280433f740208359032a0014010854a8083080c7ee403585f201da002c0351fba002c1af806b0042230c0208005050a046c869842f05460ac4023cecf0122343a020cfdd103e00ac61440359fba002c1af806b0042230c01a842f04ee43c201ac04700430f6402081751fba230c40f823b00563d9c02c8023008a014c15a802114fe34b47ea873100c200d2029c81f02ea01140208f6700b208ec15e870f0736021c038402180823d9c02c881f00560ad4029814b00c607dc239802080a7207c02280410476053402d817512ca004c038837307120c540054047885e030201ac0530015000e03c80471fba00d402a89f71402004c00180bf020e1ca480b808b016204dc608404780f201bc4fb804724c600aa03cc01900e700ac4fb406f9ffa0092031c14b0105017669c8d4304f230e200dc01b18b9009e02a8ea719220174013807e805f00bc012402b80562a2c015802525da04fc0158a05004a4bb47fe80550206004c03781fe8057015401292ed0026026403180790112009403992ed08c6028c005834f0056029c04f802f00e2062a015c00b069e1cf41c4802b09923e92053cffd15360ab443b876b190a2a32051c0251e2201ca04fc10111d50266031808900e600947888ffd0292002c1a783890c86037c2e380ac80c7009404492ed1ffa118c031911d0322058c6954073820e118c0128fdd013201cc7fe806b00de32fa04cc0891fba118c65b40719d4e08ec1af80710016480c02485cb18e101d60a4896300ea281a048cf431c5502263438072810f4bb4012408380a2233203bc2ff1aa901b615b8ac080d30c3c2ba403985720adc010c03907320e5c008c0110042002a033c0bb0af2004405e83190015017e1a1807b00be090461a82350145017e0a5823b013205b2028c051036a4472028c0510002017c11a911b021a1c2c0d4837e80bf014400080cb012208ec968837e80a344741cc86a90049013600c802480730bf418d800a806b255c02a8083006a257400c8960806b00d404185c712ba3ff44b140358106257401a810902423ff40b189450d0e44742c584631a5500d604192ed12b9009e89f81c51ffa009c01c807914fd009e27384c9038a009c00c8035140a01e40b2403580160714013804d006a0152026c227038a019c3c58a848073009c00c8ffd0016281489f84e7099200e44a58077144d00e602a8725044e190c01a838900ce098a01bc3891d4d00d61c487810b8e221c36e4027a27e13241ac824300323ff419f806d001600bc0cd805102b2009c02a8a7f071227dc0158ae7159e2bdc2e387810ce61f1c42f80f70c0500ae3218036804f01e400c803d032201cc88e8d20801701544f88a4b028e01e4005801914b2162c00592ed0032118c01381471d4e00ac2e3804d002500ae00592ed1ffa02aa013c00b1ffa296a005ca55028e002c4a780350e6e002c4a78a55028e01540158fd3106a216c11787290356296c0a880690c06049c2c3863f11b2497c304915f14a1002e40f8a59010e002c01380688017017c5298a59010e29540a3805500561ca4098801313e2162c03480dd223a13b439886bb0072348437481370015017e52c805f0026021c52a814700aa00ac7e9883510b620bc40e89f10b16022443e83eb08c60e84526408794aa051c02a802b1fa620d442d8d6d13e1017e0138a5914aa051c02a802b1fa620d442d89f100d235b2015c02b00be027c0438221004f48541ac8026810f00ac52a87e3010d027e04f8a5480bf295402f809f8356021e52d84d71499017e4a78a55028e00d652c80db13e100ae52a801309b2293200ccf61003202740538363015e42e4121802b09e200d488e806b00be16e401140359fba01ac7fe87b1193629fc02a85c7223a05dc0838c1e8033090c1b1925108e611d41b0806b006a00644e58150806b272c7ee815119710066121802b06c63f7405792510052006464884f121720d8403580a70e7a3ff401a847508e6119c07f81a5010e030c2bd809f01e6047c68c8c18818731dc0088068810f32948858179031100d67ee806b006a447423f40359ffa021c01a40af86c60f047ee83611ffa324485c80ab851a004a053c35b021d027e6048c31083630ea04ec02908c5024e10f811c811f3d6c1e3408d806a32fa042c03518a5020e287802480ff03342c580ae80e7044c02a400b8016067a030c00b00c101be00580d280ab002c02a406980161312031c00b02b5017600580ce808b002c049403580162322015c00b02e5009600580ec8047002c1a8401f9cb61cc41ac8636803b0bb4731401b9af61b3c00bcc5518460352006c36b0e823852005c00b01b200340228073002d))) (q (q (ReplayFast.packedGroup 5 0x5a004c02b07320e5c0118005056e0ae4004805f00a2007403380110016198c1af8107008a0232004c02305720adc158802b07320e5c1518001000a00bc0ba849f1e5e4494111801505c6007400782eb014200241b283c106620604631400982ea000424f8d71073a0014050800f034609140bd814b06b2004c934804b076601f43f080b70166002452f82cd006900561cb8023056e3cbc111849f02ea0e64000800b06be0d5418c9269002a078c7f78024802b00540029125034609743cb8f21001600c4000805500460ac41518233185200841e080750556171c7468e2d167a0a4a017c05500460ae415b802b07320e5c002805b009e0b8c12a801d001e0bb423c802f06ca0cc41978223030203f4019ca8b0b1600ca027c02305620a8c002800b06be025a003c001000a30a40298c9d00b232840038444803730a402e4017800a05d46bd82c31f1a1e6c7bb879d10a6002c000804f0626006c00b8057043a02d202bc005002e35ec0c2805a809f05d402d83af008d0106001881f00e500760008d45003a127c1438ad28073001489281a30002001462d825d193a01640298ca10f3a189c1e140358002390404d8e1e8067001489280011c8e31f467a8e67076209e43ed8ded012a0ac47104029801e028413c812a80430a8c1588020803b00040028c91060a0bb4613400f80020c1c00e40018052002c0078175000211e401a803303ca3534001830500b500ce002800f005200043188479001605d41cb80930336000c01c80c7056e01a2000c005000200a4005800f02ea010402b804f000a00ca02bc3990652031c15c8bb0809f11d489f8129000604e40c780228083003c0ba806b00ae00a400580050b963244753805b1aaa000c185817b103e00ac02780811c0e3bfc74b403980b60c14023403398d2016a014c00500520c3c00040298052003c01e830d06be008c028803902ea000c0028d6080530b8c0078175000a008c01e806b061a0c3c1af835506c20e5c1cc8cc500ae000c02d825d0f3a1f4401680331dfe0ae415b80110c6a0d9c1c5838d0052119c07285390b220dec03289d3044500b602b8005198a097402d804700360b0c3ce81cf071d00a6100819d0d9e35ca007c00f08c600a4007c023000a00f4016800b072e0e64007805b0082018477e8bb1057231a2030c00b060a172c0368046808300b4005800f00b60c14183803d072e01ac01182a3000a0ca41ad80611af60174023801700560cd403d8c2b0b560b0c1b3808f0529003e01e8399005a002c0358655004600140018359103e00ac037800f029642045d880131cb60ae46b1804080df000c1ac83970c62) (ReplayFast.packedGroup 3 0x4c0228036800b001c004800f03560014008c1ab0296002c022803b2405003e0008009000e0b8c0068107010900361ac836300c60dba005c2e304fa007c5fe4009804a001c7fe8a7f00320b8c0708026800f002c1a2800b06c20d7c002c001008a041c628400180d600f4020804d000200140158009001e05d424f80290002002c18c805f007200340828006801b001423f82790019003e004802b00460004002805b1af601542aa801105c6007400782ed00f611e402180b500650046004802b0036002c1cb80010022017c88e8169014a0c62008c0050012016c161801108f2011c10c83ae8023002c004802d02a6)) (q (ReplayFast.packedGroup 1 0xb8c00180110019000e0008fdd032a065c00382e3047e000c024800a8007000411f800880030004002802b06c6000c08380550b1a3142004ca7f000e) (ReplayFast.packedGroup 0 0x1f806b013a0004001823f0055000e0008fdd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24823 : (runProg 6 (evenMask 217) (s24823,get4 s24823 0) p24823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h94 h96 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24823 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z729 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1897,(R (R Z6687 u44 44) u108 108),Z1897,Z1897⟩,⟨(R Z2881 u24 24),(R Z7349 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z980,(R (R (R Z5382 u22 22) u86 86) u102 102),Z980,Z980⟩,⟨(R (R u106 Z2186 106) u108 108),Z6817,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4770 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,(R Z5783 u100 100),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z587 u44 44),Z5030,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1499 u95 95),(R (R Z6152 u44 44) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2635 113),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R (R Z5273 u84 84) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1943,(R Z6731 u82 82),Z1943,Z1943⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7420,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3986 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5410 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2301,Z6847,Z2301,Z2301⟩,⟨Z3115,(R Z7711 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z424 1),(R Z4860 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,(R Z5816 u102 102),Z1356,Z1356⟩,⟨(R u49 Z2511 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6275 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7227 u82 82) u94 94),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z793 79),(R (R Z5323 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2065 104),(R Z6751 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2972,(R Z7586 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4214 u84 84) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5548 u100 100),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2343,Z6882,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z7756,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z486,(R Z4912 u102 102),Z486,Z486⟩,⟨Z1396,Z5957,Z1396,Z1396⟩,⟨(R u113 Z2536 113),Z7058,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),(R Z5152 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,(R Z6519 u94 94),Z1782,Z1782⟩,⟨Z2750,(R Z7254 u82 82),Z2750,Z2750⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,(R (R Z5344 u22 22) u86 86),Z922,Z922⟩,⟨(R u106 Z2113 106),(R (R Z6774 u44 44) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3009,(R (R Z7625 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4298 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5756 u100 100) u102 102),Z1287,Z1287⟩,⟨(R Z2370 u42 42),(R Z6915 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3211,Z7817,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4950 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1433 96),Z6067,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2570 113),Z7134,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3378⟩,⟨⟨Z702,Z5183,Z702,Z702⟩,⟨Z1828,(R (R Z6611 u44 44) u108 108),Z1828,Z1828⟩,⟨(R u63 Z2808 63),(R Z7296 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R Z5208 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z6713,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7353,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z189 u100 100),Z3879,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z990,(R (R (R Z5387 u22 22) u86 86) u102 102),Z990,Z990⟩,⟨(R Z2212 u44 44),Z6827,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R Z7693 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4785 u22 22) u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1307,(R Z5792 u102 102),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6993,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z591 u44 44),Z5054,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1519,(R Z6175 u82 82),Z1519,Z1519⟩,⟨Z2664,(R Z7187 u82 82),Z2664,Z2664⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R (R Z5280 u84 84) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1950 u40 40),Z6736,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2932 49),(R Z7441 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4058 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1145,(R (R Z5414 u22 22) u86 86),Z1145,Z1145⟩,⟨Z2319,Z6857,Z2319,Z2319⟩,⟨(R Z3121 u108 108),(R (R (R Z7726 u44 44) u94 94) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4871 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5829,Z1369,Z1369⟩,⟨(R u49 Z2522 49),Z7033,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5084 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6319,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7236 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3508⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3810,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5328 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6755 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2990 u42 42),Z7595,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4258 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,Z5577,Z1235,Z1235⟩,⟨Z2348,Z6891,Z2348,Z2348⟩,⟨Z3175,(R (R Z7762 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z496,(R (R Z4928 u84 84) u102 102),Z496,Z496⟩,⟨Z1403,Z5979,Z1403,Z1403⟩,⟨(R u49 Z2542 49),Z7106,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3324⟩,⟨⟨Z679,(R Z5156 u100 100),Z679,Z679⟩,⟨Z1788,Z6540,Z1788,Z1788⟩,⟨(R Z2775 u22 22),(R Z7268 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,(R (R Z5351 u22 22) u86 86),Z941,Z941⟩,⟨(R u106 Z2168 106),Z6778,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3023 63),Z7631,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4422,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5760 u100 100) u102 102),Z1291,Z1291⟩,⟨Z2377,Z6922,Z2377,Z2377⟩,⟨Z3224,(R (R Z7844 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z543 79),Z4964,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,Z6087,Z1452,Z1452⟩,⟨(R Z2593 u82 82),Z7142,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3395⟩,⟨⟨Z710,Z5190,Z710,Z710⟩,⟨(R (R Z1844 u40 40) u44 44),Z6623,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2824 63),Z7322,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R (R Z5226 u84 84) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,(R Z6720 u94 94),Z1929,Z1929⟩,⟨(R u104 Z2891 104),Z7361,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3883,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1038,(R (R Z5393 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2230,(R (R (R Z6834 u44 44) u94 94) u108 108),Z2230,Z2230⟩,⟨(R Z3096 u44 44),(R (R (R Z7700 u44 44) u94 94) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4791 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1324,(R Z5806 u102 102),Z1324,Z1324⟩,⟨(R (R Z2475 u40 40) u44 44),Z6999,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨Z602,(R (R Z5064 u84 84) u102 102),Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2670,(R (R Z7216 u82 82) u94 94),Z2670,Z2670⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z5299 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2004 104),Z6740,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),(R Z7567 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R (R Z4125 u22 22) u86 86),Z247,Z247⟩,⟨(R u88 Z1156 88),Z5418,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2329,Z6872,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z7730 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4890,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z5863,Z1376,Z1376⟩,⟨(R u113 Z2527 113),(R Z7041 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z645 79),(R Z5093 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1735,(R (R Z6432 u44 44) u108 108),Z1735,Z1735⟩,⟨(R u113 Z2731 113),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5334 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z6761 u82 82),Z2083,Z2083⟩,⟨(R u106 Z2997 106),Z7604,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,(R (R (R Z4273 u22 22) u86 86) u100 100),Z300,Z300⟩,⟨Z1242,Z5643,Z1242,Z1242⟩,⟨Z2356,(R Z6901 u82 82),Z2356,Z2356⟩,⟨Z3196,Z7768,Z3196,Z3196⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4939 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,(R (R Z6009 u44 44) u108 108),Z1410,Z1410⟩,⟨(R u49 Z2546 49),(R Z7118 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3331⟩,⟨⟨Z689,(R Z5161 u102 102),Z689,Z689⟩,⟨Z1809,Z6555,Z1809,Z1809⟩,⟨Z2790,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2790,Z2790⟩,Z3602⟩⟩,⟨⟨⟨Z153,Z3860,Z153,Z153⟩,⟨(R Z966 u84 84),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2172 106),Z6791,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3036 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4735 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R Z5766 u100 100),Z1295,Z1295⟩,⟨Z2384,(R Z6960 u94 94),Z2384,Z2384⟩,⟨(R Z3228 u94 94),(R (R Z7848 u44 44) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4976,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6107,Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3417⟩,⟨⟨Z719,(R (R (R Z5194 u22 22) u84 84) u86 86),Z719,Z719⟩,⟨Z1880,Z6659,Z1880,Z1880⟩,⟨(R u127 Z2840 127),(R Z7332 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R Z5234 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R (R Z6726 u44 44) u108 108),Z1933,Z1933⟩,⟨(R u88 Z2898 88),Z7392,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3911 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1048 u22 22),(R (R Z5405 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2240 u108 108),Z6840,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4797 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5810 u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7012,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3257 127)⟩,⟨⟨Z612,(R (R Z5074 u22 22) u86 86),Z612,Z612⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z6219 u82 82),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2694 u100 100),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),(R (R Z5313 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2010 104),Z6745,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z7580 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4189 u22 22) u84 84) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1162 88),(R Z5467 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2339,(R (R Z6876 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,Z4895,Z460,Z460⟩,⟨(R Z1390 u95 95),Z5868,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2531 113),(R Z7050 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z656 79),(R Z5129 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6495 u94 94),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z887 u22 22),(R (R Z5338 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2107 u42 42),Z6766,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3004,(R (R Z7618 u44 44) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1282,(R Z5678 u102 102),Z1282,Z1282⟩,⟨Z2363,(R Z6907 u82 82),Z2363,Z2363⟩,⟨Z3200,(R (R Z7810 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z512,(R (R Z4944 u22 22) u86 86),Z512,Z512⟩,⟨(R u96 Z1426 96),(R Z6035 u82 82),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2550 49),(R Z7127 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3352⟩,⟨⟨Z694,Z5178,Z694,Z694⟩,⟨(R Z1815 u100 100),Z6579,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7289 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3633⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z973,(R (R (R Z5378 u22 22) u86 86) u100 100),Z973,Z973⟩,⟨(R u106 Z2182 106),(R (R Z6813 u44 44) u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4746,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1299,(R Z5778 u100 100),Z1299,Z1299⟩,⟨(R u106 Z2393 106),(R (R Z6977 u44 44) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u63 Z3234 63)⟩,⟨⟨Z562,(R Z5019 u100 100),Z562,Z562⟩,⟨(R (R Z1494 u94 94) u95 95),Z6135,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2624 113),(R Z7175 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3433⟩,⟨⟨(R Z723 u94 94),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1892,(R (R Z6676 u44 44) u108 108),Z1892,Z1892⟩,⟨(R u127 Z2852 127),Z7341,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,(R (R Z6688 u44 44) u108 108),Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7350 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z172,Z3876,Z172,Z172⟩,⟨Z984,(R (R (R Z5384 u22 22) u86 86) u102 102),Z984,Z984⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6824 u44 44) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3063 127),Z7685,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4774 u84 84) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R Z5785 u100 100),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6989 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z588 u44 44),Z5031,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,Z6155,Z1506,Z1506⟩,⟨(R u113 Z2636 113),(R Z7184 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5274 u84 84) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1944,Z6732,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7423 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z5411 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2316,Z6848,Z2316,Z2316⟩,⟨(R Z3118 u108 108),(R (R (R Z7718 u44 44) u94 94) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4863 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z5825,Z1362,Z1362⟩,⟨(R u49 Z2515 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z617 u108 108),(R (R Z5080 u22 22) u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6276 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7228 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5324 u22 22) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2066 104),(R Z6752 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2978,(R Z7587 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z275,(R Z4246 u84 84),Z275,Z275⟩,⟨(R u88 Z1218 88),(R Z5554 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2344,Z6883,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4916,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1397,Z5959,Z1397,Z1397⟩,⟨(R u113 Z2538 113),Z7065,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3319⟩,⟨⟨Z669,(R Z5153 u100 100),Z669,Z669⟩,⟨Z1785,(R Z6523 u94 94),Z1785,Z1785⟩,⟨Z2753,(R Z7255 u82 82),Z2753,Z2753⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,(R (R Z5348 u22 22) u86 86),Z924,Z924⟩,⟨(R u106 Z2116 106),Z6775,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3010 106),(R (R Z7626 u44 44) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4302 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R (R Z5757 u100 100) u102 102),Z1288,Z1288⟩,⟨(R Z2371 u42 42),Z6919,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3214,(R (R Z7834 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4951 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u96 Z1439 96),Z6071,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2572 113),Z7135,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3380⟩,⟨⟨Z704,Z5184,Z704,Z704⟩,⟨Z1834,(R (R Z6612 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u63 Z2811 63),Z7297,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R (R Z5212 u84 84) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1920 u102 102),(R Z6714 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2886,Z7354,Z2886,Z2886⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3880,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z995 u24 24),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6829 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,(R Z7694 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4786 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R Z5802 u102 102),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨Z593,(R (R (R Z5057 u22 22) u84 84) u86 86),Z593,Z593⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z6187 u82 82),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2665,(R (R Z7191 u82 82) u94 94),Z2665,Z2665⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3749,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R (R Z5283 u84 84) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z6737 u94 94),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z7450,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4060 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R (R Z5415 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2326,(R (R Z6858 u44 44) u108 108),Z2326,Z2326⟩,⟨(R Z3122 u108 108),(R Z7727 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4872 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5853,Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z7034,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5085 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6339,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7237 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3510⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5330 u22 22) u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6756 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2991 u42 42),Z7596,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4259 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1236,Z5583,Z1236,Z1236⟩,⟨Z2350,Z6893,Z2350,Z2350⟩,⟨Z3177,Z7763,Z3177,Z3177⟩⟩,⟨⟨(R u106 Z498 106),(R Z4936 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1404,Z5991,Z1404,Z1404⟩,⟨(R u49 Z2543 49),(R Z7107 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3325⟩,⟨⟨Z682,(R Z5157 u102 102),Z682,Z682⟩,⟨Z1789,Z6547,Z1789,Z1789⟩,⟨(R Z2776 u22 22),(R Z7270 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z963,(R (R (R Z5353 u22 22) u86 86) u100 100),Z963,Z963⟩,⟨(R u106 Z2169 106),Z6783,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4462,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R Z5762 u100 100),Z1292,Z1292⟩,⟨Z2378,Z6924,Z2378,Z2378⟩,⟨(R Z3225 u94 94),(R (R Z7845 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4969 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1456,Z6095,Z1456,Z1456⟩,⟨Z2594,Z7150,Z2594,Z2594⟩,Z3397⟩,⟨⟨Z712,Z5191,Z712,Z712⟩,⟨Z1871,Z6624,Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z7327 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z5229 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,Z6721,Z1930,Z1930⟩,⟨(R u88 Z2892 88),Z7367,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R Z1044 u22 22),(R (R Z5394 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2236 u108 108),(R Z6835 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3097 u44 44),(R Z7701 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4793 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1330,(R Z5807 u102 102),Z1330,Z1330⟩,⟨(R (R Z2476 u40 40) u44 44),Z7000,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z603,(R Z5070 u84 84),Z603,Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2671,(R Z7217 u82 82),Z2671,Z2671⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R Z5301 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),Z6742,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,(R (R Z4126 u22 22) u86 86),Z249,Z249⟩,⟨(R u88 Z1158 88),Z5441,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2330,Z6873,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z7731 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4891,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1377,Z5864,Z1377,Z1377⟩,⟨(R u113 Z2528 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z646 79),(R Z5106 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1736 u42 42),(R (R Z6473 u44 44) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2732 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z878,(R (R Z5335 u22 22) u86 86),Z878,Z878⟩,⟨Z2096,(R Z6762 u82 82),Z2096,Z2096⟩,⟨Z2998,(R (R Z7607 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1259,Z5650,Z1259,Z1259⟩,⟨Z2357,(R Z6904 u82 82),Z2357,Z2357⟩,⟨Z3197,(R (R Z7788 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4940 u22 22) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1414,(R (R Z6011 u44 44) u108 108),Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R Z7120 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3341⟩,⟨⟨Z690,(R Z5163 u102 102),Z690,Z690⟩,⟨(R Z1812 u100 100),Z6563,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2800 u102 102),(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3613⟩⟩,⟨⟨⟨Z154,Z3861,Z154,Z154⟩,⟨(R Z967 u84 84),(R (R (R Z5374 u22 22) u86 86) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2179 106),(R Z6807 u94 94),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z7649,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4737,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,(R Z5767 u100 100),Z1296,Z1296⟩,⟨(R u106 Z2386 106),Z6961,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3229 u94 94),Z7849,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4988,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z6111,Z1490,Z1490⟩,⟨(R u113 Z2621 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3418⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1885,Z6663,Z1885,Z1885⟩,⟨(R u127 Z2841 127),Z7333,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R (R (R Z5268 u84 84) u100 100) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,Z6727,Z1934,Z1934⟩,⟨(R u104 Z2899 104),Z7395,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3974,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),(R (R Z5407 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,(R (R Z6843 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3108,(R Z7708 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z406,(R (R Z4798 u22 22) u86 86),Z406,Z406⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5811 u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u104 Z2494 104),Z7014,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z613 u108 108),(R (R Z5075 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z6223 u82 82),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2695 u84 84),(R Z7223 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z5314 u22 22) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2013 104),Z6746,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7583 u44 44) u94 94) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1167,Z5518,Z1167,Z1167⟩,⟨Z2340,(R (R Z6877 u44 44) u108 108),Z2340,Z2340⟩,⟨(R u127 Z3153 127),Z7744,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,Z4897,Z471,Z471⟩,⟨(R Z1392 u95 95),Z5870,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2532 113),(R Z7052 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5148 u100 100) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z6503 u94 94),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z7249 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z888,(R (R Z5339 u22 22) u86 86),Z888,Z888⟩,⟨(R Z2108 u42 42),Z6767,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3005 106),Z7620,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4282 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1283,(R Z5679 u102 102),Z1283,Z1283⟩,⟨Z2364,(R Z6909 u82 82),Z2364,Z2364⟩,⟨Z3201,Z7812,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4946 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1427 96),Z6043,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2551 49),Z7128,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3372⟩,⟨⟨Z695,Z5179,Z695,Z695⟩,⟨Z1817,(R (R Z6583 u44 44) u108 108),Z1817,Z1817⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7290 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3635⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z974,(R (R (R Z5379 u22 22) u86 86) u100 100),Z974,Z974⟩,⟨(R (R u106 Z2183 106) u108 108),Z6814,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4752 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1300,(R Z5779 u100 100),Z1300,Z1300⟩,⟨(R Z2398 u102 102),Z6979,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3235 63)⟩,⟨⟨Z565,(R Z5024 u102 102),Z565,Z565⟩,⟨(R (R Z1495 u94 94) u95 95),Z6139,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2632 113),(R Z7176 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3434⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1893,(R (R Z6679 u44 44) u108 108),Z1893,Z1893⟩,⟨Z2855,(R Z7343 u94 94),Z2855,Z2855⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z731 15),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z6695,Z1913,Z1913⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7351 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z178,Z3877,Z178,Z178⟩,⟨Z985,(R (R (R Z5385 u22 22) u86 86) u102 102),Z985,Z985⟩,⟨Z2189,Z6825,Z2189,Z2189⟩,⟨Z3068,(R Z7689 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z382 88),(R Z4780 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1305,(R Z5790 u102 102),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6990 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z589 u44 44),Z5047,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,Z6159,Z1507,Z1507⟩,⟨Z2645,(R Z7185 u82 82),Z2645,Z2645⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R (R Z5275 u84 84) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1946 u40 40),Z6733,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7429 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,(R (R Z5412 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2317,(R (R Z6851 u44 44) u108 108),Z2317,Z2317⟩,⟨Z3119,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),(R Z4866 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,Z5827,Z1364,Z1364⟩,⟨(R u49 Z2518 49),Z7031,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z618,(R (R Z5082 u22 22) u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6283,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2700,Z2700⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5326 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2076 104),(R (R Z6753 u82 82) u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2988 u42 42),(R (R Z7592 u44 44) u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4254 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5555 u102 102),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2345,(R Z6884 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1398,Z5960,Z1398,Z1398⟩,⟨(R u113 Z2540 113),(R Z7096 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3320⟩,⟨⟨Z671,(R Z5154 u100 100),Z671,Z671⟩,⟨Z1786,(R Z6527 u94 94),Z1786,Z1786⟩,⟨Z2761,(R Z7256 u82 82),Z2761,Z2761⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R (R Z5349 u22 22) u86 86),Z936,Z936⟩,⟨Z2135,Z6776,Z2135,Z2135⟩,⟨Z3013,Z7629,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4306 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,(R (R Z5758 u100 100) u102 102),Z1289,Z1289⟩,⟨Z2372,Z6920,Z2372,Z2372⟩,⟨Z3217,(R (R Z7835 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z531 15),Z4952,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1444 u84 84),Z6072,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2573 113),Z7136,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3392⟩,⟨⟨Z706,Z5188,Z706,Z706⟩,⟨(R (R Z1839 u40 40) u44 44),Z6615,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),Z7304,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z739 15),(R Z5214 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1922 u102 102),Z6715,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2888 104),Z7359,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3881,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z996 u24 24),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2215,(R Z6831 u94 94),Z2215,Z2215⟩,⟨(R Z3094 u44 44),(R Z7695 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1317,(R Z5803 u102 102),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6997,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨Z594,(R Z5059 u84 84),Z594,Z594⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z6191 u82 82) u94 94),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2666,(R Z7199 u82 82),Z2666,Z2666⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R (R Z5284 u84 84) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2001 u40 40),Z6738,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z7451,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4074,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R (R Z5416 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,Z6860,Z2327,Z2327⟩,⟨(R Z3123 u108 108),(R Z7728 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4875 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5857,Z1371,Z1371⟩,⟨(R u113 Z2525 113),Z7036,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5086 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z6411,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R (R Z7238 u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5331 u22 22) u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2992,(R (R Z7600 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4262 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1238,(R (R Z5608 u100 100) u102 102),Z1238,Z1238⟩,⟨Z2351,(R (R Z6896 u44 44) u108 108),Z2351,Z2351⟩,⟨Z3194,Z7764,Z3194,Z3194⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4937 u22 22) u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1408,Z5999,Z1408,Z1408⟩,⟨(R u49 Z2544 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3326⟩,⟨⟨Z683,(R Z5159 u102 102),Z683,Z683⟩,⟨Z1791,(R (R Z6551 u44 44) u108 108),Z1791,Z1791⟩,⟨(R Z2778 u22 22),(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R Z964 u84 84),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2170 106),(R (R Z6788 u44 44) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3025 63),(R Z7640 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4506,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1293,(R Z5763 u100 100),Z1293,Z1293⟩,⟨(R u106 Z2380 106),Z6929,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3226 u94 94),(R (R Z7846 u44 44) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4970 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1465,Z6096,Z1465,Z1465⟩,⟨(R u49 Z2597 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3399⟩,⟨⟨Z715,Z5192,Z715,Z715⟩,⟨Z1873,(R (R Z6655 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u127 Z2834 127),Z7329,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R Z5231 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,Z6723,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7375,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1045 u22 22),(R (R Z5395 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2237 u108 108),(R Z6836 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R Z7703 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4795 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5808 u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2477 u44 44),(R (R Z7004 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z605,(R Z5071 u84 84),Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,(R Z7218 u82 82),Z2678,Z2678⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5307 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u104 Z2007 104),(R (R Z6743 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z7577,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z256,(R (R Z4127 u22 22) u86 86),Z256,Z256⟩,⟨(R u88 Z1159 88),(R (R Z5464 u100 100) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2331,(R (R Z6874 u44 44) u108 108),Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z7732 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4893,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1388 u95 95),Z5865,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2529 113),(R Z7043 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z647 79),Z5110,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u42 42),(R (R Z6475 u44 44) u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2733 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z879,(R (R Z5336 u22 22) u86 86),Z879,Z879⟩,⟨(R Z2104 u42 42),(R Z6763 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3002,Z7608,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4275 u22 22) u86 86) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1260,(R (R Z5663 u100 100) u102 102),Z1260,Z1260⟩,⟨Z2358,(R Z6905 u82 82),Z2358,Z2358⟩,⟨Z3198,(R (R Z7808 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u96 Z1421 96),(R (R Z6012 u44 44) u108 108),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2548 49),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3345⟩,⟨⟨Z691,(R Z5164 u102 102),Z691,Z691⟩,⟨(R Z1813 u100 100),Z6564,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2801 u86 86),(R Z7287 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3620⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨Z969,(R (R (R Z5376 u22 22) u86 86) u100 100),Z969,Z969⟩,⟨(R u106 Z2180 106),Z6808,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3045 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R Z4741 u100 100),Z349,Z349⟩,⟨Z1297,(R Z5776 u100 100),Z1297,Z1297⟩,⟨(R u106 Z2387 106),Z6968,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3232 63),Z7850,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5013 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,Z6123,Z1492,Z1492⟩,⟨(R u113 Z2622 113),Z7168,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3420⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1886,Z6667,Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R (R Z7338 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R (R Z5269 u84 84) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1941,Z6728,Z1941,Z1941⟩,⟨(R u88 Z2900 88),Z7396,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5408 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2295,Z6845,Z2295,Z2295⟩,⟨Z3110,(R Z7709 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R Z4816 u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5812 u102 102),Z1341,Z1341⟩,⟨(R u104 Z2495 104),Z7015,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z614 u108 108),(R (R Z5076 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6255,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7224 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z791 79),(R (R (R Z5317 u22 22) u86 86) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2029,(R Z6748 u82 82),Z2029,Z2029⟩,⟨Z2961,(R Z7584 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1181 u95 95),(R (R Z5542 u100 100) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2341,Z6878,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z7746,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4900,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1393 u95 95),Z5871,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2533 113),Z7055,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z658 79),(R Z5149 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,(R Z6511 u94 94),Z1770,Z1770⟩,⟨(R u113 Z2744 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z889 u22 22),(R (R (R Z5342 u22 22) u86 86) u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u106 Z2110 106),(R Z6768 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3007 106),(R (R Z7623 u44 44) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4290 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1285,(R (R Z5753 u100 100) u102 102),Z1285,Z1285⟩,⟨Z2368,(R Z6913 u82 82),Z2368,Z2368⟩,⟨Z3203,Z7813,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4948 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,Z6063,Z1430,Z1430⟩,⟨(R u113 Z2568 113),Z7129,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3373⟩,⟨⟨Z696,Z5180,Z696,Z696⟩,⟨Z1821,(R (R Z6584 u44 44) u108 108),Z1821,Z1821⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7291 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3637⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨Z978,(R (R (R Z5380 u22 22) u86 86) u100 100),Z978,Z978⟩,⟨(R (R u106 Z2184 106) u108 108),Z6815,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4759 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,(R Z5780 u100 100),Z1301,Z1301⟩,⟨Z2401,(R Z6982 u94 94),Z2401,Z2401⟩,(R u63 Z3236 63)⟩,⟨⟨Z579,(R Z5027 u102 102),Z579,Z579⟩,⟨(R (R Z1496 u94 94) u95 95),Z6147,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3436⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1894,(R (R Z6680 u44 44) u108 108),Z1894,Z1894⟩,⟨Z2859,(R Z7345 u94 94),Z2859,Z2859⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z6703,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7352 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z188 u84 84),Z3878,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z986,(R (R (R Z5386 u22 22) u86 86) u102 102),Z986,Z986⟩,⟨Z2209,Z6826,Z2209,Z2209⟩,⟨Z3071,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4784 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1306,(R Z5791 u102 102),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6991 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z590 u44 44),Z5048,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,Z6163,Z1510,Z1510⟩,⟨Z2647,(R Z7186 u82 82),Z2647,Z2647⟩,Z3455⟩⟩,⟨⟨⟨Z35,Z3745,Z35,Z35⟩,⟨(R u15 Z760 15),(R (R Z5276 u84 84) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1948 u40 40),Z6735,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z7439 u44 44) u94 94) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4010 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R (R Z5413 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2318,Z6854,Z2318,Z2318⟩,⟨(R Z3120 u108 108),(R (R (R Z7724 u44 44) u94 94) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4870 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5828,Z1366,Z1366⟩,⟨(R u49 Z2521 49),Z7032,(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z620 15),(R (R Z5083 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6311,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),(R Z7235 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5327 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6754 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2989 u42 42),Z7594,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4257 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5558 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2347,(R Z6890 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4923 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1402,Z5967,Z1402,Z1402⟩,⟨Z2541,(R (R Z7102 u44 44) u108 108),Z2541,Z2541⟩,Z3322⟩,⟨⟨Z676,(R Z5155 u100 100),Z676,Z676⟩,⟨Z1787,Z6539,Z1787,Z1787⟩,⟨Z2767,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2767,Z2767⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z940,(R (R Z5350 u22 22) u86 86),Z940,Z940⟩,⟨(R u106 Z2167 106),Z6777,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3018,Z7630,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4310 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1290,(R (R Z5759 u100 100) u102 102),Z1290,Z1290⟩,⟨(R u106 Z2375 106),(R Z6921 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3220,(R (R Z7843 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z539 79),Z4953,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R (R Z6083 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3394⟩,⟨⟨Z708,Z5189,Z708,Z708⟩,⟨(R (R Z1843 u40 40) u44 44),Z6619,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R Z7321 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R (R Z5225 u84 84) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6718,Z1923,Z1923⟩,⟨(R u88 Z2889 88),Z7360,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3882,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1037,(R (R Z5392 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2229,(R Z6833 u94 94),Z2229,Z2229⟩,⟨(R Z3095 u44 44),(R Z7696 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1318,(R Z5804 u102 102),Z1318,Z1318⟩,⟨Z2454,Z6998,Z2454,Z2454⟩,(R u127 Z3250 127)⟩,⟨⟨Z599,(R (R Z5063 u84 84) u100 100),Z599,Z599⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z6195 u82 82),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2667,(R Z7215 u82 82),Z2667,Z2667⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R Z5290 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),Z6739,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,Z4114,Z244,Z244⟩,⟨(R Z1154 u24 24),(R (R Z5417 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2328,Z6861,Z2328,Z2328⟩,⟨Z3124,(R Z7729 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨(R u113 Z2526 113),(R Z7037 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5087 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1733 u42 42),(R (R Z6431 u44 44) u108 108),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2727 113),(R (R Z7240 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5332 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6760 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u106 Z2994 106),Z7601,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4266 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1241,(R Z5615 u100 100),Z1241,Z1241⟩,⟨Z2352,Z6899,Z2352,Z2352⟩,⟨Z3195,Z7766,Z3195,Z3195⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4938 u22 22) u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1409,Z6007,Z1409,Z1409⟩,⟨(R u49 Z2545 49),Z7117,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3327⟩,⟨⟨Z688,(R Z5160 u102 102),Z688,Z688⟩,⟨Z1808,(R (R Z6552 u44 44) u108 108),Z1808,Z1808⟩,⟨Z2781,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2781,Z2781⟩,Z3601⟩⟩,⟨⟨⟨Z152,Z3859,Z152,Z152⟩,⟨(R Z965 u84 84),(R (R Z5360 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2171 106),Z6790,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3035 63),(R Z7642 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4606 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R Z5764 u100 100),Z1294,Z1294⟩,⟨(R u106 Z2381 106),Z6930,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3227 u94 94),(R (R Z7847 u44 44) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4973,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z6103 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3412⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1879,(R (R Z6656 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u127 Z2837 127),Z7331,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R Z5232 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,Z6725,Z1932,Z1932⟩,⟨(R u104 Z2897 104),(R (R Z7389 u44 44) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),(R (R Z5403 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2238 u108 108),(R Z6838 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,(R Z7704 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4796 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5809 u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2478 u40 40),(R (R Z7011 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 Z3255 127)⟩,⟨⟨Z608,(R (R Z5073 u22 22) u86 86),Z608,Z608⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2684,(R Z7219 u82 82),Z2684,Z2684⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R Z5312 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),Z6744,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z7578 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,(R Z4150 u100 100),Z262,Z262⟩,⟨(R u88 Z1161 88),(R Z5465 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2338,(R (R Z6875 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4894,Z459,Z459⟩,⟨(R Z1389 u95 95),Z5867,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2530 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z648 79),Z5111,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1758 106),(R (R Z6476 u44 44) u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2738 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3536⟩⟩,⟨⟨⟨Z113,Z3827,Z113,Z113⟩,⟨(R Z886 u22 22),(R (R Z5337 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2105 u42 42),Z6764,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3003 106),Z7611,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1262,(R Z5676 u102 102),Z1262,Z1262⟩,⟨Z2362,(R (R Z6906 u82 82) u94 94),Z2362,Z2362⟩,⟨Z3199,(R (R Z7809 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z506,(R (R (R Z4943 u22 22) u86 86) u102 102),Z506,Z506⟩,⟨Z1424,Z6015,Z1424,Z1424⟩,⟨(R u49 Z2549 49),(R Z7126 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3351⟩,⟨⟨Z693,Z5166,Z693,Z693⟩,⟨(R Z1814 u100 100),Z6571,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7288 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3632⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨Z972,(R (R (R Z5377 u22 22) u86 86) u100 100),Z972,Z972⟩,⟨(R u106 Z2181 106),Z6812,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R Z4742 u102 102),Z353,Z353⟩,⟨Z1298,(R Z5777 u100 100),Z1298,Z1298⟩,⟨Z2390,Z6970,Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z7852,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5016 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,Z6131,Z1493,Z1493⟩,⟨(R u113 Z2623 113),(R Z7173 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3432⟩,⟨⟨(R Z722 u94 94),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1891,(R (R Z6675 u44 44) u108 108),Z1891,Z1891⟩,⟨(R u127 Z2849 127),Z7340,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),(R (R Z5272 u84 84) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1942,Z6729,Z1942,Z1942⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7412 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3982 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5409 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2300,Z6846,Z2300,Z2300⟩,⟨Z3112,(R Z7710 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4859 u100 100) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R Z5813 u102 102),Z1355,Z1355⟩,⟨(R Z2503 u108 108),(R (R Z7027 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5078 u22 22) u86 86) u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7226 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z2064 104),(R Z6749 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,(R Z7585 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u22 22),(R Z4206 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5543 u100 100),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z7747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4905 u22 22) u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1394,Z5955,Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R Z7057 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),(R Z5151 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1771,(R (R (R Z6516 u44 44) u94 94) u108 108),Z1771,Z1771⟩,⟨(R u113 Z2745 113),(R Z7253 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z917,(R (R (R Z5343 u22 22) u86 86) u102 102),Z917,Z917⟩,⟨(R u106 Z2112 106),Z6769,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),(R (R Z7624 u44 44) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4294 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1286,(R (R Z5755 u100 100) u102 102),Z1286,Z1286⟩,⟨(R Z2369 u42 42),(R Z6914 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3208,Z7815,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4949 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u96 Z1432 96),Z6064,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2569 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3375⟩,⟨⟨Z697,Z5182,Z697,Z697⟩,⟨Z1822,Z6607,Z1822,Z1822⟩,⟨Z2806,(R Z7292 u82 82),Z2806,Z2806⟩,Z3639⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z979,(R (R (R Z5381 u22 22) u86 86) u100 100),Z979,Z979⟩,⟨(R (R u106 Z2185 106) u108 108),Z6816,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4768 u22 22) u84 84) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R Z5782 u100 100),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6984 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3237 63)⟩,⟨⟨Z586,(R Z5028 u102 102),Z586,Z586⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z6151 u44 44) u108 108),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2634 113),(R Z7178 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3437⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R (R Z6683 u44 44) u108 108),Z1896,Z1896⟩,⟨(R Z2880 u40 40),(R (R (R Z7348 u44 44) u94 94) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24823 ok24823)
