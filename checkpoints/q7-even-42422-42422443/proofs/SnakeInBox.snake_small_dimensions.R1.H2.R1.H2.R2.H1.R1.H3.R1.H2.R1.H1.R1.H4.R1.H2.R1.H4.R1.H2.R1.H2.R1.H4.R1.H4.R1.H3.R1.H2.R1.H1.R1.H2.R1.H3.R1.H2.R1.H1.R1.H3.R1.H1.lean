import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s29546 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8117477209723059650596) (lf 155653)) (node (lf 56628540137479) (lf 981870486713761816) (lf 56628540137479) (lf 56628540137479)) (node (lf 5436399685) (lf 9150666026733141884986) (lf 5436399685) (lf 5436399685)) (node (lf 6778560549) (lf 1004423676470984774) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3178869) (lf 936846584397054000) (lf 5033271307)) (node (lf 4093992997) (lf 1080980466318344216) (lf 4093992997) (lf 4093992997)) (node (lf 131405532717255) (lf 1117010363385905238) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 747672311913824264) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 864783498371137576) (lf 909834881834975292) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 963856088607408156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433429) (lf 1004396185324437524) (lf 7852433429) (lf 7852433429)) (node (lf 16712130775) (lf 6789140486433576091660) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230797) (lf 1117024659922944112) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109995) (lf 7822257252446690033710) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 122608700391472) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 7453250299084138692628) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3391803) (lf 936839987327270950) (lf 1089541)) (node (lf 31338833174565) (lf 819750793317302296) (lf 31338833174565) (lf 31338833174565)) (node (lf 860241) (lf 9150548936441364922432) (lf 860241) (lf 860241)) (node (lf 16577781927) (lf 1098992671106433104) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167620109) (lf 3473791) (lf 6979813424) (lf 5167620109)) (node (lf 11068532865974057385996) (lf 1135039055815114776) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347153) (lf 936823494652854280) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295408787) (lf 1116999921649516590) (lf 129749620686908) (lf 14295408787)) (node (lf 134152767963284) (lf 9297942731852075089960) (lf 134152767963284) (lf 134152767963284)) (node (lf 1761367) (lf 122605479460884) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 7305676342096147333132) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319055) (lf 9297861653864642740240) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 8043744282121173909550) (lf 8389107741) (lf 8389107741)) (node (lf 51132995575837) (lf 1004423675128807474) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958111) (lf 8117450179329202356244) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 891806189405732906) (lf 13221601413)) (node (lf 57728186064937) (lf 864793387331960856) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388921925) (lf 1117009263874179148) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 1099008064269221996) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 89620666875928) (lf 945870276460675120) (lf 11745239183)) (node (lf 4362477615) (lf 9150368772665060474908) (lf 4362477615) (lf 4362477615)) (node (lf 16107839632) (lf 122604674154504) (lf 16107839632) (lf 16107839632)) (node (lf 16846315731) (lf 945830694041911304) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677893641) (lf 1135009371618508858) (lf 9003074065242245660740) (lf 1677893641)) (node (lf 9076653869361651925158) (lf 8043645199630836695080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 1062939679261450276) (lf 6510272537) (lf 6510272537)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214797329) (lf 819734303461523472) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268019740704) (lf 864791190456238134) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1827031) (lf 1099000916973879352) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 6789167521225479897124) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122313) (lf 3473761) (lf 93465468174378) (lf 1122313)) (node (lf 7181033515) (lf 113254932774936) (lf 7181033515) (lf 7181033515)) (node (lf 59929625468997) (lf 963883576398102606) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 6272631650169745866760) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059465) (lf 136352529055768) (lf 891813885987225656) (lf 114908697059465)) (node (lf 62126769446953) (lf 8855301932278463594524) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206034056095482002) (lf 891817738975625228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 8117504215927661133832) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 113260637192270) (lf 1099008059235991656) (lf 12550627467)) (node (lf 12416639145) (lf 9298122875837170237480) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978123) (lf 891817740988891178) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 8707745985290935238668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1400995) (lf 8855364976076177129488) (lf 1400995) (lf 1400995)) (node (lf 116561454579844) (lf 7600923351756606799930) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925315) (lf 891820491177246788) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 828752495416639524) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 945846088681275428) (lf 1204357)) (node (lf 127005338443943) (lf 1134992876326060056) (lf 127005338443943) (lf 127005338443943)) (node (lf 663623) (lf 1080969471202000960) (lf 663623) (lf 663623)) (node (lf 16443547845) (lf 1098987173548294214) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3252619) (lf 891813885987192880) (lf 11476770955)) (node (lf 7315365931) (lf 117654187327512) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092566125265038) (lf 1117012562409160794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 7231889363602151653384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 1080956280485314600) (lf 1062957271447273532) (lf 12013756563)) (node (lf 12013838485) (lf 1080949679992864796) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206611) (lf 860288693830090772) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 7453223273088327909388) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572181645) (lf 783705503086870544) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 864786791067549742) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294605) (lf 115461539381296) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105595) (lf 81367887380500) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 8707691956389057855526) (lf 1409392645)) (node (lf 26940786663433) (lf 963865983540641816) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1135012667535917120) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 122609640210514) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 702640716170477700) (lf 89619861536784) (lf 936856480001851440) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 7084306414808068325404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 860285394489851912) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753663541456) (lf 1098953083654111240) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14295408773) (lf 927841589735833654) (lf 891820485338775620) (lf 14295408773)) (node (lf 65424633258023) (lf 8855256902879259574312) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 1004396186398179364) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200477880) (lf 828739301008605196) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269903) (lf 7600815242275805528080) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 9150566940944269787182) (lf 516151) (lf 516151)) (node (lf 121510733455517) (lf 1004410481391730744) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 8707800032884510294036) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1062942977795948586) (lf 1105927)) (node (lf 101716168335525) (lf 1080966172666970136) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 1117010363385823308) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 6272523563778688778248) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 95668450738200) (lf 1098992666072973360) (lf 11745222791)) (node (lf 26941189333009) (lf 7084387479601361141788) (lf 26941189333009) (lf 26941189333009)) (node (lf 50033618214931) (lf 1004384090159480844) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1098953083654209544) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 981890282822516800) (lf 945864780378947654) (lf 1269787)) (node (lf 1515577) (lf 9298023796645367906344) (lf 1515577) (lf 1515577)) (node (lf 794709) (lf 105014501015590) (lf 794709) (lf 794709)) (node (lf 16846119099) (lf 891789696731414540) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509830161) (lf 7600923328666862616592) (lf 6509830161) (lf 6509830161)) (node (lf 140750441922720) (lf 954863182198439990) (lf 140750441922720) (lf 140750441922720)) (node (lf 942181) (lf 122609103093820) (lf 942181) (lf 942181)) (node (lf 1157563659344281792) (lf 7674611236765148987428) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2751668233) (lf 3195235) (lf 882798992432857130) (lf 2751668233)) (node (lf 129205167055019) (lf 6443073560) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344237589254090412032012) (lf 1117005965339394126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 138554573168868) (lf 7231862342004387381256) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 114909770817673) (lf 878297595318222876) (lf 7305793459875714990136) (lf 114909770817673)) (node (lf 32439284424723) (lf 981870486714155036) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433491) (lf 945860934504169484) (lf 7852433491) (lf 7852433491)) (node (lf 16712114405) (lf 990866691792273416) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944730714125) (lf 1080980469741125716) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 1080956277062631464) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357895706) (lf 105014769811498) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 8117477196528920117260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6778331173) (lf 1080943082923098128) (lf 6778331173) (lf 6778331173)) (node (lf 1630279) (lf 9298023806540972556346) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 945863686705791044) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 891802890870947876) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 1098968476817358884) (lf 1204359)) (node (lf 127005875364007) (lf 864783491727163416) (lf 127005875364007) (lf 127005875364007)) (node (lf 581641) (lf 8855365002464456196160) (lf 581641) (lf 581641)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3375485) (lf 1062950674377408560) (lf 11476885643)) (node (lf 7315267621) (lf 119853210615832) (lf 7315267621) (lf 7315267621)) (node (lf 53331750412365) (lf 1117024657037197408) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 8117333079141820743688) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 837765199141748782) (lf 1062958370958917692) (lf 1220629)) (node (lf 16443187365) (lf 9298275991627431346204) (lf 16443187365) (lf 16443187365)) (node (lf 134704470319253) (lf 1004410478975811604) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 1080943082922508304) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738222026781) (lf 9150449847353957941294) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 129755190755376) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 936830091722620948) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 1062940778772791334) (lf 4630683653)) (node (lf 57727112241161) (lf 864791188308672536) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 954876376337989708) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1062972122370768988) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 837759150552727568) (lf 1098986069003108400) (lf 85771571798148)) (node (lf 131403384971431) (lf 756690505747988508) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 74773166522376) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 7305739390291907379208) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 8707773037675025088580) (lf 5838921751)) (node (lf 101717107957911) (lf 837761896110571560) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 122606552842276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615723) (lf 909804095509233676) (lf 8389615723) (lf 8389615723))) (node (node (lf 1564823) (lf 9297915697060171284496) (lf 1564823) (lf 1564823)) (node (lf 1564855) (lf 9150666020136072118318) (lf 1564855) (lf 1564855)) (node (lf 121510666338460) (lf 936853738202202168) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034801) (lf 6272640672762163413028) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 7231952432688632627242) (lf 10134560903)) (node (lf 828755251310133384) (lf 927847081589604376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458688525) (lf 1135026961187029068) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 7231754255613330292744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 10939367448) (lf 1098999263142838320) (lf 1187857)) (node (lf 62125695688721) (lf 837755299040804892) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605092925651) (lf 1004396184787566604) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087124272316500) (lf 8117450172732132589576) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 8117504252211544850506) (lf 6107144219)) (node (lf 31339772715033) (lf 1134999473396219944) (lf 31339772715033) (lf 31339772715033)) (node (lf 696345) (lf 105014769352746) (lf 696345) (lf 696345)) (node (lf 70926889558125) (lf 76972793757708) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12953329809) (lf 9298023783451228373008) (lf 12953329809) (lf 12953329809)) (node (lf 680003) (lf 954863183003811894) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 120959097602108) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 90163980402724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 756683911430455428) (lf 3211625) (lf 8707755008982864412714) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 963883575726948376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100948774286038799349235726) (lf 963886874932985940) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 738665112659066888) (lf 7449731119) (lf 7449731119))) (node (node (lf 936836693155233928) (lf 927831143905607708) (lf 8707746009480191049784) (lf 936836693155233928)) (node (lf 12550856883) (lf 927827291588378652) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158341) (lf 122604942589964) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549845) (lf 9003074032256896827400) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237020685) (lf 1117010366271782998) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116998273120780456) (lf 9298239969427482083368) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733373595) (lf 1098983323848310826) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 990868890815528972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369281669) (lf 9298239956233342550032) (lf 15369281669) (lf 15369281669)) (node (lf 56630151012359) (lf 8043735281518988918842) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852597349) (lf 107764958167108) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 1062939679261163556) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 8707628905994274553894) (lf 1335435)) (node (lf 8486322021408760414342) (lf 92365419511832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383241) (lf 8855392024062220468288) (lf 5436383241) (lf 5436383241)) (node (lf 6912794663) (lf 990906280049344592) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3359103) (lf 111055640952880) (lf 1155085)) (node (lf 4093943821) (lf 131948912312344) (lf 4093943821) (lf 4093943821)) (node (lf 7583965263) (lf 105014769737770) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991998988336) (lf 828737101985349640) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10182981046450943836164) (lf 981880387217866798) (lf 114356189265980) (lf 10182981046450943836164)) (node (lf 134152768077988) (lf 7822203205952626606120) (lf 134152768077988) (lf 134152768077988)) (node (lf 134704470204565) (lf 1004417076045676564) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 8707610877302113878028) (lf 8121131065) (lf 8121131065))) (node (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 68723570860061) (lf 927837187193028654) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 860288695843356722) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056383) (lf 1098959680723877908) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 1062940778773151782) (lf 11074084997)) (node (lf 31338833158153) (lf 100062001020952) (lf 31338833158153) (lf 31338833158153)) (node (lf 981897982089117834) (lf 1117005965339246668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 129749620686943) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154239499) (lf 107212048171024) (lf 936859778536783920) (lf 3154239499)) (node (lf 1071961176664260750) (lf 6862972507520915324956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027440272) (lf 945860934235734024) (lf 14027440272) (lf 14027440272)) (node (lf 16443662547) (lf 882780298319200264) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 954865386523361338) (lf 990899677141106756) (lf 14429642887)) (node (lf 100617327796375) (lf 864783492532666408) (lf 100617327796375) (lf 100617327796375)) (node (lf 712789) (lf 1004423674189283364) (lf 712789) (lf 712789)) (node (lf 16980599027) (lf 1062926485121531916) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627507527822) (lf 8855220860888101011472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96716463925156082222497824) (lf 9297996782744185028662) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 794719) (lf 105015709335608) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 7674593222366639472676) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 882798990016872490) (lf 13355835527)) (node (lf 101166412513416) (lf 105559559241752) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388872717) (lf 1117024657037197388) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630988) (lf 6051198663690790535176) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 82209907429036952849072136) (lf 13087014936) (lf 97863514685490) (lf 82209907429036952849072136)) (node (lf 4362477585) (lf 864776895462899740) (lf 4362477585) (lf 4362477585)) (node (lf 8929206034056162730178) (lf 105012756185100) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 7674737322161552801800) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 13087014988) (lf 990906274210873424) (lf 12550643867)) (node (lf 66524816023593) (lf 8855392010868080934952) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967193) (lf 105014769451050) (lf 8120967193) (lf 8120967193)) (node (lf 68727329235005) (lf 7453367388276404027404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 352291) (lf 1080943082922934288) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1080963973644025910) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 129755190755388) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 990882084149395492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92368641532038) (lf 3457393) (lf 1062942977796407338) (lf 92368641532038)) (node (lf 3288686629) (lf 1135020364117164056) (lf 3288686629) (lf 3288686629)) (node (lf 131405666967755) (lf 1135023662652194900) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 747672308155727880) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 936849884542795832) (lf 5570207763)) (node (lf 16308986035) (lf 8855392004271011168284) (lf 16308986035) (lf 16308986035)) (node (lf 7852499029) (lf 1099000914021089292) (lf 7852499029) (lf 7852499029)) (node (lf 7986798647) (lf 8707529812508821061644) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663780156267462668) (lf 131954482479200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 819750796135940142) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 122607894986800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 738671709728833556) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 30239321546759) (lf 864776894657298456) (lf 30239321546759) (lf 30239321546759)) (node (lf 963883583311200390) (lf 8855419042361449857082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693637) (lf 1098986074036666436) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 7674728330355460833316) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 8707773020082839044132) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 85768349646872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581701) (lf 9298276008120105762874) (lf 581701) (lf 581701)) (node (lf 16443613413) (lf 108864469794886) (lf 16443613413) (lf 16443613413))) (node (node (lf 80396297311661228071944203) (lf 3277173) (lf 97863514603568) (lf 80396297311661228071944203)) (node (lf 2885984269) (lf 1117009263874179096) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125297862) (lf 1135024762163822678) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 8707610875103090622472) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 92365419511843) (lf 936856480001851452) (lf 14161191059)) (node (lf 12416606373) (lf 981870487116922908) (lf 12416606373) (lf 12416606373)) (node (lf 64327672045637) (lf 105013292957716) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 738667308729532428) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 1135039058432458864) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260044443) (lf 837765194645454894) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817037) (lf 122609103093808) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056879) (lf 8117333085738890510356) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3440955) (lf 91266444820518) (lf 872488965)) (node (lf 22542605918217) (lf 864786790262095896) (lf 22542605918217) (lf 22542605918217)) (node (lf 663561) (lf 981890278326222912) (lf 663561) (lf 663561)) (node (lf 15503777959) (lf 990907379560972370) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3506559) (lf 129749620326448) (lf 86321394720907)) (node (lf 11068532865973654683660) (lf 1135043453861691416) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 6510223437) (lf 860277697908342792) (lf 6510223437) (lf 6510223437)) (node (lf 1153054011731837136) (lf 990866690986606600) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537312389) (lf 1135002774548742190) (lf 134148204068924) (lf 10537312389)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 5839151175) (lf 1062972117538930708) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 7674611223571009454092) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564833) (lf 6420223621556246741008) (lf 1564833) (lf 1564833)) (node (lf 1564735) (lf 963865984212058158) (lf 1564735) (lf 1564735)) (node (lf 68725718556701) (lf 105015708975160) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 8707745989688981749780) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 936842186350526506) (lf 11074183301)) (node (lf 57727649128457) (lf 102259682131992) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132727140427) (lf 1135023662652096588) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 92361661374488) (lf 990906273405468720) (lf 13892722831)) (node (lf 3288719377) (lf 7084369465202851627036) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1098983321566609416) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 990866690986704904) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825410069) (lf 105564055633984) (lf 8117504250012521594950) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 864783493874843688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991319) (lf 1062972118612672548) (lf 991319) (lf 991319)) (node (lf 16846315707) (lf 828739304229896204) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346521) (lf 9150404794865009737744) (lf 4362346521) (lf 4362346521)) (node (lf 106115624272032) (lf 8855301946572114755638) (lf 106115624272032) (lf 106115624272032)) (node (lf 1827023) (lf 107764957872188) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 765702100633337892) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1677795335) (lf 3490145) (lf 1062942977796046890) (lf 1677795335)) (node (lf 3959775243) (lf 116553870311448) (lf 3959775243) (lf 3959775243)) (node (lf 51132458639373) (lf 8855401038958056620110) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 738665108900970504) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 88520417976457) (lf 138549404860440) (lf 945857082320977976) (lf 88520417976457)) (node (lf 62125695639569) (lf 9150449837458353291292) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 1004411577950584844) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 936823496263729160) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111115) (lf 113262784675918) (lf 14698111115) (lf 14698111115)) (node (lf 16711622839) (lf 981877084186689576) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 1004413778987139114) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 891789699013197836) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 9150512881256066826256) (lf 1466531) (lf 1466531)) (node (lf 125357547602052) (lf 864793389479493690) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 828752498369429540) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 990882084955062308) (lf 1335429)) (node (lf 100616656707719) (lf 783718697226534936) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094343) (lf 1116998268757835840) (lf 7047094343) (lf 7047094343)) (node (lf 16443547813) (lf 1099000917913403462) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3449251) (lf 936849882931986480) (lf 13624254603)) (node (lf 7315218445) (lf 1080981565829988376) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 1135026961187078234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 7305676339897124077576) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161240211) (lf 1116985077504344104) (lf 1098986069003108412) (lf 14161240211)) (node (lf 16443138213) (lf 1116978477548699676) (lf 16443138213) (lf 16443138213)) (node (lf 121510330785941) (lf 105013293056020) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 7674584201973245181964) (lf 16577781943) (lf 16577781943))) (node (node (lf 720662262378037388) (lf 819734300642705424) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998013082) (lf 7822284274044454305838) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718605909) (lf 120959097602096) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 882786895388868628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 882796790993616934) (lf 2483134469)) (node (lf 57727649128487) (lf 95663954444312) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033081294923) (lf 9150666030031676768320) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161833) (lf 1098993770618060882) (lf 7584161833) (lf 7584161833))) (node (node (lf 79174300680324) (lf 734172510832263184) (lf 990899676335603760) (lf 79174300680324)) (node (lf 91277957943850287122169870) (lf 756690504405811228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 860288693024784392) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753663525072) (lf 7231925392399170682888) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 954848892909928580) (lf 100066497658934) (lf 8707755023276515573828) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 9150404808059149271080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 105014366699556) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200461496) (lf 76969840869388) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1564827) (lf 756683908678221840) (lf 1564827) (lf 1564827)) (node (lf 516143) (lf 1080959575597514798) (lf 516143) (lf 516143)) (node (lf 139103053766813) (lf 891817741928415288) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 8117513229723985657876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 801734196187250730) (lf 2617319431)) (node (lf 92919941079177) (lf 1116994970222805016) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 119853210615884) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 630578717843881992) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 100066497314840) (lf 115455700910128) (lf 13892706439)) (node (lf 62125695688745) (lf 837755297698627612) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 860277698176778252) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 7305793433487435923464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1946378259) (lf 105564055797824) (lf 8707809067571555745862) (lf 1946378259)) (node (lf 35737953558569) (lf 92365419806760) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967253) (lf 1004410480183771174) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 936825693676208140) (lf 2072701) (lf 2072701))) (node (node (lf 6510092321) (lf 864770299735310352) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231119008) (lf 1116992771199696950) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106994141370981130044981282) (lf 114362027737148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 765702103586127908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3228003) (lf 8707746001783609655338) (lf 79790579942186610048679940)) (node (lf 129204361715851) (lf 131948912148504) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344827939109294114947084) (lf 1135020364117311566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7305649318299359805448) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 819744752848519196) (lf 7453367412465659838520) (lf 720655664502898824)) (node (lf 63225878470707) (lf 85768350040092) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933397) (lf 1004418175020449804) (lf 5704933397) (lf 5704933397)) (node (lf 16712114389) (lf 8707854069482969071624) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025429) (lf 117658683703382) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 1116985074618466344) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825607806998102042) (lf 122606955855914) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180253) (lf 8707773006888699510796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10773348921001831055364) (lf 1116971880478933008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839118407) (lf 1116994970222952506) (lf 5839118407) (lf 5839118407)) (node (lf 8929278100447367282850) (lf 1004418178778546244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 909817289648865316) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 9003074047650059616292) (lf 1335431)) (node (lf 6715398561535624495238) (lf 92364077334552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012361) (lf 9150512907644345892928) (lf 7047012361) (lf 7047012361)) (node (lf 7047274567) (lf 122609103339594) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3391869) (lf 1098979471933243440) (lf 13624369291)) (node (lf 4094042125) (lf 1080983764853276696) (lf 4094042125) (lf 4094042125)) (node (lf 62127843434573) (lf 1135039055815114848) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225898279995991999184976) (lf 765686710423339016) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46731190542357) (lf 864786796906020910) (lf 1098987168514752572) (lf 46731190542357)) (node (lf 16443187349) (lf 7084333443002902364200) (lf 16443187349) (lf 16443187349)) (node (lf 134705007206597) (lf 1004411578487455764) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 6272640659568023879692) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 990878240020267148) (lf 1116971880478343184) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311931) (lf 95663954690094) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 129757338239024) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056439) (lf 990873288056373268) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 936839988938145830) (lf 4630814725)) (node (lf 31339370061861) (lf 100060658843672) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291233317385788735498) (lf 963883575726948428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449976939) (lf 1098999268176199772) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 864780748316999696) (lf 936857579513495600) (lf 1171471)) (node (lf 131403384971407) (lf 8855193845887406506012) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 1004410478170505224) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 7674674271766769500168) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 936856481612562500) (lf 12282159251)) (node (lf 135802102669491) (lf 8855274917277769089064) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 882810541331480612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 936825693676109836) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826967) (lf 7084333429808762830864) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 9298239972726016966702) (lf 1564847) (lf 1564847)) (node (lf 138553297944732) (lf 945860937456959544) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 747687701318516772) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 7674674290458467172394) (lf 11208302727)) (node (lf 101166412513444) (lf 954868679756480536) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928551710733) (lf 131948912312396) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389533805) (lf 7453115184498247565320) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361882121) (lf 117658683621400) (lf 129749620686896) (lf 44531361882121)) (node (lf 4362477609) (lf 8855274910680699322396) (lf 4362477609) (lf 4362477609)) (node (lf 118211795902611) (lf 105012756086796) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 882780300735184904) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 8707800062571324244042) (lf 6107389979)) (node (lf 66524279136297) (lf 8855364989270316662824) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120868889) (lf 122606955397162) (lf 8120868889) (lf 8120868889)) (node (lf 70926889558077) (lf 1062926485121630220) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1335331) (lf 927820693310636048) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 8855392018564662329398) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 122610311200828) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 882795691481890852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 8707773023381373927466) (lf 79174032212100)) (node (lf 1053937981793255562) (lf 113256140750872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 9150548947436481200212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 8707601867903835865096) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155217544) (lf 89620667432988) (lf 7674737348549831868472) (lf 936836693155217544)) (node (lf 12282388627) (lf 8855364982673246896156) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1062954524816015372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 6051198665889813790732) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569877) (lf 1080983768276009050) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1099000916034355242) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527069) (lf 8707854071681992327180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1026913085091496068) (lf 756690501989793816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127008023109831) (lf 954865382027067450) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258181) (lf 122608700686404) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 1098968476816998436) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 801731996492890150) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1080956277062172696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860229) (lf 9150539929242110165056) (lf 860229) (lf 860229)) (node (lf 16040911047) (lf 1004423677142073424) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946296333) (lf 3383707) (lf 114354578489392) (lf 1946296333)) (node (lf 7315365925) (lf 136347495694360) (lf 7315365925) (lf 7315365925)) (node (lf 5436465169) (lf 860264503768612872) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 74770817613832) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10182981046451145187332) (lf 95668451147822) (lf 1062963868517138492) (lf 10182981046451145187332)) (node (lf 134152768077972) (lf 783718700582027304) (lf 134152768077972) (lf 134152768077972)) (node (lf 1098995421161226388) (lf 1004418175557320724) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121032761) (lf 765688905688498188) (lf 8121032761) (lf 8121032761))) (node (node (lf 86441664369572614215221262) (lf 702640711807500304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575901) (lf 9150512897748741242926) (lf 4362575901) (lf 4362575901)) (node (lf 53332555702301) (lf 105015306321970) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023663) (lf 81370840268820) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 828755793683021866) (lf 13221568645)) (node (lf 57728185999397) (lf 1080963973643681816) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 963886874261880908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 129757338239080) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 1080953530431176720) (lf 990902974870536240) (lf 5301985295)) (node (lf 1071961176664227982) (lf 7084333436405832597532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773392) (lf 990896930509520904) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662515) (lf 891787497708158984) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 8707854102468317904964) (lf 14429905047)) (node (lf 135801968418983) (lf 7600923341861002149928) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167513) (lf 105014367158308) (lf 5839167513) (lf 5839167513)) (node (lf 16980599019) (lf 828739301277106188) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830105) (lf 9150368766067990708240) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241712) (lf 864791189114060854) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 778331) (lf 122607895380024) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 747687705076613156) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 891806189405831210) (lf 11208417415)) (node (lf 101166412497032) (lf 1080969471201902616) (lf 101166412497032) (lf 101166412497032)) (node (lf 59929625501773) (lf 1135039055815114828) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104396091627) (lf 666607514862911496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907429036952849055752) (lf 131952334995480) (lf 882803390479368242) (lf 82209907429036952849055752)) (node (lf 7583834161) (lf 7600923335263932383260) (lf 7583834161) (lf 7583834161)) (node (lf 8043744303020015894674) (lf 122604942229516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 891787499989942280) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 138546787221539) (lf 1062963868517335120) (lf 14698127515)) (node (lf 66524816023577) (lf 9298113868637915480104) (lf 66524816023577) (lf 66524816023577)) (node (lf 991257) (lf 122606955495466) (lf 991257) (lf 991257)) (node (lf 68726792364093) (lf 7674728317161321299980) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 417827) (lf 1116971880478769168) (lf 417827) (lf 417827)) (node (lf 5704884293) (lf 1116992771199860790) (lf 5704884293) (lf 5704884293)) (node (lf 1892547) (lf 129757338239036) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 90166933192740) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92368641532036) (lf 3482023) (lf 9003074050948594499626) (lf 92368641532036)) (node (lf 4094042155) (lf 963886874261880856) (lf 4094042155) (lf 4094042155)) (node (lf 114912858300559) (lf 981902372954128470) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 783718705078321192) (lf 8707800052675719594040) (lf 5570453523)) (node (lf 102816619585683) (lf 9150539909450900865052) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 1004392886789505044) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 136350381572192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 9150404811357684154414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 12818284592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 8707601874500905631764) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 56628540153895) (lf 85767007469592) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035941177349128326) (lf 9150566947541339553850) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693605) (lf 1099000917779185732) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 8117450188125295378468) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1106053) (lf 3391789) (lf 936838889426518052) (lf 1106053)) (node (lf 100617059377319) (lf 1080949679992307736) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047012421) (lf 927847081589702720) (lf 7047012421) (lf 7047012421)) (node (lf 15906676933) (lf 122608834904134) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3309941) (lf 101159096746032) (lf 9597722763)) (node (lf 7315218469) (lf 1135023662652096536) (lf 7315218469) (lf 7315218469)) (node (lf 8191291231262545068174) (lf 9150666042126304673878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 765686706665242632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 92369916264488) (lf 990899676335603772) (lf 12013723795)) (node (lf 12416606357) (lf 9150566931048665137180) (lf 12416606357) (lf 12416606357)) (node (lf 64327135043605) (lf 122605479002132) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 7231862344203410636812) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506840682645) (lf 1135043456478969976) (lf 121506840682645) (lf 121506840682645)) (node (lf 855786745484361882) (lf 9150422825756193669166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057755) (lf 114362027737136) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 8707628896098669903892) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 828753594928267302) (lf 1409359877)) (node (lf 57727112241189) (lf 95662612267032) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094281) (lf 1080969471202164800) (lf 7047094281) (lf 7047094281)) (node (lf 1108016365720617126) (lf 1004423677276291154) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321394720901) (lf 3539327) (lf 891820483057057840) (lf 86321394720901)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 860280996443275272) (lf 7583965261) (lf 7583965261)) (node (lf 140753663541484) (lf 74773770403848) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670533) (lf 837769597188259894) (lf 1099008059235991612) (lf 117108525670533)) (node (lf 31339772796967) (lf 7822239234749645635624) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 1099000914557960212) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 765688909446594572) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826977) (lf 7084306408210998558736) (lf 1826977) (lf 1826977)) (node (lf 532543) (lf 9150548926545760272430) (lf 532543) (lf 532543)) (node (lf 68725718491165) (lf 122607895019576) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445859000902036996286) (lf 8707754996888236507156) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 990885382684278826) (lf 13221666949)) (node (lf 57728185999369) (lf 954865381221548056) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 981902372551442508) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 92369915805720) (lf 114356189265968) (lf 11745222795)) (node (lf 7583703087) (lf 7822239228152575868956) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 1099000913752653832) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 74773770502152) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410057) (lf 927847087293972544) (lf 936857581124190278) (lf 3825410057)) (node (lf 9076653869361651826838) (lf 8855301938875533361192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712729) (lf 860280998456541222) (lf 712729) (lf 712729)) (node (lf 16846250203) (lf 8707691942095406694412) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830169) (lf 837748701971038224) (lf 6509830169) (lf 6509830169)) (node (lf 140750441922744) (lf 9150449851752004452406) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510321745) (lf 122608700391484) (lf 6510321745) (lf 6510321745)) (node (lf 17249018049) (lf 7231889378995314442276) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 7305793452179133595690) (lf 22541666230281)) (node (lf 7181131819) (lf 117653516156952) (lf 7181131819) (lf 7181131819)) (node (lf 59928551661581) (lf 9150548944137946316878) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 6789140484234552836104) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 114908697043081) (lf 756694358065217564) (lf 101162049568824) (lf 114908697043081)) (node (lf 62126769446929) (lf 9298023790048298139676) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820755) (lf 1004413776973873164) (lf 6241820755) (lf 6241820755)) (node (lf 16980582645) (lf 945830695518486536) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 1080977171206242382) (lf 14698373275) (lf 14698373275)) (node (lf 106115288719529) (lf 8855419032465845207080) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961290) (lf 945860936517435434) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792886373586534460) (lf 8707754992490189996044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351717) (lf 981863890047156240) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8855301948771138011194) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 1004413780731969604) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 8707691955289546227748) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 8707854084876131860516) (lf 1597573)) (node (lf 127005875314855) (lf 819747494782369816) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399625) (lf 1135012667535753280) (lf 5436399625) (lf 5436399625)) (node (lf 15369543845) (lf 1004417079669555274) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3187075) (lf 990893079265738800) (lf 11476787339)) (node (lf 4094042149) (lf 1117010363385823256) (lf 4094042149) (lf 4094042149)) (node (lf 1712209) (lf 9298239996915272777818) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 7453250292487068925960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 936857579513495612) (lf 14161436819)) (node (lf 16443138197) (lf 1134992876326617116) (lf 16443138197) (lf 16443138197)) (node (lf 134704470319301) (lf 122605479100436) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 738667311682322444) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117288054694580748428) (lf 864770297587499024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 864786792409727022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 122610311200816) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105583) (lf 891794094777827348) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 936839987327369254) (lf 4630618117)) (node (lf 31338833174537) (lf 1080959575597105176) (lf 31338833174537) (lf 31338833174537)) (node (lf 50032947060747) (lf 9298239982621621616704) (lf 50032947060747) (lf 50032947060747)) (node (lf 8121032745) (lf 1099000918718709842) (lf 8121032745) (lf 8121032745))) (node (node (lf 85771571798154) (lf 756694357259911184) (lf 107759119401008) (lf 85771571798154)) (node (lf 91277957943850287122137102) (lf 7895963154052764991516) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 74771019038728) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 801715507442368520) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 7674755369545411149892) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7084387486198430908456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 122606552743972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 882782497342357516) (lf 2056315) (lf 2056315))) (node (node (lf 1826971) (lf 8855193839290336739344) (lf 1826971) (lf 1826971)) (node (lf 1581247) (lf 1116988373153349678) (lf 1581247) (lf 1581247)) (node (lf 139103053717661) (lf 909832140437930040) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 8707854076080038838292) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 8707664936990316838954) (lf 4765048839)) (node (lf 101716168335497) (lf 1135009369000722456) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 1080983764853276748) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 6789032397843495747592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 102265520603160) (lf 120953259130928) (lf 13892968591)) (node (lf 35737416622097) (lf 7600896313666168111132) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 1004393985764278284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187077582389332) (lf 7453367386077380771848) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946378251) (lf 107215269396544) (lf 1062958370959196230) (lf 1946378251)) (node (lf 35737953558553) (lf 1080956277062467624) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510256153) (lf 1004423674323501094) (lf 6510256153) (lf 6510256153)) (node (lf 68727732084845) (lf 945832893065166860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10805813393) (lf 8855301925681393827856) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 927841585239539766) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 115461539381308) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8707628904894762926116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 7674737340853250474026) (lf 92918464454791)) (node (lf 129205167022219) (lf 136347495530520) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344827939109294114897932) (lf 9150666037728258162766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 7674584199774221926408) (lf 7584211023) (lf 7584211023))) (node (node (lf 936828446616682632) (lf 837759151358033948) (lf 7674728341350577111096) (lf 936828446616682632)) (node (lf 11289920813158002606098) (lf 1116978477548535836) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995625029) (lf 1004423672578670604) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664461525) (lf 1062924286098735112) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537319477269) (lf 117660831187030) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622825) (lf 1134999473396383784) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 1062954526829281322) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 936825695286984716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11342749829) (lf 1134986279256850448) (lf 11342749829) (lf 11342749829)) (node (lf 6912925767) (lf 1135009369000869946) (lf 6912925767) (lf 6912925767)) (node (lf 1876069) (lf 990899682979577924) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 936838887815741476) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 765703199339659302) (lf 1597575)) (node (lf 8486322024707362447522) (lf 954855485616750616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 663621) (lf 7896161332227578953792) (lf 663621) (lf 663621)) (node (lf 7047274535) (lf 1062972121162809418) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3416479) (lf 107756703416368) (lf 13624500363)) (node (lf 7315365937) (lf 1117012562409111576) (lf 7315365937) (lf 7315365937)) (node (lf 44535523155985) (lf 1135043453861691488) (lf 44535523155985) (lf 44535523155985)) (node (lf 111225898279995991999184944) (lf 8707628889501600137224) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10182981046451145187346) (lf 95668450983982) (lf 111057654333500) (lf 10182981046451145187346)) (node (lf 16443023509) (lf 783718699239850024) (lf 16443023509) (lf 16443023509)) (node (lf 121510330671253) (lf 1004413777510744084) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131113) (lf 747674507984289804) (lf 8121131113) (lf 8121131113))) (node (node (lf 990879889489035404) (lf 6198808649475800924176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124061) (lf 1080959575597350958) (lf 4094124061) (lf 4094124061)) (node (lf 68725987057749) (lf 134153237332016) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 81370840170516) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8707800042780114944038) (lf 9463472261)) (node (lf 26940786647049) (lf 954863182198259736) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461643) (lf 113256140750924) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 1099000919389798492) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 108858631045168) (lf 3154255887)) (node (lf 855780147877691534) (lf 9150341751067296202780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595473) (lf 891817738707189768) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 828737105206640648) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 102265520750650) (lf 8707800059272789360708) (lf 14429642899)) (node (lf 101717107859607) (lf 9150422822457658785832) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1004410480049553444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 990868890009862156) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564815) (lf 783705505100316688) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 9298276001523035996206) (lf 1581121) (lf 1581121)) (node (lf 1135028616763703452) (lf 1004418177973239864) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034753) (lf 6789149506826970382372) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 828755796904312874) (lf 13355786375)) (node (lf 92919873962120) (lf 963875879145439256) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132727140421) (lf 136347495694412) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 630578721601978376) (lf 7584194637) (lf 7584194637))) (node (node (lf 82209907356971112272592904) (lf 117660831105048) (lf 134148204068912) (lf 82209907356971112272592904)) (node (lf 3288670225) (lf 9150422815860589019164) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 860288693293219852) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 8707745983091911983112) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537361555) (lf 113262784528460) (lf 8707854105766852788298) (lf 10537361555)) (node (lf 66524279136281) (lf 7896161319033439420456) (lf 66524279136281) (lf 66524279136281)) (node (lf 991329) (lf 860285396771553322) (lf 991329) (lf 991329)) (node (lf 68727329366109) (lf 1098955282677465100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 303139) (lf 981863889644388368) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 9150539923744552026166) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 12818645052) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 891802890870849572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 756683911430455428) (lf 3285391) (lf 936842187961401386) (lf 756683911430455428)) (node (lf 1053944578863022218) (lf 1080977167783411736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 1080980466318442580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 9002749773083725561864) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 891813888269008952) (lf 1204243)) (node (lf 16308953267) (lf 8043735265026314502172) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 1062972117002059788) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 666609713886167052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51131384569869) (lf 1135026963804553306) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064487979) (lf 7084369475098456277038) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 105015306240048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 1062926485121990668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 819740897712504856) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 9150539925943575281722) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1062957277017636932) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 7305793448880598712356) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 828753594659766310) (lf 1335443)) (node (lf 1384489) (lf 1116985074618007576) (lf 1384489) (lf 1384489)) (node (lf 565257) (lf 9298113881832055013440) (lf 565257) (lf 565257)) (node (lf 16040911015) (lf 122609505992784) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 3408255) (lf 115454224334896) (lf 42333143965709)) (node (lf 7315169293) (lf 138546787385368) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192783) (lf 1004379691844468744) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279994892218925104) (lf 882780298319101960) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10537312403) (lf 107214061436974) (lf 120953259130940) (lf 10537312403)) (node (lf 1098979476094877844) (lf 8855220874082240544808) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9003002017000365523092) (lf 1004423673115541524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554745) (lf 765688906493804556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319067) (lf 702640713149677584) (lf 1319067) (lf 1319067)) (node (lf 8389140541) (lf 954858784957300782) (lf 8389140541) (lf 8389140541)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 1062930883168141332) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 93462515286058) (lf 10000375941)) (node (lf 57727112224777) (lf 1116992771199516696) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 134153237332072) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 111057654333488) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 783712103512260636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422773392) (lf 1004423672310235144) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 909801896486076424) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 102265520914490) (lf 1062957271447568452) (lf 963870385950048390)) (node (lf 135801968320663) (lf 7822284270745919422504) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 1062939679261188132) (lf 794711) (lf 794711)) (node (lf 16980599003) (lf 7231952416195958210572) (lf 16980599003) (lf 16980599003))) (node (node (lf 4362346525) (lf 9297942718657935556624) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 7600923349557583544374) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 1062972119954849848) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 8707610890496253411364) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 909820588183748650) (lf 13355901063)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1135043453861691468) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091621) (lf 666607515668217864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 131954482479128) (lf 8707755013380910923826) (lf 79724190736521)) (node (lf 7583703057) (lf 7822284264148849655836) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 882810539720867852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 8707754990291166740488) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 138551552344140) (lf 1098993765584797778) (lf 12550627475)) (node (lf 66524279021593) (lf 963862685677174824) (lf 66524279021593) (lf 66524279021593)) (node (lf 1794139) (lf 882810541734133802) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 8117450174931155845132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351843) (lf 1134986279256686608) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 9150666024534118629430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 134153237332028) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 1062939679261065252) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1138699) (lf 3506545) (lf 828760191729549360) (lf 1138699)) (node (lf 3288686605) (lf 981901273039798296) (lf 3288686605) (lf 3288686605)) (node (lf 131405666967751) (lf 9150566962934502342742) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943791) (lf 747672308961034248) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 819747502097350696) (lf 1062950674377801784) (lf 10134659219)) (node (lf 133603213631667) (lf 9298113862040845713436) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 1004393986301149204) (lf 7852433477) (lf 7852433477)) (node (lf 16712130803) (lf 6272631652368769122316) (lf 16712130803) (lf 16712130803))) (node (node (lf 86322065875085) (lf 136352529055840) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 9297978763947629002798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 14965768240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 765693303735009300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 30239724199943) (lf 954848888546885656) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 1080966172667281466) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 8707745998485074772004) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1138821) (lf 3359023) (lf 8707800041680603316260) (lf 1138821)) (node (lf 96218610196615) (lf 1116978477548142616) (lf 96218610196615) (lf 96218610196615)) (node (lf 4765294601) (lf 105559559340096) (lf 4765294601) (lf 4765294601)) (node (lf 15906676901) (lf 1062972120894373958) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403029131) (lf 3342709) (lf 882806686598234160) (lf 10403029131)) (node (lf 4093992973) (lf 981902372551442456) (lf 4093992973) (lf 4093992973)) (node (lf 8781650092566125297806) (lf 9298276023513268551766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 765686707470549000) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 92365419733032) (lf 107759119401020) (lf 14161207443)) (node (lf 16443187379) (lf 9298140883638609985564) (lf 16443187379) (lf 16443187379)) (node (lf 121510330785989) (lf 1004400583371014164) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 7305649320498383061004) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506840682637) (lf 756683904919994384) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078634) (lf 9297996778346138517550) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555816989) (lf 122609505796144) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 828743699055116308) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 828753597881057318) (lf 2483101701)) (node (lf 31339370061863) (lf 954858784151683096) (lf 31339370061863) (lf 31339370061863)) (node (lf 860169) (lf 1116998268757999680) (lf 860169) (lf 860169)) (node (lf 8121098345) (lf 115461539561554) (lf 8121098345) (lf 8121098345))) (node (node (lf 702640716170477700) (lf 95668450910254) (lf 909834881834975280) (lf 702640716170477700)) (node (lf 26941189349415) (lf 6862945485923151052828) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 105012487651336) (lf 5436448785) (lf 5436448785)) (node (lf 132507124990160) (lf 1062924286098276360) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14295474325) (lf 864791194952532022) (lf 7674737355146901635140) (lf 14295474325)) (node (lf 30239992635415) (lf 819747497601056808) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 860280998322323492) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437688) (lf 8707628891700623392780) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269911) (lf 756683907336044560) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 981880382721572910) (lf 516155) (lf 516155)) (node (lf 139103053766869) (lf 882810542673657912) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 936830093333495828) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 93465468076074) (lf 13221798021)) (node (lf 89464347826477860678582280) (lf 981886979388424216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388921869) (lf 117654187327564) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 92363473354776) (lf 1062963868517138480) (lf 13892706443)) (node (lf 35737416622121) (lf 9150404801462079504412) (lf 35737416622121) (lf 35737416622121)) (node (lf 63228026216531) (lf 860268902083624972) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1062924286098374664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84626873552489231146975240) (lf 963875884313002048) (lf 8707800060372300988486) (lf 84626873552489231146975240)) (node (lf 9076653868811560468630) (lf 9150449844055423057960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885273) (lf 105014500917286) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 882782497342455820) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346513) (lf 864770298393133072) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 9298023804341949300790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106390194929471084095471648) (lf 122608834625596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 7305676355290286866468) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677860873) (lf 3162467) (lf 7674728333653995716650) (lf 1677860873)) (node (lf 102816082649227) (lf 119852807847960) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468941) (lf 1080977167783559246) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817700) (lf 738665109706276872) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114909770817677) (lf 783715955829489692) (lf 1062950674377441336) (lf 114909770817677)) (node (lf 1466419) (lf 954848888547278876) (lf 1466419) (lf 1466419)) (node (lf 5704933445) (lf 1004417075508805644) (lf 5704933445) (lf 5704933445)) (node (lf 136905641205973) (lf 8707809033486695284744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 1286173) (lf 1286173)) (node (lf 136901614297257) (lf 9298140890235679752232) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961242) (lf 990896932791222314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 7674755338759085572108) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2751766533) (lf 9298140877041540218896) (lf 2751766533) (lf 2751766533)) (node (lf 1026937276495052932) (lf 9150449853951027707962) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 1004417079266902084) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 882795691481989156) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1062939679261524004) (lf 1138823)) (node (lf 100617059360903) (lf 837761893560287256) (lf 100617059360903) (lf 100617059360903)) (node (lf 860231) (lf 927847082797678656) (lf 860231) (lf 860231)) (node (lf 1099008066820014244) (lf 1004418179181199434) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624270987) (lf 3219847) (lf 101162049536048) (lf 13624270987)) (node (lf 3288637453) (lf 1135024762163740696) (lf 3288637453) (lf 3288637453)) (node (lf 5436465229) (lf 9298276025712291807322) (lf 5436465229) (lf 5436465229)) (node (lf 70926084153393) (lf 7674611221371986198536) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 108858631045180) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 9150666010240467468316) (lf 12416491669) (lf 12416491669)) (node (lf 117112149942421) (lf 882810540257738772) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 8707601870102859120652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 990879889489084564) (lf 79169937670160) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575931) (lf 8855301942174068244526) (lf 4362575931) (lf 4362575931)) (node (lf 51133398229021) (lf 12818645040) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105567) (lf 909808493555744788) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 91266444918822) (lf 2483200005)) (node (lf 57728185999399) (lf 1116988373152940056) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829040082955) (lf 9298276011418640646208) (lf 58829040082955) (lf 58829040082955)) (node (lf 108807751488355205487820840) (lf 122610311299164) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 85771370446980) (lf 819744752043212816) (lf 1062957271447273520) (lf 85771370446980)) (node (lf 96218744414351) (lf 8043537106642709839900) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 105012487749640) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 7231952413996934955016) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 1116992774085738550) (lf 8117477227315245695044) (lf 3691192343)) (node (lf 101717107957927) (lf 7822257249148155150376) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 105014366797860) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615731) (lf 891789696731316236) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237135) (lf 9150341744470226436112) (lf 1237135) (lf 1237135)) (node (lf 1564859) (lf 1135002771931267118) (lf 1564859) (lf 1564859)) (node (lf 138553297944788) (lf 1004413779926663224) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067521) (lf 1062930883168501780) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 828755793951522858) (lf 9597689991)) (node (lf 101716168319113) (lf 105558217064472) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625469003) (lf 1117012562409111628) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 630578718649188360) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 105564055535640) (lf 1062970465587003440) (lf 7600842263877932630150)) (node (lf 62126769446959) (lf 7822257242551085383708) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410953392339) (lf 860280996711710732) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681428) (lf 7674728314962298044424) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959660571) (lf 1080969474624847936) (lf 9003074066341757288518) (lf 3959660571)) (node (lf 66524816023607) (lf 1116985074618302504) (lf 66524816023607) (lf 66524816023607)) (node (lf 991317) (lf 1062954526560845862) (lf 991317) (lf 991317)) (node (lf 68727732084797) (lf 990868890009960460) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12953329821) (lf 9150449830861283524624) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 8855364996966898057270) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 122609640030268) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 828752495148138532) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92918464454789) (lf 3342691) (lf 891806191687614506) (lf 92918464454789)) (node (lf 837765199679471754) (lf 138546787221528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 9298239990318203011150) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 8117306057544056471560) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233932) (lf 864780749122306076) (lf 882806689014251576) (lf 936836693155233932)) (node (lf 11289920815357025861650) (lf 1134992876326453276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045651) (lf 105012756545548) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 1098953083654569992) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 1080981569252753494) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184553) (lf 9150666016837537234984) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139083) (lf 1062972119015325738) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 8707800028486463782924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369314469) (lf 9150666003643397701648) (lf 15369314469) (lf 15369314469)) (node (lf 47834057990151) (lf 9150512904345811009594) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1004423676336767044) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 90166933291044) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 765703200144965670) (lf 1204363)) (node (lf 8486285992611741450374) (lf 963862685005709336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094341) (lf 954868680561950784) (lf 7047094341) (lf 7047094341)) (node (lf 7449927719) (lf 1099000918181838922) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 108856349261872) (lf 7453250302387237781643)) (node (lf 7315267597) (lf 1135026961187029016) (lf 7315267597) (lf 7315267597)) (node (lf 6510223439) (lf 9298276037806919712880) (lf 6510223439) (lf 6510223439)) (node (lf 111225344864161882050265136) (lf 9002776794681489833992) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10182981044251920580612) (lf 927837191689322542) (lf 1062960569982206012) (lf 10182981044251920580612)) (node (lf 101167016476820) (lf 7600842277067709333544) (lf 101167016476820) (lf 101167016476820)) (node (lf 134705007206549) (lf 936853735786283028) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077753) (lf 747674510937079820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270363) (lf 6420169578360718196752) (lf 270363) (lf 270363)) (node (lf 8389107771) (lf 1116988373153185838) (lf 8389107771) (lf 8389107771)) (node (lf 53332555767837) (lf 134155384815664) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 1062930883168043028) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 945847188192903206) (lf 10000343173)) (node (lf 57727649128485) (lf 963870381587218456) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398212802) (lf 1080977167783411788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 129749620686911) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 89619862126608) (lf 1062958370958917680) (lf 5301739535)) (node (lf 1071961176664260774) (lf 9297915703657241051164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16107839694) (lf 1004413776705437704) (lf 16107839694) (lf 16107839694)) (node (lf 16846332147) (lf 8707691939896383438856) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 8117513256112264724548) (lf 12282159239)) (node (lf 135802102669479) (lf 9297996775047603634216) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272597) (lf 891817740586237988) (lf 6510272597) (lf 6510272597)) (node (lf 8255135803) (lf 76972793659404) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826959) (lf 783705506442493968) (lf 1826959) (lf 1826959)) (node (lf 35738222010417) (lf 7822257256844736544822) (lf 35738222010417) (lf 35738222010417)) (node (lf 138553297895580) (lf 1004423675531460664) (lf 138553297895580) (lf 138553297895580)) (node (lf 8657969249) (lf 747687702123823140) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8707691958588081111082) (lf 11208351879)) (node (lf 828755251310133384) (lf 981890277923356696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162629) (lf 138546787385420) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 8707493781512778776584) (lf 8389501005) (lf 8389501005))) (node (node (lf 82209907429036952849072140) (lf 10939531288) (lf 828760191998033970) (lf 82209907429036952849072140)) (node (lf 7583703081) (lf 9297996768450533867548) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 1004403881369075724) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 9002893888271801679880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 116553870311459) (lf 1062960569982451786) (lf 10537361547)) (node (lf 35737953443865) (lf 954855486422417448) (lf 35737953443865) (lf 35737953443865)) (node (lf 794649) (lf 860288695306485802) (lf 794649) (lf 794649)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 79171280273424) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 9298113876334496874550) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 14966128700) (lf 1925351) (lf 1925351)) (node (lf 3457291) (lf 936838887815643172) (lf 3457291) (lf 3457291)))) (node (node (node (lf 92368171745412) (lf 3375473) (lf 8707800044979138199594) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 1117005965339246616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 1117009263874277460) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 6272640657369000624136) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 1116982328255512604) (lf 8707773031077955321912) (lf 3422724115)) (node (lf 12550824083) (lf 954848889352650780) (lf 12550824083) (lf 12550824083)) (node (lf 6241820741) (lf 1098983321835044876) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 666609714691473420) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 131952334995552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 819750794793762862) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 105015708942384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 738671705970737172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 30239724216359) (lf 837755296490422296) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442498) (lf 9150548933142830039098) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852630117) (lf 1062972120760156228) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 7453367401470543560740) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 91263492030502) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1134999473395925016) (lf 26940786663461) (lf 26940786663461)) (node (lf 7046995977) (lf 963875879816708160) (lf 7046995977) (lf 7046995977)) (node (lf 16577781959) (lf 1062972121565462608) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167521805) (lf 3441023) (lf 120952453562416) (lf 5167521805)) (node (lf 7315365901) (lf 1117024657037197336) (lf 7315365901) (lf 7315365901)) (node (lf 53331750412305) (lf 860268901815189512) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107217) (lf 891787497708060680) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670547) (lf 1116988376039227438) (lf 1062970465587003452) (lf 117108525670547)) (node (lf 134152365310100) (lf 9150368779262130241576) (lf 134152365310100) (lf 134152365310100)) (node (lf 1098999269653250196) (lf 105013293416468) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283577) (lf 7231889365801174908940) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319063) (lf 8855139796094808195088) (lf 1319063) (lf 1319063)) (node (lf 68723839311901) (lf 9150539919346505515054) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 1004410480989077554) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023615) (lf 7748515297854340235284) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 882798990016774186) (lf 11074117765)) (node (lf 31339370061833) (lf 1135007169977434136) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634058124478159274122) (lf 116554675683404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 134155384815720) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 1062960569982206000) (lf 9731956871)) (node (lf 3288719401) (lf 8855220867485170778140) (lf 3288719401) (lf 3288719401)) (node (lf 131955422773392) (lf 105012488110088) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 936823494652952584) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 1080966176089964602) (lf 1098986069003403332) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 7896071247040891846696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967255) (lf 1062954526426628132) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 7305739392490930634764) (lf 16980598971) (lf 16980598971))) (node (node (lf 6509830173) (lf 7084369458605781860368) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288176160) (lf 7822284278442500816950) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827035) (lf 1098983324787834936) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 765702099828031524) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 936842186350624810) (lf 13356032135)) (node (lf 3959808043) (lf 1135012667535654936) (lf 3959808043) (lf 3959808043)) (node (lf 59928820162573) (lf 954876377143345230) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399416036) (lf 6125057697579801018376) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059469) (lf 136350381572120) (lf 882806686598266936) (lf 114908697059469)) (node (lf 35737416572945) (lf 864776896805077020) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206032956583854226) (lf 1004410478438940684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 8707773004689676255240) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698111123) (lf 981897979403911246) (lf 1062970465587101788) (lf 14698111123)) (node (lf 12953526455) (lf 8855401018067335692328) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 1004410480452206634) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 882782499758440460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368227) (lf 927820694518611984) (lf 1368227) (lf 1368227)) (node (lf 125358554259650) (lf 864793388137316410) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990891) (lf 134155384815676) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 1098968476816900132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 97860561813552) (lf 1006739467)) (node (lf 7315267627) (lf 116554675683352) (lf 7315267627) (lf 7315267627)) (node (lf 114912858267791) (lf 1080981565830070358) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7674593206973476683784) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 837761900606865448) (lf 891820483057057852) (lf 10403094675)) (node (lf 133603213598867) (lf 8043744272225569259548) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704818709) (lf 860280997248581652) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 738667307924226060) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 138549404860512) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 7084387489496965791790) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 107764957872176) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 7231889370199221420052) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 56628540203047) (lf 963856087935844376) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1116994970223116346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564517) (lf 1004417079401119814) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8707755005684329529380) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p29546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12262e1848886830ec41a0434587620d121a3c3b1068d0e361d7838c870f0ebc1c34385875e0e1210cc1df043108560ef82148437077c10d427583c209d2270c3d909c1136e1ec84da8427077c10943fd87aa0ff229ac5c10a6914ce2e085328a631704298433f87620cfa1a1c3b106850c060f1830084ef078413b43ff87aa0ffa1fdc3d507f50fde1ea83f687f30f541fc443b87ae10ea21ec3d70879137e1ec84de8a5b1704296452f8b8214ba1e2c3ad07890f0e1d683c28afb16fc2be45798b7e15e22bbc5bf0aed15ee2df857aa45b0f5491651fd8c0e475226cc3d909b117a60f091fc802b17a400a5241839e47a28d0c5c1234146b61d891ac90e30114438523f8cf21aa2445c8810da11f9e42f888b0fcd0ae610982190c3a0ae291ec0c100e1200e4458802902f222c40b523b8cf21a9291cc83b110948de0e783c8a46b1f8c44252338c0a0f9a918c65b0cba17aa917c163232948b602f862307fd48ae0f1873f0e720c02914c0c9018a007a913cf93213e05bc79a522585aa0b5c4e652238e7a16ac3bc44dd87b21372910c3b30182465a90fc1dd007248342e680b0a43b058c05e81b88fe320d43f84a318e7e0e1a1f2c03b07c9283633a86730bd50d4e1a98a3114220d3c5064a3186b60d54591435386ba0d4c1ac8a30a3df18348f752158f161e4c3ba44dd8d8a13725e2cbc52429486e9048ae3071e2b5226ec10d09b92fde610839117ed46f63df91bd241617aa90cc3d70c9617aa00ac5db002a08621c4c3af0711485e01c805300e12f165e28357069a2caa5e2cb4706a22f1290aca3d143a0d2c52e52138206137a908d20b2419483e180801f04ce05841c5520d80a6086226cc5bf0b821362905c6210c3a1e92176c1db05d948261ca839b17cd481e14a829f1dfd481639f8388a407302c576839117d546f63df91bc878f1f041e3518987b21372403d189100d0e2e1d7838aa4030ebc39f838aa3ff05640c851fd8c96025413a42bb87660aea8fdc3ad039e0f0a8fcd1f91e4e3c7413f8f529e4f459c13d8f26a3f33c6c79582891e7143de14990f6a3ef0adc7b4c6810cfa17aa7aecf6923ee3d742258f72a3ef3da48fb84491ec147de2278f699ed63da42308f589f0f3e1c0a08e9898b71e4c3c48728989b313462d858518a544ee228844d227547d601691f38bf20f7241dc85910751f8e42c87e2a3e320f43f2c8270fc947be02380b0a25b188c89651ed8cde0eac16880b5055547ae06080eea3d31f041e443bf8f5a0e940e5839d077d479e33786530d3147963d783bca3c716e43db84b30b8d47860e883c8a3bf202c3ef51dd87aa170c2e083fea3b7050428081169017223440540f38ca6195462b40ed81e6068407642cb85960b844d951d9821a1382195c3a90655475e29b854114c5470e1d291c2a3ab00fc05851d3811610e28e2c5c10cd2007c0aa81b8855b0e943db91c5055a474641491cf9136201a8e6c85d0fd722543f5473b8e761ce42f5517f83a207ce06080f0816307740f940ad815a001c058421783be085a89ac08b087544b60ef917e9ecf431c22590b89eb73d9c89a8f5b22593d9e7b3844d08963dba7b3d15308ca3d9a1e5c3ad07953d6e229844b1eb50ab633781f70559121e2e180cd090d472e045843ca39316e40e591c30b8e471e418886390ca218a8e2c3a90696470e0e583c0a38300f407e801ea37f1cdc0a9837aa37b19cc3d251bb8b7e0ebc3a487a487c701141f14195818207440754193832606740ca51b98a0a03dc08c41eb8bea07aa447c15d003d1f563fc888f0fa946de0ea87f703d51cae39f87a48e4f1cac3c58726a36b07540f551b38ba617341fd51b1814e05f40c181b8911303940554873911221ca8d7c7570da51f463e888830da546b6386813b068546ae00d800707c546a60728072a34f17f4018850507b946962f285d107cd468e27a80f902314686386813b0a61467e3fd87e190ea1f828cec04107c5466e0d0819f05761e6c1a251998c8217ac00d8274a32f19e415d51958e7a15e203dc089014d01e603d800500f11aae1eb91948d4f1a9c3c686aaa32b192c04a843a81ff1d1c1c340fd81fe03f40dc51938a561c3a8c8c3d30c0a0f8a243c683090d463e1d982b88eff170c341848a8efb1df43c4877ea31b170c2435189913621da41fc88d107d211643d884490e30f4c8c447cd8f9a21c2407c7d1101d20361e9860d07c52006400888f1019462e4478800a313182428c83e6856b0ecc15a518787a60f8a06dc0db230b21843ecc87b0fb119a609a8139003d199633485cf0cc9460e09b8133003d0f261d683c8a30302d416680d8a2ff017c10c517d874a0efa8bdc06d00de007a8bcd1771e360a74824517785220a3c13c8f26a2eb3bfc7ee828b1f7d43de14b827d20c531265368c550a823122875d17521ee1194875517588a611348785173834206a40c84f4f9e9e3d4c231911e9e9f11942308f4ea2e31084883516f8f221e240ac8388a2db45b43468689214145b68518691224145a68b4916b894a12b424c8c34a2d33eac62984af13b13eae25184a7091e277a779c7910f1e396602b805b0371391602083e68057139c27b8faa804745a40158023004e3bca015d1691cb200ac7225169804a00a40178e46a2cf0a7c14a82891e354596144829505363efa8b1c1cb0779) (ReplayFast.packedGroup 6 0x48fc96e865b25be4a345f782ab0946309c5d6838f05824a22155cc5518722e5c60581cb0ce202ec12f838f0582492c8e882aaa5bf09cc046808901dd4b7624686a697df2ffc24b8beea5b7072c92552d9a5b227ac2538c54a5b3128c25789daa5af12b496acc59092231b2969c1c723da1ee48e788290781219e43381768fbb1edc0e487dca5a300d405352cf899e14c295fc683257d4b3615a81af068d4b2e3998760a5934b2458585a518a94b262ce859915d94b1e01b8072913304ec29945678b2a159a40ec81d11314b1632090a2a4ab1eb492a52c3a4520aea960c4cf02794afe06682baa57b05640c752bb8df60caa95cc4870bd2481a8dec15f03712fee39a873317f5219e3f78824829b053c39a814d02ed159e32982dd09661eb48f191f710c21e148de415182a2159a3e6c7cd10cd4ade10282b7056a1e6c0d78344a56b133c8d05207819a481a959c04107a54a061d79280a5631f5c00f52af835203c2956c03b07c14aae325918ca553187c1fe524583964912953c105003d3d9e7b390a8a54b3f2414d90769cff3b8c73682251cfd4a8e42a885ca5431fbc41847dd8cda02dc3ee529fa18e0a6c7eb529d841e0bec00f529b8d7e1c3a94cc7c723c14a5e0aa815722f54a5605291c4a4cb053c932529382aa055c00f529182ba06e2932c39924c947a60e891e8a51f2154425528d82b24802945c66521453cd679a8f2d08923cc2944c25f20794a1e22690aea50b1c143d25283885619c423952818e860e2493fc6bf0f4949f60e7927b8f8e0f2293cc1cf23fd49de3c682baa4eb01540395273a4e6118c22890a6a4e742ac22690baa4e31d1c1c5526f829e0e440bb526d873e1ebc8be526b8b3a1eb42e352698f2a0e2a933c14f24cb1cd41be52638c8209c2930c60907cd3c8e1478f22a4bf1f1c354525d910620aa8fbc7b723ee478a92dc04107c1229615a82bb0cfa09d244bc7ff1079210e39b842b0ad120fe8c1834481af167406b47d98e9215f206bc1bf09660b7404d91e3114a21840cc87d901ad1fc605b847508261a6a235cf0b1e4609e47994433807a02a217fc74302ba0bfc1c643f190661a620a6c7610fe2225a0a5c7ad037e16742e3885d1106210c3f5885b1092028432b925708da05dc0bd846b0eca1e1439887330e5e06640a5814d0a0a1b44440883f0fea1f2c21983f108e949660298216a4af1eb42cc865724ab47dc2e352538c0a0f7a924c15b0af5487631183fc914b06fc92448778e6a2294337825f10ee473c40f921d05551a763cd85328d2f1a743c18696a4a31ee48be524f8fb620c2926c0c1231d492e3dd917ca493478c8e68176a48f030490752458f7645f48e3d1c70b8d48ce04580aea44b115c796487f82ee47342e34833906621fa90ec19906f948462e3887d90c621f2907c679231d481e341918ea3ef1d84441885ca3eb08c47ed51f3891a171a8f3c1cf0795036e0e484ab013e036c2e347d7809e01440dc400380061f5a436c19b10d91f7606b86990fba21fa8f2c6770911476e053800f00e1472633b86a8a37b21e434c51b98cf20ada1bdc81f06f546de4418764a363077c8de519b83c6483a8ccc5fd236d460601e91b08573077c15c5163876647da89dc1df24213c9e1498f26978b00948ed42ad85c20ab2452c7ab23cd228e0f0919891430e948e4489f85a6489244ec5bf2439226e229913a912b11948fa48938536481a171c35317890b2e17182ca911b0e948f2487b879a47ca432c1a3233507ae0ea81ea90b300c48dc43c1874a0f02155c3ab055510ce1e7843290af071c8c045c78b72171a196c3a90659080e0eb820285530eac15442ef83b60bba41ac3a522c50ef61d283bc87770e941dd43b9874a0ee21eec3cd07b9132e1e884ca8ad316ec2b444738b7a11ca2b2c5bb0ac920ce41a8832903b20d440e47dd906a1f720cdc86503351fbe43287ee908f2194423484d90ca2132413c86510ad1f6e43287da8fff209c3ff4813904e204a001c8590005214642c8850810721ec041487990f621e2404c87b1011220e44a889290ab225442a4843912a210a410c8951041201644a880490d3226c43448499136212240fc89b103d21d643a88828feb22343fa47cb911a1f2a427c88d109d1e1e4508786913322943c3486f913a1e1a436c8a30f0d21ae44f878690d322643c345cb90d6172a433c8690b951fd643385ca8fe721bc2e547d790da172a0cdc7f503351f4e3f9819a81071f5c04140038fa6000a3e7c7cf00051f2e3e58002874f011428a83e686f70e9c1bd437d874e0df22b5c5bb0ad5159e2dd856688e316f423844758b7a11d2266c3d1099900ae27f802a87a70f4c919522f8b7e48ba90fc24b243d28c61d78a3087cb0f4c1f251958b7e465290bc24b242d0f1e1d683c6a41b077c9064e4587a6391290cc1e1243148161d79204a4270f6490951e38392478a8e1c7bb2385490e0e891eaa3a70f5c8e951d98d8a47628e5c3d72395469e1e691a6a36701548d951bf874e46fa89ac3d72269469602091a487c70f4c1f1519d87a646728cbc3b3232d03fe1d780fe856f0ecc15b42bd87660af2245c5c3091509be0f0826e84e70784139427183c209c22bac5bf0ae90f861e983e087cf0f4c1f343df87a60f7a21fc3d7087d10e61eb8438886f0f5c21b44858b861212241c5c30905)) (q (ReplayFast.packedGroup 6 0x442430884a924ae44847f885f30e5e1cc40f587ff0fe52a4e3288a1294930744433814b23d22924549865325dd2a4e0e888672532052c8f48aa3154129264f981bf02ce2ad41af81d110ce052c94c80c1028e022498292fd013247a45498a9f15421ecc2ce814d14920e843f58035007e19948f98b35046e3fc2549c9f303a2219c0a5929923d219940b392f10c52441416b90a28fcf022413a87e70bae173c3148a05a41a475459a49f3956a0d7c0e8886702964a640608147260a4bf48f489f30792022406081d1075a28145048aa1014a29bc332912f02b6060432a82d7152e160c8674a05811207441d68a93140a2dcc9764bfb86e60e5c962827496e719444fd4a938f1e1e2404480c1014a1994897930b02b605640c082750fce173c8ea8aa3166a18a45248a93072e161488f4b35a1a63bb411a900e93e72ad41af81d110ce052c94c80c1028e022498292fd23d20eb450f8a1b13e60294509866507921664328912f02b206045078397223d08e611c8fda956b07441e1486786d61f141e5414d873205320a5d299180215645b981c503a203040a38089260a4bf412e8099261e2fec0a582750bae173c32091d5156a0e8459a92c910cd2ad65878ab525930b5c8488fdd21a60d7c11e920d1d4d052e5fd930f253215645b981c503a203040a3930525fa47a41e1835f259202240a58b0f156a4bb616b91f3815e199401a803f1fba3a9c11e90d282971eb4044809907421fac0108035007e0104332917f1fe244248908ec7091a075430083cd047a052c5a747eb802a07441e481e101820eb4897814902ba05dc00f87eb00a621748f9917e97f74c3c94c855916e607140e880c1028e022498292fd23d20eb405291fb0cca0f241af87890f1e44bc985815b02b206048bf8bfb04ea12342e791d526224bb4989c585189d4c462cc9257219e0a34806530fa53215645b986530cae3162600c1d106920f0a433cb0f18021674933814f10cd4c3698682410466403a986cfdd0476434a59ac7ad166a2ad45b7859d0ca60532953d2a7261a3f8c11a908ea61b090c11e8fcea54f3a6475a82371cc944be00a878f0f123bcc0dc8219254e44ba985c01503c2014c906801f0bae055413a92a703712dce0e88b7326130d7c1e15307a306007c1798342a60b0aec981c78d0791321e17b838896e7051c97e80c103a20f243c682bb16e645fc1d6878f006a00540f0808900a6007c083912d0f8a1e2c8f485590a8214b46434b73a5fa07441e487c524f6051c8f48b72a60319a42994b7381ca15645b98c9705ae18ac0348ea4a38302240f091c0a5ff022405752fd83a24bf2579c4ad092e2bca0a3c1d1028e4bf61b483c2a5f7156c54e52f986aa04bc37b832c828f07440a383c2a5e74bcc14e82971fb54bce79b82911e194b9e9738f2905223c02973c29d052e3f3a970cf45051e3f92640d00f21a60a3c7ba40f381e6324c32b8c52832b314c9798b4a828f051c0ca91e10f8a1f1c060878d0576074497391e919014a9e0f08267254e0e22640c35f241a175c2e6805300ee001c01b82750cc24b84640855b16d6324464a8b0b05ae194c1d090a29903280c54d8a9d1532189c1d0865322412a266408a9b0a862a22640c5450ab6320297bc5550a922a0a0a8c73302a14bae2ab8555140d45562ab9154a583194c3b24535827614d2921c585141147fe3999254a2ab155429e8a8ca25f175c13a4f4f9eba226c897846522a9042e2ac8c48820f042c08381b8960f16642cd8583160d227655186551541051e0a38195018247843c682bb00a61f1c3c787890f160744973924323d20eb41e1835f241a44b42eb889d1e9e29148ff92ea9e9f16cc7a7489d913a05940dc8389020a04f490fc4cf0a5922762f48275002e024444e92c10af93d3e06082bb241a17642eb912d002a014c90f8f4ea5eb4bd42cc859d13f54bd6537859b1411487e0608267243e06e41c48105060a0c1c8cd803b0a3d487e0b2843d149547fe0ac8a449e9f17a4525c48b096d2916093818a828f47843e391e90cca490c0ca87c501821e3415d878f0f121e9c0e892e700c212341d68f4f23f60d241af921f241a175c8ff857f0b5e056c0c581b902220c140968389028e1f9c3328a4b112629141cb8aa1143e4bce31492f185ae434a522c54b1489292e3328a4b15462a84977c65514dd2a8e32b865314d5292e7a98ff1051e428a3f3ca9f143a2a8c525865305ae0e5c8514147838a171c3f38146a5db31645f58a6d18ba194c39a8397038a49528ffc19123fe4bae0ab82749e9f065495691e10f8e47a433287c50b6e155497585931e9e155c882ca0707422a8a7a7cf4f2209164e2cc859b0b262bf2975cc410a9a29b2974c007001e01da5fcc7350e662fe2973d18f056a1e3434083cb06d20d7c90652e586d21e341e5528b83a21d2c1d0927b1922194c94552e3800a003c05752e182b2062a96fc3af02b206e296ac15907154aae3c486a898db2a8c2c28a9493d709cc33d92aa93c74b5464846718ce232444f7849f18d919c633884b3094231a2338c9eb093a278a155c6710555492e34180cd09110aae155924aa5bb0a0c69552d99fa23cac141903ca57704c495d524b98b212b462a51d181122fba338c2ab0ce12fbe32082728ce3128c2528c90855712343df91c925b249040e687bf091a) (ReplayFast.packedGroup 6 0xebc1d88e3d0d760c1c1808db90012004411091b50ffa1f8c08b813f00e632fa882c545099538ce00b8009015538ae00780aa9a2f00d49624cb9980232e46638d0316e609e467f4cb999724c8460081e51a2e13fc7158a93006608848d491b49c5703d49924d178d920d241904cb9a64200cc600932f1a8e38ac65c8ce9198e3354711830719ed32e60198d471a2e38cc88291af1c46107465c51af860e10746615105883a32aa719cd1701ca38cc20a8db09c6700cc6a383071c4e38f4711ce232369345e20e8c9f01ca105468b4e2b9526087c6698a93043e2dcc6a882811af5388e35784f501f21fdc3fe87fb109e1f8c43a84cb022e151c3684e2189ea1abc8d74c01a65e4bec2ef8c0119ba370c7018e0985023572600c305152600cc60088870ffe46d410f82211aed300618292fb0d5a0c346a38e0919d233dc66a84f11801382618292fb0bbe0c347118e091c0638f471087191aad388671087191b4528861a7835b144138867158e211b7138ae38c8d769c432a4c1db82a72209380e1d783b31c0538266a3830d1c564bec35686d100c200f420a84031c4249d47044e2b89fa139c7154e23807a4bec3568101061a351c998933309c638cc2788503266a388a719d33309c600f471584ed1c664cd60c4812aa6671b4471e5331860a079454981f507620eb46dc825706a54cbe20d93209c43330c0728e20a64333745b99320a65b4c84995c3af07661904701532985860b645c7532785a20b9451151898d72462213bc5df04ed4c9607c83af0762351c18086bb1c554bbe2eb8666996b0ebc1d883b304e24bbc1374c9b8bae197a549ca93193632d2991c32125f60c62990cd5d0502370a98fc5cd263b175c33152fb875e0ec46f8c1010601378631f9134996b32d46f08df09c07022413b4de1a5f6100c7014cb5a5f6106c2078de099372a4c64d83b30762173410d805325f632d298dc6370fe932d665a8411084e380a65accb5081e32fa085d311188e042c5325319a622299498bc559188d4c56536930ba6162f2a988c521189214fc2a38a68a61f175c21d530b869a0d546055309800a461a64dca931936461a982c0f719c248d45e253038ab231ea670c5f119c144be2a08c889ac317fc8da4d378f220ec43cf83ad1a6d262e4c5834f131934de1b886eb0e41281607b8a0499374bec1d783b107660014003803b008e010410d85d704ee326c8978d61050634da897c3af076609dc2088ca305063292670c6b1225d326e6778ce10826326a97dc3b107664bc6311805f04354bbe2eb800f04354bb631f91caa59318141f152c580e6003c054528b88ee1aaa93fc0450a2a0f82933c04507c1493e2b691caa3e701541fe51e58c120f7a8d4c7fd233f1f8c8bf51998c12223a8bfc143022d454602a91a8a25f1c5428086d09a9f18246a7510587620ecc1d690cf96ea0d545114ef38d721bd26a7c5131c8935262a384ca9a8f0ebc1d8810d0d8a0c026a2c63f0cbd300638c86d0978730ac1aa8bc297ff0d341608a2e97f7273c1618b9096e70ebc1d98a0e9663011c551c60d07cd2a4e6a38d4915262a8413d8d4495430ebc1d992629527352414a8d4e9493045c91a86d0941f02241374a05822e467c0f549f3805e045c8cf91b4920f1e443cf872892071acc07d84ca918f1e443cf8724918721d43fd488f8076461a423c60907c9206e35886d0902b1ae490948058f221e7c39047eb87620ecc3f3c05304251f5625a91e48e6307840ef82b68e5f1f0c35246ed8d8649fa36dc609233911b636d86ed1ed10df6320865e85471e2c3cd86a485431f548da4195817a02fc00f414ba49e0f020a3c583085612448a840218742097c933401583a2030400a9303231d005600a814b253247a40794015802a052c94c92fd16d247a40a381d110ce4a640a580150182022498281f525fa097404c83ad1922324c54c8ab506be2f6497c8815100a00841e48665032a0e844638b08832b0a84151823722410086044825d013209d45fe88c3072e0a8411b82a2802b1fac55a835f02960744060814701124c1497e8867075a00545b582d707924a2c5fd8b0b118e2ffa00ac1d10182051c044930525fa1f9c3f587ab156a0d7c0a5929903ea02648f483ad0792223c4818907164e4be440d88150fde211c4108883002a45fc246866506fa27cc10c85cd0c224754502912f004202940ca8ab10b4a0e843b0846d0eca3fc4890872f0e6217cc3fa9198940b05240ac816515622d8c0dd83a10b2205da4f9c78f000a016c96f80ae86fb097413a8b310bae1cd41cb821906fa05247794015802a02240f0803500a64834897801f0bae057413a488f83a20f2497e80c1028e02249828ab506be00540f083ad0c52230c13a89f3006a014c447912e93e74a643f38ab523d219943148eed166a0c3c0a08fae9187175c2e7864114091fae0a581d110ce47a497d8c948fcf052c8f48a9d03a24c243f581d110ce4a64060814701124c1497e91e9118627cc13a86410fcd27ce0a581d10182051c044930525fa0eb41e48a03118f02940ac912e91871fac0a581d110ce2a6c31482d7074242823f5c14b25fa28620a5c1d110ce4a64060814701124c1497e809923d2052c55a835f13e606fc5248a1f1436231c46187ad0b3a2a4c0a68a0f07421fac0028021007e010410c8a130cca))) (q (q (ReplayFast.packedGroup 6 0x1c2e783e698c735ac2258e1294f31e843c7848d0d4629e45488a6909262a62548c491093a29aa53cc5c314e629de53084a914e91e0e3c185c689df16fc2e18d2f1c2613bc54b8a79085629ba277cd2f1c2606cc3b98a710f1e1e742e184ef14031c84500842b147f29cc29f8a76940316fc5488a710f1e1e743908c6289df29c43c7879d0e424c420d9c4ef1c5e16fc51f8a01036606940d68313031d13be6b68d211c7e38bc2df8a3f1402049c26d8dd71c521d642778a849adb38bc2df8a3f140206940d68111031d31ee2e085bf0b860fdc1fc85d7001e10fa636ca9118c714fc54a4a3f836638bc3cb878f034a06b43bc8313031e28fa08bc117148f48d436941b38f1e06cc52387970ef129f61a1834505ea295e10685ea948f38bc5238a57153a16345344a578b0a160c5374a479c5e16fc5488a970b32299a0d9ce2f0b7e06cc51f8a019402291c548859d152d291e2c38591153928fe2df86f10dba136471484e514fa29fc2c389fc836736ec717879703661e3c0d281ad0f3a16fc6eb83cb0322063c093830d09b60d0c1c48e29147e1dec9768e1309ca157c53e4a3f8b7e28fc52b8a4707262a5a51fc5bf147e2a7452c8a390b160d3c53f86eb153528fe2c2858114be28fc542834f0dd631b2630c5c10b7e31ec2e18c61188e474c6b64a87950e12b46314dab9b4e1a926cecd9d1b4f06dc0d28605111e46740754d9d8f421e3c3524d6b8b7e170c8e98d2f19e2119471d4c638b861704631849718fd2a1e2e085c318c2126463f4a718b86170453885bf150e29946d38d9d085633c471d8e1305161aac6b54d9d8b86170453885bf150e34bc6ce4da78b86170453885bf150e474c6ceca651adb10ac7094d698b8216fc35686af19d6359608184e09abb327467844db8b8216fc26d4d498d721362699c18b0b61136e08184da9a5f16fc2e18d0f8c7e10da64ec5c10b86107c2028c9d19c6342e02a83f89a131d240b2838a99ff0e7c1cc8a4099ef49cc79a4cf39dea3e3c2268f8a99df077c0ee825299b3017c90e4a019402490c5014cd58f861ca2395c7bf0e55333e07b86b1022e21468ef82ee84071f8c4288cd4809b01341014ccb90a2204265dc4c30afe15d42af8451187932e63208666993319043314bf78c7e10ea5faca630ab230fa5e2c64b08792ede1218fde970316bc0ad85b6965f16bc2db815b0af92c2e3f28bc480c7018c08b47f98fca045a3fbc6ef0eed14d6049809507150e8e386853483f3173c2e6847707f6003c21d416d802e02ba05cd18b0ff1020e5ff84f3010607e418f80b90746336205cc16d0c0200cc27180b91a162cbc07b87fd0fc604640b3841d082a32bc5c08dca817300cc30080b90ffa1f8c0b687f70836347a3fbc4e301ee046408b816702e61fdc20e8415176d1fde37581b10f3e142429883af075a156c2a28bf682db05b46cd41fd8ab62c2a0fdc2ef10b20e6436941f981062ffc2798cdd1a1e00bc6e181f9017217ec0fe8df483f3370c6ce8d0f01ee00bc27187f70ffa213c3f18119022e05cc6f6831f01ee138c2848de90d664412001c1d703f207ec0014bb7997638645c0c0e51a2d1f4e07d86b30999020e04187d31b852cbe54991b5043e35ea3e9c41b1ba9020e0418cdd083633ba1d1c2810536333c5508cf281072ffc2798083074510be5b98d5c874707f414d8df483fb4cac7044083862e020c0b6c28116e63552041c08309fe0a045b98cfe82d718fc33340b9952646d410f82810171020e3008033152632e41408083236a087c05ccb731aa1020e07b83cd1526075c1d183b107660eb43fb87fd0fc620ec08c811707ba05b40b58b2f07222efc5c5832705d607fc0fe87f50f9618c421780b91c06020c64c87d2965f2a4c1d783b107662edc5c081f7165e0db42ad8bf499732a4c1d783b316e633fc1ba8b81054e340a409c03522a11fce17788130fe52ffe699841b1a7513ce2798bff199634bc5b98cb899d320ec8d34cd59a92045a663c167015d32e6693827b1a552ffe5ff83091972351c54981d7060633dc6638da71a1236cc66a8da3079a141435780f916e638846ab8881110a18dc42787f51076132c3088619234e14846d5845708960fdc6d884771b59331e67b8bff061232e46a38cc719ba370c5b991a91ab9331e6748cc71a162dcc67f827b1a0533a66748d6901f214140188d6519b135a65b98d691ab20a546a84d699ad209fc6bd4d6981f214140188d659c42467c4424ce999d237345b98d8904f6359267bc30b19ee37745b98e2297ff0c2c720917f17fe33cc6ec8b731ada09ec6c84bff99722a843648d47075e1e443cf83ad06120c0c5ff8cff1aca355c6ac8031235e468c3918d690e2e48228d7c6af0a0a1f8c44286d10e2e35a25ffcbff1b4609ec6bb4bffa35e35ec54982a70d921e441d8879f07660eb43918dd50e2e2e445ff8b7aa35f1b241d787910f3e0eb413d8d031b1200c428286af01f21c8c6c7871724121b4491a8118a35309ec6bf4cb9997217f42fb917f9bea37e65508d7f1b8609ec6ae4cb989e632e42fc8df91c8339045508ddd1c47365413d8d709bf317cc1858d3a997334cc1858df889e713cc30085fb19ba4cb46fa4c0189d645fa279d32118024cbc65c8d471526347c71384f31c46087c6c74e238066388a279cd471c4e13cc07c80331526) (ReplayFast.packedGroup 6 0x6cc3cb878f0cb20f3c4518ced01020fbc8fe831506120c3c10e87791c6a36846db86650cce17c435887170d0e18c43e6862e91470c543cb878f0ef2196422481b30f3a16fc1878723036e337c66d8cf919ae29c43ac871719d6157c64741b78c0e199c32081b72566369c338c1270159196669781b30f2e1e3c3ce85bf1c22372418a830f0ef2385c3918daf0eb21c5c64a8583191d158e07d86b30fe50f9e13d8d96836f06b43cb838b03661e3c3ce8d5f1bde371418a8309061e37ec39187791b3e36a43ac83750e2e300a016c02d1a5e06dc451802d101a0a2c68041b791461964016880d036e0a2c69441b78366228c01685bf0b8606dc53c8439086e003c2eb91dd0ac506de0d9878f0f3a30cc1f385150e4206dc71a8467188a255a0dbcc3307ce02640d98c450f3a30cc3c787210f2e14543ba860d03661e8435281b7034a170c338888f197519c60db81a50b8603bc3388e1b1b0e1d543458c96988b0c3c3564c338a320f9a451c1b3005a31ec2078e068cb300b44068659053a0a0c6b746599a5e00b6451828f005a19644518c33053a364a619cb0503660a3c20d8d80954712dc6f348a3805a19640d98c331146350c021841b1bee145455148a3988a1b24016865909b6228c69682931a61228e3cb81ad0f3a010c30380b106120e2436388a318c60a4c1438d5298c735f413e8d5a91471e840db864104e2228c10482ba989312dc7064c45805a19646198c4514f22c146318dfa988b350c18a8e4298670a5c14f8d7c986317d42f985f11a6a0c546fd4aff9c5a1c5c6da488b8c8209d226dc50b09b519660168d150cb2222c68884050365222e54a888a95eb144c6784a958f421e3c2e18daa91173464223846f0b82170c6198c350a46346c29b85071861196668986591a22222c69186050b82170c98483f891170a7426c8cfa8cb3344c44581b2886310c432c488b8b82170c20f83f900aa3282218c68b1a0900b604c81a5035a00b42188d1d1a2a06344454a018b82170c30a861319fa48b4689488b88a234940d9878f0f3a1c8438a888b0ac32bb42c38c54886300b42638561086211446dd49578b823122445c5bf189d10c6263802d086215842288a7103661c542df8e2d0abe312c2e085bf0a7e3112356c7150e3637022b0c1b3084e103c65b8d9d1bf910c6263802d03661e3c3ce872114f237946fd87151116352c21885c10b7e31f46448541152910c630a81d70e2a13e42f883cf0abe37ac26484310d5a1582445c5c10b8648b42b1c40f1bc515863fa888a89ef158c2b0886c89df00dc12684ed80a601da218c5c10b8610c46348c650a822802264c5c10b7e3592263c1b3084e32f46ce840f1c010f4e02283d287df07540ed8d3906123682040c5c10b8618543098d4d245a3802016c4ef15ea21c427684f71bde113401681b30be635247128081079e17042df85c3198230ec61e8c3112ae0f7426384c9086220dc3e587f500920fbc57f4cc19a92139c7124cbb81d612f227bc4ed197613dc2288099198132ee2288d4901321e5c0d281ad0b7e37ac2af8cbb1896165c0c88ae889db352404c8e0f1c22379423184ed198306940d685bf187a30fc2c3819115cd2bd66a48099034a06b42df8d1d1a2a063468d855f1982139457a4cc19a2a34746a48d1b0abe11443cb8cbb0b7e165c62544ef89de34341498d0495ff18448ee8e0094f3106c0d944ef8366146428880990b8206940d685bf0322106c6f58de51bde37142af817515fe1bac53c44c58b7e1dcc2d941b39ada131427781b30a3234840a09199198133c66a781a5035a16fc4388d32898b13bc2628df319e221c46904cf189de13146f98609036605041f28cc098c31abc52391a289df35b46d985bf0b8613bc70e8c6119e2474c7098db11c76113c7178dad1b86330407284b89b63170c6d985bf18c233c48e98e130c0a4acc4478cc11b96370c7174c6183663184709845308a238ec7178b050c0a34844478141198131862df85c307ce34bc21b8e3b0b9e119c4478e2f1b863302277cdb318c233c4223845f09dd31866d981b30f1e17043ce85bf0b86474c7098445088638ec71792b30a0e370c3908db11c5233042158d9d1c0a148c630855918c936ae25c8dab096d372e0d98db10282157c6908a711c51370e0d98515028234826d9cdbb036617046d94dbb8f1e17043ce8721189113be2778e129b67151c98b4db183661e3c2e0879d0b7e1c846d8912f18f936c62e085bf0a8e4c0a6d6c7970f1e16fc3bb85ae9b3b17042e18d0a8fa31f4441c4d6d9be6131626284031c0935ae2e692ee98db18148ce4c638ee616fc28b85ae960b18141d34a798b7e2c0c29f8b0494e3143c26d4a3f8b8216fc2e18439086e005c2ef84e08ff31fe441e480d8b7e170c04a864b087d13be6978e3a898b17042e1841d07f2015466041b394e206cc29e8a68836716fc0d984c50e9616bc53884ef1a5e384c40686eb0b7e28042158c6c9403170c51f480d94e21e3c3ce85c3140113be26286571c751366023880c898b170c2778e3b14f238742628c631be612dc6ce84b8898b13142778a710f2e1e3c53787770dc64c42262c4ef036629c43cb878f0b7e16bc6b58a6714c6131471484d90d721dda6b5c5bf0b5e38ec3cb878f18c637cc1f38e1308a633c46a7877687cf16fc2e18439086e)) (q (ReplayFast.packedGroup 6 0xb5460491e113b133b62e785cd08ae117c2228eb920563d1c68c91008fcb222434887950f1a182c3bb830f0c1a173c6768cfb0456090c149827b0606344468e827b0b9e17346718f271d2a41ac3f2925908821a0c89a907299db183420b91089113341414a8d050d161e543c6860b0eee0a5c13f8d230456090c676902d1cfa3c5480b803901122222676cce30ac647e46768e869a472d3432b8b709a4311e489a4d19a4b21a0c89a4d058f2a1e3430587770b9e3414149827b19f60b5c11582430606344468c8d1d9e321d6c80c4d1984f6338c2b18f2719da3a5267dc78d1a3233ec68dc3031a2133ee3ca878d1a02056467d4d199a2a2dc41cb8b329a2b0b6c680923716920e5c5964d05a2361834884841f080a34147634d1380aa0fea688c7950f1a0e240ce8159079220f41698c2d07422b8241ecb71073a2d123f2cf8520f641ac82691a70d6203dc41b883d10161f94177839510b1343635880f705dd341e683829505263c3a683cf03052e3fc2682d11108fa46ca671c5cf0b9a338a559cb7107422aca680c2db05ba33f41e481d113620e844ca4cfd96920e845544cfb86060e2267cc1cd01d533c607b85ca99db039490b4ceb8562069261ac7950a6a0e1c1c4827302ca1a0c61a4ce38562085c00782728fe3024413945638ac60a5413d90768ac7446c13f905e896312c43f843d187a2158a66dc7952555335e0f1929c99a316148ff4a05805e2812640d2f3190133363d592c08fbb12843ee4877872e21da664c7eb227532361618c8c998300bc8da472b875e1caa65ec2e525a532ee05d92829087054c42140d78742035a538c13714e122560de926c906b06fc9354815879a2252088c7bb106900b6088802c8a23144440a47d581861f52650c28d04f2418264ec19d035203ba64ac28d04f2417a647c40b082e3fd2646c2bf1159322602092328c2713d43094c7da54e08cc1208e7087ff17542e985cd006a015405780ab07fe038c06e91c498f7229413748998e1a2262630c5a918c1319637b832a98c70224042918e98c3133c2bc4c4f802e00240738187015115e60ad8578989b1e6c3ca86c71419311602e83f8986b190c21f4c338c360fea618c0590371274e7d589d313ae126c61a49d3895e125c4e94c01980212bc25684a313b1300660089e9094a275a600c4b1094e314a538c20b0689280611f8239848a08e2238c0b7093e11c24b8c97118f2154454e49718a92155c542495d839a02fc0dc495b9402256c4b8841312b9256e500895b1d9e102c7694a01940229c257fc24f00f128064b88a0112b929c64ad8eca940325c4212912692bb257489949718832107c203914492bb1094206912892b7256c77184051db1256e20b84011db5255e5498223043e329a46ac5c3018606e2469c1df07aa188c39d48c391a623542f548a38e224c62450c9710a8225ea439c64b012a16ac21e47f18cda02dc418882f0fb6213443c87f101b1203635482550cea086a3e6c67b0bd515c63dd88a08127024c2b8843c8eb7022413a46d18f7a1c82366c5bf23791ab61c481a7067d196637587268c7306f49374635869e0d3454d462f888a11bc61b4613805e31822e5c6b105d915862c28a6e8a2b014c03944db849e01da264c6091c89131601c8076886303e460043ef89ea1b421f3cb69092e2d4a0ecc8c3236906de2ef85d10ccd069604482728103357466f402d805a00fc04081b30f1e06940d6879d0b7e136c0c481b71a5e2c142628309061e16c42d980af18621c8c90283cb09c61d2c00780890d5a486c6ef8dcf1ab6372435786d507a2076431c88810fea184430991dd1b8d06de040802d03121e5c3c785bf0b6216cc28b8776805b020401681b319920fbc18a8cf9036606dc67184db19d61e3c2e0879d0e421c5429184e918e506de1f38cf5036610c42e185c1245a33342f784db19d60f446b484e9036e220426487150d9913263ab8cda836f18540eb85ef0fea06dc31a8cd1101a33921f7c515193a337a1f3cd5d160a337a0dbc1d90bde4c6a040c7970f1e02043bd81b701020fbc1f34431862a33e21f7c31507de390c71a875b1bbd0fbe1f787550eb2376a1f7ce310eae374a1f3c1b701021e843c786a503661e742df8315061e1c8c1f783e71b2e35e438b8c95191e160c62e43e7834a1e3c1e583e70d16390c6de871705b630ba1f3c3ef0b7e32341f38c9287df38c46c68e351b6e1a2c38b8c9687cf160c62641b7810200b40d987970f1e17042df85c3199228046918d1d0bde06dc69287750eaa474c68a83cf0c6a113c4ad895d18a2157c68d91d91a0e1ac42e58873086106de040802d1992347469185c30b7e474c68a844f0f2e1e3c0d281ad0622063c686877b07961d6c606839b15dd020601681a5035a0204664803f031e343405780891a0209ec68240818f2e1e3c04083ef062a1de40db81b30f1e1e746978dc91c2e1d6418787231b5e1c5c62e41b7810206cc3cb878f034a06b43ce8309061e0e241e58723036e336c0c88cf919ae1c5c90141b78f1e1e7418787230f2e1de41f780810c0e06cc0db86670bbe190426485611bbe0f9c6b945618b7e140c2b0871715fe36942af875918a115862df8c4f0ac2049c62043ef810206cc3cb878f035a1e746e9831506120c3c3bc8e3507121c8c6db871717d60e5c62e40818c0e) (ReplayFast.packedGroup 6 0xd7452d4dad80b608626c3cd871d6a08ac73d4d87848608a48134b2994362d141a68b289afb403c6c38e7294f7150c2a78a7a9ae735cc6be46ad8d5a03ba5cacc0905822e526d5c08b015536a601d80729adb3ff4787844d20052d6650d8b590a9a2da244fcd6d05ba0b1416b89a28ea71d4c44f82db05ba26926d2c0c50155368680382971e151e1e3c38423082a39a23c3c7871ff1356e6ad82db058a0b5c5894d9f96d2155c50d4b419682400c7fe84492019356e6ad8b4505822c726cbc05f042d364e72f822b1ce136366088497184934e602d8d389b0f107c7fe4d798ca619545a84ce99af233a413f8fcb08263f1a6becfcd04fa3c3a61ac0c5186935e6739827f1cc135ce14b827f1df92786803827f1f91126e24d89e1091e276224dc2d9093630426b7cd6f0a972a642a58a809adf15642a98c749adb35b44d682bf137135b616182d5163935a62ab92f69acb30941608baa9abb4ca44e682c11371356e16982bf171d1d4e3a9889f13591a366ad86910d1a3eba6adcfa90d163e9a6a9c0c10d0635360e68d4b896e03c26a4c4bb12b5350e3c6879b0e51350697482729a7b1bdc097886c9a730cd410c4d119a721a346884d39a01e1a448034d319a6239a42018e6a9a63104420e8ff49a3711f402f83fa99d3403c6748e729a231a2c8024ceb800e33aa680c78d0f3633ee374872499d3104c7ff4c3581120ad23a7c1af01d51ab6061868487ff07441e543538f1a1e6c39041f183e20ffc1a982951fde09fc14a82970f1a0f142e787950f36182c3bb872321ca3d44830875b011209cc158902f044e1d3c61a81ef1a620d3c59482f10d5930d60f78b448e9f0a5414b8f51078a1a3416d82dd0ca61d3c88c89d101ca09621a9c3530c160a547f74353852a0d4a5a0cb411ff6113c7fb4b41889611848004787883a39b21a9c3531fdd1d4e16c82d516891d3e16d82dd0ca60b5c4d891e116911c4e20e8e6686a718342e7830f052e0a5413f8f512246441c7cd90610eb60c0c1b990d9186a1ac407b911505de112c1a9447982b20e221ffc1f122422d0423c900f03de43f41db879b0f1a1c8c8b08e371c720f143ca87770b9e19ac149827b1eea41e40448ce304e640e4341822716762d245a38b450ea61d3c3898b390f0e124c1ff4b418c16403a23cc1f108f207bc8074ab3883a3ff2349c0c1056911e63ca878d0eee07c489085d30b9e09ec23c8d0720263f34044875b19c609cc7de868305661a4c688837f05ee2acc41e82d316812ace13d8fcd1a0e022491b801525a239cc1148ab296831e8c3d08b45113e08a4739803501c64ac2349c27b1f9a341c04487a30f2a1e843c682db05ba0b5c680923702b22ce435589a516922cec1c49003014a07343ac842b037240345a086690afa16a426e447984f60a4c2e78cfb1eea41e416b8d1b0eb50ffe43c869286a733a440841f18b9e0ffc0f8868b052a09fc1a9860b1a0e3f847e18089048209cc158825308f134567f680e51ccd0d4e0f883ff04fe0a5434585cf0f2a1e343cd87770e460d4c6838ff31fc23f0c0448717048209cc5b782b104a50d4e0f7879b0f1a1c8c34583c506a60904347cb4516de0d6c50d435384fe0a54345904f19c640941158d2283e31e341ff83c50b9e07c4304860b1ffa3fc46838fe504f609041db8fcd011209cc1588253168a1a4416e9007083e26940728e7283e31e341ff83c50f361c8c0f88ff11fca404c13d8241076e1c5c7e68b471856094c1588d3283e307bc69c827b0f2a1e343bb83c503e220f4120868f19c6415a0f8c60d0f361e3439187950eee0f142e987a30f420b6c16e82c505ae345468089a516262d1c0ac92d5039a03041c48267037204140f882f1003e01441a990f1083e3ada69cc79b0f1a1c8c1e2912521ce1c5c12081ef1a6134ce16d82c5172134c65b782db168d2c8e15886848d1f08ac120902887ff173c3d1868f16461a2c14a827f1a62341c7e1808904e61a0c15886ab04aa3fac68283ff1fda18bc7f44d3183de1a3a696c0c11a5307340784c8f991e3fdc2298f04991f11942258f0896471a3c2e787a3164618243058ff11a0e09ec7e6808904e61a0c15882551a0a0ffc647900696471a3c2e985cf0f2a1e840f78ff11a0e183c13d80411f9a1d6c0448b23015602bc12a80dd22f6038c0ac92df1a4b04141c44d1d811202aa675c00f00e52c8e3ca804119d61f9240ec19d035203aa3f2c38b25aa0584057468f8fca1a3c345847904560a5413f8fb719c63f0a23cc5cf0f2a1e346918b4d0eee341c14a827f0c123f9c7e1844b08ae1d6c7f584791fd91a3e3f285cf0f2a1e347f88b23103a1a445a68d0704f61a3c7e68777011218241398ffd0d061104355900296473fc41158fbd19c609ec7e6481d8fca401c7f887950f1a341c13d8fcd01121a3c3bb86091ffa341420f8e728d1f1f9468385cf1fe209ec7e6875b0d1e20741838d10903b1e543c68d0102b20c1c1c4468f8fca3fc413d8fcd0b9e341c044827305661d6c6a08d3d0692174c3ca87a10f1a19ac3079013008202bc055923702b2073441e838925be0b6c34782e7066219a45a48b23167e1d3c37d881d257534667398d0581ca33b601a80aa88f31e5423c8535087522260e6818a8fcb1e543c6860d0c161ddc44486910fca348c11582431a0a0a546764d0585a6)))) (q (q (q (ReplayFast.packedGroup 6 0x19e46b981f113660b0455289ba936737a46b981f113662a944e74de9817219e44d98d730ab62c82365c7a90d9637a26b9c0b903e226cc33c82d90586288c552855b172134068bb8d7296432624160898c954b0db468049b58b5649224d9c9ef03e302e433c81f1092b12544da82d3057e26ca4dac49513460b044d2449585aa0b641618b1283e302e433c807924fa26a455281f1057e26244cb89bb00d218b44da80ad014239520f8c0b90cf249f405684950fee07c224ad27d0cee19e432e869f09292c5617891ac954b02e44d4867905860b54505855b163d26c683a841f20cd265609d834683e307c416a82bf136a265c55289bc83e307c44d889a7132a2a9632b83a101423d4a4d8c2c3162a2a9404f865707423d4a4d4c6e91c2512560f884951352269c4ca83a101423d2c24889aa892b0b0c58b8b15154a125404f83a11e9507c659082c3136102e670280b903e21e3470d83ff002a0da470eca2d057e286a70dc78d13220b547088a1a9c0b02e40f8878d1c3638447024e1b87fe00541b48e1985ae0b145054e0585ae0b744c34b6f986a229205ccb6f03e238143c680b91c1f383c7088b68817307c405c89ef86d21e341e240b996de02e430181f11c2638142ac89ee96df02e430181f11c2638143c68b6f1c220b5c6da4e138f1a1e6c1b5872296df38140f8878d16de38461b483c496df15645b74e0f85aa27a26dac2dd13552dbe16b8db493df2dbc16a89ee9c1327a41618baa9c0f1e346714e05817207c48f486649c070b1416e89ba9bdb0b7416289b69bd7490433241f18172180c3c6879b0e4207c46b280b90c061e343cd872103e233ea5eec35b069a2f726ecc5ad0ef1374e1b08320826b04d426f41f185b602e4301878d0f3607c43908ded14b107c605c81f105b6155c6924dc7a0da10148334db1840a0d841294a7585e24812502c2f1240a27260d383468c3304bc632449b8b3631621f5c7bb238e04420f8c60306a505ee2ab8b8c817317543c6817b0936338c05c85d51b6102e62e689c90baa126c0bd8dc70d06344c060806f00da02e40f88279052208742e985cf0f461e8407280e30c3202243ad91c122f6057408381b9020a19a41488dd314ea2a2c1f5914d228e43747d2914b140a105c27a912b0c12453a6e9c2db14a2295424c83eb228d186683c861920e1371e2ea817b093602e43c682a119c70da41ff42a185420b1416d8a228543296c1608a2c80d70a8403549c98baa05ec0f881e519c6272412a4d659532155454f4d258aaa29724e4c29104f22722346c03307b902e62e680b90d0617540f8817b09360a4413c828f0d1a35946898d251bb23dd2692c24d0d2603042ea85d30b9e1e8c3ca87a101c602243ad917b02ba34940dc4d6583ca09544e4c2b1139133ee2ab855b192102e634685d502f60da405c85571ac9338e2ea81f1051e09e414881e5093605ec2e785cd04aa27240d280ed1a36371a4e4c5cd1d2a41e420989c920e2346c83b468d817217540f882790522079424d817b0b9a155c346878d0baa126c1ff8d648d1b1a0c12d8d1304a60ac48bb907920e2039430cc40b20ed02e667d85d502f60da405c44bf81fa04f205cc55719f60b142ea81f1051e0a44146817b043a079424d85d30bda173425f825500da37ac34180c10d26344c7a980e30d1a02e40178691236a40e46e9914c8173174c2f680e501c61a3481a9147005e02e225fc2db058a17540f88279052205ec0f285cd03ea09345c684bf0562186468d8ce29c03104c8384dfb8932303a6f9c37f037133ee3c6879b19f61e342ea849b07fe0b6c6f7c5571bdb156c6134deb85b60b145c64de98b3e1d926efc109037137768db882a8d1b1e8c3d080e523821a326edd0eb1e8a3cf42258f409b97112c43d449b83e2126c6e540b9809a02e48da4dd9881e3d926ebc13b068937567248f2108263c926e9c0b90099373e01991b49b9b00440394dc79eea395c2098f648937371c24d49c9884a41e230cce9505623a0a25fc255056241dc3489078893707c40bd89c909363574146829104f21a0c8b484be893709e414881e51aba1a0c25d8d5d0d06126c30c49c99aba1a0c0f8827905220a340bd81e505b60b744e484991b9a12fe2e7911b097e418a6e6c6831392126425d86189b9341e474a841f20d5186683b82b104a903568c280d4809b1864026417b82f636c66e581f0832f12dc076417b9b9205ec0cb4d5399c63a526a5cd4b1dba100c76a4d4b883a10448954ce3a0e2104c83c43e7883a44220cbc1f11b92065c6ad80c10d0609e4148828d20c6338c0449031043e0f9c05780351a950f9e073911b07ce0b6c6d841979b92356c06081f104f20a4414685d3039a028c0528dcd014a073406085d30ba2173c3ca87a120c61d6c96f8159071204148cd80511aa505ee3c691e082f305e40cb817a9b9b1e8c3d0918325be06e44528155041e007a3fbc7950f1a1fda6e4c1f11b92372e1468291051e3d4a41ac59d106a47340bd4dc98ea6371e3c69237015937161fd80c90569370e6cb805f0d0630ca642c541190912fe67584bf0d0609ca356c5cf0b9a47ac3564dc182ba45ea6d2c0351b4a00d468e82b49b7b09041138fba9b7700d42764db797620b0c4f74db5935e0b745b74db383de096a6aecd5d05b60b7416289b29b632cec24e8b429b5f) (ReplayFast.packedGroup 6 0x246c48e8a0d0bce179433b8b990f1a3eac5c186dd244615ac5d344d59f562ae2261c17b037605443da835b07360ef441887ef0ab2154c48d891d141a19cc33b87951726028426186391f562e0a261cb930afe163c5d384d5245e130a2a9c553173905462ac8b8c829b239c4748a0c822719dc09c817b02a22ed40898ac1172e384c5d68b91073a070c92b87351f762e12089cbb517220e740e187af172e195c05085a5029a2e145d68921123e283433b8b9b0922334441a8ba902260be45cf84d50dbe31320f8c19f1f49054609c81510ab22eba0a8c17b02a204e43d48559171a070c1ce81f11056220c365879517262af448d891d0cae28347418ba70b1a4b2a365c39d02722e4c5ce86570d95054609c8559037605ec5c6891b175e24743da81f1141a20c44138553173a2e4c32b80a10b4a05345c58b830d920be40a8402182721e3401085750e660b0c15f8e11130d1cce09c8021131215d416a89ef141515d659082c305b2288a010c1390042156c0a7454b801e0fea0a7c14f13760b645c8414f85860b044e740218f1a008470889ae804300848f4814e89a31344506414f829e0b0c15f878d0ab238444d54021829e04e42ac854b253219dc16182bf075605ec3c6866b0f3627b445c88b713be26ac3d48a0d0b7a48dc1b48f8f133a0f2c4e2819f00421cd471a882113821bdc437454b8ab2053c15f832b02721e347048ce316d1053e09c878d029e47a41e283690ab21cca261c43b0ae9053e3c691e1029d05465068c4d1cda130c26a854702a22e820a7c32b02721e340a7854b0ab249f455e454ba46e2afa0a7c54b02f619ac0dd85430cee3e3c2ac89b7175e2e645bc8b830f521cd42de80b70752053a399c9b705aa2c6a2a5c78d06be0f122a1c55917550cae09c832b058a0b5c3c6855b163e338c699446d8c8a09c2195ce030ab237b209cc17b065611b433c88db11ba3da43418a9f0d021e6c2a581390a862a2a2a5c6790a962a7a236c32b1b6a403416d8a58865722441958733201a05ec33c8c911c5e19e44bc846d0cf235ba448c6790e6636d48068890929b003c06488a49123309416c89e886571ccc6da900d0cf205ec648897912ee324c61287a91ed20e741ad81c3077a20b440b8d6f0a8e31fc6ee8bd90dee04bc7cd832a8e67383c717873305b636d4806867902f62534809846d88da3b72435c6791db51d860bd8eda8e670b6c6da900d02f61ccc7078e2f0cf23c8433e86830f2a25346078c291ed2194c3b08c0709263a0c611842b086e12dc8a94761984e154c60b473385b60b5c6da900d02f6383c71790130d061e543cd8c2715be25345a18c0f18521ec41d08f690b7a194c36f8e6917820d5409787610e6a1ccc5f18ff518451d8637b83a90f2a19ac3cd886910d6224440b876118ca16441738e6b1845404e16d8db50ab6154460d4e0f85ba0b6c6da900d139536d66da900d002a19e43c68e0e9b6b00544f782d71b6a403633c8557201a155454f82db14b9403600a85570cf2155454f82dd1325400613f8fc29ff743dc8fc4ff9a5ce4b827fbc2f908f13a0e2d48e829feb135417c86c69fe707840ef81e325990f663cd813b07b20e8c1ea8f6903be078c1a343d98cfa1a043cd83d91c763da40ef83469a37186c68d4fc781da46744ad4fab8ce61e5417c8faa8ad710ac0a98737237e15ac26182e7189937663788dd88fe30e1c3f883889f77056400d4fab80360e1c7d4c16104e53e9e0d780f09f4b06bc0774f9b85ce39b27c7c78d00363e160ce83c8803719cc3ca83890716078c17c8273003628327b2c1a723293d161b68f418dca1c9279ac5e10d093c8631d86609e33056417883889e2b077c0f183409e1f19140d24edd8f2a1e3476e4f098f2a1e343bb4edd8eee3b6e31d86629db31bac39247cd8cfe1f32765c2f907110036006801b015d3a0e26a85789cfb05649024e6986c239a273dc3110eed39a61028e689cdb1e543cd84d10dbe1b1a735c4d50d8d39a617a83409c831e343cd836d1c8139161b682589c831b64391413989a214c4296813907f538fe1ec83d50a5938ee0f183d90d8a17aa432c20510c938e61b483ca9c6f00140078181015d38d617a83429c6300d403b42fd85fa0e22717c1e103be1a4a714c17b0cc5377626891a098fb31f411f92a696332c6415f82c1167927866ee89e09c4b033c0dc49af935e0b5415f89ba935f2c7c16189ae826b14cc09a852c9c4702341394e218ab63152421c843251e32ea6eec2911c412e2e3d4839d038637740f84b1997160b4c58c4e21a0ee09e48034e13972e123c5cd4d25800a003c0e680ae935326a415f8e1293532e341698b1a911b07d412941f1873a0d6c446417b817219e40bd81f11352386c5528d249c3728ac1608a589a4b26a40f88e1b0582349270dc9a9017219e470d49a982f62a940f880b90cf2155c2ad8c2705822eb20bdc0b90cf205ec4d48e059c0a0b4c15f8a229c0b282c1608a10935326a405c817b0cf2381415f8a2b1c3715545174e0582f628642aa8a1c82f702e433c8e051352386c16982bf02f5386e2ab8b1b1c270b045a14e05817219e40f8855b168f2d1c16982bf17212d1e58f82c1168d07c60f89299017137a611b821f1d0135ce6b99005043e40ca0a7c14f1a7935ce11b822b1f7126ce1218229046a3eea0f8cde90172)) (q (ReplayFast.packedGroup 6 0x6c03786630cf2193c0f78aa50c0a00840578db1186a15ac12683b9158e06f6847841b210d006e31d800d0cf2270433186830f3607bc552825514562a32006c00d026a06f434f8bad0cee19d43cd86ad1a26006c268c1f1151904d63ca878d1bb1006e3ca800d0c7606f433b9135136a19745d6869f0d5a19d4689888f00da073401087a30f421e343cd869d034e006c3bc818f09a21b74186811d0626255409a91b1068204f200dc1bd175a1a7c00686770146197435680dd0cea344c03781cd0042006c3cd87730312135c18f86cb03c62e4c4aa917a8d5b073434f86770cea1e8c3d0878d0f361ccc4e080ed01e2257446e80a51122203426bc1dd13dd00360de8bad0d3e19dc33a86ad1a2600340f8869c801b06f4356806f0019134685c90a9218611241decd691415003632e80af003219dc33a8d13175a003426889de801b1e543c6800d0cba02bc00c8a0d0dba1de4043863b0cee44d433a85b1077a15f426b8e3b123a093c18d47b58816105c85246cba086426c1408fd68d5b06f45d6869f0cee2ebc4e080ed03da02bc0078c330d3b1a744ef469590fa1a5a313cbd9069a2a622a7c54f153506f60de86270c761e543c6879b0cc617443428aa50dde11f491187790b5a288a313c63b037a198c0e689870f461e543d0878d0baa07bc34286ef0d5a030c3bc80a30302062407881b922f6041418f41bd8f1a1e6c7a281bc8937040409542a992a2156446741bd837a1e34671856a837b18ec33181ef00421e34671864f0cd61e6c0de83b9093626fc12986cb03ea2c6c414882f239e21e42aa862717562ff412f82a889370ee40de866b069215543da83c1105e21e424d86278c4e1a525d7c25504b603b41b092e30a852eb63c6879b1e892ea672a8f5f080e3d8a5d3c41920d120261968809055115ae2b5855b0aaa29625d2cc09094630922a7c54f14fd2c6e3da83c122fa0d6c1cd8ba6893733ec54c43b9837a19ac3cd849b07712b461cd838f15a11a563dc8694961f1e343cd8f4094fb0d8478a8a7c94af0d8478a813b1bae38d452b4ac786b60d3c5d2486394623ea4902449b905e21e44318ac70f76126c25686988937126c58743b9837a0ee41a48b1b0d96486c96d925119212c6e5038b8d07364b6a431c831105e218c43c8ac70f76171c2568cfb153d2b1e6488c550f722c6a1dcc3b907821ee45634ba78aaa280a5d2c55514712c6e2528698958f0e6c58741bd9636070c0de8a02940f2b1c1a68a0697470c0418f4ba1a59e16ca5c6c63517b515ae2b58a5c95ab2e341c9839f15a92e365888391180521fe0e4887e91373d747a7889b08ce118c898487f813a166c43f49e9824e064a40cc6dd063d1ea63da87a89013202440c49cfa33a29ea4e5c98d04a9270e2d289d6937f096c12980530a851d76441875c936f2e4c00f40d581aa171a4c8c10d09bd18e617886390711263601a8072931726344c5835b06aa26fa4c6c9cf13260d344e1495992b2263417289b692b325644f4498d984a0b345d5498993224c9c4c682cf131126de1688b8c9323296c4c882cd145925664db82cf139513562ad84d48d8f0bd436344d18f3614b471f84d092ab256424b84a312a927d64fc834f13e91ea63d48c289737180c32f4b9997260c7a5cbc6dd05ea0c625c9c7a30f4204146ef4b8b82c237025c2c24f04960d12545c13b13bd25ee4bd855711bd2a2629889de945326044a882cf123d288e09a89de930f0f544c3491d8f2a15f42bd891d09ba1dcc18f89bb820604aa48ec7950f1a169c378877891d326ec48e88e9144614fc545491d937624746428a88937726ec4748a230a7e29541678a2891d315642a388e89377247454485411375261e1eb89871707030c2424a3b94760d3c52d4b2197ba2f0a58fc05b0a852c6e0e581bf038a27e2560ca71260d2a3629989de94f729ec20d84271d7129ee883841d1d8914e629c85450ab61544639453994f62a0c29c8a8c957b22644ef4ab98c360fda3a7c19f0e9d2a265448a9e8d0b17343424a8994ba0b3c5174a2b80be30ca511ca9914b20b3c5154a0b9c4229a24f7c9c513bf455454449c59c7e4c024e0c19f1f4d26ee5d282cf184123a64748ba292c736346fd849d09523012342c5cf0d0925664ac848f12c526be2d285911895261e2ed8f348a871e8c3ca87a10f1a150a4bcc6430875248606184b6923b324461382cf175923a663f82cf183d23763d187a11173021c04281b8912301641fd4835802a3092413c64504e5207e67482790522354a3f7c0910371150e905821a82730a44831411382fa02ba010c139022600842a18e191c39008609c81130a86008494c8e048a8704e408985430fde155470d480d84b60d8440647ef945e0b0452e45439c0e0082089c02102721e342a1811323c2356a399c19d255d1b2e17892050c73069c1a145438ab6008409c85430227044c160878d0042338c6f7456b8aae309a2a9d2e30435150e94c8b4689ab155c2a88c768987130c25184971809130e607848f180d006e339827104e6024400d43bd807a02bc195c0170255054664a8fed04f63f220a6c1a90719044e19581390226150c5d8411380424a6409c81130aae2eb2089c113027205ec26181510ab20ef41c7814d1f762e0a0a6c4d502990ef65c9835b03861ed40bd83bd106220a4413881f157a) (ReplayFast.packedGroup 6 0xd7452748df8e321c6c86a423186ae29b209ac1350cea02e433b8d1304621bbc37886e507ca00845c9469d8012004403b42318f2a1e343bb81350cea02e433b8d130d3e197444782310dca1a72450c0391c0d1a7601087b484631e6c36881350d3e08c40f88675017219dc689869c8a8f151c45088de8a8f26fc46b854712d526fe2ac853f1185200e61b89be87b3115422190a6826b04d405c800d100647a437286f10a721b9436e86ef06e204ec1ec8e131bd1200e3ca878d026a1dda27ecc9109fa13fc7cc4247848e200c4164c3798a630da6e0c643086d35ce6b9844708b244c26b9cf6108823daa629c29f05120a6c77e4c37986e3c0c1428f1c986f0a746e04bd997b2449c207913297b3106c2019144940b35cc5ec448f98a645ac2478497186d1dd6005801300ed0ee602a8c32826b47a43cd8be3077204d400d43b98172003470e86831db6384c303879b17c6193c1b88a050f362f8c0108a1d0ad61dd456883b89c3b3b6c05c85cd1a261e6c0068be306e222643cd8be313bd2fae201841b082a4512576cbeb072a2bb270dc54d11b5314e8b5848f18a5319e2528b688803100420b910e891f45ac251848f18cd3866302888e9c27014c10b4e0f9df60a1c7d84d6f9ade0a0414c8f1e9c1328442a68b3c8eeb1dd48504e078c0e02c26ecc45d08c642a25eccfd7218a089481047759fa2089480f42318172038c3d187a1001a00d403b87d70f2a1e3471b8778817300343cd877501722f8c94c874f17b237641a282e30042423c74c901d046228726ecc79b17c619e433a8dc3157a35325ecc7750172377c3cd8be31bb2008433c8bd91bb937ee6e18abc9bbf1a7c0764ddd9bbe37726f7c359153537a61b187950f1a1e6c6f487769bdb03040754de99bde0dc26a6c61d042913462688c26984b1edc9088698936726cc6124b238a0e2cc2419c53b16b91dee30e8b22832f3a648478231203902e605c81971bb200345878021078e37b48f787750f361d3c1a182e3106508e66ad8bae832f065c3bd8b0f032e008411c477b832e2c3c0068a1c832f37ec8f4877b0042065c05c8775184a377c1588bd88ef735342468021001a065c05c877b0afe0d246f44197832e37ee3cd8be2832f353405c877500423a9c8698413216e11f40cb4def860e0d1a6f6c7950f1a0c2c3bb4de99b4219545a2857116d1377e8ba828522f1377679c8fdd050641226ecc7950f1a39ea5ecc7950f1a2f626e0c28b053e3f0a5ecc64508da2f644314db59d4e08f47ee4da1967215c45a54c69892631a26c9c51f00352b462aa8a0795a2281a26bc4d724a13636726841f1e7920ce8479087083e3a62342c6851db5135e41984d69adf3f141438f049ad30a641408f129aa70a047244d4d8eea03b21e3c1d1078d34ce3028eda936726cc6f48d9299c7338c1b84d2594262d3c1ad8b3889370c8424d831899d30c84671c32f063d334619c8316842f187410b4c958d621b4a648d0b10a023e2a612cc851d4a30947314c85990a47d47d94c85847a088c8114239a54e08e4626cea50476398a0b6c00902d9309611e82251cf1301635786d2962f0b0458b4b999d4e398c1428e84903f431c14290428eeb30140068775103e2e625fec1652409207e33c817b1e1e2ff48ea881e973330143ba8679001a2ff47878baf23de31cc5d6840f17311dd63ba879b17c600823bacc05184a1e543c6879b189a2ebc36d925b0eea141c368852d13bd31ce86984271d4d313623e84b6984b303c4e08c050f2a1e343cd86db24b61dd428386d1151130163d180b90cea19dc34f865d1f8e30146928c3281733b6c05c8605175d308e82390a105023f6a607cc0f1d42431420f90a8981f303c20b84251d39303e7528419215930164e0873301e223544484bfd8cee0f5461980130fef1e543c687770fee1b745064b838cf6472c5c14ba7974e39fa50ecbfd0aaa155c50e4bfd9432156c5b54be38dca1b42316c62d0c5631625d3cba7046208f47dc4ba7a00a088c81949b193623a2474984171d1d26c64d88425174d2f765ee8ec51d72105c75f4bdd97ba109420f910297bb441c20c911897b70ac441349b783c626da5ecc3070eed26463628990940f281c56f4bc381ca1a9a5dacda105223dbc1478da097633f5c14e8f3297272e4c85a840321592e4e207841b21492b4e5c98ad2975f2ebc752841d21592eb65d68fda975f109c20d8e9c975b411c14290d2801b1e343cd8f4500192e962228457214d2e667ea828520811ed65cc87b5215a100485a4b99a15242cc20290c49727459482482811fb92e3681e828b21452c6e143916720912b4e81e90a3050a3f42006c00d11b92b1e1ad8a688ef71e543c6877a94572e9425284ad180d281e1ca8be293eb07740f6801e92ab255450349bf9ea6418c1418ff0930f0e545ef495d87360e3c569495586b627d248ec00b003202ba46ecf090c6b1bc400d454f8396070c46b44d58c6a2e341ad8a38803735a426a854e801b18ec006867910fa006c33181cd018238bc34186790f2a1e342e986ef0ef212dc6a691eb00da01bc05181891732007a43ec1ef0cc520363dc83c089a3307c2a38a5880371e6c31d800d0cf2198c55286830d02006c0cb8d13096e1342356c34f06b628ca00dc01b001a19e434184b689af1ee434c401b801a19e43c68ce30c76))) (q (q (ReplayFast.packedGroup 6 0x1e277dc2f1068d0b2e25a86a684570b2c1158a1c9c0b1efc6b5422b80aa01dc01c92e91c621874115821e9b87187c38691f284570a3c13e829704562eaa605c555181536f62ce81bf24a9219e30f870123e50b2e16590f101d2219c6ad4b199b8636f47da422b97de3ec41158fca859743c407488671631087e702821f0595381678b82371df52c6687884b50f86342c58c86eb02952c664d48e050a9a2c62878d0f11fee356a878c7c30d5243ae33b83b8a1bb18ec31e87a49c4b22e471249cd939a0f2261bc679186d43661579291111537ce7b485eb0c82463a19cc3391be542c694981cd037203bc0519182a0ef1db43b8851ea0e718ec320924c92f34afc4bc907284d709ac33e924ca0e71aac15b50398d72137a370c0c720e51b5e36b86e10bd53ef60d0918e9f774afc355456f8ade0e227b6cfbb1eea3eec7b68fbb08ae3d7a5d5cbab045608dc7de4baba01e087c81c4b8f8f863e6a5b4c2bb232e05ec79049b98c8241da165c22b1e190b1e16582c7137127360d082ba858f0b2416389cc937326e416f8b8e94b7318c055483596d20afc1698835175528b650d82bf05a628b400a8a5a85df1ac41774fb59b863ed41158fe2a0fb1a9c0108c370ccd370e11b8dc2a027318c0574a53a026294a83dc78b0f361aa209ac4eb026941de4458271011a0aea839c435231941b631f887ca0d3030415d506780e600e41295065818619dc25a918ca0af1c042984fdd8caa12a42cd8c249e4f19043ad4b1ba3f23c9c58d489391260a34683489391263f7414c8f38932b1c344ca504d86220c2c8d650498c1602c281ac1b901d201e22b7c6470ade10f2819c4771cd940c65e292070871023e047847b087107e60fc8477230e0014003930f07f521c610282ba8b97063c6a7818a840321c421741d79016075c35880f70fea1f2c10085caa05f1704942502d8dda0c0232fc5d10cbd40ae3298c24a053181c12d4a498d5e03e45244a9f800e4642548d03b20fa0dd48424a77839a063a539cb21153d040e01b810289f313ec27c8f98892729dc54c8a69092629ca53bca9114ed328e5498ca3045234aa80ec1a7071115a62c1842b0b8e4a8c2b45013a0262a0c3e2901ca04f1f141b783c4a03b0dac1e250138e22006a806c7c707893b2e3a18eca90ff12ac43f4ff783a2219a7fac7c707fd3f1e32a8a628d2b12cc34a91e28fdf09bc04687ee85db1b9439340fb81f60bb27ddcfbb08b211948ad4fbba27a117c8994fb98c7e10f26d7d1072206102c87f44bf897e06e25f6c5e30baa199a2fcc39d071e2fb22f9c5f90be617f48b0435986b236ba7d9ca9f06ae30aa64bc6550cae325a6cbc1e11b2d3eae3e183670e5137e638183429beb0bcc19f4d7fa526062a66eca0d0d4910be6fc8df51afe0a5c13f842f19b9384e5e1898c96932d2477a81731e552b9e5738c430b3a30fa0ecc5ff03b2301208dc7af05b6194c709811a899b03e427a86af09993ea63e386a49f4f18740668e6c9f4b067c1e5452d8e0214b27cdca0d0d51058e28991e482bf058c0af4f8f86160e227b7d1ad132246827b5c6030ccd3d760b2874907113d6e2ea85e70de93d0633f83f309110f5e1eb86031e81057e0af801e8fb3223c076474582ca1f623a0c7410e8a17aa7acc67723193d3e06184889e8b002c00e812a8657001c1954f418c7e17aa26dc03909b53cf63e1814a9e6b015403b450b8a16484a359c0850116463211dc23b1981040e081801e85db1acc1764f138f820f121f5c1cb07d53b761d887030f493a3e33c8114978b02545e24e83896a03048cb8e6d80be39b273fc00b003202aa72cce59043539ee832906908263a22736c62307f539ae38485328d6f19e48cb86b7056d1b062018e9e8d7b1b0435e87a49cd303148c74e4d8a0e494a35bc0c504e91ad635b86b50f4938de1ce917c9c6b047409192289c431ef43944e1d8dfe1bf42f54e138f0a1d7a708c7c506d6479a6fdc7c324621bf436b872281b3071c06c414b8e021c8206cc14b01b137a637186d09bbb12d433b8c378f7e1aa20c6c18d0132020a58ec52700ba0ff2589c7010a6526b62fe88590d62291a4d1c9a3163a26b41668b44817330dc05c823b045e3eca4d2c61f0f49268e4d282e5059e268a4d2cb1305a2269255cccd905761a0c55c4dd78e62007c91480530575370e10f8233204d365e0ef82bc8963071c3dc84b122f935ce2ec88909937173464d4c37a11e30dc7e7469b85c219b424c869a87e31e543c486a487771e243c9872082371ee41f883ba822b1f0c35440018236000408a4aa787262a9a5a4c17102ea3e2251cc357069628e2596caa916920e645964d338c561a5a692cf370506411a690d0ed083643e2309c5ff0c2521de16288769a0334046ee477b8c8a1dea3d9c69f1a651ea63d987a899931f047084b0f8e0e39a230cc3550c3126d63a18ff691bb1cf44da47f38e1a375a30ec6231b2d13de3218d20844316ec27b420383b61fca09ac0f90405003609a8b0f001a237205cd02304423f6a006c135001a02e41e38b0f004222843cd8cc90c3a0b8c6eb89de8c3b0b8c30e8dfa99931e543d0878d1f9e423c4ef8a1d044a4074664861d1b862262648c47d1865314e3b98320986f089480e49bf86ae0d64541496b9eb635cc22b845f088a3d62118cd2512d608c4605496b86b2) (ReplayFast.packedGroup 6 0x178c0ef85dd132a02dc1b18546816f078c0ef89950bce17542f185dd10aa151a059c0b3000604e445384bc8167000c19380b31c5e12841d4849f114e22ea059c32710c2000c05981e303be0784717873123720ad4456866b0f1a1e5445d81a903420e3471c88b103ba078445981cb05b60e3c8218fd7050a135a059c0b310c2000c0ef81e10e620ad43c681a1016e0f2448040b780060c9c05980b7022333bc1b682a8816f1cc40f081df056a068497240b3864e16e443080030272077c0f0814d016e04441948731056a1e6c33580b31fe6071c494411180062184193814d016e0b940f181e121020dd482140b786e60ed41d488a7121215a405b81c903be078439882b50f3619ac3ca81a9035e3fcc4968111069233ba088c7bb074a04441f588310afe213423a847307d210a4299857b12de25cc37d813104410536001832703d2078c0ef81e10e6246e415a8795029a24fa1d4c13903be07848dc896483d304e40f182e503d24914194893701aa257c2c3858511e239f44b3432985ca12c20f4c13903d224dc0ee81e106521f74144829b1f910ca60ee81e1050e0a647e44327800604e44b08861120a229c4bb866d0b7a078c0ef81e11c5e1cc415a88b709421e6c3c68795016606a40d08ff3071a24ac49e81c71c72252a0e3c3a903c6077c0f082e50f72071c840904320420ddc1bc8327065221b2453c1df03c246e2430c00303be07848dc8003027238bc43088a7094222ec24f8964914f077c0ee8a0490c3000c71781dd03be25dc2508a048f03252c4678541128d1286001813909421e0445b44a1800604e425984a112c11e0624e88b48ecb0e3c1cd88ec8e6f254c1cb89328ad3253c1c7893e83d3078c0f08385070e06a43ca8d96827303343418d968007000c0ee81e104ca07a4569856904f204e22b4c1dd03c20bae8008ff084cb07740f0826505be0ba6781827d1f850b7e13c828f1e3909960ee81e125b107a62ea85e303d2198a001c00312260e3c1ce891105be248a0f4c0031226078c00c85e303d2239c48a8bed1cfe218c6ee89111236245c21d87bb0396124446e891902a61cdc2b441e982ce2472001c8c90f0207740ef80031f0a23ea001c8c903d2243c48f87651222229c1a8800306d62182131c1df203d000e0f181dd03be07847f090d7209e000c81241e986be078c0ef81e786820cfc3c58fa48007099413182eb05d207a40f38002923f1d944888397072a248c92088e690c323243c0c55b123d1d960f181e1070a0674430838681ab059406a42df83c6078451840d98f760b7c06c47638eca1e043b14fa786be479a1e5c7930f160f2c1c44c3998aa30e424e89e29f430e241c2864903493e4e1b491fa96931a7c35086b4934713e47c94075807601d21ecc9a307b242ec22090aa934742e48618449215112ae5a4922681ab078c0f08749071902760df859b0956027406a42c7858e268a7cfcf31214e119485f4f8586de094a71fc7c30e45383e3ca87789b9f107c8374d6d8e060d126b4c73314e9354e3c98778997735a47074b818922139a34cc4b305ba1a624bec00d20d125b633b86a490e340ec7e782831e51217606088708ebb1f1c8f345e58eba21722e9c5e50ba5176e0158fa109d644da2e9c5d30bb513962728f9e91c312dc26088d98186122a461c421225117965c088e10aae156c4be45e18e8a16c22edc96d0a8a23622e9c53d0bca174c2f085db0aae230a470cb8111c2155446c4b19835a1e9242dc6011b9d21563818340909705641c244f1806613c40ec4849801a4932421c2f106820cfc3c9901c8f071c0c7d547258f261e243924589862a064a2b2c7930eed02e658c80b889cf160c42144698b5a1bc43be442b8b1232ec215884b10921e0c42a885b08d2171c27387810ac930960e484b31849323e3e283c4866f0cdc10c43cb833a0f2a430c789079121167278d531c8d21063e08f8524091e0e4208845109221843c1847298670bc418c4c0b834e067c0c74b818e0238fa4edc67709051dfe066877e8d7345bc91b44ef85e237e21c1c5cd0bb2337216bc155023a063a165c1cf031d08ae6ce822b07660b5c87584ef05961f0c3d28383244201e2277c61f1b86344c1ead12d257d0b2e50e83d509de0b2c0f2823719010e0e87586b90c920e0a165c22b05ae43ac5c08e6d09de0f5402a82cb0d4e48ec7d48075242e40cc3e1803b13b6323c6b64b8187aa08ac16b92bf24422ce625c86a6870743ac35c8a2d076636741c146b9a3723e9c8c743839f4e44b409d92e904ea336c1c1903487ab08ac16b90eb1b3a0f542eb861f0c461adc3958d6a89df015471843d58456344c90392bf225a370c51680cd05ae43ac39892e9027622841ea8b3909de14c435c8ce89673190458a827493b72ce45c0855513b52e0616f8c0a9673275c16f8c06945b336495f8d0a898b0d8c58a42d780aa08ac03c80c1106a44b4262836305ae2872262c22b00f2030402a8835225a01dc01b84c519d208ac03c80c11572015441a912d02760ecc7368b151c6201dc01d9207257203a446a8dc325d217a4445801505ae287471086eb1702226c5ac82db1671131602a84c4906b4afc61982ba85af0b5c03c88350aae28b287bc7710ed61e925d0cba10b6d1ae635c90f18c0637ca7dac4c1090d3ec637487269e2f11dc5fb422b8456)) (q (ReplayFast.packedGroup 6 0x4a005c00b0d0e000c0ee85d50bc60784162866315a5002e009806503c6078400e8a310032178c00581471bba4a6405d843b11ba04e449981cb1279051e00181dd0baa178c0f0893f0cc6097c95240bb80ca00740058013029a02640f181e11462000c00c85e31bba4a6421d88dd027224f449b8935127602ec0a3842b0291002e0098065029a078c0f0801d146200642f180e5248215a46ee843b11ba17540059187000604e449982c1175d053600981e303c20074518814d23d215a20a6c01300ca078c0f0801d1462000c0ee85d50032178c0058ddd2532461c21d8d6f11ba04e4499893505820f6c67b81498b5a24e209cc003071e250c4a5894509ce2522088c0c32319036649f8935095224f205ac94f128612a44a5401380260e3c06c80b5120204444a540d981b202d40098003059204e40a68149124d05360f181df132a04e405a8780829307dc0e04139871e004a06cc0b500260e3c459401383c6078400e8a311162004c4998003059a077449a8e7f013e035678d82811dfd004e009927d00c9004e032801d2482004a05ac01d24820192038c7011bd1004e00182a5002625641638071131215645144071803a078c0ee86e506da0c62009c0d50272004c0ee81df001602d44a58111120201c44d940b5803a078c0f08a31000607740ef80b519de09541a4836d06c201840a4880d105a20c440b87db01b205340f3893d116e235c65e83750c31079e0018559115212cc42b414d80ca007400182ab10ae22f206cc8cb125e156449540b5803a078c0f08a31016a02dc06c40b583c6078400e8a3100060e3c49e88b111fe02d415640d9800607740ef892b124a22bc47e81c1016a12cc1178c8501b1035600e81e303c228c4001893f01aa24240e081f7016e24b206ac977003a078c0ee814d06321bc406a414d91b60db42ac8980827300740f181e11462000c09c893f129e22ec16681e303c2420c1ba904682730074001814d059e04e20a6c94b119e15643c089510e022f8a09cc1e103ba308a06ac9771c3625a2032c0d500ca078c0f0801d1462000c12f88ed03ba0064005813907360a04143893323d2029c77f4139923a099206ac06504f609e40f4406583c6078400e8a3100ca04e406a89328273078c0f0801d1462000c00c800b0262029c45882e505863c6a032c1e103ba01941ca8fc30272247416f413983c201941ca903c826347a400e406582620074001806511ea19bc162814d071e23bc09c83c706d20d7c46088f70692239447581f7025e1bdc404414d8006019447a82c503c240f2032c1e303c2007451880032532019447741318032002c05380d5029a23bc47981390261074e33787b723da201c34c414d872a099206ac1e303c20074518800300cb0b043b2903c803b000c032825f003a07845f6814d20c5019606a8065000607740f0893305822fb4569414d83c2077400e800304be3f0c148864f15a503560a680d4838f418c1488ad2829b078c0f0838502b2247206ac265003b007403281e303c20e741d08737109623ba00ec06503c607844a9801d071e0e6c4a0884b11f10076001806512a60b040f0801d121a03540fb8931029a4a244a040d5800601944a982c104c5007600e836d03cd00760f181e10006071c12f8941070a0564130801d03ba002c18b831901aa1bac09540d583ba078c18c831712820354288814d126201944a9800303a6077c4c28f5b069e146486b8fe1204a438c86f81ff0c020f420e3c06512a6078c0ef81e1202e412c82783251262071c4c2835b11c507a600181dd03be07847e88fc3054e3eda0f3c8e30ab626120e3c1e303be0d9c42a41c183c6077c0f0901506ea406a0a4c54f1296071446740b3889e3b42032c1490baa178c03292990cc202ca0a4c1490baa178c03292990cc2000c0ee81e112120afc569414d83c6077c0f08387070a1e4c4e44149a5fa0192059c00303ba07841628ad280cb01940ee81e306320c5c09c8f5b024e403405985d50032178c0f0800b0cc2029c40183a1026207a2032c36900c902ce03288bf06d20524498900d0166260a0a4c1e303be0d940f340b391c60704813898500060b4405a81e303c20d54059894106d22a42059c7b1000619bc1d581e303c203541c3838512ea1cb40a485bb1a79019600181dd0baa178c0f08c8d00ca19845694065829a01943e380030026002c0598071038e3e9c11082a903ee0a1448642a992620e5c492422183ba077c0f08e5f050239da0e3c1dd0032078400580a7055221141cb82e48167000c0f181dd0032077c0f0800b10960e1c1c280a70f26069c65d8347016624340fb89308167000c14283a103ee23aa032c1e303c2019445f80b307420e5c11040b3838e22b2032c0b300ca231409c85591215019603281c7064e238a0e3c003191a071a193c3a1072e23040f181e110962332172c8ed013622c2154c8bf03ba00640f0800b014e23e404d8844850b078c0f083a1072e23fc42588e4844322c442588aa816725fc05981e983c607841d08397127a212c47941c7802607740ef800b1fa2407c03882231d3502ce4828003116e0b244bf80b312ee053600c800b24fa029c13240b38baa178c34386530cc2428a001c00303be078434980b2827338440f181dd06d60c5c18c86eb1e8904c6460855911ed02de2f381e30baa) (q (ReplayFast.packedGroup 6 0x1f3601c90488f6f02440dc47b186da1c9a3d2cfdf21aa08f475442c786c20b1a3d0c0e7055919a63cd861f02220fea016c02d0cd1146601685188f3b00b45a44797805a43623c7c02d1c491e0601690dc8ecb00b487b4339805a0ce2273c02d09cd12fe01684be8e8b00b43f74741805a40b239dc02d11711af601686bc8d6b00b435a4737805a3962395c02d1db91bee016872a8ddb00b437646a3805a4b7a156c02d0559041e01681068d1b00b49404689805a1f5a317c02d2301170e016920a81fb00b407e45c1805a1e920dcc02d037116fe1a48a0118fa31322c5c7bf0dca38843c986ff07561dda289ca590a6e2952263c4c70a262d5c2a08b548a27153441944c7942a285c29b8a18888700b433483fa87d72c1c22141b3873e0faa016c58b005a38642c58a95005a36740d984c7081e37fa263c58b0f1e131c3ce87210f422a5435181b30b86144c3448e430e2a30e496b8c688a27162c016878f098e1e7439087a1152a1a8c0d98d9d0b86278c38a8e0b1c8618bc70b8a3f150e148c71644c78b7e162a016c68d005a131c6628a7923ca32ca263c02d0f1e17043ce86c90e4214e2016c02d0d921e3c2e0879d0e42277a016c02d098e3314289858a8d1b109c0d946019d9607da2c5c1b30836162a2f1c01704e916fe0168af5098d162e20785c10b86378c2138d0b196516162c28aae8ac317fc64a4467a34e00c43fc445590b6180444b868c805b11540168a690b82116e2a28c4688ab158422d802d0b7e115423386eb0f1e1e7439042cb824e0b2a2c0c9dd0b0a27522b0c02d0b82228a233d31318b9115601685bf08aa312c62b858b187d11768eb8a650a9a30ea22dc02d0afe1e5c3c785c10ef21b94085445588aa16542c08c5088ab310c2c28c3c88a31584533444388722bbc2c28ae88873161c2ce8c50835b177c2e88662805b10e401685c3035a110c2248aa308aa10e40d6802d0b8612dc22884430e6d115621c802d0b8612dc22d44398b7e170c6978439086d06b601685c3035a379422a8c48835b00b42e184b708b63834636845d19c902063028662805b1e843c786a50f421e3c354802d0b8616fc0408437035a1bec6f241ad805a170c2df8081086e06cc2318ce50972039420f8cb6805b112422884430afe1e843c786a50366170c2338cdf1bce12e40728cb30e7634d401681ad14ee17042e192e307f2178a39dcd8101ca32cc13c8d5f23a23a0c2f1c4131bc5119e2e18c6d0df6339a040c4670102178c22184510892379c39bcc6d19cd178e233863f0102383422e8ce508aa31b46f2408188ce18fc2eb80810e6e178c6fe47378b82170c1fb472d800a38aa2f1c4670c7e02043208d631b06178c0d985cf233a10146f245e384fa3392040c4670b8611442f180810df7369c25c45e388ce31b40d985d7089217042e183f70972378c07284131965119e3c7846688b7178c22d844f1c19178e70a84431c3d119e2e785e30bbe11d221cc5cf0b7e170c8e9843923561bec6fb846719bd1bee230846319e90e4e67f89f7072627e205dcdb1040a2c3c0f681ef01760aac24f43cb86be0f2c31c83430f123e922a4c5490aa229a2370c6e90db207da36bc1151c820992355c3491fea0b8a34cd06700f11a4e2fe850308c21d543e8887a8d0f3424180414b82961e24630452f899e14ba335c4031ec506360d581a3031919a602e8c308c37025432582728c33056453b45f58e0638822f5c0cb003d179e1cd92448ba7029444445bda5c603aa2ddc4cf259e169c7b245b9807a044e04381128ad3002c1d782cd03fe038c06e82f7062e0e243cb80fc8a9f44d43a24547837e3f72299c79b0f1a1c8a28cc61b134914462e98b8e89df174c6f944e78ba642c2258c5d321e112862e986d68707174c1c1449f8ba64b0a081c5d3020512462e9874088eb174c66e415f8ba6057a239c5d31afd10ee2e98f9a8857174c6eb43db8ba64a521e8c5d325250eae2e98dfa8753174c70e43a58ba638d21c6c5d3107d0ca62e989b6864f174c3fb42e58ba629f2168c5d314ad0b3e2e989f4859b174c5c542c98ba64a5a163c5d315810b062e987cc832b174c0ca42bf8ba64c1a156c5d323810aae2e98f688553174c66b42858ba648c2132c5d31419098e2e9919a84c3174c8b1425f8ba6471211dc5d30e7508862e991828407174c33441ff8ba645ea00fc5d3003d07de2e985ea83d349743b141e79c0636da0e3c1c704f23c8a0e3cfc904fa3c2a0e0c6ab20623704734414d81ee1ac410141498e0233520a3c1ab163104e61b184ee8263255c65140d98bea08ea05dc1331be902d633d86e080cb174c1528003245100765c18f4e80330ed44aa4013903e3f5a005c00303c2002c009825f207a000c00980b500ca007400c85e305860b0492088b3129637744a1843b128a23745c08948816b002c0f080030026097c0ee8fc30baa178c33181c68027004c0058e7f04c9004e0f181e1003a28c400980d903c6078400e8a31127a000c0f181e1003a28c4009893f026224cc167866f126a002c0e5865509ad004e0f181e1003a28c449a800b00ca000c00c85e31bba4a6449e843b027224cc46e82c11276160c922400b83c6078400e8a310026002c05a838f01b2377409c40b58176004c00e800b016a252c4a18ddd0922251209cc93d126e124449a40bb8262) (ReplayFast.packedGroup 6 0x23067f782931e1922ae03d88ab0526108478548ab80f61a462108fec86df0dac010407b86de01ec1488279051a1a448319121034a02242e7919d1153442420f8d051d8d1a4613c828d23a222aa1b7c28d051e0a447a988c905bd0d967a3823388363d4203dc29104f20a3447288e706ca4a648f488a923a2446c890807b084a3b1a03dc8e511ce01ec1b4823286cb239c4728291051a01ec348836f06ca008492f88c10c364744044911b22d227ac24180cb25e2272a473c8e505220a3447388c10c36474478781a52236448408885d7084a102c7638d1322212306472829104f20a34460906291cf239413c828d1aba1a9c8e888c091cb0a341478f5108423d2a471cf4b082e1fdc7a348dd815a49f46f548bf9ad6086a454c66520c51a4644f927d015908ce148828d045608cc071929901ba0f243c684890d22186c8e888cb222e446c8888bab08de45b45a94691852209e4146906302a2418482d8de10d2208dc82e846f16a508ce01a889f24fa476a0f3c36125e101ee0f388dd034a173c45f807b046609b68ce8fe6846722fc03d871303ce186c03d88bf1fd622a455a823311ba3c3c0d280e50222175c7f68d1304da3fa246ec1e7117e341c5f7800700f63fbc467d19108363f9a45fc1e7119e06942e7807b052222fc8e88ec72242107c46dd19d221122fe14888a9156a079c30d807b0466233c8e88f0f034a039488b81110bae446c689911104db11bc13688be919f0a4403d828f1ea601ec0f388c997de001c7a89191116b106c7a348a99152096c45a48b9883a3f9a454c1e7119a233c6ae807b1192079c4548d070c8222e40a7871b1fdd233e46481e723f633ac5f792d11a0d23260f388c9119b00d468e48cb806a014c17d48c980f6079c148828f119235744548f530c8222e40a7871b1ea123268fd8ceb17de4b447a948bf962e2cea17dc1a50112175c17d826e83cf22fc03d8fc304fa3c0c13f8ff118da3f9c389807b117e3f0c13e8f0303ce03947f6827f1fe231b420a8fe6918b105c7f741e783ce096c45f807b1f8609f478181e704a6014c4c648c182a231b420a9058917f01ec13c88aba0c209e416f829120c631b420d905883cf01ec0f38fc300f609f4781827f1fe222d47f78c6d1fce105c20f8d1483cf0a4403d827920c60b7c45a906118da416420b841f20be0394743407b851a09ec14a829300f63f3477e81e718da3f1445580e5117b107473048ab98da3f1420a8fc883cf09ec146807b1a4e22d40f388ab04b6094c02987838f86316c3c188af8b86086a455c8a9076e079c8068bfb04f60a3403d871b1f9515a639d80aa83cf0a4c13d828d00f63bf46ae91fb015901ee005807b0c8222bc45b81e6843f1f0c39f865d0752170433a83aa83cf186c0f388af20ca2ad403d864104e22fbc048828d0526474455088a90016008410f82531e1a39b4783856908163c2c35086670d1a1cfc2e182848ad318142028f04843f008414983b7051a002c4d48b470ad2199c3df86fb0d1a0a143108709043e22aa457c1e7156a01ec320827117de003c6ad88af0cca1cfc3de86630b9a05ec129872b043522be0f38ab500f64744320829311520edc14688af0ad2198a457cb91058a30aa0f3c07b0c8209c45f780911542002c45a81e71172008445787bf0e7e1974129868d1177170c0fb48b9801622de66a87270c060ea217ec00b0f2a05ec13282fd0a8522be0f3900d00f619048e8829311520edc1468bfb1e1a1c5c7b58f1083cf01ec32091d105260a344548d5d078a3c4c3e2866103ce15a63018f0d0e2e3c4203dc29511520edc14688931a7e4c3478781a50c9201ec45a8ab5115e356c3e185c113521c04455407b9126022413781a50bae3c3c454828d052a186c2b4807b156a09b41288e73116e010455948b7852a0a348018893076e0bec05f820b00be016c2458fff116e1a8c05748b781ce401c2378c13177a0d5452842fb8016007c10d815d05f63e82136c08904de002c01a806d059a09b47d0407b91260224676807a84db0bdc00f407b80f6224c044826f034a175c14a828d1a7e22a400582511ce622dc2ba813f1ef610cc01e817d1f421f5c1368736916f224c0448295051a34fc0cf81a10c5e3dec09f857480f7224c044826f034a175c8fd83c300f64b440ce800504a23e84178821a8ad31cbc2b48c8f1ab915a63978295051a224c4548ab50ad239cc0a282a0916b1254806889e91671efc35248a991520a3413d829505263f047f291d11e0122c6080801e915f2ad44d488ad8aaa2d1a455c53d167d08ce454823304823fba454cfe104f20a44147904f21ce474479d48a7881e3cba136c2fb04da007a451cbb51762431a44bcfd71e660a6484d487b834606d40774497895a125a436c105027921865908a3b14e5125e24b8bce88d73fe4235485b8bfe3302235d2e72121004e4f08012838f11ac04c81c71fae0a0c82148578932125c649485589322bc2425c545190521161db8bc6907f12442bd483382c2207e0ae801e901314ac954450d8a1a4792403c34d06b62f2a223cf2d2152111c85348038f6a0ee460747f983de199a3fbc6a70fb331b430287d88fdf3d9c5d290bf088242ba099c133021d0f2e17883ca8fbb099c0b09269231d1f6e30284ee8f4b07943d28235046e3bba3ebc05b00ae06e23e8c37f0371)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3946828d1d010a318c90787608ae709e403d85730cf2318c21f86a118da008c1d9800b0bc202ac0568005007a34c43118e6d240e03343208f2702a2056431781870372202458e851b115118be736920719b219e41d9831f0702170429287010a3b147400d45e198da3a0c6984573887e130413c807b0ec2318c21f866518da008c1d9800b018241cc92680e70226198c79386030d7a34c48198cd90ae61dc43de8d928ae71cfc2e087790a4a146c2f0443f84f201ec174843f0cf2318c676924701c6153a21fc2e904f201ec3b08c6319da318c01a842b0766038c9268f270f2e057408292050cc90ba613c8c6d00461e1a16ac187030206e2169c64b087e0ba42b988b485230a4416982d50c5d22d632585e905d238ec1c442eb804622f417548a98df646ec2d746918d220e741cd8afc8f431e8447547b3818241cc46e47a1a0e60202089c0e702251af606083b3014a056473e86a305521f5c101886c8d2330741d08adc8867276416d89c680b7022402d84328c5f26641d089d08a9f19e4631803508560ecc793879702ba0414955838889e32d4c169801518210e9e3cd878d02f6008431d8f2109421c8a174c0890c9617a42a7843e85bf03f4131429199fa0e6c1ce8ab6851f1ad4376831e84f309e414980231e1a0a3c2138e46851f008c13c82931e1a341c70c88e6851b00dc190427980f609e495f80231a0e0ba432083b31fde0a341478e670e26104c7f38fe90c0a1ecc47b82bb13721cfc33188910d421462147c0231a0e38647f3802308363fba146c0230d223fba13cc0231a0e3fbc1468fe90826101413c8e66851b008c7f7828d05d201ec15882af1a0e19041d9800b0c46336414787131fce181447b87db0476198c350902e851f008c683841b04f10a36011869084f338647f34233986e199a0c1c795001600d4071806d059a0ca41c4402385220a34011828f1ea601ec890818304f2030415d817b0466236a13cc28d00460a44890827920c60a3c7a9808905be09b445442dfa242108488d4183851a008c148912104f2418c1478f53011201ec1d982af0562060c16f80e5084e3b1a16fc23322120104005911b081610948888ec700be188c8f98e6d01c6097c644918c8467105c20f911b01ca3b1a089c03d0f42044c3eb418385220a3413c802320c644841478f5304da4424202841f22223b1c02f898c80b70224317818300b60ab203ac13d0371008e0118c6d00e90766889871721c1054630188bb0ccd01d60a8828d0046022403a8d0514f501d60a88023011201ec119828d00ea488447588cc80eb08cc03d86790d5230dc0a880231e4e190414683b3055e199c3028bdd0112002c01a80531a3a02bc07183db09ce45bc43686a28047008c03d8233257e488425c828d051e3d44119807b02a2190461b82df1e95008e11981510c820a3c146807b1ea2008c03a8e831e92076432e8413080a393c4478f4683b323dc47940758466008c146828f11c63d42011c28d051e3d4411b807b046619e40a886410766002c45a874b0f7e197461b88bb1eaa01d4104828504761af43bc8f4d004613c47a34023911e0e9c01181d91ded01d6119865d0f7e01ec33c828f051a0ecc00580751c9e104c7a48cd90c46234c8178284917719743df879d0ece22ea45ac28d051e3d44146828f02a2190445a88f78c0a199a03ac28f051a014c11580751e9223ce2028f4685bf199c30284171e8d08ce0a8864100f60b7c06088dd046631b416f828d11e623d60728a7a83b313d40ec48f3846631b40a8807b05be0a34479866517ba022479383b30016038c16681ff0f2e041490248f398da36ec5ee48f1883e3d1a46ece2905750b7e0a8828d00f608cc63682df257e12ec466c8cd17b90b7e119807b051a23746368753040e26342608bdc84670544320828f051a0b7c146828f046523be3b686b4918b0f0c78981a116d10b7e0408f4682a309e4146807b240e0b7c0a891b91cda416c6508c6d080a41620a8c07b118a0a3413c82df18da416403d92070976054420b8ca091db41cc33148eb808202aa462d0731c524932455cb9505b60b145c4426d8082347203dc07b1156341c462826d04f60a547e681a50b9e46746be426d80f622ac6838ff104fe3f0c0d285cf118a1c4c13648c580f622ac68388c504f60a547e681a50bae3c3c30d900f119a039408890071a26102c7ff48c580f622ac6838ff104fe3f0c0d285d71e1e186c7f788c501ca04447f68d1311cb102c7f448c580f622ac6838ff104fe23347e148c184361cdc0ac92e2917b09ec14a8fcc915722ac03d88c123a231b447288bd115601ec46091d118da1c4c47248ab9182474445580e502a201ec63688e5118a09ec20b8fca918b23048e888ab01ca054403d8c6d118a2392467c5cd0bae1764288907c918301ec460807b119e0a4c1748bef000e4644473c41b1e09233e03d82e917de001c46742e985d209ec1498efc915701ec45588e723a231b447288eb0e2622f613d88bc91d733ac68248e780f6230447388eb04f60a4c77e8e4717de107c00391911e0923ae03d8f031cce09f420f8fc31fce2a7c5f748e780f623ac13d829311ce3bf2475c07b1e0609f47e188e799d62fba455c07b11564744636815111ca105c7f7827b1f9523967f3827b1f8922ae03d88ab118123267f684251ccd) (ReplayFast.packedGroup 6 0x3b6c43e85d70c7e0444689848f0773371c83a42fb8cd2388464d8f210222344a174d05120aa105c82942d98306474463692fd04f209ec01182590e721ccc18182e9039a21f407885d70186224215fc00b0ef208ec1fa89de84f30a540c1802303da07bc124824b04f20afc1618d5d0d4e46746a592f12066336402f8d1b0e1a0b4417d86a50f12193215fc2790046092c1248295030607b40f7800b057e07d4549919d01ce0b646a542bf8046092c0c182bf09b2256a15fc24903de4bc466c8e6d00be46b438682d10cf61acc17982ce84f307d454980230496092413d818303da07bc0058c6d23a209e46d582c31aba1ce49788cd90c4639b402f82bf235a19dc0d084f10d422312161cf93199240341614279830647446368023049609ec0f7800b077209e425a8e6d0e7339ec39c8dcf1d151ce620284071d250f16333873903ed09e636b88cf004241f431f82788773008c1248c6d03ea2a4c125818303da002c3b0887d0bae18fc13c80df01ce12dc24582d9a5e2336402f82be84f323144ad81111121060e01181ef001609e40c183b9257e41a459c802309b2008c1dc88a9001607bc13c9069078a0aec15b808d257e060c25d82d912f225aa1e2c369078922a600581ef04f241a40f68e33093d1f0626c82dc8773008c26c81830772008c12587c105bb0b741f3829711e23d423e0c02309b2008c0c183b9052a0a4c12584439cae10ae7ba841f1ec10f0e7ba8e57083e13647b043b9804607bc12589cf0046092c0c1827b052a0ee483c92071d2a39b470043b9804613640118295001607bc13c8c63030607b480980ab040e002c1e882090046092c1d981cd0772110c6a541838306002c01181ef04f20aec15b81a9137207b424f82f70c8222a20c1c3c3004610ac0f6824b0412060c9079207112212fc300d19114f512fe13d82931ba9060e01183c30412092400581ef0c8212fc26c8182897f1f0c37083a90e45060e005802303de082415784ef040e18040c183c304920814125842b04f20ecc53d8091002e1904005907d0d421e743a0831b0f82199c11d8779205e061425f47c18d420a4c320900d0016486c333823b205e33645d4840f0e363cfa1e1c00b004607bc13c81ed11e61f021bec3c306fa3ef2479c00b004609241d3824b11da49349038e6d09b23522476c02303de3262462d18d1cda256a2b9cd8d1e8510ae0f6800b0856318c4628573015523166318209040e1804167924d1c650f161e183c5034249da3cbc8c506060dac01082bb056e27340d487971371229600580c1057605ec15580b1000e00e4452881d1d9523ae13f906091cf04740ca48e59a861cba471c00b0c5e0aec8cb83a691bb050475b48db834a192446445e18f021d94333456f8ade05042f048cd903a2222464c2cf190e09ba162d06104fe4482161c2c511920b0c5d983a1157d23264cf83a113e122f6763827f1d0d10ce82c827f22110b7676382971c9d0b6621982d905ba302245cc0891f4209ba07fca3101fe1fe245ac087014d22a690286668f830aec24f81a9056e0df44dc82f724090e9e34083a68f673a1c13e8e4e85d30e1416dc2e905b625723cbc78907111e1e5e3835514bd1c4e5f38397185d18be00581a903420e940c5437d8c0e0df21e4ce07000a001c181836b06be008410c8c9b0f8221041e4888b1f79084633c81f51526002c32d8c370f7e054418d86ed03ee188410886fb0e810cde3108336864f002c3df83270d490bf65f7864104e2003c048866705fa196c5f78271001e024437d8a750c42086a0c1c7dd03060b3a300c2cf1116060e0ae81828bc33a3474884491d1115be7bf8f8308923e02278c1f515261bb419d878103ed0b1616e82c5132e0e844de42bf8e1a04ec39d82be85d30ba416284f085d30ba457044f196fe0e5455d446f8dca10fe3de8776885705ec13c42eb8c0e23b2174c3a1072a30b49008be484f3008472082aa830709a403dc00b03de1802011c02304f20ba41758089030610ac14a807b1a0a399a03dc02304f20ba4175807b08560a5413688b8885709e40c182e905d602240118d19004609e417482eb00f609b4559407b830609e4011807b0182039421582bb02f6467421f82951172399a21fc279030601ec060842b057605ec8ce80e505d2008c6be442b84f2060c03d80c105d20bac0448023076610fc0728e6701ce002c7f7871308263f9c7f48041085510fe13c818300f6030417482eb0112008c1d9800b052a039473980e7201e35f420980411ffe10ae0578cd900be0f6a1dcc3b30182081c15682050562022400580af07a20f6c0dc818f19b221b4245856f0bd1060e13c82e905d6022421f8035030602aa169c0110855060e03d862f257e10fc2f0802301820aec1dc818311ca3fba0c1c02305d218bc03d80c1057605ec910868104f20bac0448b6f087e060c68892bf0f2a0b4c1dc85e1052a13c47ff846f200518be13c843f00a6263413c843f01c610fc02982e905d601ec1578279006a178404480230766002c3c382951fde105c2058fe70c5e3fa23c3c053006a0ecc807841708163ff47ff862f945a39b412f8c89090d178617480231fda0a54803443f85d2008c21f829511923fba21fce73200e109480742e984f201ec21f92bf0ae6369425c82e88ae748843d9443f84f201ec21f8573006a)) (q (ReplayFast.packedGroup 6 0x7662ef870e82f7173c3ad41398e3a1c7c2e0413393720ada043c64103ed008e09981d90046021c108821f027226a401c80b102f61a943e188ac843f3ea41b7900c842304cc0ec8023010e47bc44f8139007202c42e792e904e60b147fd413982660764011808723de08441dc813905b9084609981d90046021c8f782c3064e04e60d285cf23a904ce0058023010e04e410f8133042104e60118087027204cc0118087042347bc53d41338046021c00581330422087e01c80b102f6127c15d80112479084609992bf052a0764011808723de0c9c6a591d50b9a05ec44882ba8267021c01181390422076433c8023010e47bc1938133007e296a108c0230422087c00a9216843f084414a81d90046021c8f783271a9647548968e6d0b9e0f2c3ad92068423008c0438753026604e601c84ec82670a540ec8023010e47bc00583271a9600fc8ea82c500be44b466c85cf01121d6c154822102722c5400f830f02ba04cc269801a83b3008c0438e07000e22848fe91ef03b22fbc13e827b052609e20ecc1d90046021c7038007000a08443cb900d24f60c0c1af81a10432483c44588411ad508460118087114247bc53d82eb03b219e41d98023010e22848fe91ef00160a4c2b9821111c60adc45289b90c820a44421821f05c5084617581d90046021c70380430012181c8fe821105b6181c839866685d7008c04388a123de29ec011808703b20c0c1b2867923fa0bac15b9197137206a4317920505210bae011808703b20c0c1b28e07000a47f419b82eb05b70a4416d862f0c82483a175c1d90cf20ecc01180871c0e001c45091fd0c0e1efc37d85c11116234c25f42db8046181c33341d98046021c7038007114247f48f781d917de227c6ad874f103a07448f483ad01d6235464d889114f609ec39c41d98046021c00581d9074e0b6c175875283b3008c0438e07000e181c45091fd060607643a983c90f2d076683981d905fa19821b2c6791c0e001c45091fd0c0e41cc17e8666864f0a54149844285fb493440e920511150b6e789837c858b0b6c16284330772105c072856285b709ec14a907920d6105c20f856301ca3a52161c27b052a372215fc35514b10a5e1d08a5e83b3003479040a780ba2022043c0a70046021c0ec84d906ca0a5c890841b221107660538295010e0a4c7ba802309b2106c7b0414f834e0b343a240ff8f02199a053c087014e076407f802303da464420d814e83b3021c13d80a705263c9401181ed2322106c78f418395c20e545f240a7814e060c5f781d919d50a865bd834d145d076605380230496093c0c1864104e2210c5f7809100f6023400b800f154207bc64c867503b2008c0c18bef01221904138807b03de326400588ce83b303a40dc8667027a1c2437d40a7810e008c15f80a7004607b430040a7810e060c01181ed04f60a4c0ec8bef0122029a0ecce491e4a107c8c88f1e814f07640c182a11aba008c0f7800b0c8209c47658265014d0766043802303b20afe3e08023052a0a4c1e141d9804607b48c881d914f509f63d980ff083e053a0ecc087004607b48c8827b0526076413cce491e3e107c79241d9810e20740c1802311da377c053414f9e8e09f482c40ff9ea209f483040a783de0bf44dc864104b2199c1819204810f060c01181ed03de002c07f8279057e0b6c8ce80a7033a069c0d488b5010e0f44351805504de0762053c279057e060c01181ed05b60f9c6ae827f03de467407f80a70d12053c04488da84ff1e443d186a4829f0b1420d8432814f008c0f78279057e07b416d919d01fe33ac4c680a700aa061c0a781d9858a10cc161840504fe44420a7c2db057e263402a8183004607b41f3857519d607bc13c8d5d233a0c9c127824b01fe3c3c13788b90e5e210c185814f0802076486f8717221510068729121223a448c1ad87550f0d076620281d887cf3e4c96242bf84f203fc0c1802305b6039415f8563058a105c26c8432877322f421983e7083e23aa16dc0ff004607bc4e74279804607b413c82db076f33ac05542db98da03fc53d427998da03fc47a827885b3146c00d427998da03fc01181ef001609e416c82db0dae233c83e8d1305f718fc83242db81fe31b416c827900da008c12781ef20da0bec0108c6d05b2044498e8d1285b336bc2009119080a4432161d06120b2101482d427998da2f7407fc02301fe07b40558ceb01fe060c150827904b20db40a7855b0ae90a861b482c281ff09e414a827b0306008c0f681ef01fe0a84072919d04b20c0c6e4808904de22e40ac80ae854303fc14a827b0306008c15082bf20f2158c20b84d920d50afe036800b011206941378649059a2322150c0ff04f20a5413d818300460964399830311723a5483c84250ac503fe97e827904f6060c01181ed03de002c63691d105b2039406f80e704b21ce4187831106060db407f82a10d4212d416d80a307720edc0d58181057e0f421faca4702310afe39c82bf1ad6199c1fb87810a4a14721dbc3b7085e06e21dcc20318890ede20d841d1d250b6e568921a854331b413d91d101ca198c33288ab054218fc16d83b7030215ba1dbca7705d316b400d42db815e021c16d42d98306474463692fd04f6008c0f7800b05b21b5c4d8824f05d20edc467907d0c7e41942618d1307710b660c191d118da09ec01181ef05b2) (ReplayFast.packedGroup 6 0xbee1c7839d15ad06d61c98a08829f17e45ef8397181903fe0da80ff029e008c14cc4d9181d053e0a781b501fe01b47098c6d00461f043da90eb0d521e4401f878682c30e6c1d0839517d1053e0da80ff0d4e1f04303866705f603fc07686a70f821e0a07fc1b501fe039439c40ff829e06d425a80ff02c20a647368e4503ba093c689846d8b1635aa0b0c7c303ba2c6c352838324761914413846d02c201ea231c42f194e107c6c744199e4e19048e880890cce404c35e922085b30834438414f836a053c39c42a984e209bc2eb854a84ff1efc3bb414f836a136425a80ff2532008c036824f0496039414c90eb1a2646cc685861f0fe6053c3508d6b0df626e4154828704fe40fa154c02319a63ca420c82a884ff008c143903b1aa20b0c2f084632089053e0da84b50532344c2eb8d0b0496488407080e901ca136407f800b04fe0fc458d814f04e206e47c783890a4e0c2416c4299836a136439740ff80460a648508d7b036a002c26c90950ade425c25f824f10ce03fc71f456f8046101485044e78c1a467214cc02305321fdc4494299836a4a6401184b509b24254850829921461a7c3508405212e12fc736860709b2008c6bd806d049e03946898d0b0552421430f8d6b0fe6106639e85e10586343c67b429989b2425420c9097053212fe20f8e9a853339b426c9095049e039468590850fe60a6220cc4d9080a425214ccf2b08ca0b0a0dac1b5083231b414c871c88330a6412a81b50016008c3538ad301be039c0448bdb0d4a1c748ce80410b9e02bc0d2875b040e1a8c8b78105003d0eae38689de85bf426c74d8419212906d6011829901da202412a800b01aa19040da81510d421a7c5d7860507c623dc8c8831f000e1bb45f7820905090a66005829905be0db45e180e5022a18ec33a853307563daa16fc29906da202414c806d0016094c16f81151d1e07c429985431bf2180c35d851085bf0a64129880901aa190429487c300de01b400580e901c205442b787250e46081437e82de853301bc03684bf0532139c12680230d4e48848e88c2318da1f0435687970d4e1e1e6b5878707b7037407187d520ca47cc1ed92328f0f1e0c35346ad9082426a273c299097e1a9c63680dd01c601bc036800b0046094c0fa8a930a9e1ab4273923320ca1e1a356d24703ea2a4c3538cdb0d59153e2a788ca9127426c8508841882e42523cbc0231aa20a04695429985320d8425f80d50532008c12982050c3641943cb45358046225a14cc0d5097e14d4126884081ab008c44980d505320a1c7df40d580460352420d2210f82202430d88409153008c454829908423f6a454c4211e6d2106832878380461fdc6b58d130f6914d625f8cdb0a691b0e36183188a6b12fc64e800b0f064884104884120ca4ae429a838905ee07fa420cd1300461fdc3da4783897e202403682530f8222fa25fc0e5101221042948361097d14a65508782897f12d425f852901ca20246b58d131c321cbe0118b928a531e4c420824d01ca202470c869f01c203a425a92990016008c32e823b0e7e1cf43b586251372343c67b8d0b11261cbc5688aec897f2104126922101ca202470c86a10d3e038407484b500da008c2e082a9097e14a461188931ade101482082811fa9229607480e500160b24522489380464b62294c5c100da002c320814f24c6199c0dc83890c0621b4294830505b112fe07288090016277c38484be9083039440486a10d3e0384074806f00da002c12981f5152621049239073041208140a888930cce1744190831905be03f41c08740913f008c8428f2905323f3a16fc32105be0c62449c6a10d3e002c14286ed06312106072880904a612d47368e190d421a7c0369299157a2102438c65b0cba08ec1f3484183ea2a4c011821b115e17343108d6b0e7e1cf42f092631a1e33dc16188709013008c4498fd11e560a7485148078e0204f23e0c7bf001a1aa23d9c7bf0cba10ea3cbc7f70f0f39b43da47838046354496e8cd28883111c22c84411e611d860ca8cf88e73136438e472f80de01b4164809704bd1c7e636871d80462eba387c42121591c16093801a8d5b086c70288ae85874c5416186ad149d0b0e161930a8c8f038c32346d78286051472d466b97ea3102334ca190a7a285a233c50508cd198632681f684eb024413a464781ba03f40ff42b18f02198a128c2b104a1180638682c68aeb0ea4390457384a6014c2b743db81462fb41ed456f84a611d666a879f0f0503fe3e186e90db21b9407f84748ac714f452a45258a8a31fa28ec0a307b5144e67d8d6489871cec05744bf8e0a0a12221c20313bd06d60d181b501d510ce4d98a1c805b00b41fe440181ce037c0dc43e785221702169c00f05a50f9622e8c3e87931b841a94219854a000c1d985c105760a4431082188787394420d8e54877315145ae43a7869222da1bec5c304310b4e00282d2833340bc38481f6813b066404e436f86de3d5c2078f5e86df106c3354327864e294c60a8541182d0d963c38c2e864f144c2a6853b183d0afe5e082bf184d0bae2ad8a5285bb147c28d85b3099e277a16dc03f1a390b0e40382c2858b1c9c00d42c386aa2eea15bcc1915020d345e942a98a320fea14aceb321f2104c87942938c0e3262148c70b0e0e07da13ec60904f31bac1f2421f8c8e1702108c41b1901))) (q (q (ReplayFast.packedGroup 6 0xc02118d2070bd21dfa05bc0b7046109e67d882790e4d0c9e193835086b31a3c1ac8fb2846322b41188ab500f108c6011823088b7170c22d8a68846322b411887270dd614de2a4834b919e155c61f4231846206f2193c327098e28e41ab834b0a6e28da456c023115923d679b8f9521aa420c856816f0eae1f02456c8ad016f47bc05b48d3853a42da456c0b7115a136a45ac077115b01545c940b7816e202244cc61b1a0121562ce89fc86a322d44658bbf06a2294a27ccaf310aa2c2225ac7bd096902e627c89a30a02434205bc023016e386405c8b9310ce2f8a3f5c6e50cc902de05b807923d202e23f3c8df211e1c5484942b18bb21382115c2ab0575042e67486030eda0ac205cc5930cc902de70c88a100f202dc2c9810b045602e45a7855b142508ae3f580530fce483406085cd19320ae2085c231016e06f411588990215197e2ef865e816f0dc403c88a10b26234c2c98665001a0ec405b810b113246843868055115a1d94974801b0206147a469c60319320352140c00b0501067e0cf818a80b732d402d47db80161f6a2c5c36d0b1502ee1b080ba89df002c27744b1801612c2239c00b08e51f760118bac81b7008c06d47318c3e464a1d1c63f074510e62cd84388a8f008c2a3449f8e62127a34dc7b90d351f0628289ac85a31c34168426180160982114c8d304511d0e3a187c0818b03143ee43bf80460efa479c65d0cb6002c0fb427d83ea09f226ac4d513dd1f5627a8a4882370e7408d433987620ce234dc62b0d35164e07f8078829b0dd40a644478b261f5457b44418882111c85c844d1e6523c617a8316819f033c0dc47d39fa642bc14e8f2c8bcb002c2f247ad8a36147c2d484e081f71f4c66580fa8f531ea43d68c2e91d70d0c78a822085530aa447548ed8a0e16da22fc61d1579116622c8f39244a3cca22cc45921521194863445988be1164857435d8b7e2872154c2a906ae0d7461348eb96862dac1ad8a18871b3c541c648d789b2096a26ac97b0ab6155446b42bf89aa0afa471c34d17a1236e60e8a85069a2f5a084c1090371234e549822d044e329a114ca931aee08a465548b5916a2852467c54914c5232e1ab834b146923260058194832f361c0cb48a9a116421c22c8f28912f225c596839f07222cda44bcab7154e2aa23eac5a10b4a31e21c5c73307151f0617c838682f34a840bc479794b2151460f47839406151458046ad9366131a330c2030a6117961328660838b071452745978b2e394c2258e568b2f11942268ede8b27164c2cb42818f860a022cbcae70b2a165c5774235846a402a140c2810d49171e3d685e50b8d170e29e855714c90a1632e87bf050a08ec817456f8faa1fca2a7c0e901c206e216cc7bf03ea2a4c0ef82d8833306642e044b5875215d43b385c08833028c052801e87b70474091801e8747181433391870e7a001c7dc42818ce619d41e4427d9526170a10cc9950c3a0e8a07fc02301fe09f410c91ef11422eba10cc6ad0ade09f41ed865d0cb61efc25a800b01fe153c34f80e701be0a04923875b08321cfc0028218850331b401191d11846008c3c18281207e107c74247839fa6107c73146ad896a09f46368a7b0adf09f41ed84b501ca31b444b454f8f820f6e25a827d18da1c742a7856f0f2e12d413e8c6d01ca00d40118d6b0f061ed402a83da8adf12d413e854f18da008c61180e50d59153e25a80e501c609f48e8854f244112d613e802301aa12d4454865d0ade222c0039187175d15be13e88a90cba12d406a86411bbe4a6400580ff0df60ea4148856e915309f425a80d50c82008c47b8bae896b09f406a8023096a38644678b92896b14d4454802304fa12d470c90950f7e035485088c91196233e13e864101fe3a0c6a048c984fa03fc91f92e917dd12d6011827d01aa19043338605212a42844648535096a46cc465c405212d23260118417214123160058191032600dc1e848c3834e025c11048bf871e0e6c56546f58c061bd245ec3b10442007c0dc8109068d14463e1907b0a22180c39148b994322d0c1a68b26916b2cf41a68b24825703f409540758d1201d22dfc5bf254d1aae35a86f48adf0dc407f86ab0add10265ec8beb0812230a456c03b1e691c26384862491570ebc180489780461efc449c6a910e319dc40144a180463cb47e98283207d09f613e86a680d7002c2508776804f009c035484181fa041c28d47cd84420dc21c1c5cd0bb21bd217dc141199d05860b082fb15920e5c57242a99bde296213ec27d05521f0c07f838323aa182c420438384fa0aa43e1802324761a947878ad284fb09f41c183030dda1f3415487c301fe20741f8923b071202c21c1c27d03ba0aa43e1838305461a9439186730dc11f3615487c301fe1f34420c3530d4909f6680827d05521f0c01182a30e422ebc413c6eb23c909f615487c303c20e0c25a8d1300460a8c5c9827d0e411fde0118cd31b220a7469540b184e209bc2e7800701611f5673688988f0f277c55e8e6d1329152e4ca89de855303fc15491ef0a961c7237ed1ef175d1bb658d8023171a47e2154c2a90d751af60118b988d77008c56942a9a5320aa22fccfd1214208f474d42a98546152c25a80ff0bf22a2c55e8e831cda3bec15445f985c60dc42b7d2a71439152e25a80ff097e47bc01c80b123661cba25fc0e51011) (ReplayFast.packedGroup 6 0x37c52548d58f4a40445db8e748e6f1cdc12a48c380ca0ad245fc243046e39ba45cce6b13bd1eb642087ac889b3cac84a844d213122d695f9069097522b69038bc50efd22ae2a487710fa1032e065821a83cf079c30e433599b246849784217890a120c0658216819f1f5c19a80ce9153481c73682611ae60ad243dc1a90342062a436c065231d168e7ec90cd047a3a8a1ccc5a30732106c2138ece8733168c899841d1dc506d60da855b07311e0e3c185570a7a27fa433c61d042635342f5c0570915031e06385ea8e130b04384483d8f1a383a414c1050e81207e3c58d528e130fcc384447b885e107420d8cbe8127024c23d45a3884610542108ed2830b06140bf81b88b4308ec3bc459f8b3e168c2d08b508b3f2adc2cf8aaa8fd71e2c3f5481986e2468429c457782b615da1dfc00b0e860e1415583be888f111c57347eb8f261e6c0cc47d18f261e6c3cf81988f8b113423291568f6f27a409385091ba51e3e0fa8a93030e06043eb818703021e3a3bac7750d4d178e32483810bc61d023cbc4910af9095e12b811a8eeb25b425c4763917e261c56c4725934e129c2578b4a8e471c8c61483a115bd1c8e1ce839b16191c3e32b86d28daf02343db4297852e1b5c4fc429787360a5a1e1c3c3083a109c7af46fd97aa0d3460d435586aa0d6c5df447b88f606e236bc39d1411087e10f91ca8d871b0c1c846d59e5240ec14390848d9f096408d409b8136006600c8ac313f20d5457144a7894e128c4d5469d86820cfc14881af0c7e230a1b2c3a107360d92346c8ef0ece14644794687980e2b1c62a466986360414167458590da1f422b1c59d0b0915363cb85570ac50e4e2a68a5f072e29021c8c3191be20c820dac393036a297c1c88a4c87332b541cc45c98ea6303a2e2d2190d1a17a22c9c0230b2516c635e84270fb9164e64084270989131e0c480ac864f39b419340a7814e122a1fbc0ff13a50d7607f84b8868b1c0476c43278fe60fdc622861f06890af634180cd0579046e01186fd02360d720f4c6d71f0d046e08d81e90e4e1bac66a87010e06403419341e983d2046c39386eb19aa1c042df84c6877319a42ab83b88a9b0e741c78a4c8237008c37e811a898b3a9c731829d1c9511062e28a6a877f06a415e437b820a0c021a8cd0925aa16c20f4c1e50b25046e2df811a82a71b542e486ce8237287408d869d02a61c9c36486eb0dca131c22087010ca61ca43e28351142a28442ca83bf073a07a21a8c6e50dd611042a6814502860d443438b3c82a72d6450d86eb0a821c9429988c716be1c0471085c116e21f145948b45107a131495a91ad077e2ccc5fc8b6505ce20a40a9837a8d3b046c50c814502861c9c37586e5098e2db438087290f8a22e45a18687a35a0e741868e5c8c87008c71b411b8e4e1b2437586e5098e2d6438087290f8a190c220811b1c11190e5ac802314322d5c5b68b430ca6070c406839d1056220c3b1859f1695176e41788790bb517163298a6e8237008c8e1882b11060e7408d85c5199918a68968dad1625176e01186530d2d164e2c98427083a3f8c8f790ee8b27399475a91ef08363aba29fc0c11c4513b66bc8d2289cb0e1c1c48267103d0e662768be7073230ba015c02b0bb613ec272453b882a45c222ed22b0ef10f961f2845d188e14ec53444ed95aa2b8a17ac2f51031069e52a853f14b9067e0d3819e8213128c633407780f201dc718802301c6014402a80dd01ca00d427692e9015e1a8c63d87b518da136435d4105820a042226dd1e9096703fc332418392ba060a22cc0ff0a921992220cb5b0a9a287a21bc21f086d0f9e3148a6c86ff0dfc7cf43d58f7a1c8a10fc643043d0f265a684ad16950df61608f4e85531cac1be4147828e1c3c8544147882a042e20d90c4816f263c53584b314d101de05b807709b2202205bce1900ed025604a90ef080643d204ac40f083643a203bc02300ee00e445a4077812a4ba405b807706fe3e7c0a38b9280ef164c3328b930216025497480b700aa3c5c03b8cf7006e314a085cb93012a4ba405b810b06fe3e7c0a3c477261e344a085c05500ee00dc26d809519221a7497480b70b263c5c67b810b06c6219c3f581ad0cca1d94455831e8217015403b803709b602546488079016e164c67b866523d21dcc3b8876b063e0dc419883330762051c2a74095a5d201e405b859308b211045fb863f02160aa404a8f4f001a2e6c2994095816e110422c859300aa01dc01c8094855302dc08588a900f207c443d92e9088211645fb8c9d11aa07443ba85930552181c04a410b80f24ba405b844108b22fdc31f877502160f547a7867f07910f5697480b7088211645fb810b06c60f547dc869d0b26015403b84db006e1fac0d68bef0d0e0c7a085c07903e221ec97480b7088211645fb8c9d11aa07441b88abd00f207c443d92e9016e110422c8bf7193a23540e883710b26015403b84db006e042a1acc3b107cd0aa6220863f10f63514171835905520a4425485491e6637648614095915a025406a48ad8cca11045fb8fb9115a233e5f780d4915b0f5495c82f117f91a3e7ae8bc486ff0dfc9438f3886ff112c1bf43d587aa492a2a4c00d0ec9042e332800d0762042c834868f19ee1dcc2a4468f8c3603522a4c31f06661d921bfc4531e59042e33283b1066e042a13bc37f04ee)) (q (ReplayFast.packedGroup 6 0x2dba09ec0b10146037c052800b039a02bc07f8371246e00543c4878d05ba4b5435c86a305ee186c101813d11dd0b7605880af06e2005405180df014a002c50786bb23de47542e882dd08860b5216ed2370f16028c06f80a50016073453b8c0b05ae056c39b84df0a6102c605782dd06560d1c23c881d14ea127418f80b10dd911e6195834708f20c0c1788a0f0d7511e6073832b063e00fc54584c2868f0cac16e800d08f20d1c24ec30310110d1e01182dd001a0cac23c80af063e47bc29280ff068e12743164525815e0c7c8f7802305ba0034195847906be1df42bf848d0692368424ec00d249a20741bf92050bd111e68349013007e33a2195c2dd015e47a41b842dd815e0cac8f782dc865711e400a835f015e07441958213086511e6057837101fe0c7c67482f11366008c44b84ed21450cae05f85bc85fb05047ca4129895a281a090c183093a281a089c27304de192423c40af8172002c0578113023a048c3b04113822602e41878305015e03fc33281210656248c00682fc824303fc089866501720c3c18280af124604840058129032a03fc98f81ad0fb506160e68191023a048c0c2411381720c3c40480af822602e400580af039a1492057c0b9007a0d8405780ff0cca003418780ff263e09548098552815f02e4089830f001600f429281cd015e022435d4525807a270407888e70985044e05c80df01ce03f41878361001600f407f82550b72044c20087d7003e022c25b82ff240e2c7c24543018a4a2a6216ec2dd003505b604489ea81730d841b6889d017205b407f81cd05d20b5c95e877d03bf06b4180416d83be03b444e81df0e72165c971816d01fe4c7c0d6836104aa242c10d87a10731165e05c889d06c21ce40ef816d24561ddc3c5800d06da09544e088e903ce2a3213bc39b12c502e61b4836d03be1ce405c8277039a09541b6836103ce270445c859684ef1ce40ef836d06d202e412a836906da079c13b4447917e30bc1d08ae2817303fc332825501da1ccc69687c90412183c46085b7004602e42238691213d23060118e6d118123a68098041073109de00d89c104ee23064e080ed01fe104c4ef848f0a5e007213bc0ff00423d3c24788e90a5e16cc13b460f890e481c3418c890c1e171209ec05d0279104e20990c484ef09dc494489d8e720c7a209cea1082642ca3f2c36d0fc9222e00b82f71115077e0ef871c8fcb1de483b801a83bf1ce418f836103be03fc30280810c7a03fc64c931f035a0954839821b000a004418088f50fca20723edc7db0e391106220855b192e31743298c58888303fc44e80ff0881077e0118baf124a039c06f8739063e04141b08255008246740ef85d111820c0410380c5003d23062e685d111820c02492c7391011232638086d0893b12744648acd071e2b6a464c39507362f823d6c0ff091d1a2e3458ee88e6f147c16a82030f59011e02391908b2f1ccc39b418591920612201c40321290f262cb8924821304241e4492b847a3b32494d1591dc2104c8a1492783be017c00f48ad8b3a2b122f9c0c9115917be2f985ef227e17dc89e45ef8bde17c48a046c180461b02480c0ff120203b2490c60d111d22fe1ce839b162108d645f8234921f3dc4805829d22bd126624c8bcc8b43199498f85a09203248407548f58cca06b464c890e8a8f24042088427216906e63378546812306e408280908b2316442ce8b62868f434c47a90a0819f002c11080cf068d053e1bf814e81673b540598ecc924b3b5476684531ca119866928fda89a7005c26986609247245c06a4569815a061c2b448bb840a4afa43fc63f19ed1fde95c91688197032c24547d3a35a14e22cdc2d10a71027604e887e846b08d4774458d8b3a166c4ee43eb933a266c2cc89a084fb09f410d410f8a12043a13bc27707d62bac586858d160516062c089e50fee275a2c0c7d30b011fde2c689ec8fa716642c189e68f5f16a44f4409790f6025a2c7c0230fa510e632d88ba84ef10e42c74091812209da322c0ff0cc508ae005822a8b17002c2c540bb801602ea321c7af0c8514a629487f685671914159491f86c201da458c1e31161021e0f0808682a3077c0a84113996a044a460c3af1181144628886a69177077c45d44f183c613c2035c7bd00d51ece3d986a689cb0be427245318a6214e21b2c36500310a861508b90923b008c84d8f33050e410a48dc38f159d1b5601186d49233006401184aa89df326c32f84ee824b0f440c8411f824a047c00f49178c82218c93149159c6602b494683008bc7178c2e049139f76186a159c2b31c4524462c18a968fa31e2c3e8459f8b3e111a487d2010601243691a815285cb0a44172490b8602031410d458f935e163a484c48b035249c2022c009008a2e8a482c42108463b1204bc157012d23fe8c684850cfe0ff2086c6c5021a23fa309c6132181240674f840f1d49219e896877f10cd085e243861d042d23fe06382c1231923f68648759218523ee7368487066923e685088f7881e425a479c0091b991e5e063848882bf057c3cb4555941615542ab8a6c8c3f187c94d48c388363cb2454c42f0836363a28cc51923e50bfe17f92f08d8322a420e86c091533a7420890a485ff481c45440c99572032406683f884c3098417f88c2915322a473685cd1b8914262848ef28b1f315c2c78c8a91df) (ReplayFast.packedGroup 6 0x3fc1a342a7854e1a7c1d987670e7e100412982d90d8510061d9865d01fe002c11d8793054e1a7c38e824b0c4a015434c43b38de21efc3bc42a78cb6197415387bf076d0a9e00583a90dc638fa0afc0070116057a13dd1ad09e21fca09bc137067d08a65eb834d183908062288599122106c684a841b214104c60c4877c8133122c1ae4033804600cc0c481b108020ebc1d68d7b015a281c0c18763095236140728462806702640d884f3085e0804098822917fe00cc0118d951aea362c2818d610ff621d42b087591af508a61148b73013206c4279820115261e641d7879107660c3c3bc827b1aee36fc6d18d571b321d641538375170d09ee5b98a93075e0ec413d8d951aea35446bd832506ea1d645dc427b96e62a4c1d883ad04f60c9422e82a71ae235643ac884484f7366c13d8d5488bb0ec41d983ad16fa2dd45bc859908b908a65b98d671b1609ec6e84131843a04c41878077045104c610e8077026106c6242803d07c206c43cf850f151112161008804880303fc3d187910d4a08043cc8791035600f46d580ad098e1de42bd8127036e484c27e4201862a121420083131b7232ac20f820088031004189890705c5121603b84018626223454943dd806204648f883dc84eb26340298338830b233440e874f0309062e3ad827503150ace24182b3090903ee2af80fa87df02bc12d43c58bfa1b4a1dfc1410fa9020631f808085c320cc90042478d5e0fba118c55713f5059603481c30f7218ac12382e081930ecc32d865d00161a7c24a87eb01921a8490392bf0be608cc118820902ca17121c0c02311510bde24b8408851b18f41e24263849a01da000c4fb02e60002130c671256506562b68bc48323093c450418d849e02ba0aac1551dde106c76b4155883a109c89f41339ede14e2091c28d00e5040678488b281731e2c2b240a7843a01dc2df4091835e029a01bc03704c102361c8831905ee0e041314083818e0efc1c64037806e181438e403780ee01b403780e101d2039404186050c0e180c2e885cd006e126c129810106324c8c420890b0176023406a4037806e199403b824d123e01b407080e901ca18143038603001a25f406a8aa11372245c30d873f060a1614048835d11b214ac3b287e4810702e413085d5098602e40418261039a064205cc08309ca098401b86070c06175433280e5014a028c09980b90b72207c36881230f221e643bc412381ca02bc3e684008173181c13080e5026600dc332808309ca181430185d10a3e063405c8a7702b6055440f84df0da22062041c261006e181430386030baa173433285ad024602640c4818101ca02940518083080204cc10180af1a721ab2091c60304c200dc33285ad0b56174425b88890a1613f43b58771039a175408e8123001a06542a4818519f21a2424c801a89fb1e7c0d888050a6112de13081cd0baa06a425b80ea89cb00dc6f544c3903a12de1648076877f1e6c6e1848a84c3130401bc0ff0c0e098409983bf006e127e03b851504a50efe301860704c20c8219cc25300ed098607f82dc82bb230c79b413384b6046a046d263011a0ce2022c607008a21ac099404582ba00e43678607060601141df415d8c0e0984320815d0cf2198a0aec60704c21904703849f02ba222c90287f8893b181c00591fd007e12dc24e8f270c82022439f84c312fa02aa261c207041213940fb44b7807e181c25b8c630cca03fc05544b78cf23c8224ec03f0c0e2124719886b10d912663958806892f344c1cc435d86ba12da172c65b0cba0b9224ac3b30f7e170437d823b04121ada1fac6b101ee0fd2170c2e106ae0f02249c077023511ee03b80ec88f301dc07842e3875a0ec4171445d96ee0d3451241c5838a301c0e18a68838b072c0e2444381fe124c4b1834d092e03fc249834d0932189a080c00b06420c6408081fe886710cc5588b6d16ba133c2c84433886616742c38b61099e2d9a219caad156e133c2b142af80f2046a149c15f0b69016e157805a846703243bf40458c820a4c30383b301fe011411943df85ba0e621dbc6a920fa21c21a3c2dd0046051a16ec2dd0e5a0114636898d08f50b760228a9303ea0b7470c860509b20f7c12a8d3685bb011416e83ad0766125445442dd808a14a4127847a808b0114195804519d612e403c824d05b90cae01a83b685fb117418f42dda57e2bfc467428380aa4b1a022c2dd015a011436d84c109721a843ce869f0506130434f80450f3a1a84188836104aa10e417e4283a4fa180c00582830dca1d9c32d835906e10a0e3018d6b010e481c14142fd8c06002c6b586670972021c1eb863d240e0bfc2f588ae85bb011416e876d0de2130434f868d24a61b0216ec04509821e7430183111ad6021c06a42b9a342277a147c2fd1d49011638f8044850712545d74239804613f209ec2831d090116260869f0d4204f438e804506d20d7c1b5927b23de068418f828f23de18148c8800508660ae404386210bc5011638e84c10d3e1a8409e800b2322136425c828f008a136418f860504720b72022c0050c0a3cf41b187210dfe15d41fe8045010e18fc48442dd89b20dc467484328473002c1b0836d01aa19042f187d113bd04f6964871c816302c4466800b0162073405780a501be028c09e822108021a8c1e8820f0e8a1aec8f780ff06be02bc11c420f841e)))) (q (q (q (ReplayFast.packedGroup 6 0x136407c8eb9032a0c44764805d0062041c35886930a0a0f340238191195a32c407b81db06923a1c31b802d234e119c1ee8837107206ec40587f510ea33c468686d3025e0de41bb8751011e0a2c0bb408f8df21fb43f4881710d2185c196402d832a03e40ea8e870c6e136475c83111d92017401881070d621a4c76180470322115c232844b1d7e393c75e803f011e3b049198ec91d7214141e686b1195e076c0b38187030221643ef884f0fea240c308852107da00b475d408f807e075407c84d91d7206541888ec900ba00c408386b10d263b0c657830f03ba023c91940f9832a017408381d506220e5407c82891d2d03e626c86b10bee1d5c07c80310a0a1f041448287078a059c7248885007e20ec6e592331d190e561ca815583aa0c4426c8154872b0654083805d0d6217dc3ab8395110214043694395832a136408381d500ba202c686837302f60e5414f8e50872b1d5c1ca87c0832b136408381d5008e01741888ef11d8e3b541f18e9507be1f0442c87590fbe1f84775880b109e20e468691a706e605ec1e48bc5032a15742668ee687c70c4402381d51de2017426c8ed50a0a041c3588ec706ea3434408880b0fc6220442c83a107890f7e0b3816f1cae0f3e01f92fe82f70c440bd4287805205bc1fa417b82f6088a083c4d9060607540838ead083a436a083c30303aa109c20d8eaa811f061c045856d249e041c04785df0e6d0926124912c829b14140a641fb804642820b8c17102e605bc7b941719ea605c488f41918bee17f4884411982de00a407b86b106ea214408c414d8bfa03dc35881fa808f064426c839905ba02341e7804723fa22840118e4b1d0a0a1c74d404786220b74023808d01fe0f3c303805d0606093c0c686631526330c2178cbf195e329465486310c2a0f342fe814c879f1364030871c80bb0c3c02e83cf00463e5a1e7c607079e0f7c0f69187068e0c44187818d085e347c20f8c9e87bf47f418783df011a008c1f143df879e011c1ef43e39f123df41438ef4879f136402e830f03223ebc20d8fa2877f17dc369923910290a6e5e28f5d0bd1088e16d8b73031a47520f2c64b0d1e1d6a0eac24f00ed017618780231f120754187829f00463bd48ea805d1f290756188830f053e0754011824f1a063bd405782da83ab008c1878f8905123df207cceb905123a22068c3631ad902a61f1832080bb017420d8f8a80bb01743028f970c1a3ddc20784271f1a396c14e84511de901762108f908093092c03b40278c9e0efc0f28c8109ca112c22984e5088a009c1df829b2231009e27e83bf0bf6009c6a7927f24b61004283915d1a9e0124777814109d603e402489f31a9e1e92024cd4f1c7a13d2013c4fd077e142c01392ad111e141c2e6805d0996012429091f280bb039471382a6804f142c27e8027009201742788ee480bb104492d8507229101261df84cb0a46008c85a40278a1614041df802f008213f42fd81d509ca0f3c8ce925b0b9a141c2748cd907fa0124007805900ba009c27980f9085a1f3c43a86571809009e7138ee5206e0b540a082230152034401344e989fa496c283850b077e148426580232195132e28085fb01f21abc265884f0cae2204274450b89fa49fc0118f9489fb1394227802321990efe272844b089e0efc89c84d92015045e07b86b1022d0efe272844b077e114a27dc5ad0b562642229c02321590efe2728445077e136480243bf89ca114c27d83bf09b239c469d84f581ca0a9a1dfd27f09ca0efc26c8f78877f114c27d84fd0bda18346a7901124b6141c80486af01f214041df89df0a4213d21dfd25b0a0e40246a79011004a1c441df44fd88a6467427dc4d91e1913a62748c0489eb132c585885289e717dc35784f5099a213c440870e89e3141c92d41358ff621d43fe802f0d5e04d412344e5804642f226fc8a500ed134e019864685c3002c17044c78012134a261c7070d8d0ab601982ac81231e6c04844b79a3a023607f808c892f19a419041e3839a1472092c00b024904360f1810c88170d842b742f781d200ec005812524fe11ca166c35d0d4d086e10d90f5081a3ad210dc40b084a3ac2046c4c3096e199464c8607011a01dc1268913043647440068111091e14d210dc077049a25f2046c4c3263e12dc0f0821b011a06740d482cd08f1086e70c864104e217a424382f6811b326430381ad263e1994261849700ee0ce4037806d14ea023410d44c3896e32643028398896f00dc64c44a9a57e0d7224dcfd708aa42a224cc0c10455125e3018c9885830b04088449590c212b415f448586d201da211c85718de12b4635416b8c0a05aa1f9c48507e6008c21184211d490fce33f848307e612143118ba704aa0ee2242c0230b9a223c0a344638d32096222ed2bf0c46492a083d24f0ada177c04784df189e041a228c0e5080b00ec93a440180463e621dbc0351b550d9e1f9852c819735ac0db8667010e18fc17f9207019504561a98114854f263468b804f00a20b52002c2a709b2197444780ff04b60b7426c888f04aa096c8c380050f7e1aa461b86770a860d9c1978786854f008c07f82a70b161efc32d865d076e002c3b5869f097203242008451214229ec6bd9095080a066428c909688a30b7466485ad0ee61f9c90d44018f7e002c1ac858b075e1bec43181990c3e2e4a153c2a70767) (ReplayFast.packedGroup 6 0x33344b8401784be09141da814f002e008c026834901760312026c0c1009a4afc15a87ad011a422c0c688a2809b03b4131824b21161eb4903808d08d5005e001824504be0134011801700ea053c07a8205015e04142438c8905bd0416736810521163a642069088820b0ed4221841281eb02bc06082b5079e041a026c003048a097c0a780c1043a01b403780e3020a4afc8348023106a2dbc61a87ad06520dcc0ff90212192420485980f505de2004026410581c6030403a806f0256098c125810518c614cc00d4105820a07fa0eec0c1040a41a461a879b0511062e531834d01762f220a7c2c5015e098c25441259dd61a2c7514105820a0c72062c727008d01d603a81cd002e030405d80c5040e07ac0518cf9118a098c125831907221afc0ee8808818b0734060802316de253441a909719f247ac17b840280eb03040ac8075040e031414a407581820ad413390690cfa1a043ca8159039a0e2408281ff015e01ec128401781820ed400b906905161a0433e869100ea03140ac807b03d6041c03680ae80eb0ed434881cd01820ad404690690cfa008c5b7894d0bd2062c67c88c524fe053a00bc0c101fe07d41048205040e09a40e682a703d6001c00b826b0146055c0928cf904c6092c03a83910ba20aa411188088553197c40441eb839a0f6c14a81eb059202ba153c1f5041208141348207018203140ac8295839a0f6c2e9807d020a007a134c39b076a1a4414a873f01fe2be44fe8ac50f72070c011834d07822124416808d04d2205c03592f915f50a561cd891a8517030483482b5011a3c22083c0c120d2041c15a428980da01bc45e42879502155c63a4229876a0a1c1a688ad04510a1e42a8a84850b238c53f42738ab629fa12fc25f1739075e0a0873d03ad097e2ab8a26848b0bac1228ff714a6155c60b4249804640aa123d0af0836434a122cc1b002a2e7a120c27d04a9026e04d898a847f0db471041e784aa079c12d402f805e0dea095c02f025508be01783ee830b00bc0c2422d805e0a9a113c02f0dad0636017818c815f00bc05740b1805e02c2112c02f0ad1033e01780ce844700bc455421f805e20a2049c02f0125086e017821e83fb00bc16a41eb805e125a0f2c02f10810416017810483c700bc0f141dd805e11620edc02f0a91075e017843683ab00bc15441bb805e0a120d9c02f0a9d06660178198835700bc25a41a3805e1aaa03ac02f00e904e60178138833700bc21c4151805e05420cbc02f0fad065601785e0832300bc3c0417b805e1d920bbc02f0e8905d6017874082e300bc39d416f805e1ad20b4c02f0d9905560178688829b00bc12f40fd805e03f20a0c02f0b81044e10d8294811f096c1858089007e0c5412c83cf0226081c16d81e1039a023c38e412f83c209cc10486e082330aac926411787ee123a083c0ff0d061dec12940f9806e199a07bc59d0365036690c845d0c3501fe10e807700fd023e1e885ca80ff023c4d980d9048201fa06cc0d9011e26cc740822700fd036604789b3047e01fa047c9b3011e01fc122822d2045023e4d98e791d4a08bc03fc025032d01f618f80250635018e925861b056501760118f88809700bc01a8569076e02441ae4047808e0d5451a834f14a5011e37e8a828027004c26c802301ba037c6074013802614fc2eb802301ba030c44885468027037406f80130d7a10943ee4033a5d607f4501402f8046011c6bb80251a5600bc6ca83810c12363c2138ca71c3246746c8829d19a500be6c78d2b0066340c2ff802f152608940f587fb026a21d46c48ce11a8e35d2019c0330a51011e6c7834907022a4c0fa83af034606ac1d6822f008e35d4025805d0616094c6bd85cb112e1b94171405d808e35d40258d031a8e36241c08d950be21c5c12388870ffe036426c8d2a809700cc1848528808f0d24483804b008e2a4c1a481f5062a094c171404b808e00cc5498325045e0d241c081f5075e068c0d583b1075a365446387171656094c5988d7b148a486a023ca93064a340c1a4879107621e7c394871b028628f2016c1711f3a3be40ba8fac804b01740168155020e4c14016841d08a601fc0aa80470eae17dc083805d005a009459884e3011d011e07c815500fe01740168107008e0c44025860d0446018c1ba930520f1018e0258b3109c6041c0aa805d005a009417d404b81f200fc0aa810700ba045c025807d00c6343440887e3198e2162031c0f9020e01fc016804706e60dd40bd841f20f1012e0aa805d00fe00b4012810701ee011c20381190096018c4058cf11a1a0c8c1ba812f06e605ea097d07104924062031c505004a1f7c0314119879a03dc0ed87cb0f9e1f7c440880f0299045e023810702aa00b408c805c81f3011c07c805d03aa041c016807f02aa136418885ef022e0466982913c822f10ac0b780f70a0a0f7408c8d4b083e3db43e2928b20f103e6023831109b217bc083815500fe075402e83c30eae1404143407f89b201fa047c141022d01fe0ea8a7a805b017408380f703aa011c1818311069213640ca80f91d9232c465681911d721414016825d00fe393c0f283cf1d7a059c22583dc80ff141401883cd0d6203dc23283bf102a119c1ee87510e9a20dc41c81bb02d2202c43a8cf11a1a206c09792650dee208c4128821102e066c437832d00fe18cc0eb402d83aa)) (q (ReplayFast.packedGroup 6 0xbe00487bf107a1aa4352800501ea0d7200ec01d0012002c3be883d005e07bc24e804522e608248c7823b0ef21efc64c402f8026002400e883d0006002c19083a50576081c1ed8ceb04b50076001802f003a0022017c02f002600242438c37007a3c2431d887d06422c140b2403d805e121c0018c3722d2004c01e8321031214d201ec02f090e000c0048c3722d200f40f780410c5e32648c740418046426c863829f1e6500f601f8e33093a0b6c0328f09231d00be2d58873240e070200ec4c106ba03240804013802600944048013003a064c2d6800324a60d1a009c025003a00240018361002600f40174013803a01f400483610006004c020804b006e11a2009c01305d2004c00e8d928097010468e91a5122900f60808009000a4acc001872d0cb619743df8025001616ac3b591cb007a1aa40ca819906b2012c25c8233048100f6011869f11250076382801386da0026249801d0026000c16e8305004a002429a803d186e248a01ec025003a004c00182dd00120c1473e87f71245007600e8101003a0024012800305ba196c00587b3186e26d413880d4803b01f4004819309f6009400192410e96059c00982dd0ea6300400e40138012004601288088013000c92080110026002401a8041007a00fc03e83212456016403a846f24820dc203ac75305ba303a02cc0110026002401e807d245600fc190804100061efc13f82dd0046224a009c0112482124c009810102720dc2009c01300fa124c0128011000600dc68e86ba806f12dc0d68914805f1efc71982fc803b3f5c7c886132191004e249801100064904093813100ee0b749598371022a1722008c003001600440d481a1035e004c00e802f044a063a017c08503120f6c40f8057071900760098011010a06840d48003001600740c4811d060a0e9440f80c7019d00761b180250026004404281a10352002c03e82f5031e0ccc17985ab0b5a007c02c8a22802700440d781a10352490401e803f00fa33a40c7832109f603442d688188023124c1b180030022062401e813104c236ac01182dd07b21552008c025000601f417a8ce906620bc45b7802303fa283c3be82dd0006002c3d98c010d95000e92080ff039a004c00e80a50146037c00882d7001600dc30c8a771816056c03a802300061df403e881f064206b401782c723f9000e36e86e50de240e4930802b0cd6000c1528177026600bc0238a91211a2fc42c18bf280eb004401b801d039a0b5c00980e500ea02fc31a80ae817f00440e682d7006e01d453b815b0c32007400584190026037c9208371041e02fc37883072072086429c40bfa482004401b81cd05ae01d40128ce3017b01fc50e4075804a1ef4372836305f900de00e801100260394093803706261df401192b3175d00de00e800b002605f40e6801105ae10640cb80e50d9d004600e80a3014a002c00980df03fa08842d685ab0312060407f8075052a01f401b8011245602341a881de80eb0034110820301fe1dbc3b4816f0dca050403a873111dd00de009801d031216b405180a50016037c0fe82210406060414a807d002248ac2378538803b061400e80bd001616b40bf801301fe01dc03681b306ba0f6c05f8873086a00dc37640bf812208fc00d40bd817a45cc67c40bd839a01dc03688c4803b0734480807700de01b423940138026327444481cd002603bc05e80c108f603b40378c9d02aa07c40de88b11cfa05dc48e401381e202fc00e80ff01ba0fec98f801281bb03c406e895b0db6496c63685ad0ef903c60e6847901e201b400e80a3014a002c0a683f90592134c53b85ad07c2102200ec1cd003906f60e6819b0f5a0076061847901e201b406180a3014a073400584d30592053453b88ff0b56472c00e85d723e5066e07780c30f59062e1008a9a82cb008c401415182b649242be85a9231104e609c81650c061f0c00586d9087504e607f82dd027201dc0b286cf033604e48fe869f0c0603fc39686670c7a062a09cc0ff0e5a04e424e802508ea0cac12c413981fe1cb40b2898d0d3e095412d81510c7a04e20c5c7c304b60754367416581fe045416e8726829f01544c6412fa58e096a08cc03d1b55041e2879266806f00dc33141058bfe04d207ac0f50f261d9c390801a81eb196c32e86770282002c0cc83a90a71031610e808f80ee0d2408d4075a396175c8e581d9043501ae108858e802f008c2f340038006005c5ab8557142901a607680ff0cca013600980f0802f03fc1438245009a005c1a488cb137e0d5c53f84ad0c5617d454285db0c8501360e581c314fd005e1228023101a20bc43c801714fe12b47e38d32802f09140018023101a20bc43c806902ca155c34d854503ea2e7462f8c71057a0304046806b009a31e403b801680d712346998655187d013615e8f41090e17a4325873f04e601ac63b40178c56194c7764003848a000c12f8017004601348f28bae809b0134060826300da20d44238b92809b211c0de83b5009a02ec023839d0dca236a026c04d011e01d46f6408f81760d241da80470db21ba40478118809b02ec026848d076a0a1402392450dca25c42cc8536809b01d442380c1076a03fc8f581dd008e013436c86e90dca028c08c822b09de062c097864b0fdd01d61a480ff039a2194026c6c9076a0a1415b804725b61b9441582291106) (ReplayFast.packedGroup 6 0x190431f802b256e35742eb800b01522ebc67588f323e6025c0f6824b010612ec3da40978672082c091408f80f6003c005808f10fa2e5a047c29114e207dc106846280f7000c00587710ed61dcc32e865b000a0d6413282d1172e130c0f6807a810f04a40c1400f8ee61c9c0078771032218ec0038003078e0eac043400f800e000c1e387730c8a181c0ed879b010e0c6419d800e810f0304040c0ff010e0b0a00dc19913bd001e003801b011e393430284d9111e020412b88fb0225023e6908415084243ba00dc0070ee2472408b90f9084e106c7598e1921d9001e047800b06ba006c32e869f0cb601040bd87d10a72169c002889f0daa17cc003401b89820f1c047856b0036008c2d6803307364212047c7730e4d022e547853d1539000628080010eb22432044c88f0b9a47ca043c0c9003221840dc82be80fb000c332407b9376137403e407589b2019601d849e80bb1db40a04059839e4af2025c0770731011e2d28179112900ae3f9820d04f50076067825a8013002401188df005602941a4875d000600741c980470e250076011808f003a0d2401580bb01fe012c129825b041601cc4c68ceb007609bc250841b0cc1012e011804b011e029400e800b00ba01644ef81ef03da000c1a4870d0fe604ec3008b85041a05c40ab808b1d36061c09f883f0316427a02cc05d06921d74052808f003a03fc7958193033e15fc4ef870d170a3a6c09f8a9b13262974069924480970d24052801d024e0c243e9402b803a00ac1f88f188057056400e8009011e0d2478c8843186618f4106807a8013002400ec0a506921d7407f898b0586027c02c4009801203fc1a4808f061a032c18a812e8013023c1a4801d04b603fc13a8349011e007418b82f104b602ec07f800919d609ba004c87b0692007447880091a02023c1a4825304b602ec05280ff00061bd430187af0f6e0cd403a401d814a023c005800306920c2c30581ed01960f4401582a30e161c1c1eb8087003a16240cf809700960b3a00ec00900060294305802b0f16068c27182a30e161c1c07f800b07ae1e4c78c808f03da4134185832306921d74719815109c20074112833f0496008c032909f2132427407d907e80cb008c1a481e907250076826802b01fe1e4c78c8003014a0d24047875d067a09640a7802311f20e4c00e8047873a0e3c1ad8c028057002c1a4808f0006029418580cb03da182c0048343068223ac605819f041a022c284808902be00ac0ca86a48057182c3c485af0dbe01942f240098012002c36f86f304c9002606e86730cf2023c05287950f1a002c001834901be002478c80d101de09c413286f52492182c35384f701a9002606e8679011e02943ca878d06921d74001802b008e182c0f68ef3001103be1a480a50265037e18a80de81bb19e404780a50f2a1e341a480dd062a145c06fc30d0fa600aa06ec6750ce619e4052800b000603740fb85090dbe26d413886670f2a1a9c37684f7165d03761a480ff0ce619dc33c808f0f2a1e34301860b04a600ac78c82711a0233443c740d18ba21b7c2cd40a58016034405285df074d0296068800b069211b4068800b0692144466a87030e021e4c3e1808f0e4e0f5c06f80a5005608cc1ae40a581a20d2400588b70c824b5406e81390eba000c59883e5004633cc052844c81bf0d2432c40dd86921c9c1a4808f01a21f0c005831504a6037433c820902de0e9425840dd8ae6096a068c34911c9033e26c86c0800f2fbc0038e068153136405440cb841604da064c2a11442433a063c23115d50306046924c817f008c731803d1c96023409e40b582720a02020c0ff008102960a183928133026420e841b1dd9026689e84271da902164538f3680b301644ef80ff0016008c0428547172633ac01d89c51c320a8a042c02301fe021404c8c6d080a3cdc051c4271c9502665d78055131a0572042c02301fe02145d78055131a01aa042c4050b2609b42d8407599d6223c7dc80990811016602c80ff004a0aba02cc065059a19dc01181ed03de009400d89df01fe002c2aa84d900b20a8c1f884c7018e01d416880851b5602ac396848b18c64bc4231408586fe11dc3974075801601d41bf8d1d0c9901d623b84351389019600d89df000a1fe4339802300b20d74350860701fe00943fc8d6b0c7e09ec06580450d9e118c027c04f0915016626c8146808b03fc022846280a7162448c404b821e01f2021c14311b9010600180ac807f16042bc83eb0b1a270c4f6403d8046131201bd1cb022100be19d82528007000c37286348057094c12d805304f9007626881a70a821564610401380464a7a007c33904ad0026930802a8007000c2d6801305da006a001c013001e0c843be800f0012007401e8003107a064c01f807d006e1efc71981748013003c3be802f0046002201ed28d23a2064a017cc6d032500263be800f0012000c005881f18160b945c284c1181d003e3be883d003a00f401780130012000c020804b0086003c05a8663258e40a2025c489090604648b940438016010c129825b25e2336402f81032341010e021811d07b6249c022c05504b10106001802f098100f6093802f07a6000c00e92411aba12f48b490c9218642a4281801321161a14004821d001600f43de80470816277a01ec81f2192430c85485030b42075c30383d90935))) (q (q (ReplayFast.packedGroup 6 0x1bc07280e900a601ac024860b12263bcc2398293015901ae015806a805f00bc029c02b01ca1bb2017c09d00561b74377807701ca03a403780e10de200bc93080530092126430d83bd017f008c1bf40ad9136027a029c0030de204ac18b402f81ca0c2c404402b80ee01b403780e101d20234259800d0eda0b840158053061600bc10f405381d212cc001807700de0384378812b011a33240038603013a33bc072831700921a7402986d4813b027437284b2813b008c37291991fee01dc036806f01ca03a462d809d1a020c2c18a8473070e05840d8409d8dca008c8cc86eb00ee01b403780e501d20274035d19901ca01aa04ec049062a244c239837f0b6e027a045c4df0dd646640148023018a06c203ec08b0aae212a03dc6410c36388c7ac401b803601f403d800524a60eca03dc07d01fe0b7403e83b300360d840b5802518da181403e80ff1c3232e412a82ff00f6071a03ec09d00fa008c060409d898201f603e801b017e199203ec07d011a006c0c680af1c32039404e407d80fa006c056802504aa31b4046836105fe102203ec0ad003601bc03e9233009e1eb4088800d0cc902b600d80ed049e02343ec80ad038e105c25040bf86da18d2041c5d9041a020a04bc02501a901660c880f88037008c05f801b01a1012e11a85a28037123402580bf1802045c33b8025091a002c30280590f7e196c04b81ab0035025e302828d07460fca02cc059022e12340b5809681a7258c27c839f0845016602c80ff021102fe0698077004a023405f84270159034e63680770e39024e4338dad0125015e3aa90cc803f084c02b801e813b02b420d84a08033262c00c809d057d034616e8000819f09dc27c40b989b23864117400f903e003c05c40cb81fe144a01bc03701d903266da8243046e39ca01ec4270079031614b855b088d03066008000817b1eec3d440bb891a066a041c5dd010502de219859e815b008c33040838b9a1c2202cc4a70e4901460578370802f008c0288a6b002e29bc5348059149e020c06392f5073e12b49224083802e29bc02c8a4f073a020c02c8a4f14d2008c05d92448107005c537805114d6194c05d802300b2293c534801714de165453180ad25b620bc43c882b110608040e2805114d61eac26b86970f0a1d7c364871514da052c22d405994d2005c537805114d6020c4c780d7018e194c02c8a43072e1cd48fb857f0402056c2b382cb14c5016605e8a2514d2005c537805114d6020c4c780d7018e23440608267016e15fc2ca805924f2298c396811e816f29a400b8a6f00a229ac041898f01ae031c0628f5d05ce02f451281cf039202dc329802323c61a54124885f0f0a19b440b8e110796171c5308a6d1466033438b8c65025a1a8a062c0c1017a2894534801714de01445358083131e072405b8201178a09243368fb514c10306534801714de01445358083131e035c06386530046342410086951f26284c70883e6817b29a400b8a6f00a229ac041898f016e194c011866f03a621dc612825d148634241004083802e29bc0288a6b14d2020c05d80bd1f26031a041c051010602ec00b8a6f00a229ac50980c50ca6199400a90fa817b0e840df859d0ca609243c28dbc817729a402884ad14d5013602680ec815b005c1ce8a6e802f14dc0568a4f00a229ac53484ad0006031c00b85870aaa116c53387010b7502b6028802323d202dc055c4c10001014602887c714d2170c2aa853706d60d12028ca69149e03fc4c788d1004612bc2aa80ab238615c441885c30a6e15fc4268f3d0e021b9c6f4805125ea0804267921f0aee0d9c1f4842908e22982055c55514d20d240a485c280a3080402892f481531554052c8270e4d027e01184ab0326031a04dc02503cd025e10b807e811f11dc1ae407d81fe01f2044d0330d81020e01484c080f7123460089db13a501462488c60807703f415681ff01d500a655a8015804a0052010c0230a8d0056010836900520dac1af8015034a175c10a80bc8053008404688088043121426d85b0803f18746a684888027004c01d80232142461c8d988f68027223c2e78021003e4ab401480e5131a10146758051002610f429784c100bb02d44ef4021803e11f401188f8803f466400f83530042000421090a0803f00a4359803b0016223c2e7805d00aa022400f820300f6030c08880e302d2472a03dc03b015501760058f4f11e61e5a014c4d90051013e0118000806300ec2028ceb09a900a670c880880270154027400180ba00048649199010500060a380011fae17fc0098f910052087442d813521821fec43a85010d92431438a815321361d5c47e8e4d218d00a603d80771d4100060098f91000200c401490a909ce3cca000c0131f22009484581430e32426c00090c3011e10c48608b230105023e0098f91004a422c38c808f1d4214043f1888502a61d5c8638e19028d023e03082988027023c0098921028d023e14c8013828e4b24009909a8107042c854407b884e431202ed0c5084e3a82015c76700b9001e0078007000602b4789802b00f6314c26c81ed010601cc02a82ed01360dba041c07b18a613640078007000602b4789802b010501ee0078007000602b4789802b160a01ec041c2ed01360f0a03dd2c700aa1cba015c00f0ee600ac3038097205100ae03d8f13001e1dc43b9808f0c76) (ReplayFast.packedGroup 6 0xac011802909b2095400280c70042433402181070a8e0cd43ee80151901008601484d900463f6c00d8ea504aa003410e927f02c63e5486a885b0042346c01d88ed006100ae00d8029001a00ac01381f90041010e7ca817303f500a638e801b8056010c002800d00d600cc1408023049e08747ed8029172642b400d84771f2a009c27f84548057001401540438012001402188d70131010e00488d70086009c006800901120962021c009004602a45d74007800a001a01fc00507e1007e2bf801e806f008c44c837e8063109c86a8105219500060008064805b00046d44029800200c200fc001007d007600084048037000414140158002016a009c00104d9002e00589c480230004675400f80022772003c6771f51000600881cd001e006c00080070099004600a8029003a003c0008013015e1bc43918010803b013c2ab84a3002d00560078001002602bc00a84c90059004e0078029003e0dc400e801308be01fa009c00f0052007c1b88037065e010c00380010e660e14012801d002600a4027800701fe0a6c24380ce8087003c0148025003a004c00392b900e5004e000806f000e0124009403780fe007200fc00f003a0d8c003807f225a007c028401d81fe015200cd157047a3b7a008c04f00022412007c04f000e000408b80c31a52003c07f804f156a28ac01180010022128c0658b0915320e6c05085510a8a0a1c63f8071003a03cc6498043008d004600784a5009d003e0008007001e07340018068801f003c0088ab5009e000400380ff003235a4043400f80222ad4029804f00b21b94007401180220066000806f00a6051400b4011956a013c07f80cf09262ad40b08053000e018401b80190f3604441b2801105e2186c1c34037956a058400080070f2a1d1c3a4803680c3316c24980011b662ad40b08075000e014c0308063022200041c5800701b101d600080070bbe3b2c17c819d03e61fc2031c00b0926001c3ca84810cf61a0c55287f105f20b02030c493156a0584005800700ea3d3c031879b0f2a1d0c00c8aa500c101d655a804f01fe034a039c04f01fe048202ac109009d00e601c800100e6015403a8921081101d60008aff00121302037c0231d3501b63e1836d0e5201ae00282a280cb30040554061800e0df202bd0d300ae4352028c117009d003e00783d4802b0054000c051003600944048023000e014400087ad00ee093495f80c302da009400d86ba80a3014413c802c80a30144016c0230059016607f849480a3013c065805300a21294256868680a7008c8478421009d01460e88023000e000403b83ff19de01b43c689df0f5a02ec061811103c63222027c007009d012612185f880270124009853b223101264829118808b3f542078fda80770014459402fa57e00ca004c02f000a03fc03c82a319d6002401c8049008a1352004c0ff00f20034129827500ca00ec8198555000a002201dc0ff00ca1cba004c009113500660b0863906c900262bf800501fe0a8c1f88061005e1dd43df87c700a200242db8019007618e40b0405181fe0014116800d00ea376c0478094803303fc00287750f8e1efc3d3802f00c200242d98019005e4ad44ef403386ba0032017c005050100760028664801b1a9c002c00d1c320014397400d800a006c00e800c800b03fc00d82af003600cc1938677000a1fcc386805105b200ba002ccd90009014600d8033064e22ec03d80ff0016020c8d091ad0d8a01440fb863f021a07b40f3827501a9014600d907b14e203fc303860300a100ce07f800b0066188c02f8cd91cda4bc417f8677019a19040dd80f91eb21904005801b036e199c1eb860700a3048c81440058036002c12c805507fa175c45b8d6b000a14e201dc98b05860afc05e80da8067006c022402f8d42016200fd24b003d00b60038146802b001c07640118d062172006c01b0235001e011800d000e2eba006c02d104e00340088007015e00b400d835d0186136407f8cf90e9e00546cf83b90a4223243809057174202dc487842702490056003800d0e9e0d740618cf9005a00441b183bb015e005400d834909b201fc017912d1626116c2a68783006610fc03e4033891a03fc32880f706010036016801106c6001c057801b09b20d74073925b233a17342e7803311aa01fc01786290126003403e8755009500ce00380ff0772232401184ed18e500b6008801b000e00b401980b124ce143c15c40338022006c26c86db101100b600880150036001c02886db0626058c8f286f113d200ec0168032805f032459a4011800e136412d80a5014e2872006d2151bd1001e00880770f6203940068097004603fc3768665000e000c03b806f01ca003404b86d519de21248f480d50092181c184869d0101001e03b8007002202e407280ff0642027c43f887c801b01dc00887b1001a00ec01784d9011a008c123403b81fe1102015c02321a5003604680e5001a2484404400d80ee03a407080e5011a014c30d835d00da0784006803b044e024411f80bf0aa9003607f80530c36003407480e101ca01dc008808d005623840f0806b03ca169c28d81ff044e2c7429382b080d702fc11c834a80a703fc00688b5009200be04684be80570044046877c80230394015801b002100ae072802b005e0c54404402f813a00bc015808b0706466403b8cef00da)) (q (ReplayFast.packedGroup 3 0x3e0138461089e24aa004c00b004a0014004400b8236000e007800b00ba000a005c00300d6003401a80111026002a007c71d0006001426c800980261aea001c0230012000c5d74009801e0024126802e8007000c002801509b200f200ac00f0cf20b4c016400f801e008c00a800500363a9a00ac017002a008c007801b053a1364731401b884e000a00bc023001e028c0014015802a003c04d86c0802b003c39c825a801f008c0078039003a000c0028085008a103c469400f807201b400280370aa9000e00d80290056008c75280150006005c033800f003e49fc147401f800600fc00290cd00ae143400f40158036) (q (ReplayFast.packedGroup 2 0x2400380328013002c00880b500120104001802506e21b04019847f08ee004c007854b00be188c66c83371a7207f45d0400f8006001450e800f0095004e0048003016a002c1b886c1008229ec019847f060a0cc418382f1036a07f46c94011816a1552007c57f1682003c008844900310046059823d2279) (ReplayFast.packedGroup 1 0x23000200240018025000e00142c940038006046c004c00300ed001e0018077001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29546 : (runProg 6 (evenMask 217) (s29546,get4 s29546 0) p29546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29546 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7268,(R u1 Z5 1)⟩,⟨Z937,(R Z4916 u76 76),Z937,Z937⟩,⟨(R u36 Z1819 36),Z5705,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2551 49),Z6588,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R Z7494 u88 88),(R u1 Z201 1)⟩,⟨(R u22 Z1081 22),(R Z5039 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2015,(R Z5858 u112 112),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6776 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4210,(R Z7689 u94 94),(R u65 Z440 65)⟩,⟨Z1287,(R Z5179 u112 112),Z1287,Z1287⟩,⟨(R u44 Z2152 44),Z6112,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3050 127),Z6905,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z706,Z4722,Z706,Z706⟩,⟨Z1491,Z5447,Z1491,Z1491⟩,⟨Z2349,(R Z6364 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3232 63),Z7074,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R Z7313 u88 88),Z35⟩,⟨Z972,(R Z4953 u76 76),Z972,Z972⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5741,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2635 113),Z6650,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3884,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u22 Z267 22)⟩,⟨(R u22 Z1100 22),(R Z5055 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨Z2899,(R Z6799 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u90 Z495 90),Z4364,(R (R Z7730 u94 94) u116 116),(R u90 Z495 90)⟩,⟨(R (R u90 Z1340 90) u94 94),Z5221,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2189,(R Z6160 u116 116),Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),Z6937,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z744 79),Z4767,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1520 22),Z5494,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2366,Z6436,Z2366,Z2366⟩,⟨(R u127 Z3260 127),Z7133,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R Z7402 u88 88),(R u65 Z68 65)⟩,⟨Z988,(R Z4991 u76 76),Z988,Z988⟩,⟨Z1925,(R Z5800 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2733 113),Z6710,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4050 u76 76),(R Z7546 u88 88),(R u79 Z334 79)⟩,⟨(R u22 Z1184 22),Z5100,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6020 u116 116),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2955 113),(R Z6833 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4510,Z7768,(R u44 Z580 44)⟩,⟨Z1389,Z5263,Z1389,Z1389⟩,⟨(R u44 Z2249 44),Z6227,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4834 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1631,(R Z5604 u112 112),Z1631,Z1631⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6492,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z7190,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R Z7441 u94 94) u116 116),Z141⟩,⟨(R u22 Z1027 22),(R (R Z5021 u76 76) u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1941,(R Z5824 u112 112),Z1941,Z1941⟩,⟨(R Z2801 u86 86),Z6749,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z386,(R Z4116 u76 76),(R Z7634 u94 94),Z386⟩,⟨Z1200,Z5145,Z1200,Z1200⟩,⟨Z2135,Z6066,Z2135,Z2135⟩,⟨Z3002,Z6865,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),(R Z4634 u112 112),(R Z7852 u116 116),(R u79 Z658 79)⟩,⟨(R u90 Z1422 90),Z5302,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2303,Z6314,Z2303,Z2303⟩,⟨Z3201,Z6999,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4880,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5655,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),Z6534,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7227 u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7280 u116 116),(R u65 Z21 65)⟩,⟨Z950,(R Z4920 u76 76),Z950,Z950⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5722 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2575 113),Z6598,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7503 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1085 22),(R (R Z5043 u76 76) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2028,(R Z5864 u112 112),Z2028,Z2028⟩,⟨Z2871,Z6783,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z449 65),Z4242,(R Z7695 u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),(R Z5187 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2168,Z6122,Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6909,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z715,(R Z4736 u76 76),Z715,Z715⟩,⟨(R Z1496 u94 94),(R Z5455 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2353,(R Z6378 u88 88),Z2353,Z2353⟩,⟨(R u127 Z3248 127),(R (R Z7084 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7341,(R u1 Z40 1)⟩,⟨Z976,(R Z4960 u76 76),Z976,Z976⟩,⟨Z1871,(R Z5749 u112 112),Z1871,Z1871⟩,⟨Z2665,(R Z6664 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R Z295 u102 102),(R Z3974 u76 76),(R Z7524 u88 88),(R Z295 u102 102)⟩,⟨Z1151,Z5062,Z1151,Z1151⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6805 u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u90 Z505 90),Z4438,(R Z7738 u116 116),(R u90 Z505 90)⟩,⟨Z1356,Z5244,Z1356,Z1356⟩,⟨Z2231,Z6176,Z2231,Z2231⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6947 u88 88),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z748 79),Z4776,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5501,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2381,Z6456,Z2381,Z2381⟩,⟨(R u63 Z3265 63),Z7156,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R Z7409 u88 88),Z88⟩,⟨Z998,(R Z4999 u76 76),Z998,Z998⟩,⟨Z1929,(R Z5805 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2744 113),Z6716,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u76 76),(R Z7551 u88 88),(R u79 Z343 79)⟩,⟨Z1188,Z5127,Z1188,Z1188⟩,⟨Z2096,Z6032,Z2096,Z2096⟩,⟨Z2965,(R Z6838 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z618,Z4534,(R Z7784 u116 116),Z618⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6250 u94 94),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6983 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4851,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5618 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6504 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u112 112),Z7195,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3767,(R Z7450 u116 116),(R u36 Z161 36)⟩,⟨Z1064,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1064,Z1064⟩,⟨Z1946,(R Z5833 u112 112),Z1946,Z1946⟩,⟨(R (R Z2805 u86 86) u102 102),Z6754,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z397,Z4132,Z7643,Z397⟩,⟨Z1247,(R Z5160 u102 102),Z1247,Z1247⟩,⟨(R u44 Z2139 44),Z6078,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z3006 90),(R Z6878 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z676,Z4662,Z676,Z676⟩,⟨(R u90 Z1431 90),(R Z5307 u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2319,(R Z6338 u116 116),Z2319,Z2319⟩,⟨Z3209,Z7012,Z3209,Z3209⟩⟩,⟨⟨(R u22 Z877 22),(R Z4898 u112 112),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1765,Z5662,Z1765,Z1765⟩,⟨(R u113 Z2539 113),Z6546,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3451,(R Z7239 u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R Z7291 u116 116),(R u65 Z25 65)⟩,⟨Z961,(R Z4926 u76 76),Z961,Z961⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5729,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2594,Z6616,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R Z7510 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1089 22),(R (R Z5047 u76 76) u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2032,(R Z5869 u112 112),Z2032,Z2032⟩,⟨Z2878,Z6789,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4322,(R Z7703 u94 94),Z459⟩,⟨(R u90 Z1329 90),Z5192,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2172,Z6132,Z2172,Z2172⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨(R Z721 u94 94),(R Z4748 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1503,Z5462,Z1503,Z1503⟩,⟨Z2358,(R Z6394 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3252 127),(R Z7088 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7351 u94 94),(R u1 Z44 1)⟩,⟨Z980,(R Z4980 u76 76),Z980,Z980⟩,⟨Z1885,(R Z5789 u102 102),Z1885,Z1885⟩,⟨Z2700,Z6696,Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4002,(R Z7530 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1168,(R Z5069 u112 112),Z1168,Z1168⟩,⟨(R u36 Z2049 36),(R Z5987 u94 94),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),Z6820,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,Z7746,(R u15 Z531 15)⟩,⟨Z1370,(R Z5254 u112 112),Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z6192 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3126 63),(R Z6951 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4783,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5506,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6466,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),Z7173,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z7424,(R u65 Z116 65)⟩,⟨(R Z1017 u88 88),(R Z5004 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1933,(R Z5810 u102 102),Z1933,Z1933⟩,⟨Z2767,Z6721,Z2767,Z2767⟩⟩,⟨⟨Z353,(R (R Z4086 u76 76) u102 102),(R Z7563 u88 88),Z353⟩,⟨Z1192,(R Z5134 u112 112),Z1192,Z1192⟩,⟨Z2112,Z6044,Z2112,Z2112⟩,⟨(R Z2989 u26 26),Z6844,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,Z7799,(R u15 Z622 15)⟩,⟨Z1402,(R Z5284 u102 102),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6294 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3188,(R (R Z6989 u94 94) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z792 79),Z4858,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5634 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6518 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R Z7204 u88 88) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3794,Z7459,(R Z188 u76 76)⟩,⟨(R Z1071 u86 86),(R Z5030 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1999,(R Z5839 u112 112),Z1999,Z1999⟩,⟨(R u63 Z2826 63),(R Z6761 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4158,Z7650,(R Z404 u88 88)⟩,⟨(R u90 Z1262 90),(R Z5168 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2144,(R Z6092 u116 116),Z2144,Z2144⟩,⟨(R u90 Z3010 90),Z6883,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z689,Z4686,Z689,Z689⟩,⟨(R Z1445 u76 76),Z5311,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2330,Z6346,Z2330,Z2330⟩,⟨Z3217,(R Z7031 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u90 Z910 90),Z4902,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1784,Z5688,Z1784,Z1784⟩,⟨(R u49 Z2543 49),(R Z6558 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7246 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,Z7305,(R u65 Z29 65)⟩,⟨Z967,(R (R Z4933 u76 76) u112 112),Z967,Z967⟩,⟨(R u36 Z1831 36),Z5735,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2610 49),Z6638,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z247,Z3880,(R (R Z7514 u88 88) u94 94),Z247⟩,⟨(R u22 Z1093 22),(R (R Z5051 u76 76) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u36 Z2036 36),Z5895,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2883,(R Z6794 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z484 u26 26),Z4350,(R (R Z7715 u94 94) u116 116),(R Z484 u26 26)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5215,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2182,Z6144,Z2182,Z2182⟩,⟨(R u44 Z3087 44),Z6930,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1510,(R Z5484 u112 112),Z1510,Z1510⟩,⟨Z2362,Z6402,Z2362,Z2362⟩,⟨(R u127 Z3256 127),(R Z7094 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7395 u116 116),(R u65 Z64 65)⟩,⟨Z984,(R (R Z4987 u76 76) u112 112),Z984,Z984⟩,⟨(R Z1919 u102 102),(R Z5794 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6703 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4036 u112 112),(R Z7539 u88 88),(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z5090,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6006,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6829 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4486,(R Z7763 u116 116),(R u79 Z556 79)⟩,⟨Z1381,(R Z5259 u102 102),Z1381,Z1381⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6220,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3151 127),(R Z6957 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4810,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1627,Z5597,Z1627,Z1627⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6482 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),Z7181,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z7434 u94 94),(R u65 Z127 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5008 u76 76) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1937,(R Z5814 u102 102),Z1937,Z1937⟩,⟨Z2774,Z6731,Z2774,Z2774⟩⟩,⟨⟨Z378,(R (R Z4108 u76 76) u112 112),(R (R Z7585 u94 94) u116 116),Z378⟩,⟨(R u22 Z1196 22),(R Z5139 u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2130,(R Z6058 u94 94),Z2130,Z2130⟩,⟨(R u90 Z2995 90),Z6849,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4608 u102 102) u112 112),(R Z7827 u116 116),(R u79 Z647 79)⟩,⟨Z1412,Z5295,Z1412,Z1412⟩,⟨(R u44 Z2261 44),(R Z6306 u94 94),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3196,Z6993,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4873 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5647 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6526 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7211 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3829,(R Z7486 u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1077 22),(R Z5035 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2006,(R Z5849 u112 112),Z2006,Z2006⟩,⟨(R u127 Z2841 127),(R Z6765 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R Z7670 u116 116),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z5175,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2148 44),Z6100,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3036 63),Z6899,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z696,(R Z4712 u112 112),Z696,Z696⟩,⟨Z1465,(R Z5439 u112 112),Z1465,Z1465⟩,⟨Z2344,(R Z6356 u88 88),Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R Z7050 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z925,(R Z4910 u76 76),Z925,Z925⟩,⟨(R Z1813 u100 100),Z5699,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2547 49),Z6566,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z7250,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3510,Z7270,(R u1 Z18 1)⟩,⟨Z940,(R (R Z4917 u76 76) u112 112),Z940,Z940⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5707,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2572 113),(R Z6590 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z218,Z3847,(R (R Z7498 u88 88) u116 116),Z218⟩,⟨(R u22 Z1082 22),(R Z5040 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2024,(R Z5859 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6777,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4237 u112 112),(R Z7690 u94 94),(R u65 Z441 65)⟩,⟨(R u90 Z1316 90),(R Z5183 u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2153,(R Z6114 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z6906 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z708,Z4726,Z708,Z708⟩,⟨Z1493,(R Z5450 u112 112),Z1493,Z1493⟩,⟨Z2350,(R Z6372 u88 88),Z2350,Z2350⟩,⟨(R u63 Z3234 63),Z7078,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7317 u88 88) u116 116),(R u1 Z36 1)⟩,⟨Z973,(R Z4955 u76 76),Z973,Z973⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5743 u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2636 113),Z6658,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3885,(R (R Z7520 u88 88) u94 94),Z275⟩,⟨(R u22 Z1101 22),(R Z5056 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u36 Z2041 36),Z5962,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2906 u116 116),(R Z6802 u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u90 Z502 90),Z4366,(R (R Z7731 u94 94) u116 116),(R u90 Z502 90)⟩,⟨Z1341,Z5236,Z1341,Z1341⟩,⟨(R u44 Z2191 44),Z6164,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3119 u116 116),Z6939,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z745 79),Z4769,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,(R Z5495 u112 112),Z1553,Z1553⟩,⟨Z2367,(R Z6450 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z7135,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R Z7404 u88 88),(R u65 Z69 65)⟩,⟨Z989,(R (R Z4993 u76 76) u102 102),Z989,Z989⟩,⟨Z1926,(R Z5801 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2738 113),Z6712,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4053 u76 76),(R Z7548 u88 88),(R u79 Z335 79)⟩,⟨(R u22 Z1185 22),Z5116,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2083,Z6026,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6835 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4518 u102 102),Z7778,(R u44 Z581 44)⟩,⟨Z1390,(R Z5264 u112 112),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6228,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3163 127),(R Z6979 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4836,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5605,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6494 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7191 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3762,(R Z7442 u94 94),(R u36 Z150 36)⟩,⟨(R u22 Z1031 22),(R (R Z5022 u76 76) u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1942,Z5825,Z1942,Z1942⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6750 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z390,(R Z4118 u76 76),(R Z7637 u94 94),Z390⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨Z3003,(R Z6866 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z659 79),(R Z4636 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1424 90),(R Z5303 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,Z6320,Z2304,Z2304⟩,⟨Z3202,(R Z7006 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4881,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5659 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7235 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R Z7287 u116 116),(R u65 Z22 65)⟩,⟨Z951,(R Z4922 u76 76),Z951,Z951⟩,⟨(R u36 Z1824 36),(R Z5723 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2576 113),Z6600,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R Z7505 u88 88),(R u65 Z227 65)⟩,⟨(R u22 Z1086 22),(R Z5044 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R Z5865 u112 112),Z2029,Z2029⟩,⟨Z2872,Z6784,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z450 65),Z4246,(R Z7696 u94 94),(R u65 Z450 65)⟩,⟨(R u90 Z1323 90),(R Z5188 u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2169,(R Z6126 u94 94),Z2169,Z2169⟩,⟨(R u127 Z3062 127),Z6910,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4738 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1497 u94 94),Z5457,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2354,(R Z6386 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z7085 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7343 u94 94),(R u1 Z41 1)⟩,⟨Z977,(R (R Z4962 u76 76) u112 112),Z977,Z977⟩,⟨Z1873,Z5750,Z1873,Z1873⟩,⟨(R u36 Z2666 36),Z6670,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3978,(R Z7527 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1153,(R Z5064 u102 102),Z1153,Z1153⟩,⟨Z2045,Z5982,Z2045,Z2045⟩,⟨(R (R Z2911 u88 88) u116 116),Z6808,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4454 u112 112),Z7739,(R Z507 u76 76)⟩,⟨Z1364,Z5245,Z1364,Z1364⟩,⟨Z2235,(R Z6178 u88 88),Z2235,Z2235⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6948 u88 88) u94 94),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4780 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5503 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2384,Z6458,Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7159,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R Z7412 u94 94),(R u1 Z91 1)⟩,⟨Z999,(R Z5000 u76 76),Z999,Z999⟩,⟨Z1930,(R (R Z5807 u102 102) u112 112),Z1930,Z1930⟩,⟨(R u113 Z2745 113),(R Z6717 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4070 u76 76),(R (R Z7554 u88 88) u116 116),(R u79 Z344 79)⟩,⟨Z1189,(R Z5129 u102 102),Z1189,Z1189⟩,⟨Z2107,Z6034,Z2107,Z2107⟩,⟨Z2977,Z6839,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z619 15),(R Z4538 u112 112),Z7785,(R u15 Z619 15)⟩,⟨Z1399,(R (R Z5281 u102 102) u112 112),Z1399,Z1399⟩,⟨(R u44 Z2254 44),Z6256,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3177,(R Z6985 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z768 15),(R Z4855 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1657 u88 88),(R Z5623 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6506 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7199 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3769,Z7451,Z162⟩,⟨Z1065,(R (R Z5026 u76 76) u102 102),Z1065,Z1065⟩,⟨Z1948,(R Z5834 u112 112),Z1948,Z1948⟩,⟨Z2806,Z6755,Z2806,Z2806⟩⟩,⟨⟨(R Z400 u88 88),Z4138,Z7644,(R Z400 u88 88)⟩,⟨Z1248,(R (R Z5161 u102 102) u112 112),Z1248,Z1248⟩,⟨(R u44 Z2140 44),Z6080,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u90 Z3007 90),Z6879,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z677,(R Z4678 u112 112),Z677,Z677⟩,⟨(R u90 Z1433 90),(R Z5308 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2321,(R Z6340 u116 116),Z2321,Z2321⟩,⟨Z3211,Z7014,Z3211,Z3211⟩⟩,⟨⟨(R Z888 u26 26),(R Z4899 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1770 36),(R Z5678 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2540 113),Z6548,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z7240 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,Z7292,(R u65 Z26 65)⟩,⟨Z964,(R (R Z4928 u76 76) u102 102),Z964,Z964⟩,⟨(R u36 Z1828 36),Z5730,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2597 49),(R Z6620 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R Z7511 u88 88),(R u65 Z238 65)⟩,⟨(R u22 Z1090 22),(R Z5048 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2033,(R Z5870 u112 112),Z2033,Z2033⟩,⟨Z2880,(R Z6790 u116 116),Z2880,Z2880⟩⟩,⟨⟨Z472,Z4326,(R Z7704 u94 94),Z472⟩,⟨(R u90 Z1330 90),Z5211,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2179,Z6136,Z2179,Z2179⟩,⟨Z3075,Z6917,Z3075,Z3075⟩⟩,⟨⟨(R Z722 u94 94),(R Z4749 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1504,(R (R Z5477 u102 102) u112 112),Z1504,Z1504⟩,⟨Z2359,(R Z6396 u88 88),Z2359,Z2359⟩,⟨(R u127 Z3253 127),(R Z7091 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7380 u116 116),(R u1 Z45 1)⟩,⟨Z981,(R (R Z4982 u76 76) u102 102),Z981,Z981⟩,⟨Z1897,(R Z5790 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2701 49),Z6698,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z300,Z4006,(R Z7532 u88 88),Z300⟩,⟨Z1171,Z5070,Z1171,Z1171⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨(R u49 Z2932 49),Z6822,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R Z7751 u116 116),(R u79 Z550 79)⟩,⟨Z1371,Z5255,Z1371,Z1371⟩,⟨(R Z2240 u108 108),Z6194,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6952 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4802,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5507,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6470,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R Z7174 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,Z7427,(R u65 Z117 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5005 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1934,(R (R Z5811 u102 102) u112 112),Z1934,Z1934⟩,⟨(R u22 Z2768 22),Z6723,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z366,(R Z4098 u76 76),(R (R Z7564 u88 88) u116 116),Z366⟩,⟨(R u22 Z1193 22),Z5135,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2113,(R Z6046 u88 88),Z2113,Z2113⟩,⟨(R Z2990 u26 26),(R Z6845 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,Z7801,(R u15 Z634 15)⟩,⟨Z1403,Z5289,Z1403,Z1403⟩,⟨(R u44 Z2258 44),(R Z6296 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3190,(R Z6990 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z811,(R Z4868 u102 102),Z811,Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5635,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6520 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z7205 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3813,Z7466,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),(R (R Z5032 u76 76) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2001,Z5841,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z6762,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4174 u112 112),Z7653,(R Z405 u88 88)⟩,⟨(R u90 Z1264 90),Z5169,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨(R u90 Z3011 90),Z6884,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z690,Z4698,Z690,Z690⟩,⟨Z1447,Z5312,Z1447,Z1447⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3220,Z7032,Z3220,Z3220⟩⟩,⟨⟨(R Z913 u86 86),(R Z4904 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1808,(R Z5689 u112 112),Z1808,Z1808⟩,⟨(R u49 Z2544 49),(R Z6560 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7247 u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7307 u88 88),(R u65 Z30 65)⟩,⟨Z969,(R Z4934 u76 76),Z969,Z969⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5736,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2632 113),Z6640,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3881,(R (R Z7515 u88 88) u94 94),(R u22 Z261 22)⟩,⟨(R u22 Z1094 22),(R (R Z5052 u76 76) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u36 Z2037 36),Z5954,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2884,(R (R Z6795 u88 88) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R Z485 u26 26),(R Z4354 u112 112),(R Z7716 u94 94),(R Z485 u26 26)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5218 u112 112),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2186 u108 108),Z6148,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6932 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4759 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u22 Z1514 22),Z5486,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2363,(R Z6406 u94 94),Z2363,Z2363⟩,⟨(R u127 Z3257 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7399 u88 88),(R u65 Z65 65)⟩,⟨Z985,(R Z4988 u76 76),Z985,Z985⟩,⟨(R Z1920 u102 102),(R Z5796 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6704 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4038,(R Z7542 u88 88),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z5091,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6014,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),(R Z6830 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,Z7764,(R u79 Z557 79)⟩,⟨Z1382,Z5260,Z1382,Z1382⟩,⟨(R u44 Z2246 44),(R Z6222 u116 116),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3152 127),(R Z6971 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4811,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1628,(R Z5599 u102 102),Z1628,Z1628⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6484 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7185 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7435 u94 94),(R u65 Z128 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5009 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1938,(R Z5815 u102 102),Z1938,Z1938⟩,⟨Z2781,(R Z6734 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z379,(R Z4110 u76 76),(R Z7594 u116 116),Z379⟩,⟨(R u22 Z1197 22),Z5140,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2131,(R Z6060 u94 94),Z2131,Z2131⟩,⟨Z2997,(R Z6853 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),(R Z4617 u102 102),(R Z7830 u116 116),(R u79 Z648 79)⟩,⟨Z1413,Z5297,Z1413,Z1413⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6308 u94 94),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3197,Z6994,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4874 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1723 36),(R Z5648 u112 112),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2532 113),(R Z6528 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R (R Z7212 u88 88) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3830,Z7488,(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1078 22),(R Z5036 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2007,(R Z5853 u112 112),Z2007,Z2007⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4194,Z7671,(R u1 Z426 1)⟩,⟨Z1273,Z5176,Z1273,Z1273⟩,⟨(R u44 Z2149 44),Z6104,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),Z6901,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z697,(R Z4714 u112 112),Z697,Z697⟩,⟨Z1470,Z5441,Z1470,Z1470⟩,⟨Z2345,(R (R Z6358 u88 88) u94 94),Z2345,Z2345⟩,⟨(R Z3227 u94 94),Z7051,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z926,(R (R Z4912 u76 76) u102 102),Z926,Z926⟩,⟨(R Z1814 u100 100),Z5700,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2548 49),Z6568,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,Z7253,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7275 u116 116),(R u65 Z19 65)⟩,⟨Z948,(R Z4918 u76 76),Z948,Z948⟩,⟨(R u36 Z1821 36),(R Z5717 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2573 113),(R Z6592 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R (R Z7501 u88 88) u94 94),(R u65 Z221 65)⟩,⟨(R u22 Z1083 22),(R Z5041 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2025,Z5860,Z2025,Z2025⟩,⟨Z2855,(R Z6779 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),(R Z4238 u112 112),(R Z7693 u94 94),(R u65 Z446 65)⟩,⟨(R u90 Z1317 90),Z5185,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2156,(R Z6116 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6907,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z710,Z4730,Z710,Z710⟩,⟨(R Z1494 u94 94),Z5452,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2351,(R Z6374 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3238 63),Z7080,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7332 u94 94),(R u1 Z37 1)⟩,⟨Z974,(R (R Z4957 u76 76) u102 102),Z974,Z974⟩,⟨(R u36 Z1837 36),(R Z5747 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2645 u116 116),Z6660,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z284,Z3886,(R Z7522 u88 88),Z284⟩,⟨Z1129,Z5058,Z1129,Z1129⟩,⟨(R u36 Z2042 36),Z5970,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6803 u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z503,Z4422,(R Z7732 u94 94),Z503⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨Z2229,Z6168,Z2229,Z2229⟩,⟨(R Z3120 u108 108),(R Z6943 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),Z4773,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5497,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2368,(R Z6452 u94 94),Z2368,Z2368⟩,⟨(R u127 Z3263 127),Z7143,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z7407 u88 88),(R u65 Z70 65)⟩,⟨Z990,(R Z4995 u76 76),Z990,Z990⟩,⟨Z1927,(R Z5802 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4054 u76 76),(R (R Z7549 u88 88) u116 116),(R u79 Z340 79)⟩,⟨(R u22 Z1186 22),Z5120,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2084,Z6028,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u44 Z585 44),Z4522,(R Z7779 u116 116),(R u44 Z585 44)⟩,⟨Z1392,Z5265,Z1392,Z1392⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6234,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3164 127),Z6980,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4845 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5606,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u44 Z2465 44),(R Z6496 u94 94),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3297 127),Z7192,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z7444,Z158⟩,⟨(R u22 Z1032 22),(R (R Z5023 u76 76) u102 102),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1943,Z5826,Z1943,Z1943⟩,⟨(R (R Z2803 u86 86) u102 102),Z6752,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z392,Z4122,(R (R Z7640 u94 94) u116 116),Z392⟩,⟨Z1202,Z5147,Z1202,Z1202⟩,⟨(R u44 Z2137 44),Z6072,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u90 Z3004 90),(R Z6871 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4638,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1425,Z5304,Z1425,Z1425⟩,⟨Z2316,Z6326,Z2316,Z2316⟩,⟨Z3203,Z7007,Z3203,Z3203⟩⟩,⟨⟨Z864,(R Z4894 u112 112),Z864,Z864⟩,⟨(R Z1762 u100 100),Z5660,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2537 113),Z6540,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7236,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z7288,(R u65 Z23 65)⟩,⟨Z952,(R Z4924 u76 76),Z952,Z952⟩,⟨(R u36 Z1825 36),(R Z5724 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2577 113),Z6604,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z7508 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1087 22),(R Z5045 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨Z2875,Z6785,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z452 65),Z4250,(R Z7698 u94 94),(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),(R Z5189 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2170,(R Z6128 u94 94),Z2170,Z2170⟩,⟨(R u127 Z3063 127),(R Z6914 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z719,(R Z4740 u76 76),Z719,Z719⟩,⟨Z1499,(R Z5460 u112 112),Z1499,Z1499⟩,⟨Z2356,(R Z6388 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3250 127),(R Z7086 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7346 u94 94),(R u1 Z42 1)⟩,⟨Z978,(R Z4963 u76 76),Z978,Z978⟩,⟨Z1880,Z5751,Z1880,Z1880⟩,⟨(R u36 Z2667 36),Z6672,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3982,(R (R Z7528 u88 88) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1154,Z5067,Z1154,Z1154⟩,⟨(R u36 Z2047 36),(R Z5985 u94 94),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2912,(R Z6815 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z512,Z4458,Z7741,Z512⟩,⟨Z1366,Z5247,Z1366,Z1366⟩,⟨(R Z2236 u108 108),(R Z6180 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,(R Z6949 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z750 79),Z4781,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5504 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2393,Z6462,Z2393,Z2393⟩,⟨(R u63 Z3267 63),Z7168,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7421,(R u1 Z104 1)⟩,⟨Z1004,(R Z5001 u76 76),Z1004,Z1004⟩,⟨Z1931,(R Z5808 u102 102),Z1931,Z1931⟩,⟨Z2750,Z6719,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),(R Z4074 u76 76),(R (R Z7561 u88 88) u116 116),(R u79 Z346 79)⟩,⟨Z1190,Z5130,Z1190,Z1190⟩,⟨Z2108,Z6040,Z2108,Z2108⟩,⟨Z2986,Z6840,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z620 15),(R Z4540 u112 112),(R Z7794 u116 116),(R u15 Z620 15)⟩,⟨Z1400,(R Z5282 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2255 44),Z6280,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3182,(R Z6986 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z786 79),Z4856,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5628 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6510 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7200,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z173,Z3773,Z7454,Z173⟩,⟨Z1069,(R (R Z5027 u76 76) u102 102),Z1069,Z1069⟩,⟨Z1950,Z5835,Z1950,Z1950⟩,⟨(R u63 Z2814 63),Z6757,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4142,Z7645,(R Z402 u88 88)⟩,⟨(R Z1259 u26 26),(R Z5163 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2141,Z6088,Z2141,Z2141⟩,⟨Z3008,(R Z6881 u116 116),Z3008,Z3008⟩⟩,⟨⟨Z683,(R Z4680 u112 112),Z683,Z683⟩,⟨(R u90 Z1435 90),(R Z5309 u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2326,Z6342,Z2326,Z2326⟩,⟨Z3214,(R Z7019 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u90 Z904 90),(R Z4900 u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1773 36),(R Z5679 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2541,Z6554,Z2541,Z2541⟩,⟨Z3454,(R Z7241 u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7293 u88 88),(R u65 Z27 65)⟩,⟨Z965,(R Z4930 u76 76),Z965,Z965⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5732,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2598 49),Z6624,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R (R Z7512 u88 88) u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1091 22),(R Z5049 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2034,(R Z5871 u112 112),Z2034,Z2034⟩,⟨Z2881,Z6791,Z2881,Z2881⟩⟩,⟨⟨(R Z482 u26 26),(R Z4334 u102 102),(R (R Z7709 u94 94) u116 116),(R Z482 u26 26)⟩,⟨(R u90 Z1334 90),(R Z5213 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2180,Z6140,Z2180,Z2180⟩,⟨(R u44 Z3085 44),(R Z6921 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z723 u94 94),Z4751,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u22 Z1508 22),(R Z5478 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2360,(R Z6398 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3254 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7381,(R u65 Z62 65)⟩,⟨Z982,(R Z4984 u76 76),Z982,Z982⟩,⟨Z1913,(R (R Z5792 u102 102) u112 112),Z1913,Z1913⟩,⟨(R u49 Z2706 49),Z6700,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R (R Z7536 u88 88) u116 116),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z5071,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2066,Z5994,Z2066,Z2066⟩,⟨(R u113 Z2940 113),(R Z6826 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4478 u102 102),Z7752,(R u79 Z551 79)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨Z2241,Z6196,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6955 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4804 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,Z5508,Z1606,Z1606⟩,⟨(R Z2399 u102 102),Z6472,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3271 63),Z7176,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7431 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5006 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1935,(R (R Z5812 u102 102) u112 112),Z1935,Z1935⟩,⟨(R u22 Z2769 22),(R Z6728 u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z375,(R Z4100 u76 76),(R (R Z7565 u88 88) u116 116),Z375⟩,⟨(R u22 Z1194 22),Z5136,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2115,Z6054,Z2115,Z2115⟩,⟨(R Z2991 u26 26),Z6846,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4592 u102 102),Z7813,(R u79 Z645 79)⟩,⟨Z1404,Z5292,Z1404,Z1404⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6298,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3194,(R Z6991 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4871 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5636,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z7206 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3823,(R Z7471 u116 116),(R Z190 u100 100)⟩,⟨(R Z1074 u86 86),(R Z5033 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2002,(R Z5847 u112 112),Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z6763,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z4178,(R Z7657 u116 116),Z406⟩,⟨(R u90 Z1265 90),Z5173,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2146,Z6096,Z2146,Z2146⟩,⟨Z3012,(R Z6887 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z691,Z4706,Z691,Z691⟩,⟨Z1452,Z5432,Z1452,Z1452⟩,⟨Z2342,(R Z6350 u88 88),Z2342,Z2342⟩,⟨Z3224,(R Z7034 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z917,(R Z4908 u76 76),Z917,Z917⟩,⟨Z1811,Z5691,Z1811,Z1811⟩,⟨(R u49 Z2545 49),Z6562,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7248,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7308 u88 88),(R u65 Z31 65)⟩,⟨Z970,(R Z4935 u76 76),Z970,Z970⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5737,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2633 113),(R Z6644 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z262,Z3882,(R (R Z7516 u88 88) u94 94),Z262⟩,⟨(R u22 Z1095 22),(R (R Z5053 u76 76) u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2038,Z5956,Z2038,Z2038⟩,⟨Z2885,(R Z6796 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u90 Z491 90),(R Z4356 u112 112),(R (R Z7727 u94 94) u116 116),(R u90 Z491 90)⟩,⟨(R u90 Z1338 90),Z5219,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2187,Z6156,Z2187,Z2187⟩,⟨Z3101,(R Z6935 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z742 79),(R Z4764 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1515 22),(R Z5490 u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R Z7126 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7400 u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z986,(R Z4989 u76 76),Z986,Z986⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6706 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R (R Z7543 u88 88) u116 116),(R u79 Z328 79)⟩,⟨Z1181,(R Z5098 u112 112),Z1181,Z1181⟩,⟨(R (R Z2080 u102 102) u112 112),Z6016,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6831 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4498 u112 112),(R Z7766 u116 116),(R Z562 u76 76)⟩,⟨Z1387,Z5261,Z1387,Z1387⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6225,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3153 127),Z6972,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4812,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,Z5600,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6488,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7186,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z7436 u94 94),(R u65 Z129 65)⟩,⟨Z1023,(R Z5010 u76 76),Z1023,Z1023⟩,⟨Z1939,(R Z5816 u102 102),Z1939,Z1939⟩,⟨Z2790,(R Z6737 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z380,(R Z4112 u76 76),Z7603,Z380⟩,⟨(R u22 Z1198 22),Z5141,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨(R u90 Z2998 90),Z6854,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4620 u102 102),(R Z7841 u116 116),(R u79 Z656 79)⟩,⟨Z1414,(R Z5299 u112 112),Z1414,Z1414⟩,⟨Z2295,Z6310,Z2295,Z2295⟩,⟨Z3198,Z6997,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1737,Z5650,Z1737,Z1737⟩,⟨(R u113 Z2533 113),(R Z6530 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7213 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z194,Z3831,(R Z7489 u88 88),Z194⟩,⟨(R u22 Z1079 22),(R Z5037 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2009,Z5855,Z2009,Z2009⟩,⟨(R u127 Z2847 127),(R Z6768 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4202,(R Z7685 u116 116),(R u65 Z434 65)⟩,⟨Z1274,Z5177,Z1274,Z1274⟩,⟨(R u44 Z2150 44),Z6108,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3045 127),Z6902,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z702,(R Z4716 u112 112),Z702,Z702⟩,⟨Z1471,Z5442,Z1471,Z1471⟩,⟨Z2347,(R (R Z6360 u88 88) u94 94),Z2347,Z2347⟩,⟨(R Z3228 u94 94),(R Z7068 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z934,(R Z4914 u76 76),Z934,Z934⟩,⟨(R Z1815 u100 100),(R Z5702 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7255,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7276,(R u65 Z20 65)⟩,⟨Z949,(R Z4919 u76 76),Z949,Z949⟩,⟨(R u36 Z1822 36),(R (R Z5721 u102 102) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2574 113),Z6596,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R Z7502 u88 88),(R u65 Z225 65)⟩,⟨(R u22 Z1084 22),(R Z5042 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2027,Z5862,Z2027,Z2027⟩,⟨Z2859,(R Z6782 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),(R Z4239 u112 112),(R (R Z7694 u94 94) u116 116),(R u65 Z447 65)⟩,⟨(R u90 Z1318 90),Z5186,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2167,Z6120,Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z6908,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z712,(R Z4734 u76 76),Z712,Z712⟩,⟨(R Z1495 u94 94),Z5453,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2352,(R Z6376 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z7083 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7340 u116 116),(R u1 Z38 1)⟩,⟨Z975,(R Z4959 u76 76),Z975,Z975⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5748 u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2664 36),(R Z6662 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3915,(R Z7523 u88 88),(R Z294 u86 86)⟩,⟨Z1130,Z5061,Z1130,Z1130⟩,⟨(R u36 Z2043 36),(R Z5974 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6804 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u90 Z504 90),Z4426,Z7734,(R u90 Z504 90)⟩,⟨Z1355,(R Z5243 u112 112),Z1355,Z1355⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R (R Z3121 u108 108) u116 116),Z6944,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4775 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5499 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2380,Z6454,Z2380,Z2380⟩,⟨Z3264,(R Z7155 u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R (R Z7408 u88 88) u116 116),(R u65 Z71 65)⟩,⟨Z995,(R Z4997 u76 76),Z995,Z995⟩,⟨Z1928,(R (R Z5803 u102 102) u112 112),Z1928,Z1928⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4055 u76 76),(R Z7550 u88 88),(R u79 Z341 79)⟩,⟨Z1187,Z5125,Z1187,Z1187⟩,⟨Z2095,Z6030,Z2095,Z2095⟩,⟨Z2961,(R Z6837 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z586,Z4530,Z7780,Z586⟩,⟨Z1393,Z5266,Z1393,Z1393⟩,⟨(R u44 Z2252 44),(R Z6238 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),(R Z6982 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4850 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1655 u94 94),Z5607,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2478,(R Z6500 u94 94),Z2478,Z2478⟩,⟨(R u127 Z3299 127),Z7193,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3765,Z7446,(R u36 Z159 36)⟩,⟨Z1063,(R (R Z5024 u76 76) u102 102),Z1063,Z1063⟩,⟨Z1944,(R Z5832 u112 112),Z1944,Z1944⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6753 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z394,Z4130,(R Z7641 u94 94),Z394⟩,⟨Z1235,(R Z5158 u102 102),Z1235,Z1235⟩,⟨(R u44 Z2138 44),Z6076,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3005,Z6872,Z3005,Z3005⟩⟩,⟨⟨Z671,Z4646,Z671,Z671⟩,⟨Z1429,Z5306,Z1429,Z1429⟩,⟨Z2318,Z6334,Z2318,Z2318⟩,⟨Z3208,Z7009,Z3208,Z3208⟩⟩,⟨⟨(R u22 Z876 22),Z4897,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z1763 u102 102),Z5661,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2538 113),Z6544,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7238 u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R Z7290 u116 116),(R u65 Z24 65)⟩,⟨Z960,(R Z4925 u76 76),Z960,Z960⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5728 u112 112),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R Z2593 u116 116),Z6608,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R (R Z7509 u88 88) u116 116),(R u65 Z233 65)⟩,⟨(R u22 Z1088 22),(R Z5046 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u36 Z2031 36),Z5868,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2877,Z6786,Z2877,Z2877⟩⟩,⟨⟨Z455,Z4318,(R (R Z7702 u94 94) u116 116),Z455⟩,⟨(R u90 Z1328 90),Z5190,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2171,Z6130,Z2171,Z2171⟩,⟨Z3068,Z6915,Z3068,Z3068⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4742 u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u22 Z1502 22),Z5461,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2357,(R (R Z6390 u88 88) u116 116),Z2357,Z2357⟩,⟨(R u127 Z3251 127),(R Z7087 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7350 u94 94) u116 116),(R u1 Z43 1)⟩,⟨Z979,(R Z4964 u76 76),Z979,Z979⟩,⟨Z1881,Z5752,Z1881,Z1881⟩,⟨Z2669,(R Z6692 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3998,(R Z7529 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1167,Z5068,Z1167,Z1167⟩,⟨(R u36 Z2048 36),(R Z5986 u94 94),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2920 49),Z6819,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4462,Z7744,(R u15 Z518 15)⟩,⟨Z1369,Z5251,Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z6190 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6950 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4782,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5505 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6464,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R Z7170 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R Z7423 u94 94),(R u65 Z115 65)⟩,⟨Z1010,(R (R Z5003 u76 76) u102 102),Z1010,Z1010⟩,⟨Z1932,(R Z5809 u102 102),Z1932,Z1932⟩,⟨Z2753,(R Z6720 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z349,(R Z4078 u76 76),(R Z7562 u88 88),Z349⟩,⟨Z1191,Z5131,Z1191,Z1191⟩,⟨Z2110,Z6042,Z2110,Z2110⟩,⟨(R Z2988 u26 26),Z6841,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),Z4542,Z7796,(R u15 Z621 15)⟩,⟨Z1401,(R Z5283 u102 102),Z1401,Z1401⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6286,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3184,(R Z6988 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z787 79),Z4857,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5629,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6512 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,(R Z7203 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z179,Z3774,(R Z7458 u116 116),Z179⟩,⟨(R Z1070 u86 86),(R (R Z5028 u76 76) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5836,Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6760,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4146,(R Z7649 u116 116),(R Z403 u88 88)⟩,⟨(R Z1260 u26 26),(R Z5164 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2142,(R Z6090 u116 116),Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R Z6882 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z688,Z4682,Z688,Z688⟩,⟨Z1438,Z5310,Z1438,Z1438⟩,⟨Z2329,Z6344,Z2329,Z2329⟩,⟨Z3215,Z7020,Z3215,Z3215⟩⟩,⟨⟨(R u90 Z905 90),Z4901,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1783,Z5685,Z1783,Z1783⟩,⟨(R u49 Z2542 49),Z6556,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R (R Z7245 u94 94) u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7296 u94 94),(R u65 Z28 65)⟩,⟨Z966,(R Z4931 u76 76),Z966,Z966⟩,⟨(R u36 Z1830 36),(R Z5734 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2607 49),Z6628,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z244,Z3879,(R (R Z7513 u88 88) u94 94),Z244⟩,⟨(R u22 Z1092 22),(R Z5050 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u36 Z2035 36),Z5872,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2882,Z6792,Z2882,Z2882⟩⟩,⟨⟨(R Z483 u26 26),Z4338,(R Z7710 u94 94),(R Z483 u26 26)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5214,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2181,Z6142,Z2181,Z2181⟩,⟨Z3086,(R Z6929 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z726 15),Z4753,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1509 22),(R Z5479 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2361,(R Z6400 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3255 127),(R Z7093 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7385 u116 116),(R u65 Z63 65)⟩,⟨Z983,(R Z4985 u76 76),Z983,Z983⟩,⟨(R Z1918 u102 102),(R Z5793 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6701 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4034 u112 112),(R Z7537 u88 88),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5072,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6000,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2943 113),Z6827,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,Z7755,(R u79 Z555 79)⟩,⟨Z1376,Z5257,Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z6198,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3140 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4809 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1617,Z5591,Z1617,Z1617⟩,⟨(R (R Z2400 u102 102) u112 112),Z6480,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),(R Z7177 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7432,(R u65 Z126 65)⟩,⟨(R Z1020 u116 116),(R Z5007 u76 76),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1936,(R (R Z5813 u102 102) u112 112),Z1936,Z1936⟩,⟨(R u22 Z2773 22),Z6729,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z377,(R (R Z4106 u76 76) u112 112),(R Z7567 u94 94),Z377⟩,⟨(R u22 Z1195 22),Z5137,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2121,Z6056,Z2121,Z2121⟩,⟨Z2992,Z6847,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R Z4593 u102 102),(R Z7815 u116 116),(R u79 Z646 79)⟩,⟨Z1411,(R Z5294 u112 112),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6302,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3195,Z6992,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4872 u102 102) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5637,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3366,(R Z7208 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3826,Z7472,(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,(R Z5034 u76 76),Z1075,Z1075⟩,⟨Z2004,(R Z5848 u112 112),Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z6764,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4182,Z7665,(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),(R Z5174 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2147 44),Z6098,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),(R Z6890 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z695,(R Z4710 u112 112),Z695,Z695⟩,⟨Z1464,(R Z5434 u102 102),Z1464,Z1464⟩,⟨Z2343,(R Z6354 u88 88),Z2343,Z2343⟩,⟨(R Z3225 u94 94),(R Z7039 u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z922,(R Z4909 u76 76),Z922,Z922⟩,⟨(R Z1812 u100 100),Z5696,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2546 49),Z6564,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z7249,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7309 u88 88) u94 94),(R u65 Z34 65)⟩,⟨Z971,(R Z4936 u76 76),Z971,Z971⟩,⟨(R u36 Z1834 36),(R Z5739 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2634 113),Z6648,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3883,(R (R Z7518 u88 88) u94 94),(R u22 Z263 22)⟩,⟨(R u22 Z1096 22),(R Z5054 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2039,Z5958,Z2039,Z2039⟩,⟨Z2888,(R Z6797 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z492,Z4362,(R Z7728 u94 94),Z492⟩,⟨(R (R u90 Z1339 90) u94 94),Z5220,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R Z2188 u108 108),(R Z6158 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3110,Z6936,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z743 79),Z4765,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1516,Z5492,Z1516,Z1516⟩,⟨Z2365,Z6412,Z2365,Z2365⟩,⟨(R u127 Z3259 127),Z7131,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R Z7401 u88 88),(R u65 Z67 65)⟩,⟨Z987,(R Z4990 u76 76),Z987,Z987⟩,⟨Z1923,(R (R Z5798 u102 102) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R Z6708 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R Z7544 u88 88),(R u79 Z331 79)⟩,⟨(R u22 Z1183 22),Z5099,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6018 u116 116),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2953 113),(R Z6832 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z579,Z4502,(R Z7767 u116 116),Z579⟩,⟨Z1388,Z5262,Z1388,Z1388⟩,⟨(R u44 Z2248 44),Z6226,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3154 127),Z6973,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1630,Z5601,Z1630,Z1630⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6490,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7188 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7437 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1025 22),(R Z5011 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1940,(R Z5819 u112 112),Z1940,Z1940⟩,⟨(R Z2800 u102 102),Z6748,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z383,(R Z4114 u76 76),(R Z7633 u94 94),Z383⟩,⟨Z1199,(R Z5144 u112 112),Z1199,Z1199⟩,⟨Z2134,Z6064,Z2134,Z2134⟩,⟨(R u90 Z3001 90),Z6861,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4630,(R Z7849 u116 116),(R u79 Z657 79)⟩,⟨(R u90 Z1421 90),Z5300,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2300,Z6312,Z2300,Z2300⟩,⟨Z3199,(R Z6998 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4879 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5654 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),(R Z6532 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7214 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3832,(R (R Z7490 u88 88) u94 94),(R u1 Z195 1)⟩,⟨(R u22 Z1080 22),(R (R Z5038 u76 76) u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2010,(R Z5857 u112 112),Z2010,Z2010⟩,⟨(R u127 Z2849 127),Z6772,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4206,(R Z7688 u94 94),(R u65 Z437 65)⟩,⟨Z1280,Z5178,Z1280,Z1280⟩,⟨(R u44 Z2151 44),Z6110,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3049 127),(R Z6903 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z704,(R Z4718 u112 112),Z704,Z704⟩,⟨Z1490,Z5443,Z1490,Z1490⟩,⟨Z2348,(R Z6362 u88 88),Z2348,Z2348⟩,⟨(R Z3229 u94 94),Z7072,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z935,(R Z4915 u76 76),Z935,Z935⟩,⟨Z1817,(R Z5703 u112 112),Z1817,Z1817⟩,⟨(R u49 Z2550 49),Z6576,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7263,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29546 ok29546)
