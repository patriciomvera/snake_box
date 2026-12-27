import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 7231925408891845099558) (lf 57349)) (node (lf 88255274414891845003001860) (lf 100059182366744) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 9298059835337991585850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194319) (lf 1062972121162809418) (lf 16175194319) (lf 16175194319))) (node (node (lf 79791760533807327459983364) (lf 13086752792) (lf 6936804531906789441586) (lf 79791760533807327459983364)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629963) (lf 860285394489851912) (lf 130306960629963) (lf 130306960629963)) (node (lf 17248985305) (lf 7453250292487068925960) (lf 17248985305) (lf 17248985305))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 8707854098070271393852) (lf 3422724115)) (node (lf 134702322458773) (lf 138546787123240) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 105014366961700) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 8707601874500905631764) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 918813493921382416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1135020364117164076) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1004421476105519154) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 8707628904894762926116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3342691) (lf 8707709970787567370278) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 12080021528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1080977167783411776) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952557) (lf 1099000918718709842) (lf 17248952557) (lf 17248952557))) (node (node (lf 9814001136677396004875) (lf 89620667007004) (lf 9003001997752602951730) (lf 9814001136677396004875)) (node (lf 102816619602099) (lf 9298059818845317169180) (lf 102816619602099) (lf 102816619602099)) (node (lf 999912930287337614) (lf 1062954524547579912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599003) (lf 7453313342881852227592) (lf 16980599003) (lf 16980599003))) (node (node (lf 83417800140907063963435012) (lf 113260637044800) (lf 9003074065242245660740) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 14630469672) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1004403883113906214) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 6936777493816350752788) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730837) (lf 7379508356586416799760) (lf 121508719730837) (lf 121508719730837)) (node (lf 95509714830349899919687724) (lf 119858445107246) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16577781959) (lf 1004418177973239864) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 7305757420083579682852) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 8707836071577133973542) (lf 11074084997)) (node (lf 58827026571307) (lf 138546787123224) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490495625) (lf 9298086864632337252424) (lf 13490495625) (lf 13490495625)) (node (lf 16577880243) (lf 7969660047360073564168) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095555354756) (lf 109964249595944) (lf 891813886658396216) (lf 918820095555354756)) (node (lf 33538661834773) (lf 119852807585832) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965257) (lf 1004410478975811604) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792886373586534460) (lf 7453367386077380771848) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 927853684363739212) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 963869282075574316) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766861) (lf 1062954526560845862) (lf 139103053766861) (lf 139103053766861)) (node (lf 3457291) (lf 9002857866071852417044) (lf 3457291) (lf 3457291))) (node (node (lf 1237135) (lf 7896107262643771342864) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 7527172400960118521908) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 1004421476776607804) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 7748524313849688014884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 900809545336029200) (lf 8707709972986590625834) (lf 11208302727)) (node (lf 59927477723179) (lf 16912449560) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058123378647646346) (lf 119860592590926) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986667575) (lf 9002749773083725561864) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 113260637044780) (lf 7969876248729490063420) (lf 13892968591)) (node (lf 93091568025198314593222676) (lf 1135006070465789992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 860278799299035172) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513899808129212) (lf 1098953083654373384) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84628054252200188107210760) (lf 1135039058432458864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 113254932676652) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 1062954526829281322) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 6567788577942053109796) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 10469212184) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9298122882434240004148) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623227781164) (lf 1098986074036666436) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162443) (lf 8707836070477622345764) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 90119) (lf 3539291) (lf 7231952430489609371686) (lf 90119)) (node (lf 98967120789636) (lf 112155286667288) (lf 98967120789636) (lf 98967120789636)) (node (lf 127007486189767) (lf 119859250413626) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 122609640030288) (lf 16040911055) (lf 16040911055))) (node (node (lf 79791760605869320014209028) (lf 112163272884248) (lf 8117414167024857743410) (lf 79791760605869320014209028)) (node (lf 16107552912) (lf 7379535384781250838556) (lf 16107552912) (lf 16107552912)) (node (lf 14832738501) (lf 846751500964691976) (lf 14832738501) (lf 14832738501)) (node (lf 16443449529) (lf 8707628889501600137224) (lf 16443449529) (lf 16443449529))) (node (node (lf 10134659219) (lf 981884785264377910) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 963880277192015912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 972882533879054372) (lf 5973286937) (lf 5973286937)) (node (lf 1958111) (lf 6936723450620822208532) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799962132) (lf 1080943082922639376) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860077) (lf 16912449580) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 1062972119552196658) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 7969795170742057713700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3342701) (lf 7969876236634862157862) (lf 1335443)) (node (lf 1035927981531652258) (lf 100059853537304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 16912449600) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986913395) (lf 1062972122102333528) (lf 7986913395) (lf 7986913395))) (node (node (lf 1663115) (lf 927831143905607708) (lf 7453331383668640809016) (lf 1663115)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 1004392886789505044) (lf 5436465229) (lf 5436465229)) (node (lf 16846250203) (lf 8707691939896383438856) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 119857706909760) (lf 972888576092667978) (lf 99516339626117)) (node (lf 135801968320663) (lf 1135039055815114792) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1004410480183771174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 828743700665794580) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 8855247882485865283600) (lf 270351) (lf 270351)) (node (lf 139100906021021) (lf 819754092523339828) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175128777) (lf 1004423675531460664) (lf 16175128777) (lf 16175128777)) (node (lf 3277113) (lf 8117414159328276348964) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1613957) (lf 3375485) (lf 9002812842170206535722) (lf 1613957)) (node (lf 58827831894059) (lf 963880277192015896) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081294923) (lf 138551887888456) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112160656195716) (lf 1335336) (lf 8707773031077955321912) (lf 112160656195716)) (node (lf 64324987412501) (lf 900815587817930792) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 105013293219860) (lf 1728595) (lf 1728595)) (node (lf 139105067180221) (lf 8707745983091911983112) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 963870385950048390) (lf 13826023502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953443865) (lf 837769590141796396) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944780) (lf 1004400584847409194) (lf 138553297944780) (lf 138553297944780)) (node (lf 3522833) (lf 9002902902068126203924) (lf 3522833) (lf 3522833))) (node (node (lf 1826959) (lf 7600977371862391160848) (lf 1826959) (lf 1826959)) (node (lf 11806208975238779568160) (lf 8855337974269622157364) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 1004411581708681284) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 909817290051633188) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 13087408144) (lf 8117450191423830261802) (lf 11208417415)) (node (lf 1351139265865949220) (lf 810733698323677212) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 51132727140427) (lf 131955757547606) (lf 51132727140427) (lf 51132727140427)) (node (lf 2023607) (lf 7305658325498614562824) (lf 2023607) (lf 2023607))) (node (node (lf 1225023081257508878) (lf 117660831105068) (lf 891816085681651772) (lf 1225023081257508878)) (node (lf 103915996995733) (lf 918834384642424872) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 860285396368900132) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056879) (lf 8707836055084459556872) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 79169132363792) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 918844280247222316) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1004403883919212594) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 7305658340891777351716) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 98959536488472) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 12214337590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104396091597) (lf 1004418178912763974) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391821) (lf 9003074047650059616292) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 7969822193439333613606) (lf 1106053)) (node (lf 56628003282983) (lf 131948911886360) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489772093634) (lf 13422362688) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974385) (lf 129755190755408) (lf 1974385) (lf 1974385))) (node (node (lf 109960357789828) (lf 1597464) (lf 7969876243231931924530) (lf 109960357789828)) (node (lf 1466419) (lf 900805692213428252) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 1004410478170505224) (lf 1695823) (lf 1695823)) (node (lf 1777849) (lf 801715505831755784) (lf 1777849) (lf 1777849))) (node (node (lf 12013723795) (lf 918836589504331834) (lf 972885277557784644) (lf 12013723795)) (node (lf 31339772796967) (lf 13690830888) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1062954526426628132) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 9002758786880050085908) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 900799095143497744) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 100067235512366) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892455) (lf 882810542673657912) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 7305739405685070168100) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 891803991053746214) (lf 1409359877)) (node (lf 31338833174565) (lf 963870381587218456) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095304) (lf 7896125307828606435400) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7986896947) (lf 1098999268176199772) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279627) (lf 1080971123422527516) (lf 8707709980683172020280) (lf 10537279627)) (node (lf 8929061900174174208146) (lf 100059182366760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 1004396185324437524) (lf 44535523123217) (lf 44535523123217)) (node (lf 2072701) (lf 7453331357280361742344) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 918844286085726280) (lf 972892974139195472) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 11677319212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 105014501179430) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 7231970434992514236436) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 9297996761853464100880) (lf 1319063) (lf 1319063)) (node (lf 1135011022429913244) (lf 102266661453876) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925227) (lf 1099000916973879352) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 7453367401470543560740) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3441023) (lf 7969822195638356869162) (lf 1105927)) (node (lf 129205167055019) (lf 13690830872) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 113263388508236) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675403390463279156) (lf 7231862342004387381256) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9731956875) (lf 131952334995496) (lf 1098979471933440056) (lf 9731956875)) (node (lf 31339638464533) (lf 98960341893160) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605361377491) (lf 972882532805312532) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224522429) (lf 8707754990291166740488) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31338296188949) (lf 14362632278) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416630964) (lf 1135007169977434156) (lf 12416630964) (lf 12416630964)) (node (lf 1135028616763637916) (lf 1004410480452206634) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3293461) (lf 1098959680724140052) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 8855364976076177129488) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 7896125296833490157620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930605) (lf 945863686705791044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 8707773020082839044132) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666164743) (lf 13086556184) (lf 8707755008982864412714) (lf 22541666164743)) (node (lf 11142328850567594852366) (lf 918820090991181852) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625469003) (lf 138554572243056) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577781943) (lf 8117315064743311228936) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 900827139535339566) (lf 8117477222917199183932) (lf 9731956873)) (node (lf 103916265447589) (lf 900822184887795752) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 860290893927120932) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 9003074032256896827400) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 702640711002193936) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 981894675969933356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 8707610890496253411364) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 112155286634520) (lf 1400995) (lf 1400995)) (node (lf 112163609419970) (lf 131953610063926) (lf 112163609419970) (lf 112163609419970)) (node (lf 138554371817676) (lf 1099000917913403462) (lf 138554371817676) (lf 138554371817676)) (node (lf 3211601) (lf 7305676356389798494246) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 7231970444888118886438) (lf 1597573)) (node (lf 56628540203047) (lf 98960341893144) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 13690830912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723024) (lf 1004421478253002834) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 2885804043) (lf 131952334995480) (lf 972875381953134642) (lf 2885804043)) (node (lf 92484965266054652776169490) (lf 7527172387765978988572) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12322920481182758551566) (lf 1004418174752014344) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389615675) (lf 9002812823478508863496) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 981886984287633466) (lf 8117540277710028996676) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 981897974504865832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 860280998456541222) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 7969759133148945661972) (lf 1056881) (lf 1056881))) (node (node (lf 12684894365) (lf 1080943082922672144) (lf 12684894365) (lf 12684894365)) (node (lf 33538661785629) (lf 7527172397661583638574) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892551) (lf 1004413779926663224) (lf 1892551) (lf 1892551)) (node (lf 3227955) (lf 8117396144929766834212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3228021) (lf 8707773021182350671910) (lf 4630683653)) (node (lf 1333096278779019300) (lf 113254932676632) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 119310502125705) (lf 113263120072776) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846332147) (lf 6051198663690790535176) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758505093) (lf 98966985670696) (lf 882806687403638840) (lf 13758505093)) (node (lf 31339638579237) (lf 112155286667304) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 1004403881905946644) (lf 5436448841) (lf 5436448841)) (node (lf 68726792364093) (lf 8117414143935113560072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 13423370312) (lf 1098999263142838352) (lf 3691192343)) (node (lf 31339772813353) (lf 900818886352863276) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755165) (lf 972882534013272102) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 7748479269057321205780) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 1134986279256588304) (lf 1269911) (lf 1269911)) (node (lf 1564735) (lf 12080119860) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 105015977574460) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 8117450188125295378468) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 107212047581200) (lf 7453331375972059414570) (lf 2617368583)) (node (lf 1053944578863022218) (lf 1080977167783411736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410416439435) (lf 119860458373196) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662517) (lf 7748371176069194350600) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 10939269164) (lf 8707854095871248138296) (lf 11745222795)) (node (lf 64325524299813) (lf 12080021544) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089988771729391762) (lf 1062954525352886292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104127525053) (lf 9002920909869565952008) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31338296188937) (lf 16107724912) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949035) (lf 12482723884) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241853521) (lf 1004418177033715754) (lf 6241853521) (lf 6241853521)) (node (lf 3490073) (lf 8707854076080038838292) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 85764591550488) (lf 270361) (lf 270361)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 110016824881924623630630956) (lf 990899682979577924) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260743) (lf 990882084149657636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 98960543219736) (lf 1062942977796210730) (lf 40133852274697)) (node (lf 16040452267) (lf 1134992876326191132) (lf 16040452267) (lf 16040452267)) (node (lf 59929625468997) (lf 1004392885984198664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896633) (lf 6789167505832317108232) (lf 16577896633) (lf 16577896633))) (node (node (lf 10805715081) (lf 98966985769012) (lf 1062952873400860732) (lf 10805715081)) (node (lf 134702591025317) (lf 113254932676648) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 891817740586237988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 6789140490831622602772) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 810727101253877776) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 13690830892) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 105015306485810) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 7231889378995314442276) (lf 3326247) (lf 3326247))) (node (node (lf 55528357437477) (lf 119852807553048) (lf 55528357437477) (lf 55528357437477)) (node (lf 112163408068740) (lf 12482773050) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584210991) (lf 972888583004946506) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 8117333095634495160358) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 801731998506172454) (lf 90117)) (node (lf 88255274414894044026257412) (lf 102258474057752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 9298077849736501100602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194287) (lf 1098989372571549770) (lf 16175194287) (lf 16175194287))) (node (node (lf 79791760605864921497911300) (lf 109962102112280) (lf 828760193340211250) (lf 79791760605864921497911300)) (node (lf 16174669969) (lf 8043591149838238384156) (lf 16174669969) (lf 16174669969)) (node (lf 14832738507) (lf 1004400582565707784) (lf 14832738507) (lf 14832738507)) (node (lf 17248985273) (lf 765686708812726280) (lf 17248985273) (lf 17248985273))) (node (node (lf 5570207763) (lf 100066497396790) (lf 891820483728162884) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 918844280247222312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 122606553006116) (lf 5973401673) (lf 5973401673)) (node (lf 2023663) (lf 9002749779680795328532) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 927820693310341136) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 14362001452) (lf 33539064504365) (lf 33539064504365)) (node (lf 1089999768120737954) (lf 990896933328093234) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3244331) (lf 6789203550022498926628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3178861) (lf 7305793449980110340134) (lf 1204363)) (node (lf 100617059360903) (lf 963869282075574296) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 14362001472) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974509) (lf 990910678095855704) (lf 1974509) (lf 1974509))) (node (node (lf 1171595) (lf 819744752848519196) (lf 9003074055346641010738) (lf 1171595)) (node (lf 100617462112403) (lf 112160655638556) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998050958) (lf 1098983321566609416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980598971) (lf 828737103596027912) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836929063844724740) (lf 113262784528448) (lf 972886377069412422) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 16107044904) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 860290894061338662) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105585) (lf 801722102901522452) (lf 2105585) (lf 2105585))) (node (node (lf 14832607389) (lf 7527082309176361648144) (lf 14832607389) (lf 14832607389)) (node (lf 95509714816837451367415836) (lf 131953073193006) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781927) (lf 972882535221231672) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 7453331372673524531236) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 9002983976757023670310) (lf 13221568645)) (node (lf 32438613270539) (lf 918844280247222296) (lf 32438613270539) (lf 32438613270539)) (node (lf 14564270217) (lf 117661166649416) (lf 14564270217) (lf 14564270217)) (node (lf 16846315731) (lf 8117233999950018412552) (lf 16846315731) (lf 16846315731))) (node (node (lf 112159850840196) (lf 112161125400616) (lf 7969885253729721565240) (lf 112159850840196)) (node (lf 64325524299827) (lf 131948911886376) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 1004411578487455764) (lf 5436416017) (lf 5436416017)) (node (lf 139105067245805) (lf 882780299124572168) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 13691543628) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 981883680853491756) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733389981) (lf 1098983323579875366) (lf 121510733389981) (lf 121510733389981)) (node (lf 3375377) (lf 882786896194338836) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 8043681215233716191248) (lf 1564823) (lf 1564823)) (node (lf 1564859) (lf 7600959377255090946100) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 1004423675799896124) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 7969885242734605287460) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355786375) (lf 900827137522073616) (lf 7305793452179133595690) (lf 13355786375)) (node (lf 59927477723173) (lf 1135026961187029016) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058124478159274122) (lf 131955220676686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023667) (lf 6272640657369000624136) (lf 2023667) (lf 2023667))) (node (node (lf 1187857) (lf 113262784528428) (lf 8117450201319434911804) (lf 1187857)) (node (lf 103916265447603) (lf 837769590141796392) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713690646) (lf 1004393987374891044) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9335178535360133824700) (lf 8117513223126915891208) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 84628054252200188107194376) (lf 79167521751056) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 524332) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 1098983323848310826) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007))) (node (node (lf 10805805200) (lf 981870486713761816) (lf 10805805200) (lf 10805805200)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 1099000917779185732) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195211) (lf 9002983975657512042532) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 7453313359374526644262) (lf 155655)) (node (lf 98967120789636) (lf 113254932512792) (lf 98967120789636) (lf 98967120789636)) (node (lf 113812943986823) (lf 138550948364346) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911023) (lf 118760074313808) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174032212100) (lf 113260637044760) (lf 8707709977384637136946) (lf 79174032212100)) (node (lf 16107552912) (lf 7527109337371195686940) (lf 16107552912) (lf 16107552912)) (node (lf 15906480325) (lf 860290892048072712) (lf 15906480325) (lf 15906480325)) (node (lf 2105561) (lf 9002776794681489833992) (lf 2105561) (lf 2105561))) (node (node (lf 10403094675) (lf 1080971125167358006) (lf 909834882237677636) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1080973869248479272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 1004421475165995044) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 1134986279256391696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 6715425586424339398702) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1098983324385181746) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 9002812838871671652388) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8117450189224807006246) (lf 1597587)) (node (lf 1035923583015338118) (lf 900819985864507416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 1135039055815114816) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255348851) (lf 1098997069152944216) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476787339) (lf 10940022812) (lf 846777890384609336) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 131951865233436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 860278798225293332) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250171) (lf 9002839845076273135624) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 131952334995520) (lf 990902974870585418) (lf 810733704834072708)) (node (lf 7010591510958326464662) (lf 819750793317302316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 891817740720455718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 7969822183543728963604) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 100065222246416) (lf 221207) (lf 221207)) (node (lf 139100905971869) (lf 100067638165556) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892553) (lf 1062954527768805432) (lf 1892553) (lf 1892553)) (node (lf 3359035) (lf 8707709969688055742500) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 6936804527508742930474) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 1080973869248479256) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 58829979639883) (lf 8855401035659521736776) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 6272631650169745866760) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1597480) (lf 972878680488017976) (lf 1171471)) (node (lf 33538930286629) (lf 11677319208) (lf 33538930286629) (lf 33538930286629)) (node (lf 63228026183699) (lf 122605479264276) (lf 63228026183699) (lf 63228026183699)) (node (lf 139105067049149) (lf 9002893888271801679880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759301653) (lf 981897979403911246) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511025036863824265240) (lf 100059853537324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510666272924) (lf 860288695306485802) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178773) (lf 9002920916466635718676) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 112159850332176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 9298059832039456702516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 1004413780731969604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 7748542328248197529636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 1134996725959720976) (lf 8707746001783609655338) (lf 13355901063)) (node (lf 1433647) (lf 819740897712635932) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 138552827412566) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880279) (lf 7453232278088559411208) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728584) (lf 119857706909740) (lf 7969885255928744820796) (lf 10035389081661512728584)) (node (lf 134702859460787) (lf 12214255656) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804250415303) (lf 1004400584444756004) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007727) (lf 9002983960264349253640) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 918813493921251344) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 927851479636181036) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 860290894866645042) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 747687703466000420) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 100059182333976) (lf 417827) (lf 417827)) (node (lf 11953940559313576148996) (lf 1135007169977516086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135039063399416012) (lf 1004421477447696454) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359055) (lf 6789167522324991524902) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8117396146029278461990) (lf 1138821)) (node (lf 30239321546759) (lf 138546786959384) (lf 30239321546759) (lf 30239321546759)) (node (lf 7896134315035445444742) (lf 963880277192015936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723052) (lf 129757338239056) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 109960827576454) (lf 117658683621400) (lf 9002893911361545863218) (lf 109960827576454)) (node (lf 32439284441139) (lf 918820090991345692) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523139655) (lf 1004411577682149384) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153056760913395896) (lf 7969795155348894924808) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 990899676335702084) (lf 14161207443)) (node (lf 65424767508531) (lf 1080976068271767592) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398278219) (lf 1062972118612672548) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067569) (lf 6789167512429386874900) (lf 8658067569) (lf 8658067569))) (node (node (lf 12684861595) (lf 918813493921415184) (lf 12684861595) (lf 12684861595)) (node (lf 35738221912093) (lf 8043600166933097791534) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 1004410481391730744) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 7453313358275015016484) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 8707755006783841157158) (lf 2483101701)) (node (lf 22542605918217) (lf 12482723864) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 8043699260418551283784) (lf 13490512069) (lf 13490512069)) (node (lf 8255332403) (lf 1099000919389798492) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758505099) (lf 1134996726765027356) (lf 9002857885863061717048) (lf 13758505099)) (node (lf 8929061901273685835922) (lf 102258474057768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965263) (lf 860285395295158292) (lf 7583965263) (lf 7583965263)) (node (lf 68727329366109) (lf 846751502105542664) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 918844288233209928) (lf 990910671452045392) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 819754091852234796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 122606687223846) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 7305757411287486660628) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 900799095143661584) (lf 1319055) (lf 1319055)) (node (lf 138551150198940) (lf 9297996781644673400884) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 882810542942093372) (lf 7315742795) (lf 7315742795)) (node (lf 3178813) (lf 882795692287361060) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 8707691958588081111082) (lf 1006706695)) (node (lf 837765199679471754) (lf 963882476215304216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206509478091) (lf 8855365009061525962828) (lf 129206509478091) (lf 129206509478091)) (node (lf 13724936101522781798452) (lf 7305649318299359805448) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956871) (lf 138549404860456) (lf 8117540271112959230008) (lf 9731956871)) (node (lf 64325255864357) (lf 900818886352863272) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410953375891) (lf 1004421474092253204) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664527069) (lf 9002902895471056437256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 14362894422) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 102258876825644) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 891817740988891178) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 9002956945263654748180) (lf 3326229) (lf 3326229))) (node (node (lf 270365) (lf 9298086833846011674640) (lf 270365) (lf 270365)) (node (lf 565315) (lf 113261777895476) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 1004418178778546244) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 9002920925262728740900) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 10939105304) (lf 8707773023381373927466) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 927827290380140572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132727140421) (lf 860268901815189512) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577650871) (lf 8707610875103090622472) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 11678277678) (lf 8707773033276978577468) (lf 10805715081)) (node (lf 103916265447573) (lf 12482723880) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164759) (lf 1004406082002976804) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105591) (lf 6125057704176870785044) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 85771570872336) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1080973869248479276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1004411580500721714) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 9002758795676143108132) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 113254932480024) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 138550679928886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 138554573168844) (lf 111063492853834) (lf 138554573168844) (lf 138554573168844)) (node (lf 3244369) (lf 7453250308979743342630) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 846767994779959334) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 900818886352863256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1080976068271767616) (lf 1646665) (lf 1646665)) (node (lf 1657395039200706640) (lf 1004423677276291154) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 5033287691) (lf 131954482479128) (lf 1062947375842721842) (lf 5033287691)) (node (lf 92487031319406406334308386) (lf 7600959364060951412764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12322920481182758518798) (lf 972882532000006152) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8255135803) (lf 6936804508817045258248) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1080966176089964602) (lf 8707836088069808390212) (lf 1220629)) (node (lf 101717107957927) (lf 1080977167783411752) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 860285396503117862) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 8707628896098669903892) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832378013) (lf 1134986279256424464) (lf 14832378013) (lf 14832378013)) (node (lf 68723570810925) (lf 109962840309806) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892519) (lf 105015709139000) (lf 1892519) (lf 1892519)) (node (lf 3277107) (lf 8707691955289546227748) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 972868784883367974) (lf 4630814725)) (node (lf 1333096278779002888) (lf 524312) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 13490512009) (lf 7896134315027861192776) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 6272559592575707807752) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758603409) (lf 102265520603176) (lf 7969876246530466807864) (lf 13758603409)) (node (lf 31339638579221) (lf 113254932512808) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 860290892853379092) (lf 44535388905489) (lf 44535388905489)) (node (lf 114852675792889672658419772) (lf 8707709954294892953608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 963880284506996808) (lf 1099008059235991632) (lf 5838675991)) (node (lf 31339772813337) (lf 918833285130780716) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 1004421475300212774) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 7969840197942238478356) (lf 3260681) (lf 3260681))) (node (node (lf 1269903) (lf 7527172381168909221904) (lf 1269903) (lf 1269903)) (node (lf 532543) (lf 963869282075672628) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 122608163618876) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 8707745998485074772004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 89619861667856) (lf 846770193803214890) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 14362001432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 131955086458956) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549813) (lf 7969732104954111623176) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 109962102112300) (lf 7305793462074738245692) (lf 13892706443)) (node (lf 64325524299797) (lf 963869282075574312) (lf 64325524299797) (lf 64325524299797)) (node (lf 1089990970752647314) (lf 1062972117538930708) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445872513900345131228) (lf 972852292208951304) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 1080981571400237142) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550665754) (lf 1135009369000722476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337443753328672) (lf 972882534281707562) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375389) (lf 9003001981259928535060) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 85764859985944) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 119858847760436) (lf 1614019) (lf 1614019)) (node (lf 110016382146554406048989228) (lf 1004423676336767044) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293511) (lf 1062939679261327396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 100066497314840) (lf 1098971775352045610) (lf 40134926016521)) (node (lf 11745419407) (lf 6715398554930970476572) (lf 11745419407) (lf 11745419407)) (node (lf 12249124504285802504266) (lf 860278797419986952) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2023641) (lf 6936741458422261956616) (lf 2023641) (lf 2023641))) (node (node (lf 1204243) (lf 927840490224205876) (lf 1098981670956695612) (lf 1204243)) (node (lf 134702591025301) (lf 524328) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 1004411579561197604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 6936714443421567451156) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 819734300642836496) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 1080976068271767596) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925315) (lf 122607492530226) (lf 1925315) (lf 1925315)) (node (lf 3424553) (lf 765702101975515172) (lf 3424553) (lf 3424553))) (node (node (lf 88253503491431971867082756) (lf 131948911853592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1135009369000771642) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 1004421477716131914) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 8707628905994274553894) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 9002812839971183280166) (lf 155653)) (node (lf 98967120789636) (lf 4295327768) (lf 98967120789636) (lf 98967120789636)) (node (lf 98531217821732469624815622) (lf 113262180548666) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943823) (lf 1099000918181838922) (lf 16040943823) (lf 16040943823))) (node (node (lf 79791760605869319544422404) (lf 109964249595928) (lf 7969822200036403380274) (lf 79791760605869319544422404)) (node (lf 1425552) (lf 9297969746852769595420) (lf 1425552) (lf 1425552)) (node (lf 15906480331) (lf 860288693024784392) (lf 15906480331) (lf 15906480331)) (node (lf 2007257) (lf 7969759126551875895304) (lf 2007257) (lf 2007257))) (node (node (lf 3422740499) (lf 900819991971561526) (lf 7969885260326791331908) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 927851479636181032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401625) (lf 945860936114782244) (lf 5973401625) (lf 5973401625)) (node (lf 2023647) (lf 6272640663966070390804) (lf 2023647) (lf 2023647))) (node (node (lf 51129237069845) (lf 9664004112) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 14630469676) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 1004423675128807474) (lf 7852630117) (lf 7852630117)) (node (lf 3260715) (lf 6936777502612443775012) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3244397) (lf 7453367402570055188518) (lf 1335435)) (node (lf 127005875364007) (lf 1080962874132037656) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 14630469696) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105585) (lf 1004423677678944344) (lf 2105585) (lf 2105585))) (node (node (lf 1269899) (lf 837759151358033948) (lf 7231970454783723536440) (lf 1269899)) (node (lf 133602945179827) (lf 113260167282716) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998018190) (lf 1099000913752653832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315739) (lf 7969822176946659196936) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182836931262867980292) (lf 1335360) (lf 1062958370958999622) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 16912449576) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1004406082137194534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 9002812830075578630164) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 7600869285471334072336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665309) (lf 138550143057966) (lf 103916399665309) (lf 103916399665309)) (node (lf 15503777959) (lf 1004421476508172344) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 846766895268331556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3187075) (lf 6936777505910978658346) (lf 1220741)) (node (lf 58827831877675) (lf 927851479636181016) (lf 58827831877675) (lf 58827831877675)) (node (lf 972888033719779464) (lf 119860189937736) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846315699) (lf 8707529810309797806088) (lf 16846315699) (lf 16846315699))) (node (node (lf 112160656195722) (lf 113260637044776) (lf 909828285167910968) (lf 112160656195722)) (node (lf 29140480991253) (lf 138546786959400) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 909832138022010900) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245789) (lf 7969876220142187741192) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 1080976071694614604) (lf 14429642887) (lf 14429642887)) (node (lf 35737953542169) (lf 1080962874132037676) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 3457297) (lf 7969876226739257507860) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 8855337954478412857360) (lf 1826967) (lf 1826967)) (node (lf 1564855) (lf 109963242962996) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 1062954528037240892) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 927831143100301328) (lf 882798990822244394) (lf 11208351879)) (node (lf 1351112876580225060) (lf 85764860084252) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1679437) (lf 138552290541646) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 6936723444023752441864) (lf 2023655) (lf 2023655))) (node (node (lf 10035389081661512728584) (lf 1335340) (lf 8707746011679214305340) (lf 10035389081661512728584)) (node (lf 101716973740181) (lf 100059853537320) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 860280998322323492) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872510601273245884) (lf 8707809033486695284744) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269787) (lf 79167790186512) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 131948912050220) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1099000916034355242) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 6936723459416915230756) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 1134992876326060056) (lf 303139) (lf 303139)) (node (lf 11953940561512800755778) (lf 900819985864589366) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 132507057873101) (lf 1004413780866187334) (lf 132507057873101) (lf 132507057873101)) (node (lf 3244363) (lf 8707854084876131860516) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 828753596270444582) (lf 155659)) (node (lf 1368103) (lf 360472) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 918844280247222336) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040714415) (lf 122610042732624) (lf 16040714415) (lf 16040714415))) (node (node (lf 900799099506311300) (lf 113262784528408) (lf 9002857882564526833714) (lf 900799099506311300)) (node (lf 16107552912) (lf 102265050841116) (lf 16107552912) (lf 16107552912)) (node (lf 15906611405) (lf 1004406080123928584) (lf 15906611405) (lf 15906611405)) (node (lf 2105529) (lf 6789203534629336137736) (lf 2105529) (lf 2105529))) (node (node (lf 12013707411) (lf 1135007172595253302) (lf 8707773037675025088580) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1135017065582231592) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 990896932388569124) (lf 14564384969) (lf 14564384969)) (node (lf 1827007) (lf 747678907372978196) (lf 1827007) (lf 1827007))) (node (node (lf 10478164998020239958042) (lf 810727101253910544) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221977645) (lf 6862999539014284247086) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564517) (lf 1099000916571226162) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 6936804524210208047140) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 8707745999584586399782) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 918834384642424856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 7600977402648716738632) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852679251) (lf 1099000919121363032) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 981874339434151964) (lf 7969840217733447778360) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 138548935098396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465225) (lf 1004393986301149204) (lf 5436465225) (lf 5436465225)) (node (lf 16846119099) (lf 7231970428395444469768) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 131954482479168) (lf 1062960569982255178) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 837765192095219756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 909832139229970470) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 837748699823554576) (lf 221199) (lf 221199)) (node (lf 103916332548252) (lf 7896026217641687826484) (lf 103916332548252) (lf 103916332548252)) (node (lf 1974473) (lf 1062972119954849848) (lf 1974473) (lf 1974473)) (node (lf 3391803) (lf 9002857874867945439268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 7231952432688632627242) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1135017065582231576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 9298122893429356281928) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724936101522781798452) (lf 6789140484234552836104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301739535) (lf 117660831105064) (lf 990893079265935416) (lf 5301739535)) (node (lf 33538930286613) (lf 819754091852234792) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512451469747699730) (lf 945860935041040404) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141304224719085) (lf 891787498379329544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48929945346069) (lf 1080977171206242382) (lf 48929945346069) (lf 48929945346069)) (node (lf 11511056563710483300376) (lf 900819985864507436) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 138553297944732) (lf 860290894329774122) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195157) (lf 972858889278717972) (lf 3195157) (lf 3195157))) (node (node (lf 2214830105) (lf 8855355968876922372112) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 7600977391653600460852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 107757508788287) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 7969903257133114802212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 89620666875928) (lf 9002893906963499352106) (lf 13356032135)) (node (lf 25841409253391) (lf 85766202294300) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688581) (lf 131956025983066) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880247) (lf 747672310303211528) (lf 16577880247) (lf 16577880247))) (node (node (lf 1225023081257508872) (lf 131952334995500) (lf 8707755018878469062716) (lf 1225023081257508872)) (node (lf 134702322573477) (lf 1080963973643681832) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 860288694903832612) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 8707854069482969071624) (lf 974959) (lf 974959))) (node (node (lf 3959644171) (lf 9663873040) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109979) (lf 13422362668) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1004406082942500914) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 7969741127546529169444) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 4295295000) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 112162400469046) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554573168874) (lf 1004423676470984774) (lf 138554573168874) (lf 138554573168874)) (node (lf 3408207) (lf 6936741474914936373286) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8707691956389057855526) (lf 1204357)) (node (lf 56628540153895) (lf 11677319192) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1135017065582231616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662171728) (lf 134155384815696) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 109960827576452) (lf 117660831105048) (lf 9002902918560800620594) (lf 109960827576452)) (node (lf 32439284424723) (lf 10469507100) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523139599) (lf 122604673957896) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056315) (lf 8117369107938839773192) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 12483584058) (lf 1062957271447371844) (lf 12013756563)) (node (lf 65424633258023) (lf 1135019264605519912) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374874) (lf 1098983323445657636) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056893) (lf 6936741465019331723284) (lf 1056893) (lf 1056893))) (node (node (lf 14832345243) (lf 927820693310373904) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311917) (lf 102266258800686) (lf 68723839311917) (lf 68723839311917)) (node (lf 1958119) (lf 1004411580903374904) (lf 1958119) (lf 1958119)) (node (lf 3522863) (lf 828752496758816804) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 909818389563260966) (lf 4630585349)) (node (lf 31338833174537) (lf 109955995140120) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 8855355999663247949896) (lf 110514274869385) (lf 110514274869385)) (node (lf 7718199347) (lf 1099008064269221996) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758603403) (lf 10939105320) (lf 7305793459875714990136) (lf 13758603403)) (node (lf 1482805) (lf 4295327784) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1004400583371014164) (lf 5436465169) (lf 5436465169)) (node (lf 68727329366077) (lf 7748479262460251439112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 98966516703364) (lf 927851485340483656) (lf 1062968266563715152) (lf 98966516703364)) (node (lf 1515577) (lf 837768490630152236) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 945860936248999974) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 7453331363877431509012) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 927820693310537744) (lf 1564833) (lf 1564833)) (node (lf 1135011022429913244) (lf 900818886352961588) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315742763) (lf 1004410481660166204) (lf 7315742763) (lf 7315742763)) (node (lf 3277117) (lf 7748515306650433257508) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617319431) (lf 100066497421366) (lf 7231970447087142141994) (lf 2617319431)) (node (lf 1053944579064422562) (lf 13825064984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314784459) (lf 9298086866831360507980) (lf 129207314784459) (lf 129207314784459)) (node (lf 1675407238955302964) (lf 7453223270889304653832) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 11745239183) (lf 100066497314860) (lf 8707836081472738623544) (lf 11745239183)) (node (lf 64325255864341) (lf 918833285130780712) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970954113218) (lf 990896931314827284) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664527037) (lf 909801896888844296) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48929945329673) (lf 14631067738) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 900822184887795756) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 909832139498405930) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 8707836061681529323540) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 119856431841296) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 8855364995867386429492) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 972885284470063172) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 945846087204864036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666164741) (lf 13086588952) (lf 972870983906623530) (lf 22541666164741)) (node (lf 11745452199) (lf 10469343260) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 1004384089891045384) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023669) (lf 9002758780282980319240) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 11677491246) (lf 972880879511273532) (lf 1187977)) (node (lf 134702859493557) (lf 109955995140136) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116066455) (lf 882810541331480612) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105583) (lf 6272631656766815633428) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1135017065582231596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 909832140035276850) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 6789167521225479897124) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 327704) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 900822184887844922) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1957999) (lf 122609103142986) (lf 1957999) (lf 1957999)) (node (lf 3342673) (lf 765703201487142950) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 7969840207837843128358) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 918833285130780696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1135019264605519936) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194349) (lf 1062972121699680338) (lf 16175194349) (lf 16175194349))) (node (node (lf 2885902347) (lf 138549404860440) (lf 1098976173398556722) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 109961632350236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 1004421473286946824) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 7231952413996934955016) (lf 16980599027) (lf 16980599027))) (node (node (lf 29138736029715) (lf 1135009371618508858) (lf 9002983993249698086980) (lf 29138736029715)) (node (lf 101717107957911) (lf 1135020364117164072) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056833) (lf 9002776801278559600660) (lf 1056833) (lf 1056833))) (node (node (lf 12684861589) (lf 6715425569931664982032) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 112161863598126) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 122607895183416) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 9002839860469435924516) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122437) (lf 3309941) (lf 1062940778772955174) (lf 1122437)) (node (lf 1400875) (lf 117653516058648) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 8043708267617806041160) (lf 14564270277) (lf 14564270277)) (node (lf 16443662515) (lf 6936642379230459625480) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758603397) (lf 10939269160) (lf 8117450199120411656248) (lf 13758603397)) (node (lf 64325255864371) (lf 360488) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 1004406080929234964) (lf 7583965261) (lf 7583965261)) (node (lf 114852675792889672658288700) (lf 9002857859474782650376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1080973872671359048) (lf 8707854113463434182744) (lf 5838921751)) (node (lf 35737953558569) (lf 927840484519739436) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 990896932522786854) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 8117414150532183326740) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 7600959357463881646096) (lf 1564827) (lf 1564827)) (node (lf 516155) (lf 1080962874132135988) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 1004418178241675324) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 9002893903664964468772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 107212047712272) (lf 7969840210036866383914) (lf 9597689991)) (node (lf 33538124898341) (lf 14630469656) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 138552156323916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 138554908754100) (lf 8117306057544056471560) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 11745222791) (lf 109964249595948) (lf 7453367414664683094076) (lf 11745222791)) (node (lf 64324987297813) (lf 981883680853491752) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056095482002) (lf 1098983322371915796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445872513900345131196) (lf 990866690986868744) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 1080983768276009050) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 109955995140140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337443753263136) (lf 1004421475568648234) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773))) (node (node (lf 270353) (lf 810733698323546136) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630434348) (lf 1062957277017636932) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3342663) (lf 1098968476817162276) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 102265520603160) (lf 8707836073776157229098) (lf 40134926082057)) (node (lf 16040452263) (lf 95667980976156) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 1004393985495842824) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023609) (lf 7231889363602151653384) (lf 2023609) (lf 2023609))) (node (node (lf 1543675923) (lf 12080930868) (lf 8707836083671761879100) (lf 1543675923)) (node (lf 134702859460773) (lf 117653516058664) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 909832139095752740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 738671708118220820) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 79169132494864) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 1135019264605519916) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 1004418177570586674) (lf 1925283) (lf 1925283)) (node (lf 3457321) (lf 7969759141945038684196) (lf 3457321) (lf 3457321))) (node (node (lf 88255274414894044227608610) (lf 138546786926616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 47834058006599) (lf 7527172404258653405242) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194347) (lf 1004423676739420234) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 6789203551122010554406) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 6936804525309719674918) (lf 286725)) (node (lf 11074289796) (lf 109955994976280) (lf 11074289796) (lf 11074289796)) (node (lf 118211393167559) (lf 117660227125306) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943791) (lf 115461539381328) (lf 16040943791) (lf 16040943791))) (node (node (lf 79791760605869320014209030) (lf 112161125400600) (lf 9002839868166017318962) (lf 79791760605869320014209030)) (node (lf 1966254) (lf 837755296893321244) (lf 1966254) (lf 1966254)) (node (lf 130306960629957) (lf 1004403881100640264) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007225) (lf 8117333079141820743688) (lf 2007225) (lf 2007225))) (node (node (lf 5570453523) (lf 900827140072210486) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 9002857885867424759956) (lf 13422362664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 1004418176631062564) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023615) (lf 6789149498030877360148) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 963849490866176016) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064438813) (lf 16107044908) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1062954527366152242) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 801730898994544676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3309933) (lf 882796791798988838) (lf 1597579)) (node (lf 819750800901554310) (lf 1135006070465789976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 16107044928) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990771) (lf 1062968272133914712) (lf 1990771) (lf 1990771))) (node (node (lf 1400971) (lf 89620667170844) (lf 7305757431078695960632) (lf 1400971)) (node (lf 102816619585683) (lf 117658213859356) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 860277698713649172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315707) (lf 8117396129536604045320) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 1597504) (lf 8707836089169320017990) (lf 99516339626131)) (node (lf 135801968418983) (lf 1135024762163740712) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 882810541465698342) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 6936804515414115024916) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 98965710602256) (lf 270359) (lf 270359)) (node (lf 139100906021045) (lf 6863008549512073887796) (lf 139100906021045) (lf 139100906021045)) (node (lf 1974503) (lf 990896933730746424) (lf 1974503) (lf 1974503)) (node (lf 3473719) (lf 7969840206738331500580) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3219847) (lf 801734197529428010) (lf 1351813)) (node (lf 32438747488267) (lf 13422362648) (lf 32438747488267) (lf 32438747488267)) (node (lf 1663051) (lf 131954818023496) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 9002677715489687502856) (lf 16309182643) (lf 16309182643))) (node (node (lf 112160656146564) (lf 113262784528424) (lf 7969903268128231079992) (lf 112160656146564)) (node (lf 64324987412517) (lf 95661806960680) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901283135817486237712) (lf 1004413777510744084) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139105067245757) (lf 8117450172732132589576) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 13825761358) (lf 14429905047) (lf 14429905047)) (node (lf 31339638497305) (lf 1135006070465789996) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053652125) (lf 860285396771553322) (lf 139103053652125) (lf 139103053652125)) (node (lf 3490065) (lf 9002893894868871446548) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 9298059812248247402512) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 8043681235024925491252) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 9002902910864219226148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 7969876238833885413418) (lf 13355835527)) (node (lf 1351139265865949226) (lf 10469310492) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 44535388921925) (lf 119861129461846) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023639) (lf 7231871349203642138632) (lf 2023639) (lf 2023639))) (node (node (lf 1225023080250851336) (lf 117658683621420) (lf 7453376421863937851452) (lf 1225023080250851336)) (node (lf 134702591025331) (lf 900819985864507432) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 1004396186398179364) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056891) (lf 8117540244724680163336) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 810727101253746704) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393243) (lf 138546787123244) (lf 138001394393243) (lf 138001394393243)) (node (lf 827459) (lf 860288695843356722) (lf 827459) (lf 827459)) (node (lf 3473695) (lf 7231871364596804927524) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 2953117720) (lf 319523) (lf 319523)) (node (lf 11953832472922519257092) (lf 918834384642506806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139104127639757) (lf 122608834707526) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293515) (lf 9003001990056021557284) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 7748461264554416341030) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 117653515894808) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 927851479636181056) (lf 118210990497927) (lf 118210990497927)) (node (lf 8855513644349823500462) (lf 122610311200848) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 900799099506311300) (lf 1335320) (lf 882803388868755506) (lf 900799099506311300)) (node (lf 1966224) (lf 9297996768450533867548) (lf 1966224) (lf 1966224)) (node (lf 1062970472097464516) (lf 882810539452432392) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248755897) (lf 6936777487219280986120) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 102265520652346) (lf 945863679390908484) (lf 14161191059)) (node (lf 1499191) (lf 927853678659469352) (lf 1499191) (lf 1499191)) (node (lf 14564376776) (lf 1004423674189283364) (lf 14564376776) (lf 14564376776)) (node (lf 9445859000902036996286) (lf 8707610881700160389140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361557) (lf 79169132527632) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977629) (lf 98967723868206) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 1004406083345154104) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 7231952429390097743908) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3457393) (lf 9002893904764476096550) (lf 1089541)) (node (lf 8486322024707295297670) (lf 12214255640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 112163608428616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852679219) (lf 1062972122370768988) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 1080953531236483100) (lf 8117414170323392626744) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 98959536521256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434569) (lf 860280997248581652) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298289549712696230074) (lf 7305757404690416893960) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 138549404860480) (lf 8707836091368343273546) (lf 98966516703378)) (node (lf 9076653869361651925142) (lf 900815587817930796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 1004413778718703654) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 9002839851673342902292) (lf 3318163) (lf 3318163))) (node (node (lf 10551816850932691550222) (lf 102264245534736) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 138551150198964) (lf 837768491032854580) (lf 138551150198964) (lf 138551150198964)) (node (lf 16108011720) (lf 1098983324787834936) (lf 16108011720) (lf 16108011720)) (node (lf 3473723) (lf 7305793448880598712356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 828755795293700138) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 927853678659469336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233316286277107722) (lf 8855419050058031251528) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1675407238955417652) (lf 6936714436824497684488) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 5301985295) (lf 119857706909736) (lf 1062950674377605176) (lf 5301985295)) (node (lf 64325524332597) (lf 837768490630152232) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668770955282) (lf 1004418175557320724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141304224653501) (lf 7969885227341442498568) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759301641) (lf 1135020366734786638) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 12214255660) (lf 12416639157) (lf 12416639157)) (node (lf 1135028616763637916) (lf 882810541734133802) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3277077) (lf 1062930883168305172) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 8043708236831480463376) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 112162266251316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930637) (lf 122608700489796) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 8117477209723059650596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 10939072536) (lf 891806190077001770) (lf 1122313)) (node (lf 61026049810471) (lf 900805692213264412) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 138553095848026) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781975) (lf 7969741112153366380552) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 138549404860460) (lf 909830484191166524) (lf 1187983)) (node (lf 134702322573461) (lf 1135007169977434152) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 1004403882979688484) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889000144529899582) (lf 9003001974662858768392) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 6107389979) (lf 6862891436130552741904) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 963880277192015916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 882810542271004722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 8117315080136474017828) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 109955994943512) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 117659958689846) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957302051020) (lf 1062972120894373958) (lf 131957302051020) (lf 131957302051020)) (node (lf 3490127) (lf 7231889380094826070054) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 9002839861568947552294) (lf 1335429)) (node (lf 30239724199943) (lf 819754091852234776) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 927853678659469376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242064) (lf 972892981051457618) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1138699) (lf 119857706909720) (lf 9002920932959310135346) (lf 1138699)) (node (lf 63225878470707) (lf 1134992876326354972) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523106831) (lf 945860934235734024) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389615707) (lf 8707664918298619166728) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 963872585778118714) (lf 1098986069003206724) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 13825065000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 1099000915631702052) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067521) (lf 765693305882492948) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813397) (lf 9664036880) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311901) (lf 11677466670) (lf 68723839311901) (lf 68723839311901)) (node (lf 2023655) (lf 909832140437930040) (lf 2023655) (lf 2023655)) (node (lf 3162419) (lf 7969822192339821985828) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 7969903258232626429990) (lf 2483200005)) (node (lf 31338833158153) (lf 112155286831128) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270279) (lf 9298077857433082495048) (lf 14564270279) (lf 14564270279)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279621) (lf 13086588968) (lf 7453367412465659838520) (lf 10537279621)) (node (lf 33538930286643) (lf 109955994976296) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843434513) (lf 860288693830090772) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329235005) (lf 7969840191345168711688) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 927851487487967304) (lf 1062970465587003472) (lf 1237015)) (node (lf 35737953558581) (lf 98960341893164) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 1004418176765280294) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 846758099175309332) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 9664200720) (lf 1826977) (lf 1826977)) (node (lf 138551150149788) (lf 918833285130879028) (lf 138551150149788) (lf 138551150149788)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 7969876235535350530084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 102265520676922) (lf 7305757423382114566186) (lf 4764803079)) (node (lf 1053937981793255562) (lf 963883575726948376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 117661435084876) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549875) (lf 738665111048454152) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 102265520603180) (lf 9002983986652628320312) (lf 13892722831)) (node (lf 33538661720085) (lf 927840484519739432) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 1004423673115541524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664395965) (lf 8707773004689676255240) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48932092846101) (lf 16107462768) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 918836583665713196) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 105014769614890) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 9002983966861419020308) (lf 3473689) (lf 3473689))) (node (node (lf 4362346521) (lf 138548129792016) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 9298086853637220974644) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630988) (lf 1004421477313478724) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3227975) (lf 972867685371740196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 22541666230281) (lf 98966985670680) (lf 990885382684540970) (lf 22541666230281)) (node (lf 11745452175) (lf 981870486713892892) (lf 11745452175) (lf 11745452175)) (node (lf 59929625501773) (lf 860277697908342792) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577896665) (lf 6567806576947399835656) (lf 16577896665) (lf 16577896665))) (node (node (lf 1319057) (lf 819754099167117364) (lf 990895278289190972) (lf 1319057)) (node (lf 101716973625493) (lf 112155286831144) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1004410480049553444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 6567779561946705330196) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 79167790317584) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 927853678659469356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1004413779524010034) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 6936741473815424745508) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 117653515862040) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964384813188) (lf 918836583665762362) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211023) (lf 1004418179181199434) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 7969759143044550311974) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 8117414160427787976742) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 927840484519739416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 13825065024) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974511) (lf 1098993770618060882) (lf 1974511) (lf 1974511))) (node (node (lf 5033517067) (lf 89620666974236) (lf 9002983983354093436978) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 8855337961075482624028) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998051014) (lf 1004423672310235144) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599019) (lf 7305739390291907379208) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004497941) (lf 112161125400640) (lf 8707854102468317904964) (lf 29139004497941)) (node (lf 135802102669491) (lf 14362001448) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 860288695038050342) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 6789203541226405904404) (lf 2105597) (lf 2105597))) (node (node (lf 14832345237) (lf 810727102059282448) (lf 14832345237) (lf 14832345237)) (node (lf 68723570745373) (lf 113261375242286) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 945860937456959544) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 7231970443788607258660) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 1098969576328790054) (lf 10000343173)) (node (lf 32438747504683) (lf 131948912050200) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 8855365006862502707272) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880275) (lf 666607517010395144) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571773572) (lf 109962102112296) (lf 8707746009480191049784) (lf 85771571773572)) (node (lf 33538661834789) (lf 117653515894824) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 882810540257738772) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792889672121417788) (lf 7305793433487435923464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 1135017068199903304) (lf 9003074076237361938520) (lf 12282159251)) (node (lf 35737953558553) (lf 12080021548) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788972978204) (lf 1004423674323501094) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3326217) (lf 8707709960891962720276) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 109960827043856) (lf 1826971) (lf 1826971)) (node (lf 516151) (lf 1135006070465888308) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 972882535489667132) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 891802891542118436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134560903) (lf 89619861864464) (lf 8117414162626811232298) (lf 10134560903)) (node (lf 59926403964965) (lf 16107044888) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 117661569302606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 8707601867903835865096) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 112161125400620) (lf 882808886426894396) (lf 13892706439)) (node (lf 93089501971846011145191444) (lf 1080962874132037672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345000124) (lf 1062924286098538504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252196339615170568) (lf 1080983770423492698) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 112155286831148) (lf 103916399648939) (lf 103916399648939)) (node (lf 1585337443484827680) (lf 1004423674591936554) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3490077) (lf 6272640672762163413028) (lf 3490077) (lf 3490077))) (node (node (lf 532513) (lf 85766202163224) (lf 532513) (lf 532513)) (node (lf 1663171) (lf 8855401024664405458996) (lf 1663171) (lf 1663171)) (node (lf 110016824868412175078228012) (lf 1062972120760156228) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424585) (lf 8117540260117842952228) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79790579942186610048679940) (lf 10939269144) (lf 8707854088174666743850) (lf 79790579942186610048679940)) (node (lf 131403384971407) (lf 810733699129049116) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980293) (lf 860280996443275272) (lf 13758980293) (lf 13758980293)) (node (lf 2105589) (lf 7305676339897124077576) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 1080962877555081268) (lf 9002983988851651575868) (lf 1812111379)) (node (lf 134702859460757) (lf 131948912050216) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1004413778584485924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 7969732111551181389844) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 900799095143464976) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 13825065004) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 972882534818578482) (lf 1990851) (lf 1990851)) (node (lf 3506473) (lf 8117333094534983532580) (lf 3506473) (lf 3506473))) (node (node (lf 88255274378863047984037892) (lf 98959536521240) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 109963645616186) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 1062960575552520266) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 6936777503711955402790) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p31558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcba159c1f305650ab60f982ac856307cc158425b83e2096a20cc3dd083110561ee841488230f74208441387ba104a22fc3df08bd11861ef846089b70f8426d44f78aaa13da27cc55509f149c630091568a53154c29445278aa6149a295c5530a55452e1ef914a81bb0f7406e523187c248c290ec1f1243945fe2aa917ea37307cc8dc518b878a462a2eec1ef0bb949be02687f8a4db0a749008124a4d70684097526982ba20443aac8430ea9499e2cd822ca4cb15647ca422b8b4a08aa3b2c765035d498e01c83ea8ef7210c3bd47a590861e92930c65124bf0fac92ec7cf1079496e0809240a4b31d4441e40dd80da169420c40d981ba036401643eb87a60faa92bc019040d49562ba802123b5489e38e855aa3bf12f48ef4be597ca489c4f7833f15cd489e1a49226a4a71a842a286de97cb28d45f2834115e913661f084d8a4a307b42cd8207002208b2927c1d3103249360c587618f8a1d8291ec1df247917fe351837087ef010c1fb45fd8bfe17f42c1524b83a22bcc1bf923ca49300fc045524784ea0952922c27d0c3e0a1a921c6f30df61b6a920c3d30072048c90a83ea89b3191c08c84d8a47f1c848de922f0b0548f638e855b2392455291dc3df0b92160a310c04501290fe6024862086e70f0c1b9404f809e0fe291cc10f09b548de00c8021011548d600e808aa467018411652318aa6155426a522f8b46167c387429d83d60a72916c3e1021e1362915c6a306e546f639091bca4530f8426c522794560cf451a473d901a1cf2912c03f0121488e1ee84370b321052910c1ef0b3608a21bac3c306e9487e1e186a306e948762e480af04b1486e30586070b054866270850a9e2739e4789815520a1485e0f4809f049d011e0f6804687db161c1f647cf901a1f3a3a8c80d0ea1082e312861f0e1d011e023820aa42b1f443a9c7b70ea5484e0278206a2b316948ac52118b360322907c813241b20c44178618879f1c541dd81df072a0f3a905c7170799482638c84c50ab908260f683010411481e1e984750b0e0fa28d6c585006646b2902c5850d6a177a901c7810ed548063cb874aa3ff032438f870ea3fb0f742ab8555083147ee33e868d0e1d47e60aa8122a243027c1264797908a1e5a104c04b04113d9e8908237046a3d9a890d00904663e3a7decfbd0b1a16248904fbd9f7616147de51f7a3ee44542c5913aa3ef16142c39116a3eb046426e4317877e0c5a8f9c03507d202048f8c7370f9147be2828a50a3870eec8e151ed806a0fa2115c1ef00da09f411551eb863645628f4c50514c1479e888847922654796054845ca3c705dc0b9845ca3c315548af802d02e2072a8efc4c5096627228eec7b90f1b213c3c647fb901e1d76426875c8d3b1c642fb849b0c321fec3f540c98d3e1a742c140c5818a004c06451db83de08aa8ecc0a908bd45660f79158a3af08cc7ed51d59d863b7c2378ed4a3a705ac28b44a38aae038425151d1815211828e7c5bd0bdd47360ef91c3239715748e4c7c1102b205c40a51c7808e081a8e2c3bf067a470e0ef83d0a38301148b6802c86b71a6c0b7835aa37f0f0c35591bd8bfa1c3a8ddc55307861ab438743f5809a0fd28dcc64702320aba8cfc56f233e177a8dbc2c9020204925f3c34906822f9a8dac59300b610128d9c1ff2363020c3b6c76d0e6f211c39b51af81ea022a8d6c1e523570b641318202a3530434022819d0255469e351870ea34b1c8436d51a3904a1dba8d0c7270f8d467e4118845103546763598652a33700f407a80c2a333079416c825d0405465e1e983eca32b02fc0c781970395464e1f485df23231f2c412c841104903ce0cc80f3017d463e16c918d8d6a194a395c72b1076194a8c5c673028e0cba3f0c7e1108a1f1a8c4c01b0026023a8c3c19f025946162c5803907d9188624483f88c3b188430e870ea307040c09251818b1a0b74101517f8ce6051c27d517d8ee21d3e415874ea2f719d433f870ea2f3110c04941358d4214a2097c135002a04ba04ac0a7017d024e04a8011012545ce33d868b0e1d17861ef91728bbb166c19080690459158e2f085630bb945de8b6812aa2eb16cc23885dea2e71724057845ea2d30f6c21e83f6800f001c0029168a2e3029c13a8256a2df04ac011916d01ee02fa8b6c10b0212072a251c60d09451b961308f7e87e70f6c1f946e38dc61bc4372516b80d600b28a6c1f305de45328b4c62f05391de62ab84a28e671ccc3bc47db901a1f6a416c27505111fee427882c8fa721143f047278e4e1f4a3fcc3db07f11e0642287808fab008c09942f785ee1f8a3cdc72b0ff51ca6395879a85ef1ca43ea420583da0bdc10247e58fca21043fc516787b60fda3f3c10d02651cbe39787e68eef21143bb420783da081a8b2c7990f0721043c1516383da082a8b0c8130e8b20c43a2515f82820514016515d828604fc016515b8d4205dc294515980da08b28abc55308a2128a8aac3bb079d454e172810d055d45461c18bf8a29f11e476e514d821a18f4157514b82e605dc23041ff83ca07fa840d14b210245347d682b92119452e8a582cf056e0b2c7c5514d857a0b4c7c25081a102452e8a582c305b23e0a8a5cf9d057e421a840cf8d21020b1c8595149898a26ea8a3c4bf138945160328069039545060249140a287011409943e787a60f9a8a0c47f07f1) (ReplayFast.packedGroup 6 0xf0c0ba81caa62f05d41ba445582ee115429553158e32174434b85310d7d4b9e12b860525cd4c4e30680e109494bfe09e92fea5470df411f92a2a507013409847ad83be08fc1be869b02de4a0c1ae87ad0f754c4605385bf04ad4c3e8ee8270a43f0ea490f530d83be4a0a950c69b25414bde25484bf097226f2905c1752455465697b818c8a7b14f42e7871303a612f49609195241545868b080e88e931c640ee8748a61700f405f53098b8e0962983c6970d7d4c1609d81aea60704341555301828e13f2905c71524154bfe3308316a5f7114497d52fd82f2072a97dc6f10dea4be629581bb0ef14bde3af87b0a51317442629288a32b204c3759194a5eb011405f52f38dd61afa912c06324494bc68b68130a5df00fc976d1ed01154bae1c992d2a5d31d543de83d0a5cf17243bc52e58b42105a971c75d03194b8601f8130a5bf200440852dd84be416a96dcf7b04c641e296cc6230be54b5e2e88614a5ab201440752d3a2aa06343af87c0a5a3033407451e1a5620faa3a4c5f7019a1d22153c223054e00b20b9c0b723c105c60b8817300594b3e0e5832505011fb640287eca43f05d490f52cd8de61bec37044998fd61262965c449259317ec24c46418c821c3a963c5fb04e1482690492c59026208430a52c38f8220542af529b872e4a6a960c53b257f1c542ae52bd82d21a641ae52bb8b7e095295cc717256f455435f92b5903e1eea959c1db254d4a060ef9280a4eb49d430b52b18eea1f42957c0790a1203b48b0855ea55b1e343a145178d36112428b52aba2ba0cc2954c661027a138a060c04501814a9e8aa928701d14a9693b8616a54705bc34d835ca54305bc28b529f80c2476a905d20b0ab94a762cd91daa5371c5c8aa529982ee14aa94bc5a5082d4a560b585350d2e145a949d1a30bbd4a4622884a2a51f0fec22252898e264a24904461b82fe1ab429546158c361ba430a528d83a24a2a944c80f1026207c4109288a5171c6c8aa52898d7e1bac30b52878e8e1f02942c1df0e3a45543dd82658f160992941c71d22a91fee3fd818ca5031c748e59154a4ff035c938527d8e3217dc93a8618a4f702a406352798d4214aa93bc7c3106949d6930855e8eb31d643e05273a3da023a933c5f70c31498640a8832a48f17ec13952338b3648ca91fc6970a2948462ad920b8d7e47e640f880ea3e7012c8b151ed80ba017c0e5472d8e5a1d8a3a4c0e90c2e1d2441a51cd8c0212928e2c03d017e46f600d808aa36f162c930456f903a15ba8d5c40709f9467606680eaa33301048b151959042185a8c9c1190c8e0ac28c7c011003a04ca8c0c1ef247d45be022916ea2e301148ca512187a6464a429c1ef24cd21461e991f2909f00c48fc484d8b0a4672425c58d231d211e1dd91cc8d3b12cc34e48458d3e46f2421c1ef248d21060f7921090770eec90543ed87a60fb2418c3d323d920be2db9120905700dc8c048178b1a4662406c71d238903ce01e80f2900f00e48db440583e245c214cc1eb053107ee0f281fa87a30eec1e84271878209c2125c1e90495093e0f4824e849b07a412643bf87aa101218cc3bf0631087e0f3821e843b079c10e421b83ce086a110c1e7044109ce1e08272889b0f5c226420183ca08020fec1e503f9080e0f28202853f07ac14f429b83d60a6a1e6c3bb07990f2e1dd83ca87930eec1e443e987a60fa23e2c03907cd0f961e983e4899b0f64266440187aa1002201c3d508051f0e3e287c28f2b1f143ca47498f8a1d220d7c817035d1d7e40b875e8fdf205c3f747b7902e201a3a3c8170e8d1d6640b8758801f1edc00747758f6e1dd239fc7b70e7d1e7e3db879e8e5b203439647fd901a1ff2050c83101412086418882e8f2320c43c8477d90621df23d0c8430f41200642188008fbf210c3ef481f909a212a402c84d10091fa642687e88f5b21343d6478b909a1e2a398c84f0e611ffe42787fe8fd7213c3f547ab909e1eaa40ec82b1075200e41588028f6b20ac3da47a990561ea2405c84110151fce42087f28fe3211c3f84769908a1da2392c8450e491fde42287f68ddf214c377481b90a21bba2b7c81d0add1da640d856e8ecf20842b74763903e15ba0d7c769035d1d063b381ae8e631d8c0d740a18e820282007c731001d1cb6396800e8e4b1c9400743bd83ca16148d5435d877a0d72227c3d7089d133e1ec84cea44f077c91345ff878617fa1fbc3db07ed04d62a98134a46707bc91943f987b60fe2027c3db009d48ee0f8923aa4570f0c915523987c248e28f5c5a523d548260ee9208a3871c748e152178b6e485a8f1c3df23c547961ef91e4a3eb191c8fa51d187be47428c2c3d323090d6e1de835aa3b30f7c8ec51b587aa46d21fac3db07e9456e2a2915a840b012c1024281878e0a02253c557094d094e0f8825284af07c412b425583e209528a0c3df228114962a9852487e30f6c1f8446387be118a22ec3df08b9116e1ef845aa2a707cc8a944a18aae128224fc557093d12962ab84a4865b0f141964331878a0cc2199c3c5066513561f084d486ef0f0c1bb437187860dc21b7c3c306dd08b60f7822c845307bc114422f83de08ba12cc1f104b10aae0f982aa855f07cc15744dd87c2137226bc3e109ad089e0f78226882f0f7420b44ff8aaa13fa27ec55509f913ee2aa84fa86570f14195432f878a)) (q (ReplayFast.packedGroup 6 0x20a9bac7db0ec527161e183c5078e09544e28252a6e315c42f5536f8af217aa9b1c3c3078a4d5608682b2a69b1adc329534b8b7a476299cc81d0ca1489628c84d4959b4ce4566517580ae02126a0c03702a608dc9944d3d802200740984d39a3c20802698c05702a60212696c7cf07d534ae1e183c51bc24d346b74c7b87860f1c2e480af04b50fde63d83f69a4f1d440924d238b6e113268cc7250ed60802670c79b0fb132ae2c682c704011db63b681fe98f70f141e39220938b15c400d822e8c6316f48e843f78c6232ac6918d2724de348c69391c719c211942458d410b124d2c91283f70fa6208c68c85de87ef348c69391c719c227142458d41269611fc696803318f6000c2328d31089a124c695843507ed27166918d27138a122c6a049c59a46349c69c8d3d238e33844e282b508fe34b491291751a334d5c12f8d18a2eb162410191a322e9489669c8d3d0c6232ac4e286b30d724dc26a1c3c70509348e69c8d3d1a4611cc6984d23a38e338401d858f0c6232ac4e282b5232e1f443e68775103a080c9aa8d2305fe4d8c6a14d398c6232ac8e38ce1138a0ad49bf8d3126de349c2c7803b04061dcc3e792251a714dc669182ff1a8548969b78d27244a34c43188cab08ce34b4022819f24f54dbe912863124de32aa912d2250912349a912c4651a624dfc3188cab238e33844e282b50b1e00ec10187730f9e34e61f4841b083a10ac695922518f534d60ad80849a3f14648e84d1b80c6105a40dc09f0b6e113a318cd35238e338401b89c5056a4dc469e93810ee61dc43a8881d02464e149c48d430c62348c17a8d1f02ae1a1469c4631a6de34d49b88d3d27021dac3cb8771103a271415a91c719c200dc3b98751024a048c9c293891a864e1c6a0934b0ede20949bf937507860ee41e3837f072e176438d938b1a3e0b9c68d82990c6618c409c83190f4a2e542fc881aa71734d49b88d3d2702271415a91c719c200dc3b9875102464dd41e183c5067e2f8a9b7cd3526e234f49c0876b0f2e1dc440e89c5056a471c67080370ee61d440928123270a4e246a193871a824d2c3b7882526fe4dd49c58d23072e177c1fc936f1a4d4e2e9ba89c5056a0bd41758d1f1a360cfc14e5389938a0ad49b1d3630ca14e1e8e38ce1006e34d44e282b526e234f49c087730ea2048c092937507861b4c3428d3902ae347c17a8d2306fe0e5c6055385a38e338401b8d35138a0ad49b88d3d27021dcc3a881230b1e16246938d41090e010c1f88c7b087a055469c5381a6fe471c670803703ca271415a82031056163c2c48d431a4e35049c09383890e010a9bfd1c719c20f0c9aa93571a46346412f8d4126f71b649b9c1a307654dc68e38ce103ca0f1c9b88d4326f64dcc415537ba6e2350c9b191c719c2163469a8037138a0ad43b987710ea220749bd53719a6a471c6708037138a0ad49be8c7b26e2349c9c087730ea20494091818702a64dfa9c0cc7b238e338401b89c5056a4e049c1932b046e1a1c68f5383a38e33842c48d4126aa348c36a848b25b14e068e38ce1138a0ad49c05371a6fa31ec8e38ce1006e271415a858f26e21dcc9c0c20304024d5411b937f9a460bd468f537d878e4d629b8d1c719c2163c69a8037138a0ad43a887cf024a465c0c384791a46350436a9370a6f7049432986b126e14da60c19368a6f31cac3b8537789161fe29bad1c719c20f1c5b19373a6ae346412f93611a814dc60c183c3030e0ecc691536f88ea34c29b1c62f26c6346a69ac103020234d468d936d87860f149b5c1190c8e0aca021c44100860fca9b4c6b107654d9e21e83f0a6cb01243fc536387860f14313862d0566046469a53618c460a1a8b4c04d22d14d2e2da934b1a314d7e41285d8a6bb122c1f9535b800600141279165053d4d568e38ce104c609749aa535981ea0a129abc3c3078e4d02025c04b040d4d566a08d1925770f0c1e392baa6a318bc0809351053a4d4e3cb88370ca14d461a0812324b219429a7c19d07594d3631e82aca6970f0c1e385b10b66096c0578d2ca693067c8a15347a2fa0802272c4e524594d162cc8416a66718d408384cc9717043c098443f887e0fda4e2d3331a3627145c5534384064cd6328881d0ee14cce0238ce1078a4ccc5c5c3c5078e4cd45c583c3174e2ccc11f8d192683029c129533f88820fda99ac3c506a24cd299ec62f0ca14cd699a93391a3d4cee31d9238a6734ce419e834114314ce64f4833f15a14cde1e28350a66b271468d83c5266a3384999c2b926654cd64e28d1b078a4cd46a182bd26654cd64e28d1b078a082465582bb26670d4468f49c587860f1415682ab260618f400a8cab22c6350c16e8ce0937b271426284b3137927164e284b5187d4cc695881fe8c831914320532f8d321afa996cf2921a20b747ca532b806e07ea964c0cf25914ca6042876d040145ae0e5811322d54c9e0bf86ad0a514c9606880d300594a1e94383d0a6471c54298855ca5a3077425a92d08cc3198409e8318a57b0e7c11f92bca64314ec0c64a0b8966282a98fc58f07d546560b4838b232a4af2151d15d005a0a8c19751c1814e07c48e04f2d9d52055479647fb83a605ac29987fb0ab529de298853b14ed1b062e886c0a63b051c27f49e58a6227928f7c1d902c1045e8f78c568227045c08981caa63714dc29c8aaca633) (ReplayFast.packedGroup 6 0xd5c0e6800f0e621d6c0c6805988e63402007c1e701320164007416d85fe0ec20a5c0450143043c096408d99d20fdc188808d0aca161c2c58d111a2a02840a541518a26133a050c2bb0142329a0a5d2bb19ca0f0c0a5835519e21b541d783b305fe060c6538101007249b20a5c3c3078a2f8a046cce907ee0c441e183c5011a329c0508bab17d22f8c0a582ff0cb633c41c08bf2829733a405083c507ee0c445d58045066a3454182862f0ca2067441b812d0f2e03ec14e40a187860ad415b934f19e1023667483f70622040401c82bb0492023409192410e9e1f348cb8d01078a12ec4d5408d857600e408083f7062205440ab814b02a6342463b803d02da0234680843919f2016c050416d80a2018c67c8d0101430fdc2c983d303ce0ee420e83eb0f8e1c9c3bb87970e4a100c110829902da124c24b824701421d02124c8391a0100161e183c504920b9c8e38cf504b60ad40028d1505de18f48c682eb194e0acc6768ca3002a008c4138d01017e20e61fb80e301ea31dc2158055046a4dfa413c827194e00e40da81bd0306069409286d3091a1d3c3e691970be234042de846719f9209e6538cf126ae339468885b504c2349c413408d82a6023463b482780720f0c8cb87d10f961d4c41281250bbe0e5c1c58bf88fcb4d5c672470d8f9e4612002c24926da471c173825b056a33d40029363194e0f0c1e282b3002a03ec0118d050c5a194401c883d0ea21f3c09291850306159e23280c6800b4db4682862d0af238c467285671a2200142ec8465091a12146868cfd013e16dc28984cf0fca113a002c5671a224db4682862d056a00149c08ca705d233c438687cd103a194c35886b71a1a12349c4470d8af2465c23285d98c4617ba2b3c5791c6233942da8567000a4e0465382e919e21ad413088270f9e349c8cb45678af238c467285b526da341431682b50ace329c1748cf10d6a0984329882710721ff441284cf240a144423285d88acf15e49b68d050c5a0ad4386883d0ca61ac42b3470d8c5a325a2b3c3c30d6a1acc67893731a19096e9b683c3078a0f1c1559303055a005407d80230af218f412d8ce50ace0ebc682870107861c3437c83c7075a068c8ad8d0d0db618c467e851318122e8411f8b84992f1f3c64b84652309209e41385df1a4f11d46804c978ffa1f3c26791850a22176623791d119f9159e68a8d0519ea329c01c8627036a06f467882db0bb2159c6889389091a34340d286b7030e2a122ecc7010df21ac436e86df0ca6123441e80c70ea2060c8c1456780720f0c16d86b50bb22ecc5df883d06fe349a176c77704390b9e12482e70b16471c67a42e784924db41e183c505ce325c31e82b3055a0bb417780fb1a0a159c6534c97a38e34522b3c0390b0e15942b383f703ce0f0c1e2863d231a0acc156801d056a0bb46888ced2576339464b874b0fee133426784df0a2218c467e809f0e4a015402d8c7719f2166464dc43b082d325e09181570d0a3422173c29119ea34ac1768de084930a441fb82490b1e16342c48d2b1bc2377415a82e705d60bbc95d8d911b6632fc6a78231006e328c12e932b0ee61d4409181570d0a3752124c2491a8531ce00a802301852b1e2da85da84932b1c12483f71b3e08c463983f71b3e08c40718ac700760b4410087730ee21cf440e8e03192e328c1fb803b01c608c416882010ee61cf470187511936048a651c0fb1c3d326e07a815719461a1464d4c97a6da03d464b8daf8c5a19426cfcac704923744639803b26da0f0c1e293991b3e366c9cb8daf0c7a0ab415a82010ee61f3c1f584290d0a368a9ccd36d231a00ec0e187070d2213ec6648e2b1c2e4e5e16e93590401332658f850513e931ce07183f701ea31cc664805508564dfa6e8c3f70466374407a8c72a31b0f0c1e293969ba30fdc119918d05ba37428c6c0f523194e5e31e82e7055946366428687194537461fb823300764db4647820301ea4d6464b4c8fa6ae0fdc11983c701ea0a1c63f862304be3282563c24926da0a441fb8dd1197e00dc5638d43231a4d641008233191d4d663169334a31b038c1488ac7006e0fdc6958de105ce364411882010ee61cf47018c8f81ea323a701c05502a601fa563c2b505ba34aa2ecc62d231909269b683f707860f148a693632606189c2bc82b505ca0ba47018dd11bc236446d98e3107b208c46a7825d03fa1dac3b987710ede1cf440e882526fa323c01982491b6609746f083c70516184431185d91bb909261fb80550eee0f0c1e280e300fe2b1c124833f16920e04326424987ee079c1e183c516962d4c10cc21904921da2563c3f7078e086c19f8ac68bb31ad42da85d89c070f141e1930305ca0ad41e3803b1c0620fc3ba820126b24e5a9c4c5790be138c61e183c704a9380e9b683c5229a043401d83c326060ad49b185790c4e0fdc38081bd271208c410087730f9e465c3288465230e14a471891d108da380a8c3c045230d4e261e283c326060b9415a93630c4e0a443289388a72f0fdc1188233190918c62428630a72b07f48d1d1a30bb54e4e02b84930e4e100a9c8c09f0b6e124c226538f82ae048a17bc2f708994e360089166a71718ec9145389878a36bc8a68d66a70f080495883e8a70b06740634e1f82060f0c1e2936d056618f470f53818202040c674936d1a094dfe01a83eb23e2))) (q (q (ReplayFast.packedGroup 6 0x339666a83d099b31c6c1e54cd5a41a1efa666d2b50d79331618d8350997f15542a98cb6997718ec9184cb7821e135a659c3e123e932be36c81a10a9901060208206994f0b741004ca38aa6155c22dc5bd08b5325e0318412991f2ab4554c53115513206356817f06e9001e2c58837107a1e5c3e7800707d5302e38b8697256d3026036929693cb0e9c91549e393ca278a5f9c721234d2f8e080862f0592048c900829e97570d4c12c4ba780b608725cac5af0c0247ea5c8c59b0e192e362cc84148ffb1ff43ce4b2d8a263162567c5bf0bdd2ace3378582951b172423048f584ea476a413c35f05611d9e1d482b08e5b0b1c791470d863608b22a8c75302451466339931c899f00ec1014243820e0afc14f824304050916267856503fa1dac3c087970489133e14d935b0e521dc40fd4133808a04cc1d8c023018d0a5e31d82958a3248e2122c29b053215b4006824e842f163c01d878284270f0c9bd405980b2085c1098cbe84871e5c3b54213801e00146b78101058a0fdc1e182950622364410984cf0c5e0a5c6f082f51761084e0028d6f07ee0a541888d9126ae353c08082c507860f1c5c78b9505ea0a5c6f0858d078e23d41e18b95006e0fdc59883b1048a090c10944cf852a4d5c6a783f70786083c1d88de105ea15445d843b1806e16341d88200852b4d5c3b38d4e842f01640078005042d084e0f38213042a1cb210cc1d125a5085e9ab8217195e4d5c6a38101058a163c01d83f703ce08646a586871ac618bc1d8829510550ec61e187730ee21d4440e812526d2194a14ad3570b1e00ec1e38d57050e0a143118c8f1ac2080423a870d0ee508661fb83c5062208c457542178b1e00ec1fb8219042e32cc6c582dd26fa320411982010ee634b49be8c81085635e210bc219052a0ec426782190762085c1e3825f26c238d2267c1010b1e00ec1e983f703ce0f0c1e3862f099e20ac1008767042608541078b950486091439644cf8c5e4cd214ac3b119ba18bc3b384cf198a085c12f8cd9048f121431191ce842f1d9c1fb83c3078e2d645988295048e085a267c58f00760fdc1e185b7099e465c237846d19b24dec66a44cf8b1e00ec1e981e70f8e1f443b48775042a08021d8c2c7058a337210cc58f00760f0c10c84cf1966209c15a83b119aa11b48cb87d10eea2acc12f83af0daa3362413c3f707860f1c3b38311196e0bd45d88b8f0aa308fc59f44cf813e163c01d83f707860f1c2678551058a04043b38311042e2e3c17a8dab0daa0ecc0c181a3024a369c3a7846d0f9a465a10bc58f00760f4c0f3820f042e34623b3c3c3078a0f1c5f18b91047e2d3a2a8c58f00760fdc1e18d870daa0ebc1d982b505ea068c6b38d83046211b41248200899f163c01d825f08de465c3e8877504060ad416283b11519086610c858f007635d466282c50202133c6ff825f04061dcc3e7919708ea37ca267c58f00760fdc1e186d5075e0ecc17a8183104e365a10cc0a9099e154466c8d870b1e00ec1e382c5159e1d9c08083d30ed61dcc10c87510f9e0bd41d58123232e36ac0a98465194200f40634acf82020b142c7803b07ee0f0c1d783b305ea060c6d58827824a08c49a345518daa1e7a267c58f0076097c4138cb315661dac3b987f70f9e465c232847919aa068c36b85510a2214646668107099d2ace2c7803b04060ae43438cb6904f097c2c7803b07a6209c1d88a8d058a080c10c876a951b163c01d8d8308f2465c3e8877504060b443438d6687630f0c0d186d70761209e12f858f00760ad417a82030ed61dcc3fb87cf232e119423a8479104e0fdc1e28d831b4e0c445a7482783461b5c2a885110a32381c0818d79099f18d42674059801e001402c8d6b1b6632ec01d858f058a1e0c3b987cf104e37141f684751b71209e01d858f1ad632ec16287830ed60f4c95d8d4d104e08661fb81e707860f141e38bab17622e3c14b821880b3003c002805893574d5c6a7483982aa021202cc059104f0c0c343830a8fcb003414f479f890a16f42f84783878e1d9e1008203191e0a12124c7730f9e465a02cc3c3049232cc15f8bb106aa0162124c3c305ae2ec45dc837d167d02361c08b3680b34d5c657400f800a003c6788ce9078a0164046829306f62fa2046ccf107862fe41c68b5880b30f0c0078cf1000a33a467a808d00b24d5c6728355078a2e9c1fb83c7171a083c567405999d2016465387e519da0bec68a858b008a0ad4678870107861be41aa824901f61d9c096819f0dbe302a3b3c3c30d6e34340cf8a8d072e2fe2124c3550c5e0a7c3ce87990f2e1ff43c188370ca61ac435a86b71a2234340cf8249242e33f431885110a32133c6824059856a33c46768ce902360c2c02c8183007204043448d09024a1d2c3a787970f9a4d5c6728355053e15941f584291a011d062418d1e85cf0a7c3cf876684b72cb41078ab280b333c41e1935719ca0d5402c8a8d07262fe2124c3c304922a3c1ca8a8684930f0c1c9839f17f501661e18b58801f001467a808d19da33a499b83c3056a0bcc17a8ca71a2a040401c862f00b220f43a881250306003c1d940598b1600e41e186530d620ecc0c181a3024a34343a787cd00b2465a007cd150c5e162c01c8101056a0de41e983f707721ac43299357106e20f441f8ce50f2e1d443e7829d053e049409191970272) (ReplayFast.packedGroup 6 0x4302a26d06520de10847415429822a50a2a25c1d1072e20eaa15c8050f754cc699893f0a64312a45894761a85614aa0d3c35f0611058e3b0932082bf058c0d3815e835706ac0c5544985ba35e2a23c101109d26a65ea84b5135151161af83b2a887068c1db4983931212cc4c147fb8e321feaa20c06904592bb64fd8aff067e2bb2a1fc489018d507e052941ea87b068c247543b891e030aa1cd193066550de62d85d118b950d62a086daa86350c4a19d433085e10a472854339f6610b472b54319cb63f5c2158fb69843397c2158fda9837306c2548c209f9f3f3c7e88fbb08da3f92a17c06d23b52c562e885d3162950b602a8b5a93a3274425489cca82b395ca0a8fb2a85705fc0bb83b489db01ac2768416a8530d8415854278026006c0484d478022351aa12cfdd057a3e1aa11c345156950860089418a83f064c05f541d88de20c2a04c0452811506e8c883eca82f505ca0d8e51083e394aa0dc427085a3ebaa05c1df281550660528193018d19863de87a50cc1505e72d8fb708423f0aa0ac4211f7d2afe55d8abf156d504e3e38727077d2afe1fe8abea4d3047c934855ea8230ff4271540f83460312a06d22723924fcaa05c71d25864fcaa04c19d0256501e01180bea80b044c26e540393ce141455f4fcf9f9e3ee42388fb09f9f11bc23c8fcea803040c3924b5b806a2d6a9ffc43b00c62e325adc08323e220c25a9c4b316c10e161c2839106f62d6a1c2cb53070a2d9a9fec0a701854fee0cf813282f70dd498b817b018d4e5e9cb8082a7f32b0c58985d516514fde31791b6a24316cc89053f582024f023b6c0330ed94ade1ec92b6a72b16249ca42438c6a090a9a8c2d526a10a9e0f982a6a55f075495751218b0e4482701c2351c0535061688d408d831c4c3604749896e1d22990c1d326414f9e2ca93e6912b074c44a53c58a664f129d5c0f526154cde01b93aa97e70f0c5f94d0185f64cda67ccd0119f14b2e06792ca8a2f05bc28b53f18b1e4fc222ac54308a94a6e0e8929aa583074c960482f83d220ba415c1e510554fce38e83caa39b035c8e6515b8aa6456a9f8c03b07d14fbe0f981f127db0ebc1db817506ed4fae024847f24f535e62c78d78a7d3162c21683eaa60319cc98053e58b2a165c38748f58b3623d24e7c9cf138612d461e49bda7ca26f2294c1770a51273e26184ad139d441603584129d9f3b3c215842522093b3e767841d1d894f9e2dc8582a7cb130c26084ad13a14f8e03381caa7c312e426184ad13914f7e26184c1097227329eecc490a122982069c1e101a6072a9edc34f04511cb639682c505ba4272396c72d1ea11db6119876d00fd4f6632082b0a7af155c06b81caa7ab075c0ae48958a66156a449c893112a160a9e9d3d308f211bc87853d3a1c611c486e53d1952a2ee408f8a3a9d27396c74982bf1d6d4f3e3028582a5d7074c38e92ea908f1c744234d79807635e29e6c0a704b14f2e37a86fd0db54bf62a992fca7932af403b8996a78b05ac9e253c783a6062a9e2c1d30319206640c87c32385345601b82dd1a294f0e7028d6b1ac94f06317829ca77f0b741648cea82a3040c0a853bda3ca37ea9ddc4e126654ee61f48831007631e29dbc4b316d54ed61688aaea767067431053a185fe4e829d8c557275f2c5c2598b22a75b485409242fd85fa011a9d2c5bf27494eae1688200a7534ea467582d71ad94ea616282c119e54e9e13a82529a6300c469852018aaa155c900518d8aaa155c8c653a58daa17b29d1c19d25e94e3e081938e97571e5c0f58769053e16c45d553a1833a04ba9cfc01d04594e762828bd8a73700dc09153998aaa155c64980dd18f934661728d18a72f1ddc39a538985ca04349c0c045026134e601d8d38a6fb029c12b537b8b7e10129bbcd852352370a9b9c19d24554db69b682b9059635b29b6cd8f057e35a29b4c46d16594ca602a9328a6c701849aec03d235d4d6e024935ca68f154c2ab80a908c54cae0249166a63b09d4142530f8aa6155c23f91e4a5a7333c6598cb4879b05743ac83cca58f0bc48b152b7820e18d417352b58046004c09647618ec21bba953c2b5025d4a5e15a8130a4db041c14f5261892637ca92cc797053548e62708d9494af138452b4d4b8342154c6a5522b85e60eda657c553195d48362df8258a403338c06e8cfaa3fb12d468151f583be1c741e891c9244d132e39284cb0ed1469e2aa850ea31b34a406e8dc89e4715542ab8d3b01ba37aa71ac6d51b8538c62df85ec9c3f498430b44cf8b1e133a413c63d104d328e2408ca28a9f154c24686d30a9d2bae57d833f15d5381e24191e49be7016c2c984029a2b18b468a91829bab01249bb4dd18aaa154c26b9231003a15cc8fe4dab83420eda6d3c1a30db910d62aa855708691cae39587cc9b3f12cc6364d978aa61b4c2468548886b018c21a8412890f121c9374d8384d6038c1424d79a32e4ac426745518aa21f426bac553155a14cc6374d6b8aa6155c6b3c0af0b92118a6b1c63d0561352e36b854c9a8f006c05f4d438aa6155c22e80130ff134b62ab8d2b94aa12cc52f4d27a56a1aea686c5531a19347e2aa85531965346608681309a2b49643294a63896a077406692a693c7278c299853b14c5343652e853313c1341606792c69a0315542a98cfd8a62319a67cc55518d533a606785fb261d)) (q (ReplayFast.packedGroup 6 0x234472e8e570ab2396a468d3f10b1e1f3440e86551dd63bbc2ac8ee081033b1c76185591d89014e02980810b2a22642c5888110a218bc7c481551ded22667f18fdd0ab23f9a440c58b0c9a497441845959f723ecc2ac8fb6810300cc119859527e2163c3e6881d0caa01c682180811e21014e029807111161a7444c460f91a2539c45e4595a05240ac2ac902682a352642468485091602e405980bb08ca16e42e691c72a56106c15a80e30dfa17d4280951f01ee03bc2ca84370cb61a44a6594ab14da183c1bc830904d607cca47852511024f9ca68862700a2054473a953d1ca139d6458803b27e246dc3e38ed31cea3b847838ed89163399c7618e9d04624eba0a8c151116200d41f391b70f8e3f1c7ee8f731fa63c1e393926091633ed47b38fb91f62144c590415191624fc42c78b5b0f8e547411b87f720263c1c8078151201522c60198f672362020c2c6873522125174817488193be22c4440553d9c72536c7305121806a46da806c62d236d4026a8e8033201a405480590092a6e11d4890553b8e161c2400d801d00d652d40e58541030154e6745825f1de154de80a825f1fd5492e533924b15f55476119951caa6b18bc329553388ea530aa98cc270966307a040c3eb0fa21cfc0aa8081001649021d8c015076154be31686528fc31f84226551b8466546aa96c12d06151db602a876caa571c2c37e87090e06082ca5455299d4a3e5c1199010a9ff0dfca7f493daa5224c425e893caa5312e42608944aa475484a915527a47a2ad2a92d23d15fd5486a9295211cad549611a82371ed5548e8068f9504663a8aa90c2311cd930fe2548c3eaa3f09f4143551d80aa46c2a8dc0552a29546637a870329d1545e2828a54aa2b16248d855139dfe054c7cb51b1806646c410055119f7641aca87c25d21c943f612e90fca9a307cca68550d80ae015481954db807246da323c64729b5542e2c48200aa130c0c36b8308aa0f161c7de55059cf2097c726504da09a097c7c754518b0e00d441894c30fa2015c02a877504023da2818c05700aa40c2544ca8915222d741c38bf4a89b170c307520f8e32483a66ac71b19aa4a32a0ad44d28a2097ca0a55038f1a3412a80c53318b12a26544839306fe2d52544ca6f06fa2a22a7fc169043149d638c9274a9fb0dfc1c98b56a9f70e1c5fb44d78e161c2408984d6a78f005c01280c6a4eb12f42e9927492bf1c0c2ce9493290924b60b58533278d248e08986489103248c440946f125922c6a7388b112be14cc91e54f98e360f42a7bc58f266153d62598c2c8c2f1c6c30b52c3a586470aa79c10d025953c682a8e7b0856416aa77c1df29db1c742af91c92619184e38d8612a9d7055479354e98cb61a4aa73c71b0c2649dc94554e5816602e48ae50f187260dfc50150e3a1c611cc23490dca1c743c423390e2a9c70f741ed8444937325bc4dc4c0f934a12b44d049ad896a303a4b8c05b043d25be4b78971071626b24b7c381072e25baa70c5b90bd5537e0ef855ea9a3534401654dd8332078aa6dc11909b5536697b93e11375535e3fc844493a712b44e954d59cb610947e154d38d720e8aa62cedb298a432a936c62f24d952b626094aca9a31c2c384811128bd533e1c08a88a99b167420c54cb81ae12828d9c0332365277e0ef81d303b2277a5e3cbcb0a622f1aa64cecf1db644442109122a98f14cc62254c582a63d320aec71902b952162ce8410a2675244a424c1ba252444489893692265305e60d84b3097a305aa61c58716b553062e0845ea97f029405181caa97b156472e54bb80ce1052a5cc5c304ad52de29c8b10815b02b40e5513fa27e0b4c7f049e5854227940dc832ea96b004400d80c6a903520460b84ad181952ce0a3948f066552c602280c7004604b2a57c01b082952b62598a44a9571bf437a86dd091a1b7aa54c5950b5d529e261946ca94b007c20a54a183ba12d42af48e987c20f7428c88e8a3031c2c37e87090e0617f48c081f103e65282a51c32f065a050c8ed54a1a9420cca95bc1eb256d52860dc8376a93f16e42f6549d85420dca0d5c1ef03e60cb20aec1cd0ab6204440787550eba06ac0ae549b8dfa1bd41d586dca93316e42f753cf8c124f3aa4bc019004e031a5a8c33f16a129b6385870922da04b21e6c34507990e761ce8a6c879b075c1e652698272076419d9268879b047c1c783cca92b0114096549389f613dc0a28414a9230f841ee84f6a91f07cc1f086470b05523643988750b05522e0ca80c6854b0a94197548985b63f8aa43c06b066552168af84fca90713442a5546d932a12b44c852cb87521b7262ac4fd28da13da61bc0ab04ad1fb63f684b9095a31523f6cc370952310228bc5170fda4b2aa40c4a90972303aa3fd47f097212b45bb547f96d612a45b4547d8a8a4a62a3dc35f04a951e6150918aa8ef051c19954759556047c5ee524fa49e1572396c72d1fba3bf41648f86a8e707849eb54718a760e5ca06546f89660764a30546d8282136aa35c1b90665472e38e91cb27e551a638c855ea8cf15bc32954658a0a31a2a31c03b232d5146a288edea8c31c6493a545f822a072aa00d4010ed551763bb8ba6a8b7051c198545980760802a2bc2ed0ed551561d486e0a66300ec9985453806600ec73e535fa6be1dbaa28d115084244925d3c593174d513e85c8ea30842) (q (ReplayFast.packedGroup 6 0x386a122c4bd04891aee38b85d10d764a92a2bd45703fd553e90780e10b4950bea1791c929f1553633384f682fb0bac8c5417982fa05e2aa5d1672a9300445c655478c7218ec294554582fe1ab41b951ab8cce14348d55543a4ba04ba0bcc1790059550633384faaa7f1804a5446a58d4a1aa42c1553d8c021de2a97c58d0d6e0b64a97553b81ae1292a9cc04d22cd547e2cc8410aa0f09d490747d78fe61f5a559c66b15651f8e3f887e2a9fb0074096449d893a52eaa7ac263240953ce009808a9f6b01147da54d98152030aa68c19f25e945e607a9178a99b018447a54b3814602a43bc47f581061cfc3fa54ab88364caa7dac19d1f694b7e31a829c889f16cc2275259a8d24b7c27142458e3215720fdc231062207ec122876b0ada49628e5c1df23954bdea6c92f7096a30b2a52c657279d526e1e286690e1d2a360578a8c8b4b01b42d254978b4e160a8a2c017004a030a117d145045d16962d28414a91b271c03b8a4ca61301f403d89668cdf19bc27e436586ca4c22a41c64105594d0e2c693428c87190c31f870e85e30bc402349bb948626ec03b8b028c6f1fcc3e541cf8c7218dc387418d839e0e7c0c6547d8d460dda923c1db22ab0e548aa4da5824e04a406c4da3819e491a3aecda51b46072a0c5c18b0eba1eec1e452c38e36077c26092c2a8cb199433185828d771bac35d475986921d62a2ec5bf2799499e38c9266a50f199c20391ab03821292075c1db00ee4a1c075475980ee47bc3ac91c2a8b71d64a7c54518b560322a17c719285d511e38f86daa873101c989542f83ba13142af4da78b5a035c3008779239a155c0f080bb016e369c10385570c0250e4390862307e250ba6d3c7070b42369c8a591d1039602248ad4da78df61c842de86751b4e1b6aa1cc721108a1c3c35091d0a85f1c0402c819f033a1b82405c1f704d10226278806b082d021e33384fc8003022400080868a7f202c29f5317874a4c5a9c3c41b265653228bec5710af2136c00e8414a2a31684387441383de0a02033c0670825048601b820122fa04825d8d387093d2d6631d84d486f745445d88b3f06f62d625d8c38d06fa2ec28a8cb6322a22ee29f4c57729494f9e9f38bb5072a2f2a9f3c38d0736305246dc8db11ba00b29dbc5710bd94e4e2089387882e019c3bc408d966a02345a3406380c6023a30cc5bb0bd912be2fb84af0c314c862d480c8a593051c980917f241e50e23f7c5a701911e4e68292c90fde1e4a674cce926194a9638d92a507954b3e2dd91fa98571c6438a8c2a9a2b163468a4e038062380a0a5c19f029549ee2e69506854b19b41525277806a4fa292ec6a128f9492e339945aa41f1694a1744558d521152905c3a92415132e1ec84caa2d70f748b542e783d60b9a5cac557172947861e392cea3af18343008286a3ab0d245af5109a41e51a285bc6d90da60c32821d02904623eda817c5d723220f92815c46b216d405e00a801d01214056506850916d9403e506850517052d3e5a7820f166140362c1948d0a0a239a805c48324f540265bb84b316f540065af94fd14e13f9ea59917e9fa7130425c84ad18a53f2e20393009f8f2a542998c249017202c3e54fc18b1e00ec9c34ed39da62b0a7dcc03900763bf276cc58b0072497c32a4ec79db212f4763405381ea014a7dac0a9090a031a73ace7529f13da6a328a5e99ab3354a7c4e1f8e32387c2ae4b73a76e2dca57bc84716b92ba64f88af7067e2ba2785cf691f363c2c72f4f699ed23c2c1188e729ed33aa411990149e1708dc11a8f709e0f40f48eb8ede9db34c8458d4ed389662aea763c4b3161d39d693b86129cc333549454e59a95a292a691d4f51869335693b8616982f027c6914a6d846e08cc80b4923970e12cc5bf48d198b612cc62848b1899e163c01d91e080a7014c38586fd0e121c0c105489980aa015c7b445958206490226bc4cf25624fc20a8c03527ed020618694f30609014e32d808100a61bf437a83f90db5020637a80530dfa054432d83ab074e0de402980812a561bd437e87030db61a4c17194e3088a135c05980b9050e1bd437e86db0bea183406a80f72a7616544558947124a255c324c4b319a9165638586fd0e121c0c01689232435135e9e394b5292e111414386fd0e06183490d94cd290619220a8c65b0db90206a95843d0cb6165444c84830a8214b4a9580b90176014c2328501238e106c35882b529560e9c92284370d22143414394cb01c6181c06a93cd01ee29b426b808102a2394471c8e611cb2220601c900c82a322c49f8858f1af21f34a9c881d0ca902060a8808111a2162c440924b106215ac31695230f8e3f049c98fca91a33e747f48f73046a514244cc0530dfa1bd432d86da8b2b196c2ca483da3aa119c23a8ed68c1f119c81c459f8b3e476a2cac6fd0dea014c36e949b0db6471ca5a8071074e0de42808691050e14b430685952a46492a2cad23d182d0546040858f201208dc92540819ece492a038c59f04fa476a029d1c72a56106c35882b50dea1c0ca4c84650176122c246815129c6111432d869329560d3c17182f306f20a1c8ac89df0b9a038c306805327ce189c038808111a254f2038c5951102226401a858f2a3a01c22cac5950c1e445c8178233275d183e2c6864d2a3a20f48148f0b20021d44a23405387f617d430780530102) (ReplayFast.packedGroup 6 0x60c0ce819f1b7e388c1aa94d282db4d5c6ad825f0b0e00ec67a82030ede20941f181f500b22e4c715816d19ae16420b6c25f0d6205b46df83550d72090c90b8e231c2e0a5c6fc416d878605b267ac3e303ea01645c98e2b0386071c0da81bd057234043ae4b9397264d5c6ad4b939726335e23a8e0a97272e4c64fd1c71a11300e1f1800497270f0c1e2825f1af20ad416e82c719a24c0c6bf4b578c820aca5a4c27b23b52cae1b082b281db101c222847f2995039e07381a901d92b8e1e3828694f71c5c0b5853504311e9e65493bf1a2d02b626292088157094c05580ac8efb1df43d34a6b8a12157a444c6470a31221e44488870059295e0af89ab83ae4ba2413d0e327a643e23f0c10725bd17c62be85f08f3f1e7c5be838116ad1e7e1ca837d18051d2e323933b06091c96a4884fb0396043c992470189261f82209c1f10825177e8bf915887734c04907924a86af0f1409f945f04b719a4197410586ae041412d91c70786001402c93571ade353c1aa874a86af096c8e38cf50e0206f41e283c70e4a36cc02c819d26ae209c6a7825f047e377453d85df0426376429585331725041615a825b238e33d41fb83b9078a0f1c0028d6f0f3e2cac5a5805926ae046c6a7835506ae09b46d982f305fe06746c88de114d608c42c6862f03a207f40c4876b0eb61e5c398810505391e7e0028d6f238e0fdc1888d910f3e36cc17980588f3f096c1aa89aa84b7471c02c879f07ee0f0c1e3825b104f0fdc1e187251b6600140ce8d6f075a0c441798d908f3f471c02c83c507862d243928db3238e33d41fb879f05e636441188ae28f3f0f141e18b490e4a1d2e9a78db28e4b471c67a826304ba377495d8d4e8d130f0c1e282e50555177e7da80588b2316d42ef443f954614ec62e411d823a471c687411d887e376c2c8811d1bd916462aa85570866547a08ec43f1bb6383c9878dfd092604742ab8b7e887f10fc2c88e0e887f10fc64f86890b1e047441893310fa208dc3ba8da9099e0ad43438e3305ba0b64163937719ad16462a9855708ca119c8f28dfc887f10fc70785570b1e00ec08e85530b2237f46b591e50c62357c2328e2f07d21f1c3e58727104a2b1c259855727fe37b46f993631a7d164621f8e0f0aae4ffc70d8dec886b006ca79411d9c1e164452b8c9f023a1c94717882704c6370c3cf8dfd086a376c23785550aae123c3a581f7046608dc69f8da901ba0bd46f68bcd89262f32413c05100aa23d469f474b886a376c3cf8dfd0e4a38bc237874b1f820ad452b8c9f04c6370c08e85912986038ca048c7319ae0b144138d848e4b0474988826b0f3e37f452b8c9f0e9610d46ed858f0076164413a8d3f1c1e08cc02a8467253e20c43e387d10eee1cfc10d808506761a1c6d4411d8f3e37f452b8c9f0e9610d46ed858f00760f4c0f285550aae357c12f825d013e16dc7178dc31c1e119c3f0883109261f1c3e88ded0e7e037469f922b00aa4a7c5ad80850e4a0ad4071811d2812335a3cfc5911ad6357c12f8e350f3e38ba52bc55714ae4ffc6f64a578e9610d46ed85531c1e295c71786311bfa386e233849327e21f1c39387d31be634fc2cd806123b6305c13a8d5e94af00f421a85cd04be357c6b580a701ea50ea3a5c435087e376a344c41b0aaa155c210951f1bd910fe2ab8e0f083a10ac6f693ff193d10d6a558e0f009210d46f6843322cd10d62c88dd51c5e098c6e18435261e37f42c48493087e4e8466b443f993e015c65d8e1b1a8236a421f86891c4910fe2aa855702aa295a21ad30f1bfa32ec70d85550aae10d421f8ded1c4a124c2708c5e8b2338cc3a58d5f04be09747178dc30b220ad416e82c719ae46a46c245919abe154c3188dfd0b6e027c7078e330aaa155c2c88d3f01ba37b42499353007a03d4030808f08361f842208dda8fc3119c3f093f0a6a7383c2a986311bfa124c2c681f5193e10946ea8ddb08ce1f849dc45919abe154c3188dfd0b6e0f5c7078e332aa616340f2922b253e376c9ad8441193e00cc100876b0ed21644aaf529f8aaa155c2338fc1083610742158ded192e327a915c233193e188c8c1c0f5051d1d2e719922b05ba5544aac8d6b1bfa0f5caa9858d014e4d4c8c18d850e961e5c5d5829f0b22557c1a993a71a7d1d2e16e80370b1a1dac100874b2ab6101469f474b8b1a0b7401b876b04021d2c8c19551038a1c142b8955b1a7e09d494f8229193e0cbc42786911c49556e119933f193d460e05382dd006e35ac6fe83d72aa616340f28d1f06be386c12c82530b6215c413a8d3f2abe1da43a5876b230608040c182332ab5557e2aa85570b2637b42198410a6a7029c719922b05ba00dcaac8d6b1bfa554c2c68ddb26a636141af920d1c5e11bcaaec3ed26734ce43e65353a45638cc16e80372aa255646b58dfd2aa61bfc37b93531c5e1b6c23783ed0f8e1f443cb8753053e201c1a9818307654d4e16e858d241a0d4c9a9829ea45738cc2c6955919ae48ac2df86230bde11942df80a7033a101424593ab25ea383c69f8ddb193e038c02a823308562d6a915ce332ab2335caa9858d0dfe1bdc71786db014e06749d5922b193e36a401982d3046e4cd4a85555ba756327aaacc6ff0dee370c36f82631c5e555e2df95558c4617b271ac25f04ba38d4717555182060404aa855538c5e18b4aa8cd851a3e))))) (q (q (q (ReplayFast.packedGroup 6 0xdda047c53b0d7d00ae38d8ce4804f13fc2874019924e023c0ec80190056009c259894882c3075ca2d93d481233e447c984931f29023e00c808f235212cc0158926811f038c0ee8927004f00643ad8953285e21a2010c58b07d5006625385ad094e023c465802702c2249c1ee8021003202441ed43dd87ba241c43191cd050624dc47880cf0bf6083c139878d0f722032253ce2302c2242c46580270eb6254c707895b113604f48f787550f7a2034493408f811e16b4253808f12a6383c465895b113604f43ac8926894f023c0b085ad12150f863a284a6811f24e401380190042038c04783db92a63ec43ad83db07ba1a442bf402b8eb6254c1ef402787c2058428c87571c46009c94f875b07b6108421290b8804f00842ba822d05061d6c01580270af60064460890711e2083c92b88db04ae3d8c31195368eaf254c03787568a3314644388859110905860b0801912a600841f080910eaf1a447d845198a32218c03b88c08a3301f403c885c894f1efc1e443e18b5a25621efc71d103105864ac892710ea0f7c3989255094e48dc1ee83e10a3216b445b81610eae01f442cc07b10b11d5e3ad83db07ba15fe74e924f1d3d0586442893b027605821efd23707ba0f8428c875b0afe15ec2ba81370382382c2d688b702c2224c42c888d110a01ec92f416183ae058403e807710c505863ad895307b60f741ef8e9d1d3e3a840b087570e8a493c49b8493233a218a45bd2370eb60f74438885d1182231c937487592660f748e6875b0042006443a88e9116e238c2d6809111ba01f492f49338b5a0f741f08519124e0064010809124ae47343ad8953004e15ec1ed83df0506188c12b9255248e4ab44608f0b2a463d9c23a8933091e14b48fa52ad87b64a7c2108f67118d4a7e3ad83db07ba42d421590c0a4df01e474f525f87fa3a7a927c41d1d45491ea828ea8912316b4048475b8eb62242915c41b0b5d489e0ef84c129d9485e37e86de9bc318b49a1475b9bc2249a398c66906610626398875b0311482638a855a9323097c89e4949932225228fcc4a90a2d472638a8395244e47e4983492d823e24b240cc81929bd46a642c8991111945d629d923ca2cb1c5492391c9294103963a180e4a2c30e5c53d41078c6a041a4a9c95311211b9e40a87b70dcd44ae38b83caa1c706fc38750c58b1e5162842c6690659041e0838355053e459490b507f82ea0dba7f3c2d905ae3d5a601cc0321753f9684282c721ad3ed60198589234607fa466c59328ad231e46683fd118d3ec61ed83dd2992538c49c4ef78b0e507271ac6fb0de21a4a719c71f29d138be289881a92e3164c4b845178a5e145a4c8c3dd07be532a373d1d30dce2642715c1dd01d115760ee91610ab9090e2fb84b31c3d085e12182169c4f0c8c1164e258ba24cba711c5750b5d386e237912a9c2f17dca304e0f8a1a199ca4844a78c1a0f741ef80e1094d382e1ee83df0c02129a6fec6e52202417c12f8fa88dcb37f43728fe49bfb0974131907e9bf3180424f4deda5a24ab468249538a0a37b433389529bdb1404282949112a537861a488ca9bbb14143ac4ddb897a173c70f41a7834e0c326ecd0d11fba0b2c87d4dc39b860b6410b4dc39b863c0c1618ef69b870b0416d8f8a9b7f27fc2848b389b671c3c28f82489b5312043bc46378c6e131a6c8c4b3160936160e98533249d346e2d086671a3535fe29b8b2495cb0d1419d8ae49adf16e42dd870e9abf19cc7f34d5b85a60b2c87f4d4f9556309ca388c709a7f128c2ef4d3988ea11ac7d84d35896a2c6a687c11922fd342623790c49a030504aa04cf58cae160a66bc14109f5201692f86528f4720143d14cd1890a4d2a601d0cb08ea4352068c0d701a2117a0a6c46708de44d207ec14d01fa4e6a3f2c3550fca093a5d9c58f1a712e4e06b953c95c714142af499183a614cc2ae49659f4a08dc75947df8ba612f429c8e1e88631304a3488110fbe130421847858f0a26444bb807d12c9264603d807913cd1e1655b899100ee281a3c1c67328ed1d06203953a8e53056c8ba430180aa0c022efc5df01b9147628e8180860308d469a4297815e172412b42498c86136a121c2c705b20b747904217842e0b1416b908c842f3d0415f8f24842715e432e416d82da041402491670b5a2b8a0fdcbb3177e0df45a341c784c62d1a0dac48924dd05b68e383e3042605b402c82ff052d05b610b8d09180635fc6df82bf02da389c109803b0b1e0f8c1fb81c3038e06d40de83c700b24c446ad835504ba090c0fd8e170eba18ec17d865c842f34246018d7f1b7e0afc109803b0b1e05b471383e307ee070c0e381b5037a0f1c358805926221e0c6ad877106aa09743da824303f60e8c70b875d0306043c17d9142842738ac6848c031afe0b1c01d858f02da389c1f18059060236fc1098fb51c4637e410b846d04910c060b68e27078e4c446ad8c031afe18bc163803b0b1e097440b83550ed61dc41218781103a385c90b8df90b7a1d049a68e22852f0f0c9a7416d87c605b40028d7e82db2e4c71593571ab605b43c28729052e34241808c9f856a011a180c2fd1b7e0d541fb81c3038e06d40de804706020be4668875d02020c4414c429782da1e043b593571ab6161c01d825f19ea080a0b6cc9f26ae356c2c383e303ea00ec12f805919ea080c3b887b502da) (ReplayFast.packedGroup 6 0x3ddc3dc88ad0f1a1a8444f8d0504622194454904b1cf6473421d8b9482c700ac1358285035a06340b1886b11ca00ac137828b047e0864138428b8a762292137c53b114d086643581ad031a09bc145816311260864472428b835a4f1a138c1ad02c6224c43588e50afa07c42f690610ba2192210cc02b261a1ee43c687ab1a0a49fc48992bd115106b610c802b04d607c4472889301760dbc11f828b031a14b4435858120b606b442f85310ab237b4494905d124205dc3008370835b00ac472836f047e07c4449905b043209ac05d828b10d6063434c852d0b024c343dc878d0f563414951835d035a059413885f50ab241744a3895506e349c4228849f0366149c27281a4843300ac472836f047e224c0f885f120c208648a2436f82c624520c6c16310d62394015826b031a0dbc1b885d510b224421b8c18d112607cc0f6802503de005c1b885f11f56422c8109101033e45148cd8f3f01c63aec16290f90eb61fe4872437182c60dbc487818d112621ac2be83712aaa44021b8c5431232077c605436f831a224c472802b0afa07c411f836f2aaa41821b7c02b04d60a1410cc8e5112600ac11f886b0baa03d405d886310ca230a0c6c163112621ac472802b004a005c0c688a5047e02fc07a886310ca227a0c6c163112621ac472802b03e20dc4487823f02d24af482f87b10f5e1eac3af8791109206343ff885f12560dbc10c437182c621ac472802b25361ee43d592bd12290dbe00b900b17250866682892082c7224c43581f303e20f6c1b7886902ea058c10c890914f6228a10cc1f303e20dbc0ba83db10d60864137c53b04dd08660f981f106de05d4472802b02c621ac38b816506e21a5444981ed03de08641e0889f041e22321e0d2b903ae21b218ac025002e02fa137c5311159058e0f888691206224c47281ed03de058c433802b041e22f20b1c1f303e20dbc0ba93c7114e21ac1ed89290a6a21a4481816506e21a54449802b078207bc246908920be407c18a826f0e2a058a449c86b11ca07cc0f88395073e224c83f88a690d723940f981f1125e21ac1be8393123a41fc459486b91b621ac472802b03e2234c46e820f121a21a448e823f11c7219407a8e7a91bb23940f6857d03de07c47b28fed04be555481048db9b0600aa465c02b04d60a12463c01f0aee326a439c537128509b601583c103e607bc107826d11aa1e0c473930510e5230601588af84d60a1a446cfed04be3d92442c02b03da07bc0f890211f56418407a823f1d7608cc45d486983e607bc0f8837106de1beca3548679fda3d9412f90208117022c0f681f11cf6393c12f86231d7521960f681ef03e23fb41198f7690c700ac0f88389047e39ea430c2351ed9185e1a782e183e607bc842402b80562322075c0e3051d00ae30b82e111e600ac49281ef03e2180c14080cb0e3a03ac4728861110a0de49594861a5660df443e485d83da07c489b8fd904be41da30bc8f300560a0c43342e191e600ac141885d05c2219425685ad10c10b86479802b10ba0b82209d47d07590b8626184b50b5a24d2015c8f305c2218c30b802b0afa0a3c06a84130bde22bc07a93c7116e068c34393cb10d100ae170886311e645144a2885d128217dc48f88af03be0cd4015486391e62174431894109662512431c8f310ba12f4254894c8c2f0b842be88f310ba0a3c457833501aa104c37e86f50bde221434386dd01ea22dc43189410c2e2512431c863111922de0f681ef1e0d2236476888d12c2175487c48af83da07bc07a9522911717d401546178d7e247a170c28f0afa230417085ed0c2e255a324c92b0e3a258448d88af0a7653fa30bc8f3116e217430b80bb0c92238446c88a111de12cc29d92808c9323cc06a84130bea21742e8892f129e192445946179116185c45bc0bb116d222e1ed880b81760eca30bc1ed03de3eac810823301ea3aea170c8c107b623cc06a84130dfa1bd442e81ed00a6150446385cd017622dc1d686df0c960b84490892b11b223e40fb832d89663e92170c8f3116e0354209870303e607bc40582e1066a0d0c19e832d11ed0b8647988b701aa104c2fa885d19b24a943de87bf0f42208430b84b311c223ec0fb82e08c2f23cc42e8617115223ec08f888a901723b447f930d0f761e2c40548c78dc202ec1d648c191e602ec45b88ab11822492455c8ab0a662552460c8c1115e25740b592eb11d92306479885d261a4a043e084b30ebe22a49e2894a916f0de4442889b11b2229c1c3890e9137226c450837f11ad226e1be83931149224e46c892f0712243a446c8ed12560df448d488583e607c41b7837103761bf420948758aee16ba438c1c1050121a643188ed0baa2582431c5d30b9e23ba075c34901d52176070860d0825185e2fb84b30c2d216605d82849033077c730480d897a14e494047ff8e2638921edc17f07b51fae3038280893700643f7820a87fb0ff43f587ff09361bb4a08429b8c1a530210fc21f0ad60a6a3adc58f08565472003c62f000e19423abc37306de171c9be46bf83be12cc2fb802a8d0309d41434677944a1744513457f8cee1a04387457b833e15d605480c0894f131425e899287971c5c66683ca87bb532425383dd0852107c76645198a76211a27fc0190d4e1aaca4b44a787ba3afc2118ec287bb109c217842d22050f6e0f981f10d5a)) (q (ReplayFast.packedGroup 6 0x22c10882f505e60cd4015826b050a0a1c0b1861103a21ebc15a81f303da00940f781f1002e08e47af8f611ee23bcc7b9877f048208fc080862f0b0a205414f80f5018e1e743cc87971c9211943a88825106e213c2eb884d13be4822108c1d10f5e07b40f782111ec60b8413281bd069221ea108c02b04d60a1414381630f5e022c1078211074e0f6c1738265114624343c6d16112110b9e015826b03e607bc2bb81f10f190846015820f03a21ebc0f981ef210a00ac0f681f104ca240443d823f06923dd20e8c02b04d60a140fc87af056a00ac135808b03e600940f781f1002e03d43f682f305ea0a1c0b180c703a220f474b8ef11ce63a2472287ff0c5e08441078241047e04043c1885505cd20f6232802b03e607bc0f8825f1cc639dc71d8e8b041e040431793c10f3a1e5c3e78837230a213473e84891d0d1ffe015858103e600a40f781f11d2e3bc47398e891c8a18bc1088241047e040417392b710ae3b941ed84dc83a3022c179802b03de08cc3ff823f04be074478781550d2241023ffc1ef03e23c143ff86911fed1ffe0aa888e8fdb07b40f781f11e16097c3f68233046e54da3f6c1ef03e239e41188e628f5f00ac13593608f2300ac1358285005609ac3c88163050d1e4600c802b04d6022c143858103e607bc1a883ad076e19a48c08333038a2fca0e8c08b06f221f4436887f074e0f6c0e8889d112e14d4605478d8656528c0dc86fb06ed06f601581ed03de07c4107833d0379099601581ed03de07c4481887f041e0d040de42198fe2131a0ded5371ec5058e0b18017003e22420d6c1bd21c5058e2d688e5035a058c04581f303da00942be82190a021a4434280bb033a0c241d7852707b61bf4230828b04c91b9e1ca912a8d3314cc373468981ae36a2324c3791b8517fe0ec8a6a8be34f8497b45438a1a4a1a293d3ef0115145e17f926a89cb1c74a6f43c1822a2caa1b8c71d18550dbe053836486b3043434440d9803209ac01580d8862b0f8c41e42718836529a137c5f728dd09b626192ae843302ec0458029003e07b401281f1002e17c41f9819d0346086425c9431110e142403e8ee904be3a1210cc5f1126224fc44185370baa086477681551eb10996045837929021fb4439923c843307b47ef8ee7132208620d6c8e502c6022c0ce81a3017617c4045837903da00940f781f110ba466ca909523116e06b4a05868704ca097c7fa82331d05099601581f303da07c47c38efd1ef6395c7ee8155047e00c45f141ad925e14dc48f416381160de401581631196369c0d6823f11b223840ef930d0e3a17ec06787c104d2205410788d504ca157c25480bb11bd099600c81f303de1e0c2c0857d0aee40320d6c8cb1b4e07cc905808b06f200ac0f7890f1226077c2fd80cf04d2083c4808783122e06b4a76850510f906b60f9920b1b4e02ec1e0418d8b0e175a0b1c02b04d60a1404583790056369c0b188d919d223820b1c08b1b4e0eac0b181f71b4e022c1bc802b031a248468282650f1d063604583792509058e0458379005623e467488fa811700ac00f801704de09b44608271047e058c0d688650115058e18a816306de216a0b1c315005609b4138823f03e209bc82d88c30952216c460818d02c6369c4624315805609b4138823f03e209bc82d84bf06e2230a138c163118206341388da7119509c60b1818d0afa0dc4012845f24ba09b401588df11c247e4475426f831a07cc0f881630bfe232c18a8359017609bc1be82711b4e0f02137c8cb031a02ec0b1831504de247c6d384a912410f0648984a912210d661ac837111bd0d660c68163062a232c25e84a911da369c470431591ca0c54308802b03da15f40f88359047e0dc42f792da86e3232c1b7c0bb03190d66465818d01760c5430881f303e2058c2ff857d0bde24442e981ed03e23f6c12e9078862b232c0c681f303e2058c2ff80bb062a0d6401581ed0afa07c448d85ef047e4b6a1acc315031a058c46580bb03e607c42ff80250afa369c22f925d06b2245218ac18d02c6232c05d81f303e217fc01580250afa235c47688df1b4e117c470925d06290d66015837d123e248428b8928862b145c475428b81ae1de2138c91b097a2442137c92b097a247a136c16303e607c42ff891484d34c348ee8272831b09a40c681f303e2058c2ff889b11b1063613488a103a607cc0f881630bfe235c0b4818d03de232c1368fff06b2228401588d9261a1f043dc87b70f1a368c47080d711822e4c223826f11d649c49e3426f8a66474a136c8d9116a4c3413687c084d30634012801704de09a412f80bf03e607c40b185ff1182188c442426984de07cc0f881630bfe00ac11f88a5278e09a4986890e84d307b47d281f303e2058c2ff87c10f761d7c3c593c504d224642e686a10a821b8439092fb123612cc489426f83e607c40b185ff005608fc4528393121d08660f681ef03e23fe41198f7e831b06340f981f102c617fc015826b03de236445a8285050e226c7f6930d10ca083c3dc8e7b11aa1e343c18d05118e4734470418d83e607c40b185ff031a243c44d831503e207cc0b185ff035a22ea0c6c18d070e0c54015826b050e06b445e930d0f5a1ee4467878d1a0a231493f93c6835b07c4471418d862a00ac45781f303e2058c2ff802b03da07bc2bb88a711364c343d68d4d1fda) (ReplayFast.packedGroup 6 0x74c5528aab096617dc40c8fc683a71bfc37b852d017a084c6ba86df06f2013c2f485cd0aa6155c29981d318c222bc63685f71cc23f1a109c0bd0aa614ec554416f817a154c5ed8533150102f602785570176230c3d38213017a2f4c4d384b51be902f63d3816f042638141ff804f017a11a416e82d519fe4b1c6cc421382de1e9c1ff88c3009e02f43a4818308ca155c6b58cd1268e4c3c2bc91632462084c1d4835d0206356412f8e1c8753230c027852d017a458c0b786f70dfe155c66886db017614fc681435d8072163ca3187d10ea6049416e93c304be38da109cde31ba6377c67b86b31a2905be23487a7009e02ec0b784850daa14fc6fa416f88d20ffc461804f01761d242ab82131182112c289816f1c2626dc25a8c1e82df23042ab825f18520de41d48bf9136e307c34d816f0f620d72225c46905fa340c2ac86851a15084e23482fd0f4e230c3588213268e112c67f47a7916e230c02780bb017a155c45187a717a6269c8b191fc914722dc223804f0176154c2ab88c7114631848fe89d4918f230c02347a7808e1e9a45bc04f017611a4460844b07fe230c02780bb0e9211a42ab8513116d1ec63d8874725a122de5dc81f715f5144e1bc871d0a262f4c53189a68a270de416882c527e61f043dc87470f560d6c28992d113ae0ea44d7451398ca0ea4602444b91861d242a98531119d0ffe46188b70e9211a42a983ff199e112c17e8ca9118e331c28988cf97b607dc59048c78aae35ac6688cb104be336a460c3790aa6155c63089d5019a12d4612871d2565112e45b83ff199e013c05d85530aae112c663851318c2275425a8cca889722dc027852d01761bfc37b855719a21b6c46043ff9186013c45b80bd0aaa154c2ab8d1f16b213546e88cb519be189c2bc8cc303d64d1c8b183d5198e22946548bd917b62f4c2c6853107fe112ca3348c3809e02ec3a485550aa6155c461853118ce309452e8c6113aa14148b248c388d20eac02780bb06f215546148c6b0a7e47a4a7748c18a7e332a45ec6270c5a18bc9188d7c91771bdc3828692916f067423448b58026008c09848b3819e17ec134474988d20de4027855716fe2d8c38e80bb14c6265a234c55308d21d245c4853117091d2602784690e9233e46dd80bb116614c44eb855718ca03348f48c2909ca204c3a28e2a9167154c637839518491d2602780bb08d214fe2ab853f0a62319425a89d68a7f154c2ab89d5096a3182234c04f0a5a06dc0df81a50dfe1bdc36f86e1091608240c180bb197e1ac424285e90a7e17343a488af0d0a11a2457c5530aae367c63047498aa6155c6fa8e090a263184636874913a914fe2ac804f08ca37d46e78e091a06163c01d85130a7e465a451ccff0a26341a027c8a3009e22bc45b44699bf6144c70c404f8aa611a45e788ad0aae22cc02780470f4e479445a47a78aaa154c65f8d1f16b21e9a027c4690a5a1bfc37b85531a86013c6ea8cff0db632ec5968d06916722cc5bc48b788d2154c45648b58aa6341c67b936919fd22ce0fb8b10915f14b437f86f70756196c36f48ad98ba14c462c48a99c420b7468348a5914a337c65482c7196922969df8d8d058a345a451c4690aa6540455148a18af217ba234c8a1114611a42368dcf1baa2292451c8a31b9611cc6fa48a39baa228a453c62d0c5e374c68f8d70914b2284451c8a308ee11c46fa48a39c0211a470948a18aa6155c8f243fd83aa0ff244fc537108d2276297824491371c0c37a86090c0a225e447869285eb533c548417d85ea05f2047c713073e174404745e58bca07b2449c5050966317a448c03d25d9223e32c81ec911b357c9079300910f16b461d8505148922160cc809491070434177813090ff040c26648058b1e00ec402487d8b1611e4359872b07d919ae335814109f121ee241940e90e70b7478f486d8d4250d2435c6670d2521a60b288c290cf059445a474380d64f8a374c5ab03d9126629b824481d303a437484990e8521962fb85d31cc1218e8228f8504be422a42fcfad05923e1242ec0df005920260b58397247e21744048157249921760b5923f2856512a42dd20f0946169242cc04908fe10cc1f9466b89ee4c0433582ae90af4dd420148559dd2446c215913490a340ec737842b2051213e27f86a503011f7e0e987de87fb033409d807901cb0ff407248498a6e376a420c59b03de19fc8bd81cf0b8e07b241cc031107116762ce91508033006467a46a580321a9241ec019156505e600c817882e700640b94171803205c23ffc01928a11fbe00c87ee8fdb0064a3247af803236923cec01925551e6600c94a48f230064990478d8032525a3bfc01929c9185e00c93ce8bfb006499242a380320a8a2ebc0192381160e00c921a854f0064153445b803217f21edc01910810b9e00c91fe81930064064426580324572108c01922bd00b600c802c83db00642c141d18902116a00bc029002e04c20dec4510515059601288e482c7161c4284025919600943c8802b04d6022c0f981f1050e058c31183ad076e0f6c173947d04ca05940de8909114614cc9754025805609ac0f681f103a20a1c1088025041e185c2eb86911ef9185e30b887b0b5a142448245d7805608fc012820f042209ac143828502c6175c1a7808b12020e9c48645d781161ac41d983db0c2e240c3c688a2804b))) (q (q (ReplayFast.packedGroup 6 0x238e2aa850914b5237645b88dc91bf22dc71682dd1a15237670a82dd1a05236e8f882c291af068c2a642c1858222de34382048583327c05e82b5009e04741608d171b1a371c16b88f119bd1766027811d04c6097471b8d650b7e12342ec46d78d220812160c20505821b5c3488dc08daf0b0405e8d6d193e33cc16e8cbd021a0ad497086d68f6301845c846d78582013c08e86d707f236d236bc2c1193e33cc646842d24ee1f1c3bb858d017a35b410286d7061e0c6c69288b700aa086c6c1937e8daf081415a8350858700cc02a823301090b0664f82d9058633dc16d8ca9017a33ac10287b111ae1f1c39382c119c62e4400886d691af02f467582b5009e047493b8c79007e067c3f342c1993e0b6416d87b105820b0c65486d70a02004401f88dd19f6505c45147b1840a1a4468546d7993e0b6416d8ca9017a33ac086929685870b6416d8ca9017a33ac08682b525050b0664f82bf1a0e388416c8dbc857f132465d8cbf0e910ade68f8d8c840b0adc15a82051b620afc6c782d905b633bc8f98cb8857f0adc1028db1193e33bc16e82bd19710aee0118258840b0adc2aa80bd1ad2081465c81bf039207140db86850eba18f415a804f023a197436b8d8f11c6466429f8a3b071a403a102c2b7017a237c6b440bd856e0aec16182c1057e081434380bd197108161028cde85770a4415a82bb0f62011c9d447b185760b141648291056e0ad40e481c5036e06fc38287b1065e36c467786850eba235c69088db10a5235e15b82b52332321c65d8da111de235c6ca48ef856a237446dc01122c5235e21388da8f630aec178811b05221ec215dc291056e0aec15e8cb905e21ec634388a4840b36c41028d16857b013c08e81a1254d0aee15b8d8f197a0aec3d8820519e50aee15b86871b1d0ade64f82bd056e1a1415d88d6856f0af419a82b5009e04740e28705056e23c419742bb809e047415e8cbb05760cd40e285550e0a155c47c88fb11e623bc16582b71a9636f419884e101ba36da477c2bd197623e415d88fb11e60b442aa855711de037466784e1198523ee2ab82350462341c63c84e127fe33ea47cc2bb06860d1c2aa8a3c91ef09441ba48f39a0e138490042bb85760af647982bd11bf043415a804f2692047215ec2bd11be363215dc685009e047419a82b5038a1c1415d832f0c7a23dc08d88e30dae197247bc3350e0a071415d832f009e047415a88f711e232a247bc5550aae0cd438281c505760cc406e832f0c7a0ad4165865d009e047465d85550dae37046db8dbd09c22c7a15dc2bb197615542ab82b711de037491988f719a6333c6618c7509c2056c4fb48f785760adc4779233066a32ec2aa82d11a16341c900853f09c227da477ccad05a2338a15dc335056a013c08e88ef11c623cc36b82bb05a20ae447b8cb485770cd447788e3009e047447986d7056a32a415d8ceb11ef18f432e48f391e6345c16a8ca891e70b441698cde91df0cd438281c5041a0cc40f382b5009e04742a98cbf056e0af4477870922d223cc16982cb1c4236346f88de31b8e0f6408693030b26163c0d08caf055e0d7c2a6854b1c6e189c6b286b108ca16d412f919e91e70adc15e804f023a0ad467588f1821a4d22477c3350e0a07141068331056e1bdc34948ed809e047412f8e370db3123436c92d8856f0cd4027811d229a352c9b68ceb056e33ca475c2c924b523a629d85311505239e317858b267246122c8c25f0b21238e47188e719720b2c65e48e785a20b5c6c748e399de32a41668cf291bb15542ab88dc8aa300e42a887c491c3055c92048df85a633aa15ec2bd0572345a46ec5990831236e27088a319c24cca46cc8d9068e0d0c51a48d993de0d1457a48cf919e32742108dd691af342c1688cd291ab230c64e84251c19234e6598de8825700fc09547b18f62371c15f8d8c919f109c20f8c90918f166c2d741d383a62932461c42708463252460c5550aae547a45bcd2504663232457ccad046631d2455cc9d18fa3264451c4e123691ec616382d91ad91e9e5a18531168d1d262a98555114a32cc4548cce8e1315542ab84372a3d1a6e2c682c72a69144e316862f0427084c683444b8aaa154c6bb8cb31bed0ffe9d58c9285eb15542a98d8919663872109cd1f19d5082617a8aa083a714142848c4c809f013c1ff416fa18a163c9589462817b0824677404f83a6084c32d8749009e074c05e81c9038a06dc0df8512809f1ec40e986870aae4ffc34d80410896074c10980bd009e11942a98fc70e120d0c32d816e8e13083438481c91b2636746ca8cef083a163ca3187c70e4e0a1c93082811ad6366234dc1d30426154c05e88ab009e1a6c3a4865b02de1e9c2f380191f8e166c1a18d208f4f112c05e804f0a5a1e9a3d8c2130a5a013c2f4844b017a1e9e24780a927551a6e0e98213017a07240e281b7037e1d2432d85138d0a05bc09785130d360d1c3ae47498d0e074a225c1d3039207140db81bf0752112c99f85130d36327466981530d0e1d7234dc6870a7e32e40ad8c748a7f05540ab8c868a2702f468643ff817a154c1ff4469892637ea225c1d3042602f432d812e87ff299c2998b20875310f48d3435d9aee35ec2498d7283a71bdc37f852d0426074c36d4213817a084c6ba41d38b9a02f4027852d0dfe1bdc2a98557042635d436f85e906f2) (ReplayFast.packedGroup 6 0x3f041b980330242378c2c682010ede20943b9873d0582013c08e8ddf036e372c2d9870929ea37246da80571a62068c8d88cc1256a038ca68437387520b0638280bd066a1bdc0908692839318b44024121817a06fc11b8043009e04742a981c90242117434284cd1bae3f04232819f0a9504860e4804f023a0b041fc81208583155420d850f09990486027811d197602f40df82370086154c1b9858f1f8211942a4854b0da6060c0db82c102a60f64090437383921a146eb41c98a2614040e481bf017a056c19a804f023a32ec11b803300861c142a984011c6615242328fc107f2010c6e9837319821cec3a7938e8a27140405e815b066a013c08e87050aa61004719819f0a990dce1808729231906fe05e8335238e013c08e86ff037e1c1463c85131a16056c36b8ca90e6e352c2008cf31c660bbc1b98a3b14c20e0451947378a2602f419a88ba8daf471c63c80310a26342c0e480bd02b60cd402185550dae341c9c7874d0e6e0c044798a5a8a27471c63c804f023a1f6c1fc804319ee1c243428cfb1a2e108428994da8fb7471c63c804319521c24342916919f6345c67b851308424482234d40d166d06de027811d0aa6155c70340bd836e1a4405e43e98926131a05ec1b7017a0fa4234845d1bad11a670684cd193a471c685804307c611141fd8f230466215c7e043e9a38e342c64e804f023a155c70687dd0ee60fa44de87db0086431426782331a76188c714825f263a35721f4c7dd0ee638348e38d0b193a13344608deb0066013c08e85530aae038c29f8dd70b1e1a1c716885707d21f243f88469091a02ec2418e291bf646b42498c3d15361fec26344698aa6155c8f284691859215e2a9855708ca119c9de47dda38e342c64e84cd0066013c08e87cf0a7e4c7c6eb47db8a7e375a266c41b118223546f540bd836e133405e8687194902f63ec87db0c5e18b405e47db8c96013c08e83f905791f6620d87d8857b471c63c8c9100760af23ecc8c11186324a2ecc16b1b0913360db84cd0392471c02186ff037e1d741a785d90fb2159431385130c5e18b42d587db0fba055439988571afa34dc0f982e30e1a4f6c374801d11ee0aca42bc5550aa6347c26e939f1a391f762aa855325a51f6e65f82e51af917663ae81c9238e013c08e87dd0fb60bec2d68d17036a17623eec1550d0e16b46968e148fb71a1c66f47d988ba07248e38043224233dc019858d0ca220fc3ba820104664a3c8c6479b9b7a347c6b645d98086378c5d988b1046617646a28dc711da1a046b2475d808615545ec8505080113360e484cc8b2b304c2828a348a7f12241f844cd8aaa0afe6218505148d072620d8427085e23046f341b7839207140db81bf190e0afc20d91a70eba109c4608d94857f06dc0e282bf039215540df84cd234e1d7445d853f197629246d088c1247113360db81c5057e471c6778043039215540df85530b2a14fc3ae843d1b261a142668db08b2b165422e8d928daf1bdc3828cbb0d251656021858f0b2a368465d8d1f1b6213546b442bfa38e33bc64381c9038a06dc0df8cb9057e1b5c3ae474980365342399c03304664ca236bccb9197e368401980430d0a1c248b48db11b2a364c3168421236d0afe027811d238e33bc37b87050a021a4c6a58d8f08ba364c15f8043009e047445882631b2e36b226ac58b11d51336a6d86270c5a13546d0445d809e0fe408e4401808628821ecc1010206112c2378e1c85833304663846f19b50afe20d88c1119e215c6f542bd808632448db8ca48483347c6a4420587a60f546e44043840a0b041788042817b15542a98c8319663262021c6d700860f6405e82bd048233ec63c8ca902aa230468185ad1a59090615e80bd07b2010c2aa855704820afc06e88c10fb216b469693b102aa22ba15fc8b719860b746f840bd916e0b0415a804f023a02f49358748817b0f6402188c30179090645b8ca505ba31d205ec2c1056a013c08e926b04820f6445182bf008613343cd84e1116e081445287db0fb202f4249840100a2015c39940bd840a013c08e85530aae02f416e8cad198e11745c840bd916e013c08e85530aae02f4702845d803611f422e47db916e378c16e8cc08fb32374665479b89c20fec2aa83e3083e11146214733972222aa05ec8b7040a02f46c68b911a89090616082b5009e047493587d910060f642668043116e22941208cdf194a0554213921884830b0410282b505ba16343168c7504823314656424180ae00cc3ee87750e661f6c0f283d50b2608cc3b1821d03fe16c4135824128f632c2266c3d9057e22dc16082b5009e047468b85131a0e138445487d90f361334081926b195122a61ec804318f2109c15f8d07017a33ac10282b511463314671485788362304649842d1b910f6605e82b5009e04746c088df11e2334a095c03311b64c7a021c2c1017a0ad4027811d1152010c6c08cd3021a0684095404391de22a445b82050aae0af4452874919be32a41ec862d03ca16349ff87b1198632b402d859300863304471803b28264c7a021c55727fe330c027811d00864e0c23e8cdb1996331c2d984230926215a15ec2bd058123be16082b5009e047493588a919a622dc2ab874909c24ffc66148a9857e22dc2ab88a911be4ffc47784e11be20b7467d48ef8aaa155c62f88e31886237425985ad18d1)) (q (ReplayFast.packedGroup 6 0xa7e021861c8483010c8df4213808645da102c04322d90746021916e8397010c38741c98086072a0dbc0430c865012090cf8906223db208ec4250926015c3fa84c681a3010c3a18414817b010c0f786c30d9a179c91781ec815f010c90e82970b9202bc0f8804908fe47449f593fd0bc20344993817f03c245ac989404f8ad21132021c1b703a2010c05e803d009e047407a8749235d010e090858f0086072405e8557198e4ffc2338cc328c6107424987c70e4e1f4c9308c17195a533465841d1808604840e885870b1608148e38ca8840b013c08e819f238e013c08e8d130a9e345a0e8c1c9024202f42ab93ff03a2107415e41d18aae02f49ff81b7039204840e88061238e0dcc67d8cff07ca124c3e387d3182e23d467341d18aae02f49ff820503a20af2102d1c719c507460db91c7039204841b98cff07ca46849304043836e04840e88557017a4ffc10281c9008638146f8846709260a7c71684431871010e10981030242081401c81c90086013c08e824108ea119c70091c70a9e0dcc0c193ad263d090634281210426155c05e93ff040a00e402183e70f8e1f4439387f70ea609046fd8de5271e228c9dd8d991a5e1ec46bb42418086048401c8213040a0f9c3e887530aae02f49ff8241271e0a7c3438d94853f04841098039040a0f9c3e387f70fa61c9c0e484e109260fa443f4241824200e410283e70f8e1f4c39386850aae02f49ff81c91bd6124c9308c171a7653346ae421383a2155c05e93ff040a048401c81c9008609041098587240e1f1c39387d3036e0a7c65d8de91bee124c93085b307d2113469b82f5001a48cc3428d7d06360ea44708da0853f06dc0908039040a072410992070f8e07441208e051c420a7c15b421383a2013c08e835d07b2084c65d8ca31c390d760e88241040a048405e835d1c42347c6c6829f0f8e4fc40208d16853f04040e481d10aae02f49ff8df10926081402187270f2e1f4c93083e91a8a0a7c14e435d83a209042ab80bd27fe08140e48cbb1bd2124c1ae87c70e4e1f4c1f483ff05ea35f21f4c56d0ad60fa21aeccbb03a20904102812127e2471c68342f58202155c05e93ff1bd208140e480430e4e1e5c930829d1a6e0a7e187923284830724090847508ce06dc109c3d9197637da0e8c1c9024210040e88467036e0a7c22541d1842604842c5820500720fac3e387d30e4e155c05e93ff0392013c08e855307fe0a7c17a8d7303a2112c1ae92610482533468e43ff8fa61c9c2ab80bd27fe08140e4804f023a15542a9829119660bd46f481d108960d749308241299a34da109c1210b16081401c83eb0f8e1f4c2ab80bd27fe1004109829f036e0d760e485550aa6112c60b835d0926234a14fc121040a010c16042138242162c102803907d61f3440e87d10ea61f1c3cb8043009e084c31784d50202201c14f8653039a4652109c121040a010c1098ed887d31134004840284271004090858b040a00e41f5804f023a1ad43cd81a304821f243f887d10eea04840218213099e17442ab80bd27fe08140e4806f1ad6112c01e80a7012a0ffc07183e88427471c1094401824208140218880848309046ac43d9809e04742a985571c6e074470243a99c5a32ec70c4373839204842338475009e04742a985571a26074467f42bd99f6010405e42058242072405e80430aaa154c2ab841b083a10a41028c971bd61a146f8858b230a239c3e68d73103a32cc6d78de8840b155c2aa80bd0836325c0e48121083a013c08e855308ea119c6f781d11bc907261028e0d039208148d38e0c840b0af410284e11c120af4090841f008632ec65f8d1f1c2a35ec66582c18c5e536a15ec0bd0aae4ffc6f34205857a08140db8df4857b15542ab8c5e840b0af41028121083e140405e86f70aaa1c143ae8a5b03b20dcc349834f24660b021b9c555009e192c32d8c6b26461c5434b8c23101e207c35e839517050b060908e151a66162c8da91a107c90af622482058aaa154c633412188ba0482061d1bd0185048605e812122f2375a0e4c443017907162b985ae8243373c2ab80bd27fe372410281211bc6229c021804f023a07142498dcb1ad6328c6a88ddf03d216d42c281c90eba0d3c3289233106e34a42c987688393048428088ba838b15542ab951718bd06fe27081571445048622e86850242330422e8dd71976374c2ab80bd27fe372427086871b261a1c02181c50aaa1c145ec8c2314b60bbc19f832f17dd048622e86851bae32ec6e980bd0aaa155c9ff8dc909c21a1c6c9815714b502f6027811d02420dcc15e80bd066a1bdc3828693037e00ec09080bd058208c49cc82bd193a07240218cbb19324c7c3e387d10fee1d4c9dd938f190631d4177875c85830484027811d05820dce1fc8c90858307240df804317650af634291a7039204840218ca5087a324415e8cbf1a3e31d445e94da857b048465281c9193218b415e41c98836469c09087d919390486090841b234e0b02090c2c106e64d9c1b982c1024202f40df8237075207242aa85570a1e16b47638e148393010c05e81bf046e43143b8881d0b1e154c1b9804f023a152435882c10aaa155c0e4850f0b5a19347638627246238221d4c55306e6013c08e85490d62048405e81bf046e00cc0218de3114e16349bc820086e7013c08e848d017a06fc11b804308ca) (q (ReplayFast.packedGroup 6 0x14145214025804a22fa543c1f1082a171c55949499292449c2178ed09293108c4a44a6ba9aa10bc2118e5284ab07c42d385ad04aa104433387d8870f0e1c5358a8707122a5a446c673111a09049644ab3878a07b429583ff29452aa624988da9547171c0e54aa19dd208dc7f04a9b9dbe08dc7ed47d781223d8c7c884c70fae37ca4acd23d1769031e391804505e6067417f8e350d264f1c06389590fd92a465c6942101a12a3e33d872303e24d5c3ec85490b8e4f32541cad3121b2bd45828ac9071a33a2055c253121a02aa540c9ef0a0a2c2253dc3c306be0adc173830886d30f140a38369231529ae1be8395151d298e3cf8bf7071230721c3c393073e0e1c5fd425584aa094c2b894ae948b291460a838917e9292639086dc948b0e541be8c00946b10aca6149d5839e0ffc18549d3871a0e641cd8a9693a3191418247ad98662e6460687ad17f91c0604f85b70e01217e4238c188ac3158442f82d31ea126f695a93a2936b0ffc3c649b38fb20eba41fc83f13ed26be1799408935b0d7c156857927991aae4f6850515f905c60f08193016e034c0b846a78d561a9c37449a7960e12b458b43b58b4e4f1c3ec82bd0769267e2cd870902e1264615083b692f7169c3ec82bd076525862c5858f24f63fa24aec5bf1c624e943f686cf0d25256e7429067085641d2150c2a1076506de0db81ca92b302a42e549578e061bd434947c5885a1f124aac58f16b5254e687918a929f1664337494d8786072c48dc2411235252e6108fba92931094774485590aa252476484291dbd2526216842f22291ff693687fd2665251e216842f2171250e37d8942928b15542f64173816205ca4a1c5cb0a55250601e941f0b3924fe2f3852a8afb15f42f6493b92f60cec4b1490d8036243249cc45d245124de2e88c46926b010c20b46cb8df60d8c19946718d9619c2499c065045924c67ce8f8305923be2497c0b702e124ae2b992289253174c9fc49278e3e1052492c60304d600ac1e387230fda072a490c33f15dd247e17a822c8cd746e4335491d984a14bc60c491b8d4e07b248cc5312391245e4cf8967067e267248aca3b0a0a308a489c8eb1c8a055c774491188ba1b4608992288ce31b440e5466da626359a295c6710cda07b20bcc6a502f214aa341d1df0d05243e2e281ca8d0712fc4e846798cf21a0c0e5490d80460522485c3ff22a5242636486cf0395241e32286ae917b22f44838eaf083a3ab2483c4250856436a482c08b0192237a481c1571c79240621590f491ff138418348fb80a6527a47cd0ab1d3610ac85244f580d613d247bd4c715391d5e85590a924c2429a1ebc0a70eae094a1eac3d507ae439a479c08b0e421e4436e48f182ea5272477c5a31c4d23b645d85ec91d7056c0a98f5491cf3adc0a98f3a91c73a6ca7590ac814b0294a4548e18ce6051c26682a2845f08341fb81c904ca08ba46fc65b0e3e1b7246ec71f0dc105c6116817104ca072246dc58708ea06ee31b8830836712b44da41a5837606cc0d248d5872a0e4c55048d3833606540e448cf919e0e541c98aac85db00d402a82ec919f30a41cf8a9486e7029c1b992f48f8b05543e291f10001158642f8efc85db020c5ad87350ac20bb21f3c7d7098d0dce0538373032e01a41f348c382920722460d0b305ba3c9a10cc7c90926086245ed0e91d66108486f48bb8fda0af245bcfa309263e82457c2d51f5922ae086802c915303dc07781c8914f1c1c2818a1a914b358c156813f0e61224606486da88c71a94231427184e251b2440c05305791496352852490ff0b4416a8fe290bf0b4416a8fdc90af1ae435b913a84e309c425a8b6a909f163401b8ca6908b16242c68f5c8e0f2eec511833f17591be638386f90d2521063339492907f140c28289ee906f0b7487f480787fe0aba00fc01d003e006c2d3884e8f631ec425687b109822f52231c5c508c5041e898909920ea43d40839128900b148c23147fba19a42ac35c90ce8feb26b44d947dd8986274a3edc6a50a5506de35281b68fb30f0c27f81ca8f632f242598bc289eb13d4972479ba172055c7a1475d81a652d23a7c50524e9139626084e48e9b0df4a77474983c20fa2218c1d900fa10c23a1c21710be3bea39bc42b1ecd1ca639484c112fe54ec6c8472996162624256953b16351c9606c82808e1f09d414b470980d201940e447058376478c8a5860509491bfe316887e86d30da40e446f7a496136236bc58b24c51b4e16493f48d7b063c0e4465388da38ba2f5c2dd11610f6e1ed85ea8c9b16341628037267a4d4441f8775266d190e1ed86188c4f189c320c64102b6055477c46419c9a055c71c4627aa26396a30ec58903f9175e58c85311639010e02187428b3b010c4484585808621022bfc0430b39126e021849a8ad3010c2bf45578086520a2aac0431add154e0218db28493010c124454f80864bc22a4c04322e502ae02180aa8a27010c39244e180862d5a1abc04306ad135602193d8899b010ca5f445d8086190a0e7c043039d08be021822e8897010c939444980864b3a20ac0432935034e02180d28803010c9f2420b8086082a1ffc0430c810fa6021931887cf010c2eb41138086044a1f2c04325dd0f6602191e08753010c8f64373808645c21aec04310890bd6021922e85cf010c8fd42bd80860b9a15bc04322f5) (ReplayFast.packedGroup 6 0x52e49be8a8f01ea171c20a82b705ce48847858949160a2b2457a8d0509521e3c5fe8b030f1614fc05d8267234a23520c0d1cd023a0a0c2d385ad0e46471c07191251c2203d430f8edf00ae0604462802506ce02a40a88463222a1fc420a82e70b1e3c1c57390cf15ea0cdc8d84367823a16b40718283224a03d430f8181183a231401280f701de38442d3872306ce0fc405d897b0df60ed62e587ec86cf38448e380e306ce488494e87090cd21054008801b00d205c21b3cc0d17ed060676f80571c221c8c8e3937d151e171c89a8415056e0b9c213922122763c2c867858d1655047614180e304be047451a8859052e060407a836707ee31fc082842b15f90d9e42c825f052e03d4a2980f70c3e483c13185890b4e16b439191c70c22038c2db849106ce18dc7f79055156608cc02a951d0052020c15a90670e721fcc2ac84c720d211940d183b50cce2c6231bc4750c6e481a1b3c85929e200a41b3842b085e419a1b3ce7d08523a120c0c283146a0a5c08e8859241e098c12f85ad238e038c4a190651fea355c82d80f50c3e03dc577823300aa00a454b8af5298611e494040298152169c2d687230cf6152427693d706ce064c291897b0052060251ac11d04c6097c14185ad0e46038c5c993ff171a004402889430c3e09542db83f71aaa31fc119846b146a459c08245b78e46187c12a80f70b5a169c2088667171a00449ff920f04c6097c07180430416007c05d819307e639ec7f694f10b6d250e2d685a70822199c5c693e905061c8c30f80f704aa355c82d80430f27064c4bd411d8506169c8e6811d0f2602a40f7820d2442118c1fb866904151fc639192210c3e10523e4cbf314851e4e2d6811d02a2097c07a91cd238e038c141829714861e4c3e483f718fe2bf408247c981c6471c2d691cd01ea04740a88283052e290c3c980a90b4e1f2430f802508c60adc1738bad0b6e2c223e4c283052e16b40a880a904be169c8e38e7d179e187c012847508c60b9ca82823115051e4e2c4825f20de2bbc7fa906500ae08cc3c9415188fe0fc208ec25f01ea098c2d385ad0e46184407180ef0506187c07b8151023a07bc910929d0cd21054008801b00d21c243ec801f268202ec0c983f320b622f44a1415187ee4d5c6a98d551aae31fc2128bda823b187c12f80f504c616b439191c70c22038c0a8811d0d0a19ec3488a8f0f921fc45368025175a0fc423280bb12f62f525d6c58904be3fbc826906d05a65472536c61f151e231607a85ad238e4cac52147f1a39a098c12f85ad0e46471ca828e7d189a39ec5e7823107e2231405d897a8f93097c9959064823b054430f828304be03d48e682630b5a471c30880e30f921fc453680330b6e4cac7f79019204640941b7846b023a0b9c7b34a6d81c64cac7608e6717b63afa3f8c0e30fe216dc99590268fe34cac76147c981ea16b43abd32b07b919c675784231d6d086673784231cd1054630f828304be03d48e685ad238e184407183e3007605443428691151e290c10c8475240e1f243f884c7189a16dc3ab421984be41ec827906f15de015c338415187c6187c14180f5239a16b430880e307ba054423a83150b6e2eb20a8c3e307ba098c12f93f10fa21f243ba87f11866131c54181f7043208dc119875726fa05442e382e7200d1d5e7f884931fe50546119823726820dbc1af82b705ce29b40a88ffc84330f8c1ee93f10f921fc426387c70e4e00ec10c8231189a4df461e85c705ce1d5a626ce81092639fa61ed34106de0d7c15b82e71d564fdc7464a8395060ad47e04c338076098c2c4825f238e30cc2db90311fea406c3c9836f05ce548a619c26315de3acc9a0836f06be0adc1738e911dc2548c6554b2d9dbe2cb4764460f8c1e40f2618cc3104ba2c6c61590e4986341ac7fd8c2b8b1e08cca164c21a1fa41f260ed07904ba43e2413c82704ba1b9483c847320d5304e4278f4e8c1f183c8164c0d9816543488a8f070b1e4dfa605c3151d91301681990390fc7124c26387e3182d1c0638090e496873b7c7688ec916863b5a5fecbf9006654345fe80830e7e1f449f89107221a0f9c8164bfd83f208cc81690332072124c0dd4bf99ce63b441f38ed697ef44548928f07207a3b7c2c7805b16b52aa67bd82611f4922de7278f9f116e236a4a1c1ef01c6250c0d681711cf6415482b8aa920b12fce141829697df3db47e182f71f992f8e7d182f71f412f6e23583e697ab45047f6905707ce41625e7c0f51cc50f9e930849307cd08667338e691cd600ec10c9206975b409c2379034921b00cc7fd907120e608cc08e45b784be546c119890c85ef16dc17b4b19882e2c642084b999eea2e561308f8c970b3d7c1308f6496af161c359902e85ef027c24982f724c11c06380825d20e241cc2338b4389262cb631b93f08e034184876870121e52cae16991b0963f414c12e90b096373fec12e90208f133fec13382330f122b24a818b04963352d42418b92961703d47444671846e0b4ca8a4171841a0fdc0b8867128312bf602a8afc9613097c7f8953700ae08dca994afd846654ca338c367091e19c41d94793960a2b245ad846f0f252bbe741825f1cad2a5ea18825f1d0610b483a4a43a82a290c54b8ab3084a3ebc12f9062956739f412f8e50952f3b242129106948710ac20e8ed11ca6097c73f48bf9862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1186391861f0cfa1f621b0c1c106c10f9e8ed801b08c50ed64e98a7f072a2a121c3c37d07262a2a1b0c0b1016e0d821b3c36d022a0aca1b0c3c504ca00b40e4811506650cae580834117d50aa638a9210852729742988a60845f08bc20b4269964e14144fe4255840a04b211fc3a9118508f6a5b8a66845f0044a0c804283d319cc0a3918b035607b415282a9075d06ee8ed801128321c220a1c3c50022050ca0c832b01a626420dbc20f11650016311800483031fb43ec4171878607220b1c08b00321b72063c0c71cbd04ce58d8f70819f2e1412f82631fd9031e12a8e88805f412c7c6825f216100a60148e4b04c2393a014c25f04c639ea012c46b0fc5007e0c983610765003e02b9514800b187c141802f241e00142d385ad0e46471c07a8029004a007c42c800f018e0d9c37d85c50d4a13fc3f791d1148a02ec4bd8faa818f00148e3802f003e21640078283052e02a439185ad005200942d3861101c6031c06786fb0b8a118c35284ff0fde47442488a45017625ec55488db1f3d033e2d385ad0e461844071841504160b9c333841117ca12447c788db1f29031e8e38859001e16b401280f50b4e1c8c72582611c9e031c37d85c50d4a25ec05d91d0818f16b4391841505ce2f9472640298e4603dc07a802f000a0a0c2d385ad238e007c42c80a9052e003ca1886850cf613b42a488a90b8a148c40291d1005202ec241808b0dc61f641c38e4f1f3e10ac554894a803f00bc2d68b93171a00448b387230b5a00bc5c993e90b4e104433387d9171a03dc00291c7001e034410582bd003e065435280bb03263f3c53188ad1f5100be00285a70b5a1c8c8e391cd005e3f6c6888fc501ea187c72f8425004a031c0548463082a0b9c5f28f9a818f471c002802f1fb63f1407a8e5f0c3e16b430880e31fa2031c9958fba818f124c2128d1108ce06ec3f183e70b163e047b885851fd100be30f8005238e16b40178151001e0a0c14b80a9239a169c391861101c603d4067802508c6105410582b705ce152491087ed0b622f947ba8f8f1f2a39347ce826108ea22645ab8f8d02c63e6431384830346031c099402f8c3e16b499587230b5a05c401280f701de03d400282830b4e471c30880e3001e00bc0c08d39036e1bec35284ff0fde291445b897b01761eb20dbcd39082a0b9c9108be50fad06068e3800f0b4e1c8c7d98fbf1f92161c01a8ef708de015c2d987c702c6530c3e9818115523dec0f4809f103606dc910929d0e1210540c9801e836f1c9c7b595230b2646d433e84cb09be06dc7ea4181a6fa2a3c2e38fd705ce056c7ca402f81ee03bc07a91cd050616b430880e31cae394472983151caa124c1f38637185a392401780bb016608ba0b8c0f50b5a471c99580ce823b29ac7df8fd7084e395a067ca43151e0f72002c61f030202a4067885902e20a0c907811d0b4e16b48e3861101c603d411e8025047e124413483b5078a0f0c1fb8105000a08cc3ad8d8715ce0a4c57843b581c618448e385a7023a0a0c067920f03022164054872301ea08f42d6802502e208fc2488269052e0d9c37d85c50d4a474423280bb12f630c21b3c5ad0e46105410582e70a92199c7858a8117ca4352134c367165a1714352846508c108fe2d68025052e02a442c920f0b4e1c8c8e3841108c6199c11f836704161f6412e83f7020a01646e2875b033a0ad41d6423d81ee03d41418181052e033c42c8171023a471c42a823d04d210ac082906b0052543a134d1c7023a033c0b8818110b208f407a885501ee0a0c14b8ca1161600a412ac25d1d75060606785ad17262e3400891670c3e095414180cf172606040b8920f023a471c07180f704d20ed41fb8dff020a119c61543b58b5a169c2088667171a0344105801f032a064c4138c3084d303dc12a8283019e2e4c0c085ad171a4ffc907811d0b4e471c6508b0b06ce034412e801f03263aea12ac0cf02e204748e385ad17262e340089167047b16b49ff8283241e21543488f0b134d06062d68b8d00361c8ca5c825482e30a0c067920f023a471c0718e11207a03d4077861f01ee3b7c783805502e252cc5c992e710b2307488a80290b1e21549bf41718c3e38442d385ad0e4610449f480d104aa199c3c98c1c819f047414185a70b5a1c8c8e380e3239a060411e80f50c3e05c405481510f9200942318415244208fc12e8367019e0fdc6e2810500b230ac022819d0acd033e8e3811d030208f407a861f0b5a05c40a887c90b4e02a48e6802508c60a0c391841524420d9c071823f04ba15241738f0b160a2b2457a80cf0bf612a41348b031856120c88d8559223d0d9e7648ca1056e0b9c7788f0b1d52099e1698bb2847f35848358e891ff61e24173875b0596414a0b8c0f70c3e03bc08e8181047a03d414185ad0e4618440718367004a05c402483f108ca02ec059822f17f224346028233159208fc57887d909fe0ed2117c5a70e46099a0b8c5ad06ce009407b861f01de04740c0823d01ea0a0c2d387230c22038c263825d0b6e488494e8669082a004400d80690e0205c411745b78c220d9c08e818101ea038c2db85ad239a2ff4307823309522c122dbcc0b1685131e838906b1d1241cc2c7849308ce06ea1b3c23d1189099e910929d045e007c20a423d8302473408e82830b5a1c8c8e3861101c608f49ab80a7052e) (ReplayFast.packedGroup 6 0x8fe022938484330c241d382b2830f02c405b802c82c70edc3a483ae829b05140b940ab86920cf45004005800a02aa012c39714d100161c786250c3e188c0128379000a219c2d6814d0432061c1bc85a70fde29240b186850cea0adc120816d15121424141421986920d0c2d3890513fd061e0a68da70c4a188c01283790b5a187c00288670fde1b8452485470d0e0adca3f8d9a829b16b40128005029a086411f807d0a121c741a48a5723ea0f7c0c384ad04aa29e45388a7324fe29da0a6c02506f20014433814d06920d0c19e82fd13fe280427f88f0829b16b41b085a70c4a187c012800510ce05348fa839107be473412a83e70cce1f6405d879e87cf035c0f08417017601ac1f4879e84ab12e429b8b74829b0534284866716ea1f6412a43618c4a187c012800510ce0bf41b087d90cce05321e4c34907bd0e461ef80bb28fd0d868fa80bb06c10e3e0028b6287031bf43704361942614dc50442fd94260e045014129824e04a40164283a1e2276a12ac38116a908fe509839713b508665ba839714dd06de1c8838f14f1053611f85030a12283a012c005004a2af202cce4f09ae3ab2012c0f50b5a0164141814d24260094082938d2539041610c8237046a3d92012c0f50b4e187c3118723020a016400288670506184407190ab1f1a3a6c8588233200e48849078415150e473485383e72096109401290a8829b03d42d68623020a016400282830c22038c8e3814d036e22f490795230e6e086672782311cc905368558f8d214a3a6c47c90b1007618dc119814c836f2d741a48a0682a338f478482331df50416391833500b2001443382830c3e16b4348867d0b4e03d40828351111a0f1420a849b0d4a054420881b7043219c4217842521d506de5ba8b71047e14c426541518e46187c20a83c50b5a00144338283172647342e289b50c1d041607a85ad00b20a0c002834f02a206dc0829213040e552445e4105800a0a0c2d68691069e05440db85a727b603d4311805901c60414aa5811d043225243388589085e01f43b6901c84333acc87a842721d1041615a80f50d22187c02c80e3020a22f410c82e6836f2d745978b4d036e2daa10cc00510ce169c35285ad0c3e1c8c5c68411003a09244204151a38e2e4c2d68151000a219c5c980d70b4e016415a80f50d0e187c071810505ce171410c878d0176191418580f70172095211fca070a0a2dba082c3f719e2322c6dc875b0209086635285c523a105365038b5d029a2cba107cb37168e51c4534405980b202aa0ddc413076d016602c8463008e03d40dd814387ee050c11a823118ed06ee30f872300b2001443381bb0cd2126c4d941bb81ea169c02c80470b5a187c231800510ce0a0c9109523037608fc3f788bb057a15242db8667041e104410c423f80b2011c23180f52a4606ec05d83b68433047410c822f084506ee2d385ad0c3e188c002886703761fbc45d82bd056e490ca3f85fb1b4e152a0ddc5a70b5a187c391800510ce0edc1d781e102ea1f64333893505f905360eb8da323ba0f220a1c3f7190a08cc67640f99ece3a72055c00515790166231800510ce0a0c391861f0b4e01641e284150cd21fbc4bd80bb03c219a41e2886703761cc40a1836080b3187c3118463000a219c141814d074e0eac32d87ef288e14b402c80ab0a0215241fb8b4f2a4d02ae32d8623000a219c3f794470b4e16b430f82831c661be43f686670156459c23e801304a6172a02cc14d000a219c3f783ab0c3e118c07c854926ce471ca58805881f3196c311800510ce1fbca2383ab074e169c2d6861f0e4638cc37c87ed0cce08fc055c2832442187c3118005041e02ac07c423fa4260fcc1fa801509c2542207ccb1907b903c69af8202815703e40789427202e02ac11f851d0b95053630f8723000a219c0a6867b0fb20ecc05d87230c3e0014433814d0cf61f641d98501050648842d385ad08c60fc45bc857f01ea19cc8e6947f238e548a339c4ed238e067402c852285fb4734a3f414d829a0bf430f8723000a219c33387d910150bf60a685a70b5a187c391800510ce0bf41d981810b6e1044339433f956a279c19f8ab08847430ca948abe84330474a019523085e108c10c82311d3d083e55b8b2f169a2dbc5038be5041e141480847018852108c85a467396da403c339933f270d19ce07a83dc8b6f114c5c942fd81760532117c237046239ba0a6c5a70b5a187c3918463000a219c0a686670d261f6432c888f076607842db81cb0b8a1aa45c98a9118a9053614192210b4e16b430f86230e46118c0028867045e19d417e888f07e22de48078c030afe05b482181cb029a17145a79036845f0a0c2d385ad0c3e188c3918463000a219c37c86931c6a08bc3f645fb88ae2e4a117c3f116da08bc07a83dd296a105a117c1e1074a02ac2e585fb045e0f722fdc1e101e2346c80b8705047d15fe55a8d7f24790bd61fb82f488c71a442bf85fb08c5183e9078599290e105a2fdc721000a219c2b3835100a616b433e897b000a16de80a816c8aff118c1d5800510ce0d442b3c3c50cd2126a291c1931151131e2bf893488c7131c23144cba3ea2d72263c0bb098e16b41f844c7800a219c263869103c203d42d6800510ce03bc9b982f1032602c405b8059039208442d3893507ba2db2263c4610765118e1d9800510ce)) (q (ReplayFast.packedGroup 6 0x165e00283b70b2e0d1c1a185fb0ba228fa2cbc005017628d2107c11512ae1be40028527041d05d61d783b702ea078400280471e16166c384822d253a03540b183250d024fb2293c7d70bda16bc2cb8908841f38d4a2381150a4e083a383c9fd13f627cc4f685e58ba20ab60ef85f729cd083e14280d502c60edc05880b704ca109a08ac20f055a011c3838a2d022a0a3c39185a70d26198c2f288a711ab2f14460d30915b1229e7268e9b04c63aa208ac0471c6a1be44ab9081051e0a143918925082a0ffc2ab82af04a204541ba486586822cca3fdcee91d6e098c72d4707841e0a9e15387058e460a3a153c9571c6a105421342139ab63e9c1678fe2841f0ab471a80470fc60a9c05c80bb04261c146df820e8e0b42040db87e70a0f23047c64213855a02ec05c82a7000a1f5c71a87e30bda011c37c80f701de0a1410985070bde1c145138ae1087e2f2a382c7fb11d24a443d845ef9f3242bc13190d88a0f107c4e985611d36238c7c6842f03ee27ba153c0050fae38d43f185ed038a011c37c82ad06d215fc05c80bb01660a9c28380f701de084c8b38855286219dc13188e68a0f15fc56c80bb01720da400287d70bda011c07b80ef050a084c283847f0b5e128c2cd87b12a45141e002943310aa08dc13189030ced0a9e84080f701de0a141ae8111055e19a4153851c883f3e5c85682d921ad0d7608882b0855b011c1568369145a00143eb85ef06d20fc4023847d16be2da45bd835d25850da646c88d510c90ab61f889571c6a011c156836918e60a3c3918693082a198c33382af21021c14311847c86d30fc402380050fae17bc23e835d1f2e42b413190d486bb0d7450e850917810d7600287d7038a0fc437c908101ee03bc088847d055e0ac41ae924b26020da442d8c8123a10ab637c89571c6a011c15680050e4631cc3498415100e199c5f2841f2102245c56684bb00f63b6c3838507114d0ab63eb85ef07e2011c2bf82ad28620fce42a826307e50ab6371804710aa28dc2848929055a27c2494c6e3286221540fb8928946f142433b4a35962a4fe2516c7851c9a3a6c7528eab05b236fa507c617093d252e1e3828592960a12149c2930a0a2412504d21d094528163518926936726cc501c0f501250f2e2bc85ec83a716541e581d293b7142451049cd88ea3f5a4a4cf7717c63d92382c7051291271601e93630e4926d606c87ea936716b48c145e98bd20a3a4d4c66700a61c7c3ff81ca934f143498048939ed2224c69549a582ca23224d1cb8716fe1afc5b14991a22e0b1c84749838b5623b217bcf151e123ccc17b8f3492f716b4147494b800a0a1a3a1c65b1289192632487429293268c5db8a1d17a2377456a4397919e2e245b1839714e9250e8f48c6a9243128c20c490f8a0a319a486ca8d0945241667e8c6a818700f4061432b95da174419549018332064c0e444639a7e483a088c11108c523ee12f84d691f327ac19b89ec91e30d1c57248db8aaa1b0c2f648b7944a14145ef42ad916e0ab246ccb3713fe0d2455742ad943a0d245db4171822a04440b882ac91ab0d1c1a18a04918b0d1c1a183391451230e2fa8cd4917f17042e282e6916f0d1c1a18a369167170448744d389a6550244ccc5b098230ba0afce59295a12b452c411f823e057a44bd1df139a12d4629488d9fa6348a262c9a9098a12cc4d24865a846279a2efcad709662b7a2bfc57f11b2177c5da485997a612cc5ee483b882a247a413c2bd1212022a405c39f07262efa402c3c50cd215522f0c5e1052d1fce3f68e328fe31f5c2f747e38e3e1b7a1fac4490bdd0cae1fa832a867f28248ea8ab8854719a415140ab81560cfa3eccb6514220d2456147d78ae216ba3e4ca81122a0d2452347ad8a1229423cfc2a50dd1178698985e0815702ac5a5834114090a8618682a10611129e2538b7a884f109c2098be9068228ea3cec39717e9107e20f8ae88f272a9c28289e08f1f444426b8fd68f17260c69a84c513051e2630b84a48edb2c4c26289808e931b342aa85ee8a5714ac28e4739802a48d239bc05312111c165e8813b14390dce4e283728e031c8c3ec40af98f602ba255c4ab10c90ff625883fc836f274c0db44318a1210c2322c00511f50f6e2dd83da8b2316242c844af8e3612ba2f2c7010bc915ee241857a86cf19141b34701800a232a17ac20d05e9062e1a4818a8d770e5435d44498b721122151c1ab054508968c58225291d0b5e16b82d91e5d1b8637084751a111b868648467219d13fe820912f224e44d417b907c88fb13fc23e4673990232ca338cf7d17de3f5a31bd11b222211dc88c45618ac24cb2307c30907820c3220fcbe7083d17ee1a183471481177e1a48a1a865f0cbc0d5826489ff13fc2398477217d16de03692230bbd15fe46c8ad28a3b06ac3ce44ffa19e42e423c90cc88bb117427d44cb9176006437c447da1b242f423a90cc88c704540e4443f8a1201f4752442795d627d2211c5a70e461fb444b441f946e0cf4516441386920cf451743f78e0242e420f90c086570cac52043f5924227f21f9d0e112023ada1f4c7171a4e20ea1f3c21109f50e761bf8c0087231fbc524438fa63610fa124c11304910d8629b8c2886bb22fc281850914a50bf629b8c6485070d7400c42558fde0b9a012cb47004a2cda046c385011906de0db839d16cd) (ReplayFast.packedGroup 6 0x285c51186bf027a287c107820d0946172414042d5822a05d44ab86f903220a0e34986672739064602385ad0e3e0a3c0c88a25143219dc93286bf1f363e6450f86890be50646023828f050a03540c8864082eb04542d681f702ea011c0b28143022a16ac023828504da1bf413c86070b063dd400c85ed0c7a3e6c9f68b9484db19fc33a895e82eb07dc02381651f3a04542d586f912ae38d40ba92651f3209b415e89270cce24541c693f31f1a1ef493587a51df20b2451792ff14b509b61368ef924d63e341c6839b148109b616d94431f1905d60ba828e841f08e43be831882eb07dc0ba8047050a035432086f9032105d60fb80470c82050c0ba4191825e078410280b7026105d60fb804702ea3e6428b8639025e3e3415b819106f60a1413c837482eb07dc0239264822b04540ba8369156e279c2848ea50f0a001456184c1219505d608a817513fe2ce41b4843e82eb0454107826d000a1e14752876102e909b6107811506d2011c4639528841f405408ac20f15b2083c2d181150a5a23a413684f913d909b62d1828304da083c474817500f20d14023821312ae38d4478897d124e165a107c283008e255c71a85a304da0b544ed86c50cde0014107466f944a19bc26082371fad1b1603e83410cde001439184151db6130c4ce466f914a396a16ac283008e1be44ab8e350b4609b408a852d03ee0b54109887f24d63bfa16ac66f0e46140c38f85fb07360d1c1a18a3f05aa4a244b4466f8396105447342d58fae0d1c0fb83390686011c51f8a29147a249c9259301028e17ec2f6954f073617440b18faa85070b5456c82d50b460a0c13644f9871a48f216ac5a304da1d8433784f905a918e631c86c50cb90b564658047028619d416a85a71252249415e86390cb9236e27b8c088b4715fc136c26d008e168c4b381150a5a274c46d91f515a1236e02388db083e1c7ca2149679f2e3a94a9481f70b364c2400285ae8b4709b402381150a5a168c8fa8af491b7011c7cb816d2a56236c71a893ba1ae3f9420a82dd07fe0abc0868f2a8b473e5c752952903ee166c50d85af00ee165600289a084db1654474826c8b2b09b408a852d0b2a38d44ab86f9008e142415381f71276199c0e587231432280426088468b2b274c13644f983ee276a136cb07178a291c136804703ee393437c8e35022a190403b84f9000a082c3338505138113e60fb8505008e0a1427c86670d261c7c9f38dab1f1913e66258595071a1afc7c68c3b03424c4c8c7934484db011c5158005119619d433f81432a56126c13644f7a2fe456427b84f90b46510208ecf9712ce435208ac115023a28c40238a1d022a2adc08e85af0b3628b2521cea70466404a08aca1d023a045402388db14562c1c0028a3703ee286c4d080771d4e15647514a37a4ca3e62515c04711b619fca5481c50b5e166c58381430e0a10044538a470c8228ac2cc86750cfe253caa68141267619742a995429457141462148a7914e097c13182331fd60dbc80348a78b9a229c1b79246943b287408e8a2b146300143c290151d4928ae50e811d008e16bc2cd8a2b145b4054a944a2b93ce2b0c26085092195287608a811d13a5280621f8a2493ef199c66449d3808e236c474804713b607dc15348db8cea19fc0b68f972a560adc4b390d50c46236a4b3c25f04c641441b790ac92bf0af4136c1cf0cb9047608a826d023a1d86023866f0ec2232c4af411d8afe047480a48e78cce239a08ec11d13b5257e49486390fde197249dc5030a12288a494c6750286082a08ec1150cea19fc136866f1196011c0a181f705aa24940e7878d116604744949522823b216c08e4929885e52f2492c45b2a7e18ec4af811c8cdf011c00287610cde15fa3b0c761114b231c11747619cb608d44638f6c8cdf0da433789da8e0b050c33f8675295216bc0e5859b11b63c2a337c04703ee001416ac5af0b320472136c57f05aa240c136811505070b5448189f50cea232c0b680470cde169c141816d0cba18e4105466f82da52a40e285af056e19742cd86c70d462294749908500f224ea16ac57f120600142d78599270d089e1dc8227241e08a40a2866e854f2494726420f92ce4c24107426d92f227a426180791db5083e2618eda82eb3bac16982d51cb647cc7204115822a255c37c82a7041e05d486b8ea521a6011c7cb89571c6a0454a2390d50d661c14002872311961e14349841504be1fb482885c9135a1d847f28bc7261209b2382c5af0b3654a45948b0d25862c020bac6f912ae0454153820f008e38d4a23817513ee1c144e98a011342286c5e58077125128069848eab1d4e3aa43598509144d27de3c28eab1d4e3aa43598b750a12284a4e9ce35288e1c140fb8f9d1c9a3e647cd86b3291a24962178f948e0b24943828a80924b142428189f70e0b199c382869282eb38d4a238115124a2f146df8ad9000a1be471a85090cee05d2492c925202924a67558ea70d663aa2492c20f120638d4a23804703ee3e747cc8f9b0d664f7248bc5990b5d240e58388e98a1227d2136c97915c22b4c4f4871504d90a9e3118526841f083c15348e7868e0ce451585031461236646c83470672280246cc9e706762ac22cbc9570df20014293804706f2165c2bf88d9154219dc1a48bbf0ba22ef246ccadf244e2b422cbc0470b2e44fa430c8611cb5))) (q (q (ReplayFast.packedGroup 6 0xd0408a82b5015a038c0d489f113fa12f496b8edf106a00043e1873b079e1ea41a641a982b63b7c1a284bd10d102b658a81a91dbe0dd40ad80ad13e214dc4fe41a9897a1db2076c28f01da21bc4fe83390ba211140e183fb13e61a7425985f70352387c05d853b13b103b6147834103b2056c6648b2501da174458b93af1dbe090c30c85ed0a5a14c429d85bd16424a645334345822a3b7c763834506790d061a08902873f14245834163872a058a1bdc7bf10424b5a1bac98912c626042e981d90a0a18544c388330cce2054719849913150d0607585ab06822c4459185d3097a18548678d9b106a17cca4c88270f86199c8e186aa868326141a088c906710d0608a898508ca106c15a837513f6070c4f984b31d4642e43e2834086eb26141bd815506ea3a8a1bdc4650836045415a834106eb070c9d74341a1723f041a04345880e33221a0cf9500963ca219ec89b2a750ce621983ef1992199c16ac0b3226507461358284838703b4664417585b242aa0a1c0ef03a104f61fd9258822b04f408a85ad0b56050c0ba816d03860b5445c89e915be076419c8675067a0af42fa87990bbe442219ec5ad06722b7c4f488b902da16ac57085d104de2b5c56891d712320adc3528adc86732b7c4f48e3512ae2b345688927082a2b842e88395123209bca77923d15ba2b5c25e852d25f62b5216ac13d05aa070a19bc8f111f10b564fa834515f5070e0ba8143022a16ac2d68047027a106c7cb81c315be0a1456883df0bbe12f49898fc1086642ea0e1cf97038619fc38f90d7083e0b741db819d1e55070e7cb816d038619d408e89450aaa1b540458018823b3e5c0b6811d21aa0adc12f90510507029c133c2792971070e0b68e3512ae24ea0bac143022a16b4023813d083605d40e189e9159a14140ad8adb1f96269c2ef84331cae2ecc76141c384ce0a0c4f6833713d60f140e1428391e20d141e282830d55099e2d68e3512ae099c4f68337071a27ac49387071f963322133c5ad083623c40ad83450d562bfc7e589a715f210cc2598ec31dc2099c72b41c3850633220bac175022a16b409e82d519922c8c57d88c90d7e1ffc58b87992356070c15b42d5822a16b409e8b2302ea050c09e8b250c960b5457d432da09e433c12f8f9484d343441638f9482eb1be44ab8143022a16ac2d6813d02ea21bc4f489fb13da1c741c681df02c627f44fb82bc82eb255c08a85ad027a05d456f8ad10a0a1afc56d854315ad05d609e81750e3e27dc3494175828604542d6813d03b22c8c4ab8afb0b5a0dc41c686bf02c609a458e8741051d058e8e187bf10421eec40f85d125ae39d42ac92f282872af409ec13d022a050c0b1817504250b867eb82371db5084e462821314320cf450b421386920d045d441758cd204f40238143022a058c11781ef0b5616b40b6828f0d0249140ba82bd0cfe0adc4a286a715420ebc014823703573df41308fa682eb255c71a8927045e07bc1428681044609ec0ba821301ee0d5c0c391430356286451389dd072a45d20d5c3490c4e2efc53f8237073e3ada0b1c5ab0b5a011c0b695291f2e07bc0d5885324425104032827d04ea414412e825f215a43544c189011a8e52d42f38162835707bc0238f970cd206ac922867f02da0af415b8945023906ae71a8957124e0a14147868104f641440ba825d2159050e0d58143035604542d585ad008e04f40b6952903de083442992212882021c13e827b003a09b47cb816d051e0b8438f88071fca27fc5a28b3716662d040ec866129f10b860b182e08357045409e8369035508be1178860835716b40239529065a19a40d585ab02da491415b82bd0d4e0ebc04690ac865b38d44ab8927050a0a3c340827b02ea0b8686b841f215a2cdc5a386b723e9050e46c886513fd04f6170813d06d2011c0a181150b5616b4472826d23ae268a18cc0d50fd50b864ab813d06d204542d6900f051e1d044d1420f8c2e0a2a09ec1150b5a04f20bad3ed064a058a09ec13d022a011c0a18175041e28841a48341175214141418bba841f05d40238143022a04f41a18339068e28a4141891482eb04f471a895702ea0b845128a19067a077c50b8927144e19dc1ca83cf041e539a170c349177105d64ab8e35008e04f408a81f706860ce41a38a29147e249c2fd839b051e05d41dc81471f96035451c8163065905d609e8343122904f608a85ad02ea04f451042d5a3861eec40f83950d761564360413d827a011c0a18175022a141416a865711fa2ee45ee8bd90cce16ac37482bd0d7e18145e942d58a0a076409e8047028605d408a86750cfe16ac1ba89450506021c785828517ba1744a1c8bbf0d7e2f5a141c2e124960ee48c5895322fe08946b1860703f31a9c15b41918b060a1209ec19103f2079408a85ab12ae38d40ba82d50d621c7c49386930cbe199c141887910ee286450b8a230996470c09e831885071c7c14143198b621ef43d28319062e08cc10a8eab0caa18bc2b742d5822a16b40ba837b144a2864513867703be0b548e1420f841e1efa1bdc1150b5a0a3c08a85ad12ae05d42828bd917ba2ee43a086bf17a5021e8ac9441010d0dd645b8bbb17c2470c2e882d5872a1efc73a820f90421bac96b8559257106460ba81150b5a255c37c81910d26199c45b81650fda197c71a8415051e0a1406a82d51432) (ReplayFast.packedGroup 6 0x255c34985a7084610543318157061a0c1408682b30102011406c408184520204128931682af00042d687230d26199c33189571c6a105408a80051196108c2d386f902f20684184817b022a00040b2817927ba188c78585d5022e548c184829106f2001448a828502ae1b9c20b87b926261eac0c883a508aa0acc4e7801506b6459c1fb8bfe8323188c1d981a70b96120c1e2417b8e4610540ab891e82f300141d581a1043205a600a940682cb2a04284883e82af004400e8157074a0aca0abc3b3010203661428251136902060028d47123d013600894fc80030364000894b022a471c0b2808b054e020433a8659009a3c2c1428583056e058c053843f111e1ba412c859927ba0dacaa28c5506e9013608a80810cb219fc33a80d902ca0a9c04591c71296166c0f685af116610fc142827d04f60adc352804d01da0a3c07b80b70492118ca6b404d809a00044a5811502161534181864709ee055c4f186e51d7208dc7d44081822a05948e3804d00020c340b48081033e070a040c081061905a60b28285022a471c182830d008a01344a5828f01ee109c1118325099a0a8a0b2c04d0002252c08a816502d219640bc82850b060adc1b7816282f3196c2cd815b850e05e42d741578a0a056c0ab89051c8505e692281f9076505a60b2894b1c6a255c108801f238e252c0b1828514f609dc9e681c30af2068c0b483b2803f471c18489571c6a166c1e08287099601a46a3801f115103660268001238e252c08a85431c6a255c0bc808b061a0c1418c8983008a04342d585790b7e16f40c8817b091a111406c81c282f717cc0bd89270565064624584870fc617ca0bcc1151296150c4ab8e35238e0f2c29385ab1baa05e4242848d088a06442be81c3241e4564231806d094610648c5801f0fb6191a0e1d5210ab2070c72e82311ce1070e11b82351edd0646493915902c505e62f983ab0d9e52d441d8162822309841318f74809b471c28b804d0002252c08a865b02221c14a5485af02f20adc2cd88a68223145c088811506820c0c31e808b12961ba421f85170222022c08a8341060618f437481910386145c08a811106820c0c045894b0cea19fc31e86e9116616ac922828f056e083c35284f8838700044a585170cea19fc088808b022a0d04181863d0dd222cc2d5865b0a960134024843304860fe43fc83710bde03b40e1852513c5152e28b894b022a150e33a867f0e85145e0888341022a471c18643198fae1fcc2f64191850a0c641474111a38e0d0400081150222029c133894b0d020dbc53d82b7279a4d042bc827702d20ecc0d183c4822300040b281150222145c32c819102c5145e4ab8163850a0a3c0778280822300040b2804d12960454088865b02c60a1e143819903260a3c13d80b70162267a088c59b000205941a0804d129604541848e3512ae0f040b182870332064c147827b02221c240c344f9888a191c2db44cb8542214a1e0ce33124e0a3c3319441078222a221fc5c30b8e0ada20fc6f726d50f2e0f8895c86e3269c043416394c228ec52f837113be058a1dcc0cf04662e62040c04501010e7e4a5810a8683012c000894b0422022c022810b033e063c0cb8285051e0354058899f0789042ea4a92b50216042445492f486732c7c7cd42a791be1bec7194211929606820bcc2a71496174452640d980da118c0bc874a809b471c06c804d0672190412f8f13014e099c13188e306de252c15b81150002013406c83390c82097c78980a704c6238c1b781651296255c1a081a70af24d0413b816906e20ecc14784cb016e0844291424387f20f120b4c309124e086414780f7022104b6182810d230d0366284800102d2090c06c8705126e4f7206cc11504860bfc0b4804d000216ac022812d024e0362121c16903b2142412193dd188e1c540b18c10848704541218305021a011406cc04d011616ac0b480011296045409680ed06e20a1414784cb01b207840588173031e08443ae4243822a000402681690b560674022812d814204b41218d011e16250c1bac5d11ed106860ce8045137a04b407780f70409062e076808082d3046c026850503b2000408a8e330e3e196c37d866724861b7429681a106f20e9c3c98c23180e05a40c5404d8002252c08a804d06ea17b42f98619293e0e7c3eb82b701da12341e28445054245621bac94b0cb642dc1ba83c4809b000408a83b90bda17cc2be83cb276e1864718949f0fae16f4026841f021a10fc15984150e22132c8bf864708aa5252265c50503b2250c7b48163184510fe98b9494883f17cc9db848d088a0f148ac920f00da462c49043c5aa4615645218f98809b000408a8433009a283c07682430142548caa688928773252c08a8e332a32196c37d86630cca19a41dc808b0fc60c1445d810d0bce16fc1598c81262e152a1dcc1151c66199433395190a0a252c1bc83ab18463da43c98951101a22ec2f38116873f122c2f9437586120c3436786c905ea0a3c029873707fe0c9ca20860f11510d36054848e86830ce4313834104be069c7894345a88213f21a0c3390c4e097c9e68f128673244c7964243a56a04b400e82a30459070e9c584d9002a008c00e832f10a506a67cd8f0b2162097482985c30b0903b605d828e815b19542b2864e800327d4591839f022a00044fb8e32800303b42f98b150836)) (q (ReplayFast.packedGroup 6 0x2e1a048ca0b1421021e03985ad010e106c00088670102045415a8445012203749079159094619a4719828f0fb2025419f8abd1542173c509834916cd02563bf84530f3d01ce2d680010102059456189e70836219c08a82b5015e10cc03980e3067a2aec769826f1db604747eb4073851225dc04a826b1db63f5c89a9123207640c40398589119902be000808102ca16b4561841b022a0ad414780e3015e2ae425e8edb1fae44d408ed51b207502be0008ac30e32106c4338115056a1194076878f14ca3b4c44d828b088e114c22887f315822b1444a92d5252902467cb90bb1806135a043c00110ce02040b685ad0b5602bc0ab8371044e021c27b822b0122462a057c1150cce38cc0008867015e16b415a816513ce2b14561841b088a101c55d8ed304de173c3c740f9894a037c94e408180024054040800110ce036680780af8b5a10cc333828f00920b543fc4081a38e000480a80af010200048078085a49602aa040c41b010a0004433894b022a0ad422280af0102500c2038ed31f2a22c485c40af888a08ac8ac920f02ae16ac042800110ce252c807918b09ee02460a382250c8e1a942e5828f0a4222a2040cf0b2a4603e420d84750b0e0ad426b8e4d10621f34401900f09be103c2039009010219042854085800216b480a401f8a86255c0f88120800302146ea808524260364000816d022a02440f781570b36007a04ac28926261e2a048c001010a484c0b280d90092025471a895701221f5c29f83f10b5e511c2bb8599051e038c05987290a56432c1959134812302544ab8001010a484c0b280af01b210cc0b18e35010a012408a80a70122511c1d5943e8123021402480d9000205b408a809127fa1784a65819a8123484c076944501210256000808524260594057804901b205b408a82b50cb6047417f914126561fe420d843301da119404a8b2301c6056c0bd84fe82b707c40ad40af810a012490980d9000205b408a808b050a0a9c0c8815b061a06d405784a30336484c0c54165845e54a20adc659087e1ba49954085810a0364000811501ef05b42a18957238e056c0f7831913060a3c2bc85bd01de03dc107844501ba456403681731352238402282a082b705b42a1895702b60f2c0b1415b8a86255c045816302430c642df8982810b000408a808502ae166c0f780d902da471c00fc191003e196c0ad401f83de068400f4085822a000406c81a902da471c0b2808508361f5c0d581211dd2097c742836f26fa4f3413c82b706be0242090c11501b200040b281a9238e02140d5841b0fae08bc15a803310aa097ca85812120ce1dac814937d279a1ddc02a826b06be086c188909082430ad48e3822f218a1dcc39e842b08361f5c0b6825f051e038c42890751c060484053823f1e9904868e380bb0166042c133836514f60962042c22f056a021472d8ee91d8a04847e04085856a02147db911b2052162412f80552a36419c6a080e3014e4e8c7a24085845e0ad4042858f1f82119409090412a3a1ccc07188eb02fb0674062412186f2174c23c9524810b3f844e68f6d00aa161c01a822f1062530c3e387d101c61ddc39f8289010a09ac313821b05d204820b2c1a9238e05943fd817d07e606ae8e3943082fb0a9c11782b50356119451a828f20823f84071817c82cb05947db41ab850a09ac11782b51f823db407582ec83530ad475290d5217606ac8088ea5238e54a47cb8263035242b20d5c41b084216bc2cc90c283533f04a8d846508f2038ca0790d2834f492c20891050b420cc20bdc5d102f6189c4fe419b946a3b1c89a417d8b1e54720bdc25f1fee546c742416582ca446a0bcc60d01c103663918005119600040b681150b5a169c211861f0c46471c0bc857902ae0a140c8827b01b253741ab8669082a159c349870111661a940be83b30946137499581a3091e17c460d41798b5a4cac8e38623022a001446584230b4e16b4391800102da0ad40bd822f03360f74a18885504be256c2bc843f24761a4c0bc8667082d066e08a8005238e188c2d6800102da0ad44f7897f033606440d08627298a244c25f825f1f82419a0cdc61f000a232c21185ad0e46171c20a8be483230644610826304be41720c8c1ab1fc10386070828082f7188c6018ea51f2e54a485d8fc10856432a04ac0490836232c0b682b527d6351c04a80c508ca19c427f808104be162478c8ff71d0a054c39941798022351c9fe848f03360654021416584c643820abc2750509024618481a106090206022810b024e02d40164001800200144658115012219640408675084616b499585a70e460014465894b041622cc35282850946055c420917d18a9055e3e4951f07b90246000872312ae38d420a84270103471c000800511960454040865908b6196c325894b0e4616b42d3867508460adc9ee88b30aaa10fc0b286950d4a491c583932b02ae06a41dc85d510b626ec62a849f091e221c296809104c6074a0abc001022a001446584230e46252c04086750aaa16b49958165160e196422d82b70d2a22cc120865b27ba192c1bc82eb02ae462c48a83b303be0fa40d185d5091e30ba0b2c6750b5a1c8c2aa843f248e4cac4a341578cea169c39180051196252c0e585550d4a036478588a711ae28da06cc22d288208a413d89011a8d02060008723000a232c08a86f91c6a) (q (ReplayFast.packedGroup 6 0x3c9418493b489a7471c7c5803308fe4274849842b240d132e8e38f8b211a0c14840825d155d050e0ce81432811112e01e941f231203cc22544c7a3261e0a253c70910a5121e26189ca88e301e44c040d98b120362234c6a328a90fce27584c6829b022c0a642a78e061c2c15387490701090612e8b3482c3291c6238161182106b612083f282e306b40b84255800a232c33e82550e020eba231c50909c911761a483d088b71a1419140e5819a0392098cb8b1a0204c2085c19f0215095e12b81ca8893112447644558f5a30ba19cc3650671109e22485ec83fb16340fe4423a22a442c2389112883311e470d43818dea0e02208d1e722690c8e049800085f318d43f082150ec5081e3118047040e004c9068e310d462b3c17c848d0fc508a6191822884af171c12b414987262a72052c049014a22a2035c06b0291101e27486d0812b0ffc04a81ca87f31bd437e86dc87ef12a463143f3908e30421f4c5ab289a0b9a1ecca09045d0f2e444918a878b25847de43c3a0f6097c7ee41b7953e12f454c4025836e00921c1d34507b900961c1802487830a841db43b998120a040bc9484876b162c39543a588d6305a1cec94d03850e6e8dd831f2a890e2e12f9054870f00a475d4385a60219aa1c1c80b07690d861b08c1885570aac40340db8022007406d4377a91e0dda1bac37511590dfe09d875886eb14bc29b8c6e868b14d41a242e19fa60b8219bc33707090db638b915486d70504269427f8b8609fa0f9c1f311550d6e0f0892e83031c8c0c0435783b21d3a1a2c1d71011001e2c58006868311e45ab433f983e385c61340db8816036a19ec0130fa90ce613381ca866f0e341c1839b17f50cc67ca84d72171086610c9000865708940e542db921a05e216bc4a7097e12f44cc427f84fe30da167c2d7059b0cac16688af1df50b3616782cd1e050b5e28382d71f3a0b6c77c417582ea376416782d31f4905d66ec81751f290cae16882cb05a63d02181c3031fce522477f4319937225bc4d8837f12e90c0e79d88371f4d037e251920f01bd0abe9ef82ae85ab32dc0bb82d485ff199c89940db81b61292176c9911f650aae1e182aa83fb4de40fe42eb8a8a18c2157c2af097a451a120c24118910b8644684bd187d037e250849f01be167a16ad22d196e15cc3ed42698d06225a124c8b5026209940868332835b0c7418f8269035a0722104c20904921e741a9838b04110aee4fe853113f1036e06d885c85673b84119903e855f4f7c8a48c34854f1bd490b42a38ce6464a03ac0750b5d0a1e7d9902704663b0a137c58d26f2080a134c1c906da0d72128c265066509261ce8c14848717dc63242418a62311211aca47160e01dc4df417182e20aba117d31322b205e2113c5c523b108962e3836b05761382111c47508d6437210cc38729f62a4a109ca8d264e4872064c0c90db9083ea0d856283f3097c78b41d3899a4bd20e1c10d09a906ae79b84751e7d06a65098b5116cd059662084b5138d02561b58094818f00a406340e18d0a0002068d0df21de11bc87c4027800219ec30f8723000a232c4a581cb050a009c842873107fe06e40d881c10f1a171c1ec4027800a232c2d3861f0e46188c000867b1296072c35282bd0e021a140b2802701ba011c1d7855721020344547802e81a302343d38468804f000433d80051196187c2d3894b057a1c043918685039606a41d982850b5a471c54794dd033a064c0708281061203440e0936b004d06a608a82070096005447f411593a204520d3c5b50239044608883ec8343067c060419ba6ae2a8c9e6418b8c0252ca0bdc63708e611d489e416d96ee12d44c94111a3220632017c339022200ba0b2c5010001057e159936b19ad056e84280dc8243253c0f6883d08b904762c491a3040504561829355061903de980834481db26fc25a8c3881bb084c19b8acc81b34d7c0ff40af8dc242fc81590b8812b171c357409189e61b42043c5a5034d021613490828103180400294b325e9007e1118284801f166449a4001801e375408a8001003e03dc007401f8c46003a000d1c7022a003c311800110ce0c6406c81151296003c311800110ce0c64040801f0c8a058c4c185790b7a083c2a1844501ba45644d485f301da042c1504081801e01ce311828e801f003c04280810002219c0398115010e245c19e4087851e0216040800110ce003c039816d022a0ad430880050c4a187c3c28ee91db602149098e5b084616c42bc809102ca021c3c4931300ca4a72048cab709724e52043c06d1076171442d4085800a1e1476d861110ce0ad4762858708ea108c2d885db10521dd426791c71cb501d62cc83dc80e7000403a80e3000a021c0429213295216bc2cd859902ca1ca4561807315750216043800100ea001404890cb1db653140258fd7046e2adc1ee85a5010a547a048c00116e63b4c767807d0b4a547c0428ea4810f000403a800513ce281c0af90cb1db608dc11a8fd72076484c2d283dc80eb1e141388eda80e7076493e400fa38e16b420d800110ce020408a82b5010e10cc4bd80e3067a01cc4f38ac315763b4c1378edb1fae003c8914073810201cc17090ca80e70454039897b010e10cc0008867067a16b40408091012a2d4c25e83491f2e055c15a8ea521aa430c82880750b12080c3b587d322824e4486340958002) (ReplayFast.packedGroup 6 0x3c0c12f8f1d014e099c1318f4106de1522120c0eb1eba08fc7a38f5108ea12444d98e47238e3c0ca7b80a5846608dc78880a51e5d03ae8e389b3047e3d1c7a884911e06391c0758f2f046e090413f93f11f821f1c15a82cf05721f4c090823f1e8e085c36c8f5b05d612147a583650c360d7c78e86530c8e3d4a1b2c23f1e8e51748c98f1d0ca63d4a175c5f3114231cc3b380c484ff08fc7a3821708ca119c23985f31e963d6c17580c484833d44723827f01c6090213fc0e31e0603ac7978e47047e3d1c7a88491042e000421b8f4900ae100c17a40eb81d6391a120c21709161fc2075c217047e3d1c7a884910b1e33740528f1107ea0154119846501d62d6a11fccdd06ca08fc7ae836504fe26cc723932b08663d2402b841b042e484c7818845048203ac8d94365a6560bc621e89b3000109fe4d9932b087a00044d98e4724263c0c11980a51e21093607187288483097c2548f1c842f3d4410b89b31c8e09347a380350c463d7424892070fa21dd423a8587048207fc24f84a0849b09349098f02849b00141268f1d00924ff42448623014e3d74232824108fe3d2c2d989b31c8e18447da82631e820d948d280bf2532507c4428f5b1ea2099c66e862504160bc47a4827f0926175a178c40108664e4c1f9867d10d509367a882410c463d742da89b31c8e001430892131e06097c7da84bf12ed09064d98e4704823cbc11b8216848326cc72380a51e2208cc10bd1c71e0502964d98e4703de0a1413a82411e3a188c7a88f5d238e3c0c01980a508c2085a120c24106a626cc7238cdd04ea09f478e84d302420d547a0824d1eba0bc47818033014a3d42126c59b03de0932120c28519ba09f410b859b03de16bc35382e6842f09d478e827b04fa17742cd826b19ba134c8e38f0308ee3d041858217048111de4d98e47238e3c0c019802b19ba240412683ad1eba211415a85b504be080c901824a814b097c2da85dd19ba0d4c142827d04f6134c09083551e82132c480846508ee11d40628f5b014a3d1a269c31b1722007434684e08997162466e8f4112020eb41d982b50d624a4c10144a999ba098c7a080a706ca099c17343e98e1e101413a80df0b8e0fa2250ce4719ba3c44013823329ee3f0430f8263056a09547a0449f84be055c78e4491885626cc723448ba6b63d1c21584851e9611948e38f0327e230ac3e38f1126f6216c78e8f49013e013a224c54905ce000221dc4751ea1109601e94d8883b0ae4090440388ca119c8e78f4a85531a5c29882a88773130c607404f8fa61c9c02b8493009e100a033cc0902f2019c1dc43ff8082009a1f5c19f0dc50e0696683810579043e0879348874310a49034389851e0a143018280866f1c4c38d83a0824b00e40929215232d07ee2888646811b0cdc0fd86b1011a0e241ca8bae82db05b425f84a9132909fe24f827f09410e96345867b128905c61ff817086cf50e466442f5846e2552114c6fb0de60bd4114431f8de60c7c15543018116196c1c841b5897e30ba0a1c5dd11520c6c910836704fa0b9a095c58d00660b4c11b8200824304ac0a180e3036a424c09083a5212904868e38f8b13663a640198121200a08cc0a180e300aa427409581b5212645a484f842f083a020a0a1c14307d642520dad1c71f160484802909d13663a64215858f00aa08cc095875b16b60ad4232847327f642820a1c12b0286424c8b4909f13663a6484e8425238e3e2c0198121200a06d48438301083b1cd439392612282425a0dac12b036a362c11f90a32142048480291c71f1626cc74c8233025626bc84686e304c61ae4562423f8916188c1fa414393663a6484e8425024240148e38f8b046604ac6c5823f1f824fc4a7b82b50f8e1c9c0a18df324c24234248909704c6334485143eb824240144d98e99238e3e2c119812b213a362c1f59093085608fc7e094f7056a050c846826300e6428a1f5c12b074b10cca9c423fa13a11cc23390a10af6425a095c23f074a3a64095909308664caa095c121200a01548e38f8b1e4a42742c7842b025635040aa90870d22427a1d2c23f01ea018e21d803d00c508fe0909005212a016c8e38f8b1e4a42741d2862321460fac84389b31d3208cc212823f212610743b587730e4e1cf43e792611072425c84f84d326cd10768e38f8b0c46428c2c4861f1e4a00dc6c58201056a095432443eba38e3e2c2c48121200a425402d8037213a08c499b87730f9e0fac74c933f2126107490343eb884a35021d2d095074a424c1f59095267e3a6484e84250242401402d91c71f163c9401b828504d60a3c5d380e3272d0fae0909005238e3e2c119933f1d310e968e38f8b1e4a42740909005083a08fc11991831d3108fe01b858f07d61f1c3bb81d1174d048609093631d31048614282752092471c7c58d8b03de09f42cd823f049a428c12f8121000a16b43c241219b1607bc142827d0b3608fc12690a304ea41248e38f8b04be09ac09088bf0fae425c20d882f0f0e1f3c3978ef7212610cc84e909509260e92090c23f0d22427c6c5828504fa1a340f7859b049a428c13a9049238e3e2c12f85dd0242403a126c623089108fe1428275209209f41358d8b26c63a64000823f2146188c3218548847f471c7c59087046e132c019858904be16d40ff876b0ee61e043e7882f049a425c04b84d3047e))))) (q (q (q (ReplayFast.packedGroup 6 0x252c45943a9929627521cdc94b0a450dfe4a5893486e3252c4a04249929609221acc94b0cf10cae4a588ba863f252c384431d929622a2021c94b00850c2e4a5859c853f252c14f42f79296126a17ac94b0aa50b9e4a5854e85c3252c2a442cd9296144a161c94b09c10af64a584d4856f252c26641cf9296073a14ec94b25f9034e4a580d284eb252c200420b9296082a089c94b0225095e4a583e4849b252c1d4422992960b9a112c94b0579086e4a582b6840b252c10241cb9296072a0e4c94b0391070e4df8c11148e310c15f837f160d06ce4a589108357252c39086a10801066e0cd81b30fe9066e26187f482a3252c0c78129032e010a0a1cc8f0a6614ec63740fb9296112207cc6fb123502f617080050be1020e4a5810d05ca0c7c346828301f60cac17381c301060c74365408392961a3417282e703861a8c4a582e5021a0c7c1ac81c307360252039c13b0e3a14141e6406d88f235e2031c94b0895015e1b8912d08da44da027d1c706150106300931301f100d601a8f31265600d47988f37087a3cec02b80351e62018c0208f37009e3cfc79a846b088238f406f84331e66124c0038b0f139201dc5274063806a45047984041806a3cc402480070082016e23f94d8808300d47988f370092013c79f80071e6a11ac020841b087a10cc79d82f727fa015e24485591e79010601a932b1e6100d601a8e3d26c600d471e80411e12018c799859300b601cc77d806d0f8e1c9c1df84df1e6e498479a8057006a45e471e40579e76228c79c804f1e7e3cdc23a84d90106135c02b82b50c762d6432e92250a3e2372041c04f1e7e097c14b8f1480db00ec027806d1e7d018e01a8e3d000e018a039c0351c7a106c501406da40e3cda01ac0bd006a001c147403580da3cec216803500de013c79f85870116184430f86251e6e000423a92070f9620940a18f150cfa1c040cd406d83ea00d4037804f1e7e161c0368f370856481c3e5882500e6184430f8625010608dc0a88f2701f63c540a1c25f158d03ee4a588f504ea006c1148256810701b47e0869103ea1a141674073809e3cfc0368f37085600d490387c7010653dc12f8f151f821f4439f8777000e0a24416826b1e120154161821b067601ca041c23700e71a44793406d809e06aa02bc1f50c9222c2003c04f1e7e001c2328f3708ea4d9479840079e6e252c071806d01ea38f420d91c71df601cc7988c2b1e1200140278f3f000e10dc799805705ea3c9c1f481430d0e3c5432488fa800f252c79880f508361114000915902861a1c1878f21014a1924003407380da03d471e91c71df600cc20d80e308663ccc02b80fb1e12054404187350e4e498403940fb929601b48e3843d1e7610cc77d80f5000a013c79f859b000208941f4900f04be3c52039d1411e6901b607a806d000a231c0029213295216bc0a88599049901b6798806d01ea38f400280e3238e3bec61588c71e1101b6798842b01ea38f2027cf370c46460c3118dd51e6201b48e38efb1c7a013c2158f27046e3f0407082cc80db119407d404f9c7a013c7988623118e245c7998421160e471c0a8404f9e62106c039801301ea3c5471e806d1e6612448e3829d1df63cd49f8809f0f8e013c79b429d9296124403980f51c7a0014071841b1e62471c77d8c2b1e121a34321842707ea1a1c24086de81f7119c8e78f3480db12444a58073000a0fd403680bda38e3bea036c94b1e62106c03980f5000a01b471e80131e2a038c61593f11e121f1c3e9848d090a3cf479a86531e7218ec05e842680db38f4071808b014a162c8e388311df61f1c61587971e1201b48ac91eb061e3c8432480b3017218bc07d829c892301cc79884911e6a119c79b4491800a11948e742798c0209e46fc448b93564f521c2c06101ea4922151c38505450986130826304ba3c6a130cf0104c23bd21c5c38b2a2111de4dd807b00fa25aa239c4751d6500e601c802088bb45641428389045e52ea1ecc3d9050910ee75b8eeb0d6a3ba21dad11b0d6a447207dc0fb005900861da8020852f487414b95450cd910663c087970c5e1f921c5c41904c60e2a20ccf7904c23e7a10bcc1d1fb507e67a781f91df900c610b8efd0062395a201c3dd057d0fde058818f04ca22a21f9c81d10950f1e3b8881d05ba36ba1acc3591215042e4a5810a8787075c22e437188ea1062048c1b101210c7e381831e80cb01945a44013800a004a05fc045017e0d6e0cb894b0d7909260f7835a802f005c124417383c205ca0e9c94b03a509e62cc93928193022c064409183820242112c50d06e1081e25f84bd134200145e441f197861ec425a8594804712f41fb401381ea4aec1e182791c620fcc32281f1159e0d3c173871f0d46089490682070176004c011952c84f30f1c00041f1850a16fc95d81f104f238c43f6890887e70fcc1e3835100010fce56781f11c6224fc3bf8285257609e413a83330e3e249c351920d004613521e3d45d2aae0a1413c83c70d4615221e1c5bf03e2555495d86c30d9a100400c4365a3060002175c94b07e909fe53a853b171109065bf85d118c908fe1e1913a842f00cc01b8e3e81d70c642618208814b471c78182411eae03ac7ae823f1e8e085c4d98e47085a029413f94f7093e3c4414780e3185509fe11f8f4701d610ec7ae424199ba03ac7ae8241238e) (ReplayFast.packedGroup 6 0x45a0a0ca6112860f22039c141072a090c0394141a5020ab455282fd0176314209cc0050ba604e205cc1df000a17d430680b3017201cc40c84ab02731744a1b80bb155901ce0028395072e298405d834900e6335205cc24118ca0e5440c40b3800a12f425988d101762a92029c023026a03d401580b301721ffc07d84b300a629f43068aa480a7008c05c84b3097a04d407a802b0ffe03ec02985f50e3e001c09e81df07264a34a7387c10b9a1d7c09c8a15173e2e745c7879910da24b45d0413980a61c7c00285830c1a195c42c8a5511a224b44368c60817304d407a802b01721ffc07d40b9827a008c003814903be222a059c71f000e00ac09e81350046077c07a81e1016602ec05c85d30282052466a815d0bea035c06d84a5296606cc204915b02720a120a4c3350686104c1a48149144105760ef871b29f233543e085f7102a317c5718a5482831c7c28686670ffe00040e58335118502e638f802b000e04d407a800514a20d2442f83df0a5a1404000811f0ffe0bac36d40b383c21c7c01581350046001405d80b1097a2e7446880b301aa183498980db017104e612482da817310240d9824922b60b6a059c005173a50e446840738ba650da011c005000e297c1a4813501ea04f401591c30f7a1dec01183df108e14047b4852d000201cc638811f07ea1ffc38f86db06a22f7413a880502fd01ce002889f0a32057462d4023800a2e8c0038a5f069204d409e802b00e631c40118f6923ea353c29b80bb18b5008e09e8007000a00ac09a8ba300e6297c1a494390046316c05d8d4f0a1a199c09c840f000a31c409a850d000e001452f80bb155600ac05c80b30cce00b41f3836b09920d14636413981ea13f4222814502820fbc059802c80e7001452f834901ea01cc5f881852872008c62d80bb0272140400083f506a104e60028a5f02720d2438e848b07ea51d20c2c00514be04e48e187bd10021f0438e81d707763da463491f509164aa41fd931318c6008c24b8c5b035e02ec0c28aaa80e719a40028a5f0692470c3de877b00e614047b4930107ea1ffc4939439081a2164303817f9abe07dc106823880e7001452f834923861f0440a87bd0f421c740bf802318b602ec5558393112a31b40ec805310b251d403981f718d20b7c13e82910f050766350892682ff18349898409044904d60028007026a297c5d18c47069214241ef91f5095a12e46318c5b0c1a06f4636853302bb02ec5554135800e077c09e8135066a0d0c20983491442291c260814914c20dec1b641498cd238cc4f285010e9a28ca09ac13d000e53e43e087bf104204d450a8a4702ba130430686150ba629440de828b01762974223869913c104d6003813d02fe2e6c09a86bf187104d6a7c87bb103e1f0440a860d03b231240a48c2f097a091444e83df0a5a14e46228501057e2a740bb836b24f204d4333871f05e9052630687b7037a0a2c622822f047602ec0a4422f8c1a0a2c22381bd188a08bc13f92a1140a2ffa13fc1bd017623da11dc75f0026487435180bb153a24b45e283a711bd07661ca8499262a30bc0de8c4482ff001ca7c87c1102a118a0aeca47095e295209ec00700562cc455e813d157a00145c3871b141a0f0c3e088150f7a20040eb834902ba2e2424c8b7901760e5c13f91f52396403ca1c892282bb00140ae8b870d7e2dfa0aec71f141a1834a1c9313201e2e0c1fd813b09c6197c3ff81ca827b00145c3871b141a0f0c3e0881508c62db208fc6870001001e154802b172e03540028c27177228ec5b1813d152a04bc9e88399000e0edc1d686a3023e30440bf9531097a1834a1c8c19124e24548ab8be91f8e0cec0ae417f800a309c38c86a30e3e0e6451d85d9184a05fc0e589270cce2fa448a926882ff05fc351871f000a309c2fa860b0c0e1f7c00c8c190a8221b4993801306ed047e0e68509098251a44088755023e2bea09ecb63177208ec05d8c19058e001461385d3097a28ec0ec8c23122a04ec1ab833f0dda04f2163c005184e2d8c06a80bb1832174c25e80f5147607640f0850d2872000460f83510bee051c70f81c902ee247211dc005184e1c6451d8c11098217fc408877b15f601f41a381f70475047e03e8347023d0aa60158a3b172e0b1c0028c2703b22d8c1548c1f2a6249f2154ca3b03b20b1c0028c2705520cac60c84bd0ba64b14a34413d827a4c4a195c60d000a309c51d953b07f60cac608843115f50cae306953b0516114c204832a8553183415480bb000a309c61485d11476076460c8361097a091440787e90516111c23d42a9800a309c61485d11476076454a88cf0a7a0aa460c81bd18490b1e0028c27147624540ec8509182250e41fa8c1f2a6230a42fb82c701762a5429d8b630ba2387a163c005184e17dc6148a3b03b2212460c418993ae26dc28c89728243299c57d8519164902964988189014a0b140904189858e21ca0a7c14f02a606221fbc94b07ed10fe4a59472874b252c1d2443d929622fa1c0c94b070110ce4a5856884ab252c12a442d9296129a19cc94b067105364a5814c82e3252c0b844079296101a04ac94b01290e764a5839c884f252c469409192960242136c94b04d910864a5893886bb252c1ae400f9296003a200c94b087d0fd64a589a882e7252c0b943e992961b421f2c94b12010f364a58880877f)) (q (ReplayFast.packedGroup 6 0x80c32387731d6a1d449c7405185de00d401b82b50b36022c31e81ed03ca1c0c2dc822b0b8601c42e08ebb0d0a03dc73d802900a20f54758858909b2027c10194011d69029615a82d305a20ae475e80351d1e05fc441801100e101a60bc94ba809705b40c582d6805f471c2cd810b02c6140403480af045a0c940a385dd000a012c052813711ea188c020802f0d0a0c2407c878513fe26345a08b39167a075407240f9800a06bc196402f8b3601a4057822d0652082c312862311ea042c19285dd009602940f787910d0a0c2407c802f167d042e05780050bba06c40dc830b000102be2ee8365015e190c034929d04fa0b82057d179238e01a447a859b02c6012c05280690bba06e40f78685030a4c4c13e822d01f604fc1928309015e00bc196810b098902be4ff8b45155e2cf40c3898d0efe4d9c11380af1675061e03b84b71d450616034929c8217061c0dd404b80d24a7413e859b045a0e142ee800122d2012c0c280fb0c86058c47a8109014a07bc9898045021600b423e80a9091e065413483f7073d0656a27832d06610616034859b045a051c1c285dd000216b42874163886e13b2052c59b00d208b4192929d056a177413e817f02c6011c052417f8b3607bc13641638b3601a4116813f056a4e02074c1db019a03a4959415b937611dc23889f0829303d4185411583960d8c15e40db856a036c16740dd85a6107205dc05b0027004c14240b7832228345c48997157a01dc21d4095814e0e2202dc97b26550126024805a812743e435990f6810f1e54377401586be4f3405389ad0af20614158942906ba005409f831d1109014e89b86b52271007e312861f0b4e00ac00288cb0e02021c2d68623066a0c8c0238685050a0cd400283231196072c35280950126007c1d780dd0afe02341b48115070e01940298325073a109c16780351bfa4c240a982ba80a715fc06e8501066a014c840918b09da4c2456d931315ae27a41fe8978812b072c00f8335012a171c421815a810f0cd400f80050c4a187c01588cb0b4e072c35280b7010e04542d683230d0a02ec192830700960c1205dc5ad066a001419185a7003e189430f802b1196072c35280b7022a0a943c685c510b602ea08ad0850e6202540e08388810f02dc00288cb0b4e187c312802b03961a9400f8335050a021c8428731012a21c2043c5ad066a02dc2d3861f0c4a00ac0e5801f010e055c03282850c4a54f402083bf03d2019a043c5ad000a0c8c46585a70d4a021c05dc3cb0a1d02de30f8005119600ac38085a7003e0cd405b80bb1266510408b40bb800a0cd42d68093004d02de00285ad08b6187c00288cb0e0218940e5811524a20ffa015c0050b5a024c30f86fb01f5007e00f8005119600ac17b866901b902c600288cb0c460e42015c3ab0c460c0200fc01f016e05fc19a85ab050a0a3c13580f5005600043ff867b01f60f34a4c93cb0162037200fc335051e02ec1d580f5000221d406e867b003e07c205dc0b702fe1c7c3eb87f102920fe446393cd02c502de05b80bb0bd102de2a3817f01761c7c36d88cb0fde0a3a058c195016e02c4132831c83e30e6c09f8186803f004400d801f0a39077e390817f24a50766971876483af1fbc17040e5896203920dec4d9249646e207cc00511960ebc07c93ec83673b843598ede80af015c21141af877207c20d2c58b232d066e053930a826746442c840cf819e04ca0c2c27704a5007600e82c282ff061436186d5011605fc2f187ed053d05fe0c286c30436061432b817f051202eca4c41858cae061407086c704350616142817f84d600ac2c140e18d0a1c7c07084690a8e487c35180a72336099c1ac800082e303d400040e18d0e05c40cb818f01c203d412b417182e24d8c34380e082e31a1c070817101ea05fc2a381a5071105fe07a919b01460e220b8c6870116195c9a093cd014e160c2b8869f08660e040008547233505760f9832e82931a8c9654141863e08b209ec19d07d504e625c8486826b0e540cd411787ca0eca06dc1710c9103560e781ec817316ec10d40b380be01741ad408f8b1a0f1a039c3110572087a029c25b01b9008e284850314b500664ab85b900325382009c26b000f001c015813d00462b2c0298b2500e60de41c6839306fa2b645338af30d46487c00988de80e727d40eb800516461c6c94587c1102a118c5838073162212f4255855f06ce2c5a039c005164627d40eb928b0f8220542318b070f7e208438d8073162e4ebc93340738176299ca1c929119922254590405393ea075c0028b230e361ac41ca836d0ba21f041568815162e126423180b3160d008e0298007005604f409a802303be1c6c0a0807307262034047828501671eec40f94392626102c06a8943022e4c54948890f14b9023e003802300e604f402981410f7e20843dd881f0f82205404792c114c231941a486be811f12cc1208c65011e1bac309407380a6001c09e8135004602e406d80b300e5036e5d28b9f072a179205cc053004604d409e800700560a140a081df0e3602e4039943901b612f409c80d482831c6c1e183cf14c1035698983fb094650e406a87bd0f82200440a855b02820e3c1ba8c5703c2061c22c92a9016e0a741328bec828302ec948814282731e4c05d811680e704e405c81df00e650e40a08395250253bc1498537037a) (ReplayFast.packedGroup 6 0x2fe20d952a816f001446587ef01f502d600288cb0fde086a057d3c9141902960f281eb1f0d028e311809580260a3a049c017025d00ae465802b05ed010e0778000800f3064003804316220d24528404388aa0f7c02191f4800f0a14135800712f501f60d98edc80f308d403c807d00f625b203cc98500f227d2048cbc712b100f6213930a802300f400891ae81171bc437a918301f5021604280af284901d6068822321e6119c872406b80d635fc2978b210026261425f915b0d422bec38e828f050a1c8430181df03960de404892b301960f92035c4650479012e06481a3112100b604990fa802f00b4348819d031e065c022867d0096065c0c78149005a1a44022811b066a005c09b81c102120b9c1a780bb00d611141ee82bf02c1005e33e8045032e063c0a4802d0d22067404581c9056e01d400b8197031e07240ce808b008a049c3d785fd051901d633e8d190b56166ca9c807504a20d440e180d30251012e147808b01ae0b3200bc35100ca005a016c691008a00b40988691005a012c002819d0116063c0cb80450cce10b404a81512265025605180948097067404581972602051c15b8150805b02d40cb8045009634f445a8005031e095c8e38691033a022c31185ad2a721a1c33e82f7005a02fc05280b6816b012c69e85ad2689012e002818f032e095c0228d190d220bec05a8623031e065c02585ad07e2003c201404b827a0ad400291c7033a022c0cf804501be04140a880a9014e012c16a8106820b00149c3810a816b049c0c78197008a34640ce808b033e02d40948151063e0412085c10b01761112085cb750f0a10ea082c6230176123c14b81050509033e067838b04663f02082c6030e49027e0cc809f000103e61a0856d10f903de25c820681af06c406b40f381ea4712077c5ad1405024631f809081d3079c17c40d78382053205fc41b0705027e07a8370811303d4031401b80ba017c00d80be80cf0aac1938114808703bc00280e9017a156429680f302ee03dc044953b127a0784021852d07e2001404f850f082e4dc403380f5070630ba04fc0d702e50226296855901d203bc07980f702ee0fc405e843f000a1bf430485292532022404f936f09a2143c03380f51d9e30ba04fc1e1017a035c21f840707d2027c0a640f782ee02f421f81e101ae00148ad811301ee4974a9d86f50c120a9c07c840707d2027e0a3809e81f31604aa388a1112103de278892b011103ce077800501e614e425c81b681e703bc002889881df03a405e852d11960abc30080ef0d421c8497c845701e6073c0d581ec81e71c8431186da81df03bc26181b481df272c29b84b9138d03a6077800501d212e42608c5a81df04e4074cc2f097e12f429789c3000a313a072c2171552098c96e40e181ea0312059c03d03364ecc059802c81bf4ff40be819081bb409c4b8910281ab170c2e38228817316a40f640af81ba0212052c2ff057d027e0d1819903260124052849d06fe0f942788213013d029602485e1013f02a4147828501de0e6c14d9441050101260028063023e0122033c17b08210126312800510f6012404f8247088e0de430f8001050a02bc03392430149019e24e828501520ce4140806708ba0c8427d83e502d20bd2057d31307ba30e407689bf01d23042052c001066a012443d849d09ea0f9408b8d47076e0d4c5c69345056a0b8c22884df09de050c05280af017231246088a9d22c2311205cc42f08564462057cee31dde1ff474a40a58286062409081ad00f63b7204fc005015231cc30f8001013e1bec114409f850a10f419c82f508be05e446d93128023006c00880f301ea507c126407185920b02036cb65000a263a016c08b0c42029c0c7819703e600b41eb82770409018603091ae80b34d6442740518b1a0b4c99a812a803307d419a810500320144311848d0002190c1d286850fc5014600c846503ea041411b80bb00da01c404f88c70836014402c409f81763ab475e82d31af101c60fa80ae80db08dc75d81f5020a02ec308806d1d7a0b4c05780a480db07d430f8625046e3aec00c8465020a02ec756803b0b36022c06a85b100da02bc038406d856a05fa00cc1f5020a08dc19a80bb00da0064028c2b900a23a3a00cc08b00323aec0fa80af1d5a133c3b987cf00761a1475b83a11d6500662cd862307b61a1400c821a80db08dc0fa8105066a02ec75e82d300da188c1ed949901f501b604f859b00ca07d475d806d0c2200140528373018d02967568eb308ea00ec0fa8059034e22f4a838e7a80db3aec04f8ead03ea01b420d80af08e60162036c1f50fae07140368405018d01b675d8ebd03ea0294182810d01be3ad405c806d1d71037e01d8de08173133c3b587d3052a136c758851108de206c2028e7a814b3aec75e803b268601b43168eb9021e3ad204fcebd1d5a07d401a830d014a027c75d8ead03ea3acc23a8d791782031ca8388bc814b166c31185af08363b6435883a50001027e0fa841b0bd6031c38795071d62037c18a8eaf179a3aca038c1f5023a0164308922a80a3166c045863d03da01440bf865d0e0616e411585c300e2038434280f71d5e0a8c8c780a51d6e3ad40df803480a3166c045863d03da014405c805105de00d415a859b013e3aea057c157018d027e2c48037011618f40f686850802086c75b80290d52))) (q (q (ReplayFast.packedGroup 6 0x2601980090d6a0052025c02d003614b4025803d238e00144cd8b670e3a211c2ae833506d203341868b81033e0202016c01b0a5a0de4940804b000a18441428b6700da1c5443d855d094603345b0401b807a00144658623003600b48d287910f0900b600d802d00e6001403b899a803700b401e862300360cd402686e3000a266c07387450f7e470c5b3404d80360cd4016800506f201344cd8b6701ce076c1f0404d807e0f8c8e3804d007a00144658623234a02d43c880891cae3b842f58e3e8037471c01f802d07c600f4002801b009a018c2b080c500ae2df41d58b3a80af0f8c311800500ae1094065401ba38e01cc016803d0c4600143718175168e2d9c1868a1306923a8c00d935c80c7471c01e803f07c601342b080050c46119424780a900c6023c04f930a809b188c00293a3069a05f2016c0050c4600f40168011015e01f2016c04d005901ce00291c7156a16b455b80b5158a1c5c0398977156a076c1e887c10e8e1e14073404b8c3e00f400288cb009616b405881d701120002025d1c70c4602d401e87210d6200144658611066a211c57b8ab50b521e44479803f00962244105806b281e47146a388ef1f7211941078f0680e70da419a803d003e02ac1cf82a080cf005c1cf40639af2395a02ac3bd00aa1dc42b683f280c30ad42b0808502ea0434033405f80be04d4138405f8fba059202cc6f309ce108202ac2630d6a034a029c3e3007a47da028c0f50165013642b8052807f02ec001401d863600743864009807a002201bce3f1dfa08cc786403392ca42aa00aca9b219d00267ee8ee1046e4342001c0a30006419401b91c71f664454019826321be0a0c1b782e1001205c49d940098012423c8e38fb3006e42e401e91170c9a3d0a004d1c70006419401e803700121a0488a80331f66098c86f8283007e42e48138231222e0b4c2c6835f002a4dac174910f00b23d0a01fc36f01161052019d115006e42e4001906500121a0401e9117006618bc316908f221e00fc35a805f21bd00fe323841f09b206f4356835f28f2237c0d44033807a445c8e38fb3006e42e4169803f04de07f401980c8807f000c83280a7006e42e48e38fb3007a445c35a86b321be444c0d193ab00a23b0a004c03701de0024013403781464454001906501aa00dc8e38fb3007a445c2c68405204e26cc761828700660154a85876b0ee21ddc40e828504d6013410e4037807a445c0019065238e3ecc16e82ed01063d0a004c00302ae4192001c00301464452001d1c71f6600dc03080091d86018c86f80f5007e42e416580d70b6a097c2c486b500e61e041278003012e080c3b8876f0f6a20941d194f50306119406040738d6a1ecc41183a329ea060c23280e0807f00247618061002e00fa031c21100c1002603080370b6a471c7d9825f0b12373401980b9217208dc0ff876b0ee61e0439e824f0012025c04c809d00c6437c0ce93a314ea038c061807e80c7471c7d9825f006e00cc2c480b9217208dc0ff876b0f02018c2da824b0bf21dc43da87970eee01846e682cb066e01cc847810d2172471c7d982cb0066162411b81ff0ee21ed401e911701421ad41d18183228501ce165824f01320034004824b0fca0a6403983130c66021c13940a1a172471c7d982cb06f200cc2c4823703fe1dc43da881d222e1ad41d18183014102e68e38fb3006601842da825f0b1201ac86f80b9056a0b9417d8203211e445c20c876a8173035c030806b21be005c02291c71f6600cc2da881705b21dac05c87e7211d01ae179809280c7471c7d9803300c216d412f8063046e42e401e9117238e3ecc03580d301b30ad4049406b8d621ad49b990de80c7471c7d9803300c200dc2da825f0b1207fc06c8fb50ed611943c0824f012e018c0028b2280c705f40d090df0d72444a030cf43006e16d48e38fb304be00f488b882b0ed61e040e8824a806f471c7d9825f06a600dc01e80f121720184035910f23264dac0318237019308c47619363204d018e18791c7061a3ecc88b8f4310561dc43d4876b0eee42e4169834b0f36032406f911101ea018c21c80dc811f110c044406ba38e3ecc88b8f43011e20aa030c04501e242e48e38fb300d608dc1188ec300c2409a050d0df008a445c8e38fb3025a0284889952f221d01ae8e38fb304be00f488b80f121720b4c30e876f104a00dc2da80fb05d2437c902806b025a444a07dd1c71f66097c01e911701e242e41698aae81e300dc9c48f43007a445c01b8353238e3ecc12f80f1221e464c1a7936a81e3471c7d9882b0ee2207416e85891b5d037e9b180c8806f00f48e38fb3211e037c7a1803704be162416282030ee220741aa90df06a6445c317884d2226068c1d986b104dd037e1aa821121bd035e01e9116818705640a7407780ee284a05cc25d0831017e1af841e809b15ac328403f807e01348d7405d802e450a01ec0df0d0e1a1400286230c4a187c46581cf01e202e406b8001018600f42e48739138a0a1201ec005086a123c9ae805f00ba00f2061c6850d0e000400280c281af035c078c0050d0e116a06fc6850d0e0d9206bc68705e1034e2c480f081a3098401a40cba29e3b7a064cec302a63d0a015c005005500be00f802e817f001446581d6816f057c02740698b3200141428069071102d6002841b017e02d405b80630161) (ReplayFast.packedGroup 5 0x2b2003c52d01763ab475980a31d7611d400c8e9b0d0e3af42c7803b07a607d4644800709063ac42d9801b0052029c141801f07da39943e387d10f9e1e5c3e987f70ea61dd4010803505ba213c0118e8f001600340928123039a00c409d86ff1d6a046432380590a361a3c0e5400d801a040c22781fb1d69002e75683d30b1e3af40fa8029014e007c732847500760fb43e3803505ba1f443ba884f00461d4c3e9877719123adc07e802d0ad618b4314862b050a09ac005812502460734018c03102ce026c0ec40318b66113c226816b092a0762005c00d001603fc22782210a2a1e8c18b402d88ea5572011c79702021b4c3178215175500862c783d30126020c15a8e8f029605bc0748eb4803711d4a24803501b235e2003c0bb1d5a028c7598ebb08ea001a00cc01b003202ec75682d302dd007e0ab8028803700f475e4015802e15d2008c13307d9002601182be800b02f4001c009000a471c001862301ca029c30f88cb0022060412c40118c4600248e3800301ca0354008400393660044004806b050a00f48e38623000a00c400d823f03f2005405d85dd0b3609ec00183c507ca351c062822d0e1a119418791970f8e1e5c36990472136097c7c340158c46007c0298014803f001402d8002802b0024008801b0c3e188c03591c703f200f411f83e3003e00541718254803f00248e38623083601a4a0a4015802a1b5a00dc0110c3e0dbc1144015a38e0044035872d014a00c431180050c221f1c3e88775002a006c1008037056603e400f802110f63b72010c79707a6007c7488e6d1daa18bc36985b3042a1da200fc23300e2400a00dcfdd1dfa01c47c340159fb644ec7838c128023004400491c70c4600f400d80e502ea0054028830d15b1005600a8026803700b400ac0150012471c311815701c9005600493630022471c31180050c22055c000832d0d0a187c312859b003e08fc0308d47018a0e7c1168465006207e41e080bb0d6202d400180391f8215b40888fda802300248e38623000a184401f801b007a187c3128033065a08fc025859b00c2004400f80151a8e03141cf822d08ca3ee40fc91850f9620941e086b1016a00842b6818c809700b400d40338036055c016c011004d006e3118009238e0394002801b0066009c00a826311ea3e5400f8d46803700248e3803d02ea188c072803f000a1844028819b1f72007c7ca90cf21a2015485540098c4600148e3803d00e6006c016804b009a015c0ba8009131a0c340cf80f280af013400d852d000a0cd4423898e809b006c296804b03ba4afc4098745005a01cc8e3862301ce01bc03d8009066a006c29685ad15ed)) (q (ReplayFast.packedGroup 4 0x6e40d881c1001e002c25280db00750016000861f0e46000c8e3802b000a00641d48017006e00e2002c0010d0e02ec1a7861f0cfa1c8c0018579087a003405e8005009a005c05b400d800210f406a80bb069e0ad400191c70056188c232806907b20f74010804b1292033c063400580060004343802b0c4600941d88007058600b4027801300e900060158623000216b42d38685002a19ec30f82e1003e471c00d802700ca00a405d830d0612241c2e28779000a50f40064029803e16b401e400d8056471c014839f0d0a214c1e082a1059e00fc1db800c804b086401284bb041100f62d380471406010c28087230c3e02fc0e5808d075e006c00382cf007a024201ac33d006900e601c8006809b16b413c402f87ca00a200ac06722f2009c33d839f008a166c0cb818f005e050415b831f02b9004e00980148097004c02f403f8026235201ec013118100ee00981ae8073004c03c4037802603aa01ac9a504a100ce00981d28063004c076402d8026056a014c0131a8d00960098318804726942304021802609c200fc9a50e01006e4d286a4803326943c640118026078a006c025000d002e102805c800f001c8e38e4e800f3acc05d8ead0076028c75d847500323a6c3438ebd000e3ae40d286b30f9a004440e8e7b0d363a3c041803505ba) (q (ReplayFast.packedGroup 3 0x1400182850c0600042ee8687238e055c006800f009e19240058b38801f00042cd862500460072005c0010d0e013c005400d802e0044019400b8c4600048e38191018e1a1c015809327ce1924068886302aa040499580f70aa20e2a002c005001a002c05d83dd0b32547c5c694bb028a00ba006c005000600c4005c2852626128c2cc80488013215400386b5001210ac214843a80130ed42178eca800f001c217842b21c100160008023000219f42d38723000600ac30f820b000a0d44005843d001a002402280170fce00d2006c4c722fd002600180010d0e471c5d8803b00120c0a005c01b0d0e471c4838d5f0666) (ReplayFast.packedGroup 2 0x12a26cc2d680010d22000c05d83dd000e00142cd80088007001c002859b00060026024885a8007001400180410061001e002800b000e483c3ab40078016000400285dd00061a1c8e3802b0c46180c006800f009e192499580072862215400481c68017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31558 : (runProg 6 (evenMask 217) (s31558,get4 s31558 0) p31558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,Z7322,(R u1 Z3 1)⟩,⟨Z888,(R (R Z4939 u76 76) u86 86),Z888,Z888⟩,⟨Z1787,Z5671,Z1787,Z1787⟩,⟨(R u127 Z2840 127),Z6624,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z163,(R (R Z4080 u76 76) u96 96),Z7567,Z163⟩,⟨Z1181,(R (R Z5108 u42 42) u106 106),Z1181,Z1181⟩,⟨Z1958,Z5978,Z1958,Z1958⟩,⟨(R u124 Z3109 124),Z6785,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,Z7728,(R u1 Z414 1)⟩,⟨Z1334,(R (R Z5267 u84 84) u96 96),Z1334,Z1334⟩,⟨Z2242,(R Z6206 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3256 127),Z7051,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,(R Z4775 u84 84),Z669,Z669⟩,⟨Z1504,(R Z5396 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2538 113),Z6432,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,Z7200,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3774,Z7351,(R u65 Z27 65)⟩,⟨Z943,(R (R (R Z4972 u42 42) u76 76) u106 106),Z943,Z943⟩,⟨Z1822,(R Z5729 u96 96),Z1822,Z1822⟩,⟨(R u116 Z2896 116),Z6672,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z218 u6 6),(R Z4126 u86 86),Z7629,(R Z218 u6 6)⟩,⟨Z1262,Z5156,Z1262,Z1262⟩,⟨(R Z2025 u104 104),Z6022,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3153 127),Z6821,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z480,(R Z4522 u96 96),Z7768,Z480⟩,⟨Z1375,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1375,Z1375⟩,⟨Z2339,Z6248,Z2339,Z2339⟩,⟨(R u127 Z3292 127),Z7096,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z716,Z4816,Z716,Z716⟩,⟨Z1522,(R (R Z5489 u42 42) u106 106),Z1522,Z1522⟩,⟨(R u113 Z2634 113),Z6472,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7239,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7390,(R u65 Z64 65)⟩,⟨Z1027,(R (R Z5011 u76 76) u96 96),Z1027,Z1027⟩,⟨(R u116 Z1860 116),Z5767,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2953 113),Z6743,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4216 u84 84),(R Z7653 u104 104),(R u70 Z295 70)⟩,⟨Z1294,(R (R Z5203 u84 84) u86 86),Z1294,Z1294⟩,⟨(R u48 Z2047 48),Z6132,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3203,Z6840,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),Z4590,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,(R Z5334 u86 86),Z1402,Z1402⟩,⟨Z2382,Z6286,Z2382,Z2382⟩,⟨Z3366,Z7127,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z751 79),Z4862,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5542,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z6516,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,Z7259,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,Z7442,(R u65 Z117 65)⟩,⟨Z1085,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1085,Z1085⟩,⟨Z1922,(R (R Z5818 u42 42) u106 106),Z1922,Z1922⟩,⟨(R u63 Z3037 63),Z6763,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4282 u86 86),Z7692,(R u79 Z346 79)⟩,⟨Z1314,(R Z5234 u84 84),Z1314,Z1314⟩,⟨Z2191,Z6170,Z2191,Z2191⟩,⟨Z3227,(R Z6868 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z590,Z4726,Z590,Z590⟩,⟨Z1479,(R (R Z5365 u86 86) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6342,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7175,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2779,Z6566,Z2779,Z2779⟩,⟨Z3661,Z7285,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z7333,(R u1 Z8 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z4943 u76 76) u86 86),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1797,(R (R Z5688 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u127 Z2849 127),(R Z6632 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z167,(R Z4088 u76 76),Z7584,Z167⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5128,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u70 Z1968 70),Z5985,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u124 Z3113 124),Z6791,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4450,Z7740,(R u65 Z434 65)⟩,⟨Z1338,(R Z5271 u84 84),Z1338,Z1338⟩,⟨(R u48 Z2260 48),Z6214,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3260 127),Z7057,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4781 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1509,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1509,Z1509⟩,⟨(R u49 Z2548 49),Z6444,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3527,Z7222,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,Z7357,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R (R Z4980 u76 76) u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1829,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1829,Z1829⟩,⟨(R u49 Z2914 49),Z6684,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4158,Z7635,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,(R (R Z5173 u42 42) u106 106),Z1274,Z1274⟩,⟨(R u48 Z2032 48),Z6104,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3164 127),Z6827,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,(R Z4534 u96 96),(R Z7798 u104 104),Z502⟩,⟨Z1387,(R Z5311 u84 84),Z1387,Z1387⟩,⟨Z2344,Z6256,Z2344,Z2344⟩,⟨Z3320,(R Z7111 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4823,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,(R Z5510 u96 96),Z1536,Z1536⟩,⟨(R u116 Z2679 116),Z6480,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3585,Z7244,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,Z7422,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1038,(R Z5015 u76 76),Z1038,Z1038⟩,⟨Z1873,(R (R Z5773 u42 42) u106 106),Z1873,Z1873⟩,⟨Z2961,Z6748,Z2961,Z2961⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R (R Z4226 u42 42) u84 84) u106 106),Z7665,(R (R u70 Z299 70) u86 86)⟩,⟨Z1298,(R Z5212 u84 84),Z1298,Z1298⟩,⟨Z2083,(R Z6142 u104 104),Z2083,Z2083⟩,⟨Z3212,Z6846,Z3212,Z3212⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4624 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R Z5340 u86 86),Z1411,Z1411⟩,⟨(R (R Z2395 u106 106) u112 112),Z6300,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3399,Z7144,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z755 79),Z4868,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1627 u24 24),Z5548,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),Z6536,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7265 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4024 u42 42) u106 106),Z7449,(R u65 Z128 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z5074 u86 86),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1926,(R (R Z5840 u42 42) u106 106),Z1926,Z1926⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6770,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4292 u86 86),(R Z7698 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1320,(R Z5238 u84 84),Z1320,Z1320⟩,⟨Z2219,Z6182,Z2219,Z2219⟩,⟨(R u63 Z3234 63),Z6876,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4740 u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R Z5373 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z6404,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z7179,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4923 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1735,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1735,Z1735⟩,⟨Z2793,Z6580,Z2793,Z2793⟩,⟨Z3672,Z7292,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7338,(R u65 Z19 65)⟩,⟨Z924,(R (R Z4949 u76 76) u86 86),Z924,Z924⟩,⟨Z1812,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1812,Z1812⟩,⟨Z2859,(R Z6646 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4096 u42 42) u76 76) u106 106),Z7592,(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R Z5138 u96 96),Z1235,Z1235⟩,⟨Z1977,Z5992,Z1977,Z1977⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z6811 u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4478,(R Z7749 u104 104),(R u65 Z446 65)⟩,⟨Z1343,(R (R (R Z5278 u42 42) u84 84) u106 106),Z1343,Z1343⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4789 u86 86),Z704,Z704⟩,⟨Z1513,(R (R Z5436 u42 42) u106 106),Z1513,Z1513⟩,⟨Z2594,Z6454,Z2594,Z2594⟩,⟨Z3540,Z7229,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7363 u104 104),(R u1 Z37 1)⟩,⟨Z972,(R Z4985 u76 76),Z972,Z972⟩,⟨(R Z1843 u52 52),Z5755,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2927 49),Z6698,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z275 70),Z4180,Z7641,(R u70 Z275 70)⟩,⟨Z1286,(R (R Z5195 u84 84) u86 86),Z1286,Z1286⟩,⟨Z2037,Z6112,Z2037,Z2037⟩,⟨Z3177,Z6831,Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4554,(R Z7818 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1392,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1392,Z1392⟩,⟨(R u48 Z2351 48),(R Z6266 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,Z7118,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4848,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1549 u96 96),(R (R Z5525 u42 42) u106 106),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2700,Z6492,Z2700,Z2700⟩,⟨Z3595,Z7249,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z7429,Z88⟩,⟨Z1064,(R (R (R Z5022 u42 42) u76 76) u106 106),Z1064,Z1064⟩,⟨Z1899,(R (R Z5789 u42 42) u106 106),Z1899,Z1899⟩,⟨(R (R Z2989 u42 42) u60 60),Z6754,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4242 u84 84),(R Z7672 u104 104),(R u79 Z328 79)⟩,⟨Z1302,(R (R Z5224 u84 84) u96 96),Z1302,Z1302⟩,⟨Z2121,Z6150,Z2121,Z2121⟩,⟨Z3219,Z6854,Z3219,Z3219⟩⟩,⟨⟨Z577,(R (R Z4650 u42 42) u106 106),Z577,Z577⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5351 u86 86),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2399 u106 106),Z6312,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3418,(R Z7157 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),Z4880,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),Z5553,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2768,Z6546,Z2768,Z2768⟩,⟨Z3641,Z7270,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4056 u76 76) u84 84),Z7459,Z149⟩,⟨(R Z1153 u24 24),(R Z5079 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1932,(R (R Z5851 u42 42) u106 106),Z1932,Z1932⟩,⟨(R u127 Z3062 127),Z6775,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4332,Z7708,(R u88 Z385 88)⟩,⟨Z1325,(R Z5248 u84 84),Z1325,Z1325⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨(R u127 Z3248 127),Z6883,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4757 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,(R Z5377 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z7186,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4928 u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5635 u42 42) u106 106),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R (R Z2804 u86 86) u114 114),Z6600,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,⟨Z3690,Z7298,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7343,(R u65 Z23 65)⟩,⟨Z935,(R (R Z4968 u76 76) u96 96),Z935,Z935⟩,⟨Z1817,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u52 52),Z6656,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4110 u76 76),(R Z7613 u104 104),(R u1 Z206 1)⟩,⟨Z1256,Z5148,Z1256,Z1256⟩,⟨(R Z2001 u47 47),Z6008,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z3128 63),Z6817,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4494,Z7759,(R u65 Z452 65)⟩,⟨Z1366,(R Z5287 u84 84),Z1366,Z1366⟩,⟨Z2326,Z6234,Z2326,Z2326⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7077,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4796 u86 86),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1517,Z5464,Z1517,Z1517⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6464,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3557,Z7234,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,Z7375,(R u1 Z44 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z5004 u76 76) u96 96),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1853,(R (R Z5761 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2943 113),Z6731,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z286 70),(R Z4198 u84 84),(R Z7645 u104 104),(R u70 Z286 70)⟩,⟨Z1290,(R (R Z5199 u84 84) u86 86),Z1290,Z1290⟩,⟨(R u48 Z2041 48),Z6124,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3197,Z6835,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4564 u42 42) u106 106),(R Z7829 u104 104),(R u15 Z518 15)⟩,⟨Z1396,(R Z5330 u86 86),Z1396,Z1396⟩,⟨(R u48 Z2363 48),Z6274,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R Z4858 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1553,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2727 113),(R Z6506 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7253,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3976 u76 76),Z7436,(R u1 Z100 1)⟩,⟨(R Z1074 u86 86),(R Z5033 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1912,(R (R Z5797 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u124 Z2995 124),Z6758,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4270 u86 86) u96 96),Z7683,(R u79 Z340 79)⟩,⟨Z1306,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1306,Z1306⟩,⟨(R Z2133 u106 106),Z6162,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3223,Z6862,Z3223,Z3223⟩⟩,⟨⟨Z582,(R (R Z4664 u42 42) u106 106),Z582,Z582⟩,⟨Z1465,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1465,Z1465⟩,⟨(R u48 Z2465 48),Z6328,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,Z7168,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4904 u76 76) u84 84),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5566 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2775,Z6554,Z2775,Z2775⟩,⟨Z3647,(R Z7274 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,(R Z4067 u76 76),(R Z7472 u104 104),Z159⟩,⟨(R u88 Z1159 88),(R Z5087 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1941,Z5964,Z1941,Z1941⟩,⟨(R u124 Z3101 124),Z6781,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4378 u96 96),(R Z7716 u104 104),(R u88 Z396 88)⟩,⟨Z1329,(R (R Z5260 u84 84) u96 96),Z1329,Z1329⟩,⟨Z2237,Z6198,Z2237,Z2237⟩,⟨(R u127 Z3252 127),Z7041,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4770 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R (R (R Z5383 u42 42) u86 86) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R Z6422 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,Z7192,Z3506,Z3506⟩⟩,⟨⟨Z877,(R (R Z4932 u76 76) u84 84),Z877,Z877⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R (R Z5656 u42 42) u96 96) u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u63 Z2815 63),Z6610,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7303,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R Z7325 u104 104),(R u1 Z4 1)⟩,⟨Z889,(R (R Z4940 u76 76) u86 86),Z889,Z889⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨(R u127 Z2841 127),Z6626,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z164,(R Z4082 u76 76),(R Z7571 u104 104),Z164⟩,⟨(R u88 Z1218 88),Z5110,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u70 Z1959 70),Z5980,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u124 Z3110 124),(R Z6786 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4426 u96 96),(R Z7734 u104 104),(R u1 Z415 1)⟩,⟨Z1335,(R Z5268 u84 84),Z1335,Z1335⟩,⟨(R u48 Z2247 48),(R Z6208 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3257 127),Z7052,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,(R Z4776 u84 84),Z671,Z671⟩,⟨Z1505,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1505,Z1505⟩,⟨(R (R u113 Z2540 113) u114 114),Z6434,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3521,Z7215,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,Z7353,(R u65 Z28 65)⟩,⟨Z960,(R Z4973 u76 76),Z960,Z960⟩,⟨Z1823,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1823,Z1823⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6674,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4138,Z7632,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1264,(R (R Z5158 u42 42) u106 106),Z1264,Z1264⟩,⟨(R Z2027 u104 104),Z6026,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3154 127),(R Z6822 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4524 u96 96),(R Z7777 u104 104),(R Z483 u42 42)⟩,⟨Z1376,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1376,Z1376⟩,⟨Z2341,Z6250,Z2341,Z2341⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7100 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u70 Z717 70),Z4817,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1525,(R (R Z5491 u42 42) u106 106),Z1525,Z1525⟩,⟨(R u113 Z2635 113),Z6474,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,Z7240,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7391,(R u65 Z65 65)⟩,⟨Z1031,(R Z5012 u76 76),Z1031,Z1031⟩,⟨(R u116 Z1864 116),(R (R Z5768 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2955 113),Z6744,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4218 u84 84),Z7655,(R (R u70 Z296 70) u86 86)⟩,⟨Z1295,(R (R Z5205 u84 84) u86 86),Z1295,Z1295⟩,⟨(R u48 Z2048 48),Z6136,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3208,(R Z6841 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4594 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1405,(R Z5335 u86 86),Z1405,Z1405⟩,⟨Z2383,Z6290,Z2383,Z2383⟩,⟨Z3392,(R Z7130 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),Z4863,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5543,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),Z6520,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,Z7260,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,Z7444,(R u65 Z118 65)⟩,⟨Z1094,(R Z5050 u76 76),Z1094,Z1094⟩,⟨Z1923,(R (R Z5820 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6764,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z353,(R Z4284 u86 86),Z7693,Z353⟩,⟨Z1315,(R Z5235 u84 84),Z1315,Z1315⟩,⟨(R Z2214 u47 47),Z6172,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3228,Z6870,Z3228,Z3228⟩⟩,⟨⟨Z591,(R (R Z4734 u76 76) u84 84),Z591,Z591⟩,⟨Z1480,(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6346,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,Z7176,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4916 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1712,(R (R Z5591 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2781,Z6568,Z2781,Z2781⟩,⟨Z3663,Z7286,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,Z7335,(R u1 Z9 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z4944 u76 76) u86 86),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1798,(R (R Z5692 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u127 Z2850 127),(R Z6634 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4090 u76 76),Z7586,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5129,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u70 Z1969 70),Z5986,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6792,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4460,(R Z7741 u104 104),(R u65 Z437 65)⟩,⟨Z1339,(R Z5274 u84 84),Z1339,Z1339⟩,⟨(R (R Z2266 u42 42) u60 60),Z6216,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,(R Z4783 u84 84),Z694,Z694⟩,⟨Z1510,Z5418,Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6446,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3528,Z7226,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7358,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4981 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,(R Z5751 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2917 49),Z6686,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4162 u42 42) u106 106),(R Z7636 u104 104),(R u65 Z232 65)⟩,⟨Z1282,(R (R Z5175 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2033,Z6106,Z2033,Z2033⟩,⟨(R u127 Z3165 127),Z6828,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4542 u96 96),(R Z7799 u104 104),(R Z506 u76 76)⟩,⟨Z1388,(R Z5314 u86 86),Z1388,Z1388⟩,⟨Z2345,Z6258,Z2345,Z2345⟩,⟨Z3324,Z7113,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4831 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1545,(R (R Z5514 u42 42) u106 106),Z1545,Z1545⟩,⟨(R u124 (R u116 Z2681 116) 124),Z6486,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3589,Z7246,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,Z7423,(R u65 Z69 65)⟩,⟨Z1045,(R Z5018 u76 76),Z1045,Z1045⟩,⟨Z1885,Z5776,Z1885,Z1885⟩,⟨Z2965,Z6749,Z2965,Z2965⟩⟩,⟨⟨Z300,(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z7668 u104 104),Z300⟩,⟨Z1299,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1299,Z1299⟩,⟨Z2102,(R Z6144 u104 104),Z2102,Z2102⟩,⟨Z3213,Z6847,Z3213,Z3213⟩⟩,⟨⟨Z568,Z4630,Z568,Z568⟩,⟨(R Z1418 u60 60),(R (R Z5341 u86 86) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6302,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4869 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),Z5550,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,Z6540,Z2750,Z2750⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,Z7451,(R u65 Z129 65)⟩,⟨Z1129,(R Z5075 u86 86),Z1129,Z1129⟩,⟨Z1927,(R (R Z5842 u42 42) u106 106),Z1927,Z1927⟩,⟨(R u127 Z3056 127),Z6771,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4294 u86 86),Z7700,(R Z378 u24 24)⟩,⟨Z1321,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1321,Z1321⟩,⟨Z2223,Z6184,Z2223,Z2223⟩,⟨(R u63 Z3238 63),Z6877,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4742 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R Z5374 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z6406,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z7181 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4924 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1736 u42 42),(R Z5607 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2800 u114 114),Z6584,(R Z2800 u114 114),(R Z2800 u114 114)⟩,⟨Z3680,Z7295,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7339,(R u65 Z20 65)⟩,⟨Z925,(R (R Z4951 u76 76) u86 86),Z925,Z925⟩,⟨Z1813,(R Z5711 u96 96),Z1813,Z1813⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6648 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4098 u76 76),Z7596,(R (R Z192 u76 76) u84 84)⟩,⟨Z1236,(R Z5139 u96 96),Z1236,Z1236⟩,⟨Z1978,Z5996,Z1978,Z1978⟩,⟨(R u124 Z3120 124),Z6813,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4482,(R Z7750 u104 104),(R u65 Z447 65)⟩,⟨Z1345,(R Z5282 u84 84),Z1345,Z1345⟩,⟨Z2300,Z6228,Z2300,Z2300⟩,⟨(R u63 Z3266 63),Z7070,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4790 u86 86),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1514,Z5438,Z1514,Z1514⟩,⟨(R u49 Z2610 49),Z6456,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,Z7230,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,Z7368,(R u1 Z38 1)⟩,⟨Z973,(R (R (R Z4995 u42 42) u76 76) u106 106),Z973,Z973⟩,⟨(R u116 Z1847 116),Z5756,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2930 49),Z6700,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z277 70),Z4186,Z7642,(R u70 Z277 70)⟩,⟨Z1287,(R (R Z5196 u84 84) u86 86),Z1287,Z1287⟩,⟨(R u48 Z2038 48),Z6118,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3194,(R Z6832 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z510 u106 106),Z4556,(R Z7823 u104 104),(R Z510 u106 106)⟩,⟨Z1393,(R Z5327 u86 86),Z1393,Z1393⟩,⟨(R u48 Z2352 48),(R Z6268 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,Z7119,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R Z4849 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5531,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2706 49),Z6494,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3598,(R Z7250 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7432,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),(R Z5023 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1900,Z5793,Z1900,Z1900⟩,⟨(R Z2990 u42 42),Z6755,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4250 u84 84),Z7678,(R u79 Z331 79)⟩,⟨Z1303,(R Z5225 u84 84),Z1303,Z1303⟩,⟨Z2122,Z6152,Z2122,Z2122⟩,⟨Z3220,Z6855,Z3220,Z3220⟩⟩,⟨⟨Z579,(R (R Z4652 u42 42) u106 106),Z579,Z579⟩,⟨Z1447,(R (R Z5352 u86 86) u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6314,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3420,Z7162,Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4882,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5559 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2769,Z6548,Z2769,Z2769⟩,⟨Z3642,Z7271,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4058 u76 76) u86 86),Z7466,Z152⟩,⟨(R Z1154 u24 24),(R Z5080 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1935,Z5958,Z1935,Z1935⟩,⟨(R u127 Z3063 127),Z6777,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4342 u42 42) u106 106),Z7710,(R u70 Z390 70)⟩,⟨Z1326,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1326,Z1326⟩,⟨Z2231,Z6192,Z2231,Z2231⟩,⟨(R u127 Z3249 127),Z7037,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4761 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R Z5379 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6416,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z7187,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4929 u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1760 u106 106),(R (R Z5637 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2805 u86 86) u114 114),(R Z6602 u104 104),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3691,Z7299,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7346 u104 104),(R u65 Z24 65)⟩,⟨Z938,(R Z4969 u76 76),Z938,Z938⟩,⟨Z1818,(R Z5722 u96 96),Z1818,Z1818⟩,⟨(R (R Z2885 u24 24) u52 52),Z6660,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4112 u76 76),(R Z7616 u104 104),(R u1 Z207 1)⟩,⟨Z1257,Z5149,Z1257,Z1257⟩,⟨(R Z2002 u47 47),Z6010,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3140 63),Z6818,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4502,Z7761,Z459⟩,⟨Z1369,(R Z5289 u84 84),Z1369,Z1369⟩,⟨Z2327,Z6242,Z2327,Z2327⟩,⟨(R u63 Z3273 63),Z7080,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4798 u86 86),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1518,(R (R Z5466 u42 42) u106 106),Z1518,Z1518⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6466 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3559,Z7236,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7378 u104 104),(R u1 Z45 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u116 Z1854 116),Z5762,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2946 113),Z6733,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4206 u84 84),Z7647,(R u70 Z288 70)⟩,⟨Z1291,(R (R Z5200 u84 84) u86 86),Z1291,Z1291⟩,⟨Z2043,Z6126,Z2043,Z2043⟩,⟨Z3199,Z6837,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),Z4568,(R Z7832 u104 104),(R u15 Z519 15)⟩,⟨Z1397,(R Z5331 u86 86),Z1397,Z1397⟩,⟨(R u48 Z2364 48),Z6276,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3355,Z7123,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z748 79),Z4859,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5536 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R Z6508 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z7255,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u84 84),(R Z7437 u104 104),(R u1 Z104 1)⟩,⟨Z1075,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1075,Z1075⟩,⟨Z1918,(R (R Z5799 u42 42) u106 106),Z1918,Z1918⟩,⟨(R u124 Z3004 124),Z6759,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4274 u86 86),Z7688,(R u79 Z341 79)⟩,⟨Z1307,(R Z5229 u84 84),Z1307,Z1307⟩,⟨(R Z2134 u106 106),Z6164,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3224,(R Z6864 u104 104),Z3224,Z3224⟩⟩,⟨⟨Z585,Z4684,Z585,Z585⟩,⟨Z1470,(R Z5362 u86 86),Z1470,Z1470⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6330,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3451,Z7169,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4905 u76 76) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5567 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2776,Z6556,Z2776,Z2776⟩,⟨Z3649,(R Z7276 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,(R Z4070 u76 76),(R Z7473 u104 104),Z160⟩,⟨(R u88 Z1161 88),Z5089,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1948 u6 6),Z5966,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6782,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z406,Z4390,(R Z7717 u104 104),Z406⟩,⟨Z1330,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨(R u127 Z3253 127),Z7042,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4771 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R Z5387 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2535 113),(R Z6424 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3510,(R Z7195 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z885,(R (R Z4934 u76 76) u84 84),Z885,Z885⟩,⟨Z1765,(R Z5662 u96 96),Z1765,Z1765⟩,⟨(R u63 Z2826 63),Z6612,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,Z7305,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7331,(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1789,(R (R Z5680 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u127 Z2846 127),Z6628,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z165,(R Z4084 u76 76),Z7573,Z165⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5114,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u70 Z1960 70),Z5982,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6788,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4430,Z7736,(R u1 Z420 1)⟩,⟨Z1336,(R Z5269 u84 84),Z1336,Z1336⟩,⟨(R u48 Z2249 48),Z6210,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3258 127),Z7053,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z678,(R (R (R Z4777 u42 42) u84 84) u106 106),Z678,Z678⟩,⟨Z1507,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6436,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3522,Z7216,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7354,(R u65 Z29 65)⟩,⟨Z961,(R Z4976 u76 76),Z961,Z961⟩,⟨Z1825,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1825,Z1825⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6676,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4142,Z7633,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1265,(R (R Z5165 u42 42) u106 106),Z1265,Z1265⟩,⟨(R Z2028 u104 104),Z6028,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3162 127),Z6824,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4526 u42 42) u96 96) u106 106),(R Z7780 u104 104),(R Z484 u42 42)⟩,⟨Z1381,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1381,Z1381⟩,⟨Z2342,Z6252,Z2342,Z2342⟩,⟨Z3317,Z7106,Z3317,Z3317⟩⟩,⟨⟨Z720,Z4818,Z720,Z720⟩,⟨Z1532,(R (R Z5493 u42 42) u106 106),Z1532,Z1532⟩,⟨(R u113 Z2636 113),Z6476,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7241 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,Z7412,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1032,(R Z5013 u76 76),Z1032,Z1032⟩,⟨(R Z1866 u104 104),(R (R Z5769 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2956 113),Z6746,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4222 u84 84),(R Z7660 u104 104),(R (R u70 Z297 70) u86 86)⟩,⟨Z1296,(R (R Z5207 u84 84) u86 86),Z1296,Z1296⟩,⟨(R u48 Z2050 48),Z6138,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3209,Z6843,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4610,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1406,(R Z5337 u86 86),Z1406,Z1406⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨Z3395,Z7132,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),Z4865,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5544 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),Z6526,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,Z7263,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R Z7446 u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5057 u84 84) u86 86),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1924,(R (R Z5822 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6768,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z375 u6 6),(R (R (R Z4286 u42 42) u86 86) u106 106),Z7695,(R Z375 u6 6)⟩,⟨Z1317,(R (R Z5236 u84 84) u96 96),Z1317,Z1317⟩,⟨Z2217,Z6174,Z2217,Z2217⟩,⟨Z3229,Z6872,Z3229,Z3229⟩⟩,⟨⟨Z618,(R (R Z4735 u76 76) u86 86),Z618,Z618⟩,⟨Z1482,(R (R Z5370 u86 86) u96 96),Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6348,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,Z7177,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1733 u42 42),(R Z5598 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2782,Z6572,Z2782,Z2782⟩,⟨Z3665,Z7288,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7336 u104 104),(R u1 Z12 1)⟩,⟨Z917,(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),Z917,Z917⟩,⟨Z1799,(R Z5708 u96 96),Z1799,Z1799⟩,⟨(R u127 Z2852 127),(R Z6636 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4092 u76 76),Z7587,(R Z189 u76 76)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5131 u42 42) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u70 Z1970 70),Z5988,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6806,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4466,Z7746,(R u65 Z440 65)⟩,⟨Z1340,(R Z5276 u84 84),Z1340,Z1340⟩,⟨(R u124 Z2276 124),Z6218,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3262 127),(R Z7061 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4785 u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1511,Z5419,Z1511,Z1511⟩,⟨(R u49 Z2550 49),Z6448,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z7227,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,Z7360,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z4982 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,Z5753,Z1833,Z1833⟩,⟨(R u49 Z2920 49),Z6688,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4170,Z7638,(R u65 Z237 65)⟩,⟨Z1283,(R (R Z5177 u42 42) u106 106),Z1283,Z1283⟩,⟨(R u48 Z2035 48),Z6108,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3166 127),Z6829,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4544 u96 96),(R Z7801 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1389,(R Z5315 u86 86),Z1389,Z1389⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R Z4838 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5515,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u124 (R u116 Z2690 116) 124),Z6488,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3591,Z7247,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7424,(R u65 Z70 65)⟩,⟨Z1046,(R Z5020 u76 76),Z1046,Z1046⟩,⟨Z1894,Z5778,Z1894,Z1894⟩,⟨(R Z2987 u60 60),Z6752,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4232 u84 84),(R Z7669 u104 104),(R u15 Z309 15)⟩,⟨Z1300,(R Z5222 u84 84),Z1300,Z1300⟩,⟨(R Z2107 u42 42),Z6146,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3214,(R Z6849 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z569,Z4638,Z569,Z569⟩,⟨(R Z1420 u60 60),(R Z5342 u86 86),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6306,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3413,(R Z7153 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z759 15),Z4873,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,Z5551,Z1629,Z1629⟩,⟨Z2753,(R Z6541 u104 104),Z2753,Z2753⟩,⟨Z3637,Z7267,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4050 u76 76),Z7452,(R u65 Z130 65)⟩,⟨Z1141,(R (R Z5077 u86 86) u96 96),Z1141,Z1141⟩,⟨Z1929,(R (R Z5844 u42 42) u106 106),Z1929,Z1929⟩,⟨(R u127 Z3057 127),(R Z6772 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R Z4302 u86 86),Z7703,(R (R Z379 u6 6) u24 24)⟩,⟨Z1323,(R Z5244 u84 84),Z1323,Z1323⟩,⟨Z2224,Z6186,Z2224,Z2224⟩,⟨(R u63 Z3241 63),Z6879,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1492,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z6408,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,Z7183,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1737 u42 42),(R (R Z5618 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2801 u86 86) u114 114),Z6588,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3682,Z7296,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7341,(R u65 Z21 65)⟩,⟨Z926,(R (R (R Z4959 u42 42) u76 76) u106 106),Z926,Z926⟩,⟨Z1814,(R Z5716 u96 96),Z1814,Z1814⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6652 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4100 u76 76),Z7604,(R (R Z193 u76 76) u84 84)⟩,⟨Z1247,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1247,Z1247⟩,⟨Z1981,(R Z6004 u104 104),Z1981,Z1981⟩,⟨Z3124,Z6814,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4486 u42 42) u106 106),(R Z7752 u104 104),(R u65 Z449 65)⟩,⟨Z1356,(R Z5284 u84 84),Z1356,Z1356⟩,⟨(R Z2318 u47 47),Z6230,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7071,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4791 u86 86),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1515,(R (R Z5447 u42 42) u106 106),Z1515,Z1515⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6460,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3543,(R Z7231 u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7370 u104 104),(R u1 Z39 1)⟩,⟨Z978,(R (R Z5002 u76 76) u96 96),Z978,Z978⟩,⟨Z1848,Z5758,Z1848,Z1848⟩,⟨(R u49 Z2932 49),Z6710,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4190 u84 84) u86 86),Z7643,(R u70 Z282 70)⟩,⟨Z1288,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1288,Z1288⟩,⟨(R u48 Z2039 48),Z6120,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4558,(R Z7825 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1394,(R Z5328 u86 86),Z1394,Z1394⟩,⟨Z2358,Z6270,Z2358,Z2358⟩,⟨Z3351,Z7120,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),(R Z4851 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1551 u86 86),(R Z5532 u96 96),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2707 49),Z6496,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3602,Z7251,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,Z7434,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5029 u42 42) u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1905,Z5795,Z1905,Z1905⟩,⟨(R (R Z2991 u42 42) u60 60),Z6756,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4262 u86 86),Z7680,(R u79 Z334 79)⟩,⟨Z1304,(R Z5226 u84 84),Z1304,Z1304⟩,⟨(R Z2130 u106 106),Z6154,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3221,(R Z6856 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z580,(R (R Z4654 u42 42) u106 106),Z580,Z580⟩,⟨Z1452,(R Z5353 u86 86),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6318,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,Z7165,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4884 u42 42) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5563,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,Z6550,Z2773,Z2773⟩,⟨Z3644,(R Z7272 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4060 u76 76) u86 86),(R Z7469 u104 104),Z155⟩,⟨(R u88 Z1156 88),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1936,Z5960,Z1936,Z1936⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6778,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4343 u42 42) u106 106),(R Z7713 u104 104),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1327,(R (R Z5258 u84 84) u96 96),Z1327,Z1327⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u127 Z3250 127),Z7038,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5381 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6418,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7190,Z3496,Z3496⟩⟩,⟨⟨Z864,(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),Z864,Z864⟩,⟨(R Z1761 u114 114),(R Z5653 u96 96),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2806,(R Z6604 u104 104),Z2806,Z2806⟩,⟨Z3696,(R Z7300 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,Z7348,(R u65 Z25 65)⟩,⟨Z940,(R Z4970 u76 76),Z940,Z940⟩,⟨Z1819,(R Z5724 u96 96),Z1819,Z1819⟩,⟨(R u116 Z2886 116),Z6668,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4118 u76 76),(R Z7617 u104 104),(R u1 Z211 1)⟩,⟨Z1259,(R (R Z5150 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2016,Z6012,Z2016,Z2016⟩,⟨(R u127 Z3151 127),Z6819,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z462,Z4510,Z7762,Z462⟩,⟨Z1370,(R Z5291 u84 84),Z1370,Z1370⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7081,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4813,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1519,(R (R Z5474 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2632 113),(R Z6468 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,Z7237,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3848,(R Z7381 u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1023,(R (R Z5006 u76 76) u96 96),Z1023,Z1023⟩,⟨(R u116 Z1858 116),Z5763,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2947 113),Z6737,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4210 u84 84) u96 96),Z7648,(R u70 Z291 70)⟩,⟨Z1292,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z1292,Z1292⟩,⟨(R u48 Z2044 48),Z6128,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3200,Z6838,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),Z4578,Z7844,(R u15 Z531 15)⟩,⟨Z1399,(R Z5332 u86 86),Z1399,Z1399⟩,⟨Z2368,Z6278,Z2368,Z2368⟩,⟨Z3357,Z7124,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4860,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5539 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),Z6512,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,Z7256,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3984 u84 84),Z7439,(R u65 Z115 65)⟩,⟨Z1081,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1081,Z1081⟩,⟨Z1919,(R (R Z5801 u42 42) u106 106),Z1919,Z1919⟩,⟨(R (R Z3016 u106 106) u114 114),Z6760,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4276 u86 86),Z7689,(R u79 Z343 79)⟩,⟨Z1308,(R Z5230 u84 84),Z1308,Z1308⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨Z3225,(R Z6865 u104 104),Z3225,Z3225⟩⟩,⟨⟨Z588,Z4698,Z588,Z588⟩,⟨Z1471,(R (R Z5363 u86 86) u96 96),Z1471,Z1471⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6332,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3452,Z7172,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4907 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5569 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2777,Z6562,Z2777,Z2777⟩,⟨Z3651,(R Z7277 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,(R Z4074 u76 76),Z7481,Z161⟩,⟨(R u88 Z1162 88),(R (R Z5095 u42 42) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1955,Z5968,Z1955,Z1955⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6783,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4394 u42 42) u106 106),Z7725,(R u1 Z408 1)⟩,⟨Z1332,(R (R Z5262 u84 84) u96 96),Z1332,Z1332⟩,⟨Z2240,Z6202,Z2240,Z2240⟩,⟨(R u127 Z3254 127),(R Z7046 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4773 u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,(R Z5389 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2536 113),Z6428,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3512,Z7197,Z3512,Z3512⟩⟩,⟨⟨Z886,(R (R Z4936 u76 76) u84 84),Z886,Z886⟩,⟨Z1770,Z5663,Z1770,Z1770⟩,⟨(R u127 Z2834 127),Z6616,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,Z7320,Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7332,(R u1 Z6 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z4942 u76 76) u86 86),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1796,(R (R Z5687 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u127 Z2847 127),(R Z6630 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z166,(R Z4086 u76 76),Z7577,Z166⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5127 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1967,Z5984,Z1967,Z1967⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6789,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4432,Z7739,(R u1 Z426 1)⟩,⟨Z1337,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1337,Z1337⟩,⟨Z2251,Z6212,Z2251,Z2251⟩,⟨(R u127 Z3259 127),Z7056,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,(R Z4778 u84 84),Z690,Z690⟩,⟨Z1508,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6442,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,(R Z7220 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7355 u104 104),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z4978 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R (R (R Z5735 u42 42) u96 96) u106 106),Z1827,Z1827⟩,⟨Z2912,Z6682,Z2912,Z2912⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4146 u96 96),Z7634,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1273,(R (R Z5172 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2029,Z6102,Z2029,Z2029⟩,⟨(R u127 Z3163 127),Z6825,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,(R (R (R Z4528 u42 42) u96 96) u106 106),Z7789,Z491⟩,⟨Z1382,(R Z5302 u84 84),Z1382,Z1382⟩,⟨Z2343,Z6254,Z2343,Z2343⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4819 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1533,Z5509,Z1533,Z1533⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6478,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3577,Z7243,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R Z7416 u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,(R (R (R Z5014 u42 42) u76 76) u106 106),Z1037,Z1037⟩,⟨Z1871,(R (R Z5771 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z6747,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4224 u84 84),Z7662,(R (R u70 Z298 70) u86 86)⟩,⟨Z1297,(R (R Z5211 u84 84) u96 96),Z1297,Z1297⟩,⟨Z2053,Z6140,Z2053,Z2053⟩,⟨Z3210,Z6844,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4622 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1408,(R Z5339 u86 86),Z1408,Z1408⟩,⟨Z2394,Z6298,Z2394,Z2394⟩,⟨Z3397,Z7136,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),Z4867,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5546,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z7264,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4022 u42 42) u106 106),Z7448,(R u65 Z127 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R (R Z5066 u42 42) u84 84) u106 106),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1925,(R (R Z5838 u42 42) u106 106),Z1925,Z1925⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6769,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4290 u86 86),Z7697,(R (R Z376 u6 6) u24 24)⟩,⟨Z1318,(R Z5237 u84 84),Z1318,Z1318⟩,⟨Z2218,Z6176,Z2218,Z2218⟩,⟨(R u63 Z3232 63),Z6874,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4737 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1483,(R (R Z5372 u86 86) u96 96),Z1483,Z1483⟩,⟨(R u49 Z2512 49),Z6402,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3464,Z7178,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1734 u42 42),(R Z5599 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2787,(R Z6576 u104 104),Z2787,Z2787⟩,⟨Z3668,Z7289,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z7337,(R u1 Z18 1)⟩,⟨Z922,(R (R Z4946 u76 76) u86 86),Z922,Z922⟩,⟨Z1800,(R Z5709 u96 96),Z1800,Z1800⟩,⟨Z2855,(R Z6640 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4094 u42 42) u76 76) u106 106),(R Z7590 u104 104),(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5137,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z1971 u104 104),Z5990,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3116 124),Z6807,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4470 u96 96),(R Z7748 u104 104),(R u65 Z441 65)⟩,⟨Z1341,(R Z5277 u84 84),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6220,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3263 127),Z7066,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4788 u86 86) u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1512,(R (R Z5424 u42 42) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2551 49),Z6452,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z7228,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7361,Z35⟩,⟨Z969,(R (R (R Z4984 u42 42) u76 76) u106 106),Z969,Z969⟩,⟨Z1836,(R (R Z5754 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u49 Z2921 49),Z6696,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4178,Z7639,(R u65 Z239 65)⟩,⟨Z1285,(R (R Z5194 u84 84) u86 86),Z1285,Z1285⟩,⟨Z2036,Z6110,Z2036,Z2036⟩,⟨Z3175,Z6830,Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4550 u96 96),Z7810,(R (R Z508 u76 76) u106 106)⟩,⟨Z1390,(R Z5317 u86 86),Z1390,Z1390⟩,⟨(R u48 Z2350 48),Z6264,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7117,Z3326,Z3326⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4842 u42 42) u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5521 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),Z6490,(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩,⟨Z3594,Z7248,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7427 u104 104),(R u65 Z71 65)⟩,⟨Z1048,(R Z5021 u76 76),Z1048,Z1048⟩,⟨Z1896,Z5780,Z1896,Z1896⟩,⟨(R (R Z2988 u42 42) u60 60),Z6753,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4234 u84 84),(R Z7671 u104 104),(R u15 Z320 15)⟩,⟨Z1301,(R Z5223 u84 84),Z1301,Z1301⟩,⟨(R Z2108 u42 42),Z6148,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3218,Z6851,Z3218,Z3218⟩⟩,⟨⟨Z573,Z4646,Z573,Z573⟩,⟨(R u124 Z1424 124),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2398 u112 112),Z6310,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3417,(R Z7156 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z4878,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),(R (R Z5552 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2767,(R Z6544 u104 104),Z2767,Z2767⟩,⟨Z3639,Z7268,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4054 u76 76) u84 84),(R Z7454 u104 104),Z141⟩,⟨Z1142,(R Z5078 u86 86),Z1142,Z1142⟩,⟨Z1930,(R (R Z5846 u42 42) u106 106),Z1930,Z1930⟩,⟨(R u127 Z3061 127),Z6774,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4310 u86 86),(R Z7705 u104 104),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1324,(R Z5246 u84 84),Z1324,Z1324⟩,⟨Z2229,Z6188,Z2229,Z2229⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6880,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4756,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R Z5376 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z7184,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4927 u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1751,(R (R Z5632 u42 42) u106 106),Z1751,Z1751⟩,⟨(R (R Z2802 u86 86) u114 114),Z6596,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,⟨Z3686,Z7297,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7342,(R u65 Z22 65)⟩,⟨Z934,(R Z4966 u76 76),Z934,Z934⟩,⟨Z1815,(R Z5717 u96 96),Z1815,Z1815⟩,⟨(R Z2883 u24 24),Z6654,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z194,(R Z4102 u76 76),Z7611,Z194⟩,⟨Z1248,(R Z5147 u96 96),Z1248,Z1248⟩,⟨Z1984,Z6006,Z1984,Z1984⟩,⟨(R u63 Z3127 63),Z6816,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4490,(R Z7753 u104 104),(R u65 Z450 65)⟩,⟨Z1364,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1364,Z1364⟩,⟨(R Z2319 u47 47),Z6232,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3268 63),(R Z7075 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1516,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1516,Z1516⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6462,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3553,Z7233,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,Z7372,(R u1 Z43 1)⟩,⟨Z984,(R (R Z5003 u76 76) u96 96),Z984,Z984⟩,⟨(R u116 Z1852 116),Z5760,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4192 u84 84) u86 86),Z7644,(R u70 Z284 70)⟩,⟨Z1289,(R (R Z5198 u84 84) u86 86),Z1289,Z1289⟩,⟨Z2040,Z6122,Z2040,Z2040⟩,⟨Z3196,Z6834,Z3196,Z3196⟩⟩,⟨⟨Z512,Z4560,(R Z7828 u104 104),Z512⟩,⟨Z1395,(R (R Z5329 u86 86) u96 96),Z1395,Z1395⟩,⟨(R u48 Z2362 48),Z6272,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7121 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4852 u42 42) u96 96) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5533 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7252,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3927,Z7435,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R Z5030 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1911,(R (R Z5796 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u124 Z2992 124),(R Z6757 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4266 u86 86),Z7681,(R u79 Z335 79)⟩,⟨Z1305,(R Z5227 u84 84),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z6156,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3222,Z6861,Z3222,Z3222⟩⟩,⟨⟨Z581,(R (R Z4662 u42 42) u106 106),Z581,Z581⟩,⟨Z1464,(R Z5354 u86 86),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6322 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3436,Z7166,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4888 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5565,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2774,Z6552,Z2774,Z2774⟩,⟨Z3645,(R Z7273 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z158,(R Z4066 u76 76),(R Z7470 u104 104),Z158⟩,⟨(R u88 Z1158 88),(R Z5083 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1938,Z5962,Z1938,Z1938⟩,⟨(R u124 Z3100 124),Z6780,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4370,(R Z7714 u104 104),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1328,(R (R Z5259 u84 84) u96 96),Z1328,Z1328⟩,⟨Z2236,Z6196,Z2236,Z2236⟩,⟨(R u127 Z3251 127),Z7040,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4768 u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5382 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6420,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7191,Z3498,Z3498⟩⟩,⟨⟨Z875,(R (R Z4931 u76 76) u84 84),Z875,Z875⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5654 u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u63 Z2814 63),Z6608,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,Z7302,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7349,(R u65 Z26 65)⟩,⟨Z941,(R Z4971 u76 76),Z941,Z941⟩,⟨Z1820,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1820,Z1820⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6670,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4122 u84 84),Z7626,(R u1 Z213 1)⟩,⟨Z1260,Z5154,Z1260,Z1260⟩,⟨(R Z2024 u104 104),Z6016,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3152 127),Z6820,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z471,(R Z4518 u96 96),Z7764,Z471⟩,⟨Z1371,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1371,Z1371⟩,⟨Z2338,Z6246,Z2338,Z2338⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7095,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4815 u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1520,(R (R Z5481 u42 42) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2633 113),Z6470,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7238,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R Z7382 u104 104),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z5009 u76 76) u96 96),Z1025,Z1025⟩,⟨Z1859,Z5765,Z1859,Z1859⟩,⟨(R u113 Z2952 113),(R Z6741 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4214 u84 84),Z7650,(R (R u70 Z294 70) u86 86)⟩,⟨Z1293,(R (R Z5202 u84 84) u86 86),Z1293,Z1293⟩,⟨(R u48 Z2045 48),Z6130,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4586,Z7848,(R u79 Z550 79)⟩,⟨Z1400,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1400,Z1400⟩,⟨(R Z2373 u42 42),Z6280,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3359,Z7126,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4861 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5541 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),Z6514,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z7258 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4006 u96 96),Z7440,(R u65 Z116 65)⟩,⟨Z1083,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1083,Z1083⟩,⟨Z1920,(R (R Z5817 u42 42) u106 106),Z1920,Z1920⟩,⟨Z3018,Z6762,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R Z4278 u86 86),(R Z7690 u104 104),(R u79 Z344 79)⟩,⟨Z1309,(R Z5232 u84 84),Z1309,Z1309⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨Z3226,(R Z6867 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z589,Z4700,Z589,Z589⟩,⟨Z1478,(R (R Z5364 u86 86) u96 96),Z1478,Z1478⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6336,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3456,Z7173,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4910 u76 76) u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5574,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2778,Z6564,Z2778,Z2778⟩,⟨Z3654,Z7283,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4078 u76 76) u96 96),Z7484,Z162⟩,⟨Z1171,(R Z5104 u96 96),Z1171,Z1171⟩,⟨(R u70 Z1957 70),Z5970,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6784,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u1 Z411 1),Z4410,Z7726,(R u1 Z411 1)⟩,⟨Z1333,(R (R Z5265 u84 84) u96 96),Z1333,Z1333⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z7048,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4774 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1503,Z1503⟩,⟨(R u113 Z2537 113),Z6430,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3514,Z7198,Z3514,Z3514⟩⟩,⟨⟨Z887,(R (R Z4938 u76 76) u86 86),Z887,Z887⟩,⟨Z1782,(R (R Z5665 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u127 Z2837 127),Z6622,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,Z7321,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31558 ok31558)
