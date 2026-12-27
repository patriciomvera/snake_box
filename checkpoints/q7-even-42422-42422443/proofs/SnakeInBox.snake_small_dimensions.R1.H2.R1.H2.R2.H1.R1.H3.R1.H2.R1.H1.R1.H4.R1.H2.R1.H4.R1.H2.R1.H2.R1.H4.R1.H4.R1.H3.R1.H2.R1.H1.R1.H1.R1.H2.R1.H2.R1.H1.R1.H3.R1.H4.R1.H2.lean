import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s25756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89619862323216) (lf 7674674294856513683506) (lf 90117)) (node (lf 57727112224777) (lf 138546787581976) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132727140421) (lf 134153237332004) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 7674692288364302270476) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797112474035109892) (lf 981884785264377910) (lf 8560226102284798001212) (lf 9887797112474035109892)) (node (lf 4094058533) (lf 7896071247040891846696) (lf 4094058533) (lf 4094058533)) (node (lf 7852433477) (lf 945866978798223434) (lf 7852433477) (lf 7852433477)) (node (lf 139105067245789) (lf 6936804515414115024916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 116558702747780) (lf 7600761199080276983824) (lf 116558702747780) (lf 116558702747780)) (node (lf 32439015923739) (lf 7896161332227578953792) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 107756703219720) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440927) (lf 103358119936036) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 963856087935844376) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 105012755988492) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 936857579513495560) (lf 6912794663) (lf 6912794663)) (node (lf 3227987) (lf 1044926379994775590) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1335443) (lf 117658683621400) (lf 9002902918560800620594) (lf 1335443)) (node (lf 12550791339) (lf 9297942725255005323292) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 111063492804656) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121131109) (lf 8707773006888699510796) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745239183) (lf 963877535526600768) (lf 8117504248913009967172) (lf 11745239183)) (node (lf 11363464596172407341076) (lf 819750797746552878) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1098999269653364932) (lf 1044950569250971730) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007727) (lf 8707709960891962720276) (lf 1007727) (lf 1007727))) (node (node (lf 3825410057) (lf 6715398548333900709904) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150619963546) (lf 981902372551442508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 882798990016725000) (lf 778331) (lf 778331)) (node (lf 3359023) (lf 990889780730806308) (lf 3359023) (lf 3359023))) (node (node (lf 1319069) (lf 864786790262095896) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 1062926485121916940) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542568) (lf 1062977062656868360) (lf 128108541542568) (lf 128108541542568)) (node (lf 3228003) (lf 9002857878166480322602) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221666949) (lf 927831143905607708) (lf 7231970454783723536440) (lf 13221666949)) (node (lf 15839232140) (lf 85769960652828) (lf 15839232140) (lf 15839232140)) (node (lf 1712335) (lf 1044940128856637490) (lf 1712335) (lf 1712335)) (node (lf 16577880279) (lf 846758097832935444) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 954876381639639118) (lf 8560226109981379395658) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 954858786567913518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 76969035268104) (lf 5839167513) (lf 5839167513)) (node (lf 3219847) (lf 8560199058696801173524) (lf 3219847) (lf 3219847))) (node (node (lf 51129237020685) (lf 9297996761853464100880) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 981901275053113428) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 891810587452260360) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 891820483057057828) (lf 3391803) (lf 3391803))) (node (node (lf 56628003282983) (lf 102259682131992) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047012361) (lf 909808494965243924) (lf 7047012361) (lf 7047012361)) (node (lf 68726792478797) (lf 76969035464716) (lf 68726792478797) (lf 68726792478797)) (node (lf 3449251) (lf 936852081955274800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033271307) (lf 878307492130979886) (lf 9003002001051137835064) (lf 5033271307)) (node (lf 1369129474381430824) (lf 783718699239850024) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8929206032956583854226) (lf 909834883244310596) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599003) (lf 828743699055116308) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 819734300642705424) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 954865381221695546) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139091) (lf 846758097832804360) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 765703198936973348) (lf 3457297) (lf 3457297))) (node (node (lf 121508719763613) (lf 9298086833846011674640) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288176160) (lf 107758515421192) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047258149) (lf 882808885621522440) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 1044949469739221028) (lf 3162439) (lf 3162439))) (node (node (lf 8486322024707295297670) (lf 117653516156952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 105015977410596) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1958063) (lf 936825693676109836) (lf 1958063) (lf 1958063)) (node (lf 107212047581200) (lf 936859778536783920) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1106053) (lf 107212852920344) (lf 9002857882564526833714) (lf 1106053)) (node (lf 57728185999369) (lf 7084306414808068325404) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140365) (lf 882798991828877354) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 878307492936286266) (lf 9003056046445689634876) (lf 86321394720901)) (node (lf 7852154917) (lf 92367030419496) (lf 7852154917) (lf 7852154917)) (node (lf 51132995510293) (lf 1044946171204460618) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664527069) (lf 7674674278363839266836) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 9297861653864642740240) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 963875881427320896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492372788973043788) (lf 127550328438792) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3195173) (lf 114354578391076) (lf 3195173) (lf 3195173))) (node (node (lf 1564827) (lf 783718697226534936) (lf 1564827) (lf 1564827)) (node (lf 125358554259650) (lf 860290892316508172) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257831) (lf 936859778536783880) (lf 15638257831) (lf 15638257831)) (node (lf 3211609) (lf 6936804525309719674918) (lf 3211609) (lf 3211609)))) (node (node (node (lf 872488965) (lf 10939727896) (lf 8560199075189475590194) (lf 872488965)) (node (lf 15772115115) (lf 7084387479601361141788) (lf 15772115115) (lf 15772115115)) (node (lf 114912858267791) (lf 129755190755376) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664576213) (lf 8707800028486463782924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706439) (lf 1135012670153392192) (lf 8560280149878373056580) (lf 13892706439)) (node (lf 65424633258007) (lf 9297996778346138517550) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653250196) (lf 1044956066809110620) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056431) (lf 7748515297854340235284) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 7822203192758487072784) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 1135026961187029068) (lf 35738222026781) (lf 35738222026781)) (node (lf 1802448) (lf 103358119936008) (lf 1802448) (lf 1802448)) (node (lf 3244337) (lf 846777889042399268) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 963865983540641816) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 81370236092436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 666609713886167052) (lf 7181262891) (lf 7181262891)) (node (lf 3211625) (lf 828760191729549360) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208351879) (lf 107212853674012) (lf 7305793459875714990136) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 8043708243428550230044) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 50033618231379) (lf 882806688410271800) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 1044916484390027284) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233932) (lf 981901280086278228) (lf 8707908148962381332554) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 1135002771931463726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991317) (lf 891789696731021320) (lf 991317) (lf 991317)) (node (lf 3318163) (lf 8560226080294565445652) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 7896071233846752313360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 105012755791880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 990889780730806280) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 981886979388424216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860229) (lf 990896931314827284) (lf 860229) (lf 860229)) (node (lf 13429788191944845590604) (lf 882782497342259212) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391869) (lf 909834881834975280) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10403029131) (lf 927848737299611694) (lf 7305793462074738245692) (lf 10403029131)) (node (lf 3959873587) (lf 8043564134837543878696) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 1044942878508122180) (lf 5704933445) (lf 5704933445)) (node (lf 16846250203) (lf 909808493555744788) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946361877) (lf 927820693310210064) (lf 1946361877) (lf 1946361877)) (node (lf 66524816023593) (lf 7896134307331279798330) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003542139035) (lf 936830091722391560) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326229) (lf 882796790993436708) (lf 3326229) (lf 3326229))) (node (node (lf 121508719730829) (lf 8043744265628499492880) (lf 121508719730829) (lf 121508719730829)) (node (lf 869299194305118368) (lf 111057050353672) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 990895278289027080) (lf 7852564549) (lf 7852564549)) (node (lf 3260747) (lf 1098993765584617508) (lf 3260747) (lf 3260747))) (node (node (lf 22542605918217) (lf 954876376337989656) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 108864469516324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 6936777489418304241676) (lf 16040911023) (lf 16040911023)) (node (lf 783715955024183312) (lf 945870276460675120) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1597573) (lf 107214866432024) (lf 7748515314347014651954) (lf 1597573)) (node (lf 15570641062) (lf 756690507358601244) (lf 15570641062) (lf 15570641062)) (node (lf 59928551661581) (lf 990885382885965866) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 8707745985290935238668) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 107214866939962) (lf 8560181070686570725444) (lf 1171471)) (node (lf 7852236857) (lf 927833890268758056) (lf 7852236857) (lf 7852236857)) (node (lf 121510330785941) (lf 1098989367538212938) (lf 121510330785941) (lf 121510330785941)) (node (lf 1139548161054703836) (lf 8707691946493453205524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14429642899) (lf 7084306408210998558736) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 963883575726948428) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 828753594659684360) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 129749620228132) (lf 3162407) (lf 3162407))) (node (node (lf 855771900466610318) (lf 92364077334552) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026937276495052932) (lf 909804096918732812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 990906273405468680) (lf 16577781927) (lf 16577781927)) (node (lf 3490139) (lf 8707908129171172032550) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 138551552344088) (lf 9002947954557074407474) (lf 1409392645)) (node (lf 15906349227) (lf 864776895462899740) (lf 15906349227) (lf 15906349227)) (node (lf 1071971074416656526) (lf 860290894866645042) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 138554908754132) (lf 8707908114877520871436) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 26939175854093) (lf 116553870311459) (lf 9003056050843736145988) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 864786794020339758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1098999263142862940) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 9002893894868871446548) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 9297942718657935556624) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 954876378753957966) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 114354578391048) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 990893079265738788) (lf 3391797) (lf 3391797))) (node (node (lf 417827) (lf 864791188308672536) (lf 417827) (lf 417827)) (node (lf 581701) (lf 860285395295158292) (lf 581701) (lf 581701)) (node (lf 15906726059) (lf 7453151215494289850380) (lf 15906726059) (lf 15906726059)) (node (lf 3309933) (lf 1098976173398310960) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 837761900606865448) (lf 8707746009480191049784) (lf 13356032135)) (node (lf 855780147877691534) (lf 954848890963263516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 909830485197799484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121032761) (lf 6936723450620822208532) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570453523) (lf 117660831383638) (lf 8707854109065387671632) (lf 5570453523)) (node (lf 3825655833) (lf 100063611813942) (lf 3825655833) (lf 3825655833)) (node (lf 1549304248285167640) (lf 1062926485121237000) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3293449) (lf 8560235087493820203028) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 963849490866470928) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 12818087944) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 882806686598234120) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 1044943972181000228) (lf 3506497) (lf 3506497))) (node (node (lf 100616656707719) (lf 927847081589604376) (lf 100616656707719) (lf 100616656707719)) (node (lf 663561) (lf 1062954525352886292) (lf 663561) (lf 663561)) (node (lf 16980484325) (lf 1044912086343516172) (lf 16980484325) (lf 16980484325)) (node (lf 3539325) (lf 1044942872669356080) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13624270987) (lf 981891932828155950) (lf 8560172059089269456956) (lf 13624270987)) (node (lf 1089973376620322978) (lf 819747499211669544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 1098986069003329604) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072701) (lf 6789203541226405904404) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 79172890460176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565532897448) (lf 963872582892437562) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126020867820241050) (lf 1062930883167813640) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490073) (lf 1062940778772611108) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 1134986279257047056) (lf 270359) (lf 270359)) (node (lf 565315) (lf 127556167467016) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 891820483057057800) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 1062977062656868388) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128487) (lf 963886874261880856) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162635) (lf 115461539381284) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040927441) (lf 7231952416195958210572) (lf 16040927441) (lf 16040927441)) (node (lf 864780748316999696) (lf 1098993765584617520) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1597575) (lf 13086851096) (lf 9002893911361545863218) (lf 1597575)) (node (lf 10994520702000933650442) (lf 7084333436405832597532) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 97862910623792) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 8707754992490189996044) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 107215269232704) (lf 8117477227315245695044) (lf 5301723143)) (node (lf 4093943829) (lf 9298122875837170237480) (lf 4093943829) (lf 4093943829)) (node (lf 134705007206597) (lf 1062963868517261392) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056891) (lf 7453331363877431509012) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301653) (lf 7895963147455695224848) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260109979) (lf 963886874261880908) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832803997) (lf 1044926379994693640) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 882803388063301668) (lf 3195179) (lf 3195179))) (node (node (lf 2214797329) (lf 981877083783626776) (lf 2214797329) (lf 2214797329)) (node (lf 5839052807) (lf 990868890211549196) (lf 5839052807) (lf 5839052807)) (node (lf 8121032745) (lf 990907372917112840) (lf 8121032745) (lf 8121032745)) (node (lf 3277149) (lf 936842186350526506) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630683653) (lf 837759151358033948) (lf 8707854092572713254962) (lf 4630683653)) (node (lf 15839232170) (lf 9298023790048298139676) (lf 15839232170) (lf 15839232170)) (node (lf 5436465229) (lf 891810589130145842) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 765693303332306964) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 119857706909772) (lf 8707854103567829532742) (lf 44533509398541)) (node (lf 101717107859607) (lf 95665565302830) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254360244374) (lf 1099008064269221996) (lf 135254360244374) (lf 135254360244374)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 7084387473004291375120) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 9298140911126400680014) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 129749620228104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 891816085010481188) (lf 3424567) (lf 3424567))) (node (node (lf 2751766533) (lf 963870381587218456) (lf 2751766533) (lf 2751766533)) (node (lf 7047094343) (lf 882810540257738772) (lf 7047094343) (lf 7047094343)) (node (lf 16846250155) (lf 8707529812508821061644) (lf 16846250155) (lf 16846250155)) (node (lf 3178869) (lf 1044936275599491120) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2751602697) (lf 1134999476013858856) (lf 8707773031077955321912) (lf 2751602697)) (node (lf 35737416622121) (lf 9298140883638609985564) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361361107) (lf 1044938474623066172) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389615675) (lf 6789167512429386874900) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 138551552344184) (lf 9003056064037875679324) (lf 14161191059)) (node (lf 66524279136281) (lf 864793388137316410) (lf 66524279136281) (lf 66524279136281)) (node (lf 104575551798932480008470554) (lf 765693303332175880) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293453) (lf 9003001981259928535060) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 7822347307946563190800) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 105015306240008) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 990893079265738760) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 1044946171204288548) (lf 3227973) (lf 3227973))) (node (node (lf 6715398561535624495238) (lf 105561169854488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033081294923) (lf 93464864047140) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 828739301008605196) (lf 7449731119) (lf 7449731119)) (node (lf 3473791) (lf 990900775847247920) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1155085) (lf 1135014320159031342) (lf 8560181066288524214332) (lf 1155085)) (node (lf 4094107699) (lf 837761897721184296) (lf 4094107699) (lf 4094107699)) (node (lf 64327135158293) (lf 1044943978019749958) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 7453286327881157722132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848892909928580) (lf 6715317483540607893520) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532897448) (lf 105561169952832) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294605) (lf 3221520392) (lf 51133398294605) (lf 51133398294605)) (node (lf 3473693) (lf 846770192460890148) (lf 3473693) (lf 3473693))) (node (node (lf 188431) (lf 837755296490422296) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 134153237331976) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 990899676335603720) (lf 16443547845) (lf 16443547845)) (node (lf 3490127) (lf 846767993437683750) (lf 3490127) (lf 3490127))) (node (node (lf 26940786647049) (lf 981902372551442456) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 127556167467044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843152) (lf 8707691942095406694412) (lf 15973843152) (lf 15973843152)) (node (lf 954852740864573456) (lf 1099008059235991600) (lf 954852740864573456) (lf 954852740864573456)))))) (node (node (node (node (node (lf 90119) (lf 107212048367632) (lf 8117396152626348228658) (lf 90119)) (node (lf 31339370061833) (lf 6420223628153316507676) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162629) (lf 134148203995172) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 7748479264659274694668) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474236461060) (lf 107214598504502) (lf 9002947960054632546364) (lf 9887797112474236461060)) (node (lf 4094058517) (lf 864783495485456424) (lf 4094058517) (lf 4094058517)) (node (lf 5704818709) (lf 990902981514461258) (lf 5704818709) (lf 5704818709)) (node (lf 139105067245757) (lf 7231952420594004721684) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237015) (lf 7822122127965194256400) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 954868682172563520) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51132995575837) (lf 108856349065224) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490079) (lf 107756703318052) (lf 3490079) (lf 3490079))) (node (node (lf 1564833) (lf 981870486713761816) (lf 1564833) (lf 1564833)) (node (lf 5704884293) (lf 76972189581324) (lf 5704884293) (lf 5704884293)) (node (lf 16040927463) (lf 1044943972181000200) (lf 16040927463) (lf 16040927463)) (node (lf 3277139) (lf 1098969576328527910) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597587) (lf 117660831105048) (lf 7674755359649806499890) (lf 1597587)) (node (lf 11745452171) (lf 7084369465202851627036) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967755) (lf 111057050353712) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121131093) (lf 9002920912068589207564) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745222795) (lf 981891934036115520) (lf 8560226106682844512324) (lf 11745222795)) (node (lf 11363716799950966112292) (lf 9297978763947629002798) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 990909030104334484) (lf 1062964968028889170) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007711) (lf 9002857866071852417044) (lf 1007711) (lf 1007711))) (node (node (lf 84626873552489231146975240) (lf 6862972500923845558288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 117655797940300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 1098971775351734280) (lf 778327) (lf 778327)) (node (lf 3457327) (lf 1044932977064558628) (lf 3457327) (lf 3457327))) (node (node (lf 12953329809) (lf 95662612267032) (lf 12953329809) (lf 12953329809)) (node (lf 127008023044231) (lf 1098983321835044876) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 1099005860212703240) (lf 1925227) (lf 1925227)) (node (lf 3260771) (lf 8560172049193664806954) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617319431) (lf 954870333855924252) (lf 7305757431078695960632) (lf 2617319431)) (node (lf 1433647) (lf 1134992876326453276) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1062954527366152242) (lf 14027448465) (lf 14027448465)) (node (lf 16577880247) (lf 882786895388770324) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059469) (lf 113262784872526) (lf 8707800062571324244042) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 963865985822670894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991319) (lf 828739301008310280) (lf 991319) (lf 991319)) (node (lf 3260675) (lf 8707773011286746021908) (lf 3260675) (lf 3260675))) (node (node (lf 85835946946058649289785356) (lf 864770298393133072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 9298140914424935563348) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 909824986230177800) (lf 1876131) (lf 1876131)) (node (lf 3440955) (lf 909834881834975268) (lf 3440955) (lf 3440955))) (node (node (lf 56627600613383) (lf 927843783054671896) (lf 56627600613383) (lf 56627600613383)) (node (lf 663621) (lf 936830092729516052) (lf 663621) (lf 663621)) (node (lf 1639378441399517284) (lf 801717702841630732) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3187075) (lf 1044938474622779440) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885902347) (lf 95668450983982) (lf 8707908139066776682552) (lf 2885902347)) (node (lf 1369121227842846736) (lf 7600842277067709333544) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8929206034056095482002) (lf 936856481008582724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 846758097833033748) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 837748699420622864) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 981886979388571706) (lf 8120639529) (lf 8120639529)) (node (lf 121510733439131) (lf 882786895388639240) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490065) (lf 91262686642212) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 7896161305839299887120) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 108864469516296) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 891816085010481160) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 1062963868517138468) (lf 3293511) (lf 3293511))) (node (node (lf 1384489) (lf 119852807847960) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 103360468844580) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 990868890009862156) (lf 16040943823) (lf 16040943823)) (node (lf 734172510832263184) (lf 990902974870536240) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1138821) (lf 95668450738200) (lf 7305793456577180106802) (lf 1138821)) (node (lf 128105521160359) (lf 756690504405811228) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 891806191083634730) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 7674728317161321299980) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537279629) (lf 102265520750650) (lf 9003074060844199149628) (lf 10537279629)) (node (lf 7852154901) (lf 1134999473396219944) (lf 7852154901) (lf 7852154901)) (node (lf 64327135043605) (lf 1062960575552520266) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664527037) (lf 7748461254658811691028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 6420223621556246741008) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 981890279936835648) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839352759550854397980) (lf 129749620129800) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3227941) (lf 115454224236580) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 819747494782369816) (lf 1237135) (lf 1237135)) (node (lf 116561454579844) (lf 882782499154460684) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040911047) (lf 1044946171204288520) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 9002857875967457067046) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 8053612568) (lf 9002920932959310135346) (lf 1409359877)) (node (lf 15771984011) (lf 837755297698627612) (lf 15771984011) (lf 15771984011)) (node (lf 131405532717199) (lf 134153237332016) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664461525) (lf 9002947933666353479692) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892968591) (lf 1135014321366990912) (lf 8707854102468317904964) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 864786791067549742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1062970471157170268) (lf 1761367) (lf 1761367)) (node (lf 2056383) (lf 8117450179329202356244) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 7895990169053459496976) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311931) (lf 138546787582028) (lf 68723839311931) (lf 68723839311931)) (node (lf 1802400) (lf 107756703318024) (lf 1802400) (lf 1802400)) (node (lf 3309873) (lf 882806686598234148) (lf 3309873) (lf 3309873))) (node (node (lf 303139) (lf 981880382318559256) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 765693306889125908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 6789068428839538032652) (lf 16040960235) (lf 16040960235)) (node (lf 3178861) (lf 846774590507466800) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355835527) (lf 1134996726765027356) (lf 7453367412465659838520) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 927827293198991388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020456222141603906) (lf 1044936275599810616) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1112522164304265398) (lf 1098959680723779604) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1204243) (lf 116561319755860) (lf 9003056054142271029322) (lf 1204243)) (node (lf 1515577) (lf 864791189114060854) (lf 1515577) (lf 1515577)) (node (lf 696345) (lf 909804095508938760) (lf 696345) (lf 696345)) (node (lf 3326211) (lf 8707800032884510294036) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663780156267462668) (lf 8043645186436697161744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 76972189384712) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1044932977064558600) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 1062957271447273508) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 102262634922008) (lf 100617059377319) (lf 100617059377319)) (node (lf 565257) (lf 990873288258060308) (lf 565257) (lf 565257)) (node (lf 1639378441399468108) (lf 909804095509135372) (lf 1639378441399468108) (lf 1639378441399468108)) (node (lf 3416479) (lf 936856480001851440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476770955) (lf 954858789453594670) (lf 7453367414664683094076) (lf 11476770955)) (node (lf 3959840787) (lf 783718702192640040) (lf 3959840787) (lf 3959840787)) (node (lf 7852433491) (lf 1044942872669577284) (lf 7852433491) (lf 7852433491)) (node (lf 16846250171) (lf 936830091722620948) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 954842291477086224) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 927843785873408058) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 945837291111350280) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 891803990382395428) (lf 3375385) (lf 3375385))) (node (node (lf 6936696433977169445004) (lf 963849493148254224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115624304800) (lf 114355585286152) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564517) (lf 1044938474622779400) (lf 7852564517) (lf 7852564517)) (node (lf 3293515) (lf 1044956066809085988) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241189) (lf 963883575726948376) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 111063492804644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 7231925394598193938444) (lf 16040714415) (lf 16040714415)) (node (lf 878297594512916496) (lf 1044949469739221040) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1138823) (lf 105564055535640) (lf 8117450195821876772914) (lf 1138823)) (node (lf 127555698237606) (lf 9297915703657241051164) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625468941) (lf 1044940128319766570) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 9002893890470824935436) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 1135009371618508858) (lf 8707755023276515573828) (lf 3154255887)) (node (lf 3825508373) (lf 954855488033030184) (lf 3825508373) (lf 3825508373)) (node (lf 134704470319301) (lf 945870277333106768) (lf 134704470319301) (lf 134704470319301)) (node (lf 1139548161054703804) (lf 9002839851673342902292) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12282159239) (lf 756683907336044560) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 981897974504865868) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 846767993437601800) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211559) (lf 134148203610148) (lf 3211559) (lf 3211559))) (node (node (lf 2214830105) (lf 927833887449874456) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 936825694683004940) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1044949469739221000) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 9003056034351061729318) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483134469) (lf 756694358065217564) (lf 8560235103986494619698) (lf 2483134469)) (node (lf 15906201741) (lf 7822284264148849655836) (lf 15906201741) (lf 15906201741)) (node (lf 1071971074416623758) (lf 882810542271004722) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 134706416615636) (lf 9003056020057410568204) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26939175854089) (lf 116559171977292) (lf 9003074065242245660740) (lf 26939175854089)) (node (lf 101717107957927) (lf 9298023799943902789678) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254360342726) (lf 1062977062656868447) (lf 135254360342726) (lf 135254360342726)) (node (lf 137455464202430) (lf 7674737328758622568468) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 14698127515) (lf 7084369458605781860368) (lf 14698127515) (lf 14698127515)) (node (lf 4362575901) (lf 8043744299713359953998) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 115454224236552) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 1044936275599491108) (lf 3424565) (lf 3424565))) (node (node (lf 1368227) (lf 100060658843672) (lf 1368227) (lf 1368227)) (node (lf 7047012421) (lf 801722103908155412) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 7674512144379207122956) (lf 16040943819) (lf 16040943819)) (node (lf 3342701) (lf 846777889042399280) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1140924423) (lf 864783498371137576) (lf 9002893914660080746552) (lf 1140924423)) (node (lf 1071961176664260774) (lf 9298113862040845713436) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953392339) (lf 936852082962071612) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950943288) (lf 7674593213570546450452) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 1135024766928781398) (lf 9003002014245277368400) (lf 10134659219)) (node (lf 8120639543) (lf 1135007169977614390) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 1098955282677071880) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 9002956945263654748180) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 981863889644388368) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581247) (lf 6375637000) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 891813885987192840) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 1062958370958917668) (lf 3522881) (lf 3522881))) (node (node (lf 127005875314855) (lf 954868679756480536) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094281) (lf 1062930883168428052) (lf 7047094281) (lf 7047094281)) (node (lf 1941733) (lf 1062926485121433612) (lf 1941733) (lf 1941733)) (node (lf 3359103) (lf 1062957271447273520) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11476885643) (lf 95668451344430) (lf 9002893916859104002108) (lf 11476885643)) (node (lf 1089971177395601554) (lf 7084387486198430908456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 909835982755938374) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329366109) (lf 6936777493816350752788) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670547) (lf 1134986279256260624) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532897448) (lf 981886981401952314) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126020867820175514) (lf 1098959680723648520) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375389) (lf 93461709930532) (lf 3375389) (lf 3375389))) (node (node (lf 778273) (lf 756690501989793816) (lf 778273) (lf 778273)) (node (lf 581699) (lf 127550328922120) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 909834881834975240) (lf 15638241477) (lf 15638241477)) (node (lf 3359055) (lf 1099005860212703268) (lf 3359055) (lf 3359055))) (node (node (lf 31338833174537) (lf 981901273039798296) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 115455096930340) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906709713) (lf 7453313345080875483148) (lf 15906709713) (lf 15906709713)) (node (lf 878307490117713936) (lf 1062970465587003440) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1204363) (lf 113260637044760) (lf 7748524321546269409330) (lf 1204363)) (node (lf 10994736874783047434250) (lf 783712102170083356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100948774286038799349235726) (lf 105015708942384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121131123) (lf 7674755338759085572108) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301985295) (lf 927847087293972544) (lf 8560199085085080240196) (lf 5301985295)) (node (lf 7852236837) (lf 981877085797302312) (lf 7852236837) (lf 7852236837)) (node (lf 121510330671253) (lf 1098992671106433104) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056887) (lf 7674692292762348781588) (lf 1056887) (lf 1056887))) (node (node (lf 1677910025) (lf 8043537100045640073232) (lf 1677910025) (lf 1677910025)) (node (lf 7010609527555859234970) (lf 981901273039798348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 1062940778772611080) (lf 16980353181) (lf 16980353181)) (node (lf 3244331) (lf 891810587452260388) (lf 3244331) (lf 3244331))) (node (node (lf 4362346521) (lf 92367030124568) (lf 4362346521) (lf 4362346521)) (node (lf 56630151012359) (lf 1044940126306500620) (lf 56630151012359) (lf 56630151012359)) (node (lf 13282196222757368004648) (lf 1098993765584617480) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3318163) (lf 1098971775351783466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 864780749122306076) (lf 9003001997752602951730) (lf 4630814725)) (node (lf 15839084684) (lf 954848888547278876) (lf 15839084684) (lf 15839084684)) (node (lf 44535523155985) (lf 909832140035276850) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147479) (lf 81367081975828) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398537) (lf 119859854393420) (lf 8707908146763358076998) (lf 44533509398537)) (node (lf 135802102669479) (lf 1135002771931103278) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 1099008059235991647) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 7674755343157132083220) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 837748700628860944) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 1135020364117508174) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 134148203610120) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 936852081955274788) (lf 3506487) (lf 3506487))) (node (node (lf 10773348921001831055364) (lf 100063611633688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436399625) (lf 882786897200971796) (lf 5436399625) (lf 5436399625)) (node (lf 15772246187) (lf 9002677717688710758412) (lf 15772246187) (lf 15772246187)) (node (lf 3252619) (lf 1098979471933243440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2751668233) (lf 819750800632234030) (lf 8117504242315940200504) (lf 2751668233)) (node (lf 26941189333009) (lf 1134992876326813724) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605361377491) (lf 1098981670956818492) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255135803) (lf 6936741465019331723284) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 702640708586242064) (lf 9003074085033454960744) (lf 12013723795)) (node (lf 4362543145) (lf 7896071256936496496698) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961242) (lf 81367081844744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 8707908119275567382548) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 7896134284241535614992) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 105015708942344) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1044936275599491080) (lf 7315726437) (lf 7315726437)) (node (lf 3260741) (lf 1062960569982205988) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707362447522) (lf 1135012667535654936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385855918146) (lf 12818186276) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958123) (lf 882782497342357516) (lf 1958123) (lf 1958123)) (node (lf 3506559) (lf 1044943972181000240) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42333143965709) (lf 864791194952532022) (lf 7748542341442337062972) (lf 42333143965709)) (node (lf 3825623077) (lf 9297996775047603634216) (lf 3825623077) (lf 3825623077)) (node (lf 6241820741) (lf 1044943972181205062) (lf 6241820741) (lf 6241820741)) (node (lf 114852675792889672121417788) (lf 7674647256766074994708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116558702747794) (lf 6862891436130552741904) (lf 116558702747794) (lf 116558702747794)) (node (lf 12886417576) (lf 7896134310629814681664) (lf 12886417576) (lf 12886417576)) (node (lf 68725718605901) (lf 97859890610184) (lf 68725718605901) (lf 68725718605901)) (node (lf 3490077) (lf 891806189405683748) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614215221262) (lf 864776894657298456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 134148203995144) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1044942872669356040) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 882796790993518630) (lf 3539279) (lf 3539279))) (node (node (lf 57727649128485) (lf 117655797940248) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625469003) (lf 127550328922148) (lf 59929625469003) (lf 59929625469003)) (node (lf 15973810384) (lf 9002839847275296391180) (lf 15973810384) (lf 15973810384)) (node (lf 954870333050617872) (lf 6936804531906789441586) (lf 954870333050617872) (lf 954870333050617872)))))) (node (node (node (node (node (lf 155659) (lf 1134996725959720976) (lf 8707691962986127622194) (lf 155659)) (node (lf 57728186064937) (lf 6715371533333206204444) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388872717) (lf 860288695038050342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 9002857861673805905932) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 1135007172595253302) (lf 8560280145480326545468) (lf 86321394720907)) (node (lf 7852236851) (lf 9298023796645367906344) (lf 7852236851) (lf 7852236851)) (node (lf 7852433429) (lf 990902975072010314) (lf 7852433429) (lf 7852433429)) (node (lf 139105067180253) (lf 7305739396888977145876) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677910035) (lf 7895909104260166680592) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665770) (lf 9298113881832055013440) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 111055640756232) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522847) (lf 108856349163556) (lf 3522847) (lf 3522847))) (node (node (lf 1269911) (lf 85769960259608) (lf 1269911) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 105012756086796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1062958370958917640) (lf 16577798375) (lf 16577798375)) (node (lf 3293523) (lf 6936777503711955402790) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7158066364012550996100) (lf 119859854393368) (lf 7748542335944778924082) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 819740899189112860) (lf 15772016811) (lf 15772016811)) (node (lf 114912858300559) (lf 114355585286192) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566549) (lf 8117504218126684389388) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892706443) (lf 105564055994432) (lf 8707800059272789360708) (lf 13892706443)) (node (lf 11363716799950966112276) (lf 7084387489496965791790) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1098999269653364884) (lf 1098993765584724050) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 115457138689183988937637950) (lf 7305793440084505690132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 7084333429808762830864) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1135024762163740748) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 97859890708488) (lf 778319) (lf 778319)) (node (lf 3178801) (lf 1062947375842476068) (lf 3178801) (lf 3178801))) (node (node (lf 1319057) (lf 927837185984806936) (lf 1319057) (lf 1319057)) (node (lf 1035945575865442498) (lf 1098955282677751820) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 1099008059235991560) (lf 7315742795) (lf 7315742795)) (node (lf 3309923) (lf 9003056036550084984874) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 963877533110681628) (lf 8560136028093227171896) (lf 4764803079)) (node (lf 26941189349415) (lf 7822347314543632957468) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712273) (lf 1098983324385181746) (lf 1712273) (lf 1712273)) (node (lf 16577781975) (lf 891794094777729044) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817677) (lf 1135020368882270286) (lf 8560280153176907939914) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 9298122879135705120814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712729) (lf 846753699786227720) (lf 712729) (lf 712729)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 7600923328666862616592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 1135023662652391508) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 936846584397053960) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 936856480001851428) (lf 3473723) (lf 3473723))) (node (node (lf 56628003266567) (lf 954865381221548056) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047094341) (lf 945860935041040404) (lf 7047094341) (lf 7047094341)) (node (lf 1639370194860933196) (lf 828739301008506892) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3219847) (lf 1098981670956531760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033517067) (lf 107214061273134) (lf 9003056044246666379320) (lf 5033517067)) (node (lf 1369129474381430800) (lf 7822203205952626606120) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 945863680263340100) (lf 1744981) (lf 1744981)) (node (lf 16846315739) (lf 882786895388868628) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 864770297587499024) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 102262635069498) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 891794094777597960) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522833) (lf 828753594659684388) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 954842293893496848) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171361) (lf 108858027065352) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 909830483788398600) (lf 7315693637) (lf 7315693637)) (node (lf 3162443) (lf 1098992666072973348) (lf 3162443) (lf 3162443))) (node (node (lf 26940786663461) (lf 8053686296) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 107764957872164) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 1062926485121531916) (lf 16040943791) (lf 16040943791)) (node (lf 878287698908119056) (lf 1062960569982206000) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1204357) (lf 107214061027352) (lf 7453367409167124955186) (lf 1204357)) (node (lf 12349415590) (lf 7600815248872875294748) (lf 12349415590) (lf 12349415590)) (node (lf 59929625468997) (lf 936842187357421610) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 8117450174931155845132) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 927843788759089210) (lf 7453376426261984362564) (lf 10537246853)) (node (lf 4094107685) (lf 7822347321140702724136) (lf 4094107685) (lf 4094107685)) (node (lf 121510330785989) (lf 1062960569982378058) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664395965) (lf 8117396136133673811988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 6715371526736136437776) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 1135012667536113728) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 134148203511816) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 120952453464100) (lf 3309861) (lf 3309861))) (node (node (lf 1564823) (lf 837761893560287256) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 891789698409218060) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 1062960569982205960) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 7674728331454972461094) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 13087211544) (lf 7748569357542543196210) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 837755300651417628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071971074416656582) (lf 134148203995184) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135041812513980628) (lf 8560280119092047478796) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7600842263877932630150) (lf 113260637044812) (lf 9003002007648207601732) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 7822284274044454305838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151175) (lf 1062970465587028060) (lf 5839151175) (lf 5839151175)) (node (lf 2023663) (lf 8560172037099036901396) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 8043564121643404345360) (lf 3959644171) (lf 3959644171)) (node (lf 4094124061) (lf 7896161339924160348238) (lf 4094124061) (lf 4094124061)) (node (lf 14765654176) (lf 108856349163528) (lf 14765654176) (lf 14765654176)) (node (lf 3326257) (lf 891813885987192868) (lf 3326257) (lf 3326257))) (node (node (lf 319523) (lf 95665565057048) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 105013292957716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 6936642381429482881036) (lf 16846266603) (lf 16846266603)) (node (lf 3244397) (lf 882803388063301680) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 783718705078321192) (lf 7674728341350577111096) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 9298086840443081441308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102157552558725185994768402) (lf 882808887433527356) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131113) (lf 747678905225494548) (lf 8121131113) (lf 8121131113))) (node (node (lf 3422724115) (lf 1135023667417153620) (lf 9003074068540780544074) (lf 3422724115)) (node (lf 4362543159) (lf 864791192066850870) (lf 4362543159) (lf 4362543159)) (node (lf 8120868889) (lf 936825693675814920) (lf 8120868889) (lf 8120868889)) (node (lf 3350935) (lf 9002947938064399990804) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 864770301345923088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 105013292728328) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1098976173398310920) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1098986069003108388) (lf 3408193) (lf 3408193))) (node (node (lf 96218610196615) (lf 1135009369000722456) (lf 96218610196615) (lf 96218610196615)) (node (lf 7046995977) (lf 1044940126843371540) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 936825693676011532) (lf 16980484331) (lf 16980484331)) (node (lf 3441021) (lf 945863679390810160) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13624254603) (lf 963865988708352046) (lf 7674728343549600366652) (lf 13624254603)) (node (lf 133603213631667) (lf 9297942731852075089960) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933397) (lf 1062957271447494724) (lf 5704933397) (lf 5704933397)) (node (lf 16846119099) (lf 1044916484390125588) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704458261) (lf 963849490866044944) (lf 5704458261) (lf 5704458261)) (node (lf 66524279021593) (lf 954865383637680186) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126020867820241098) (lf 990873288056143880) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408153) (lf 936839987327189028) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 981863891657768976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115624272032) (lf 115455096930312) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778560549) (lf 1062952873400696840) (lf 6778560549) (lf 6778560549)) (node (lf 3342667) (lf 1062970465587003428) (lf 3342667) (lf 3342667))) (node (node (lf 31339370061863) (lf 981897974504865816) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 111057050353700) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960233) (lf 7674647252368028483596) (lf 16040960233) (lf 16040960233)) (node (lf 878301992559493136) (lf 1062963868517138480) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1204359) (lf 107215269134360) (lf 8560172053591711318066) (lf 1204359)) (node (lf 15570763945) (lf 6715398554930970476572) (lf 15570763945) (lf 15570763945)) (node (lf 100344237589254090412032012) (lf 1098971775352168490) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 7453376395475658784780) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 7674755369545411149892) (lf 5301739535)) (node (lf 7852204069) (lf 9298113868637915480104) (lf 7852204069) (lf 7852204069)) (node (lf 117112149942421) (lf 990906273606893648) (lf 117112149942421) (lf 117112149942421)) (node (lf 1139548160517701820) (lf 7231970434992514236436) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14429642887) (lf 7600815242275805528080) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393243) (lf 113257751363660) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 882796790993436680) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326247) (lf 828760191729549348) (lf 3326247) (lf 3326247))) (node (node (lf 2214830097) (lf 954855485616750616) (lf 2214830097) (lf 2214830097)) (node (lf 5839118407) (lf 945832893937762316) (lf 5839118407) (lf 5839118407)) (node (lf 9076870068535266164902) (lf 1062963868517138440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178845) (lf 9003074048749571244070) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 9002956961756329164850) (lf 4630618117)) (node (lf 15906349197) (lf 7896071240443822080028) (lf 15906349197) (lf 15906349197)) (node (lf 1071970524325265550) (lf 882803389875388466) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135041812513980628) (lf 9003074034455920082956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175837705) (lf 116561319460940) (lf 8560226107782356140102) (lf 26939175837705)) (node (lf 101717107957911) (lf 963865983540887598) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211594469526) (lf 1099005865245966440) (lf 118211594469526) (lf 118211594469526)) (node (lf 8658067577) (lf 8560181044298291658772) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 819734302119346192) (lf 12550627475) (lf 12550627475)) (node (lf 8389140541) (lf 9298122896727891165262) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 120952453464072) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 1062950674377408548) (lf 3359031) (lf 3359031))) (node (node (lf 1400995) (lf 927841584031383576) (lf 1400995) (lf 1400995)) (node (lf 4765294601) (lf 860288693830090772) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 8117234002149041668108) (lf 16040943787) (lf 16040943787)) (node (lf 3285391) (lf 882806686598234160) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1140924421) (lf 92369916100648) (lf 8117459206319666413624) (lf 1140924421)) (node (lf 1071961176664260750) (lf 963856090218020892) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092925651) (lf 990895278490615868) (lf 133605092925651) (lf 133605092925651)) (node (lf 2056315) (lf 9002758786880050085908) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 119859854639194) (lf 9003056057440805912656) (lf 10403094675)) (node (lf 35737953558553) (lf 927841586850152502) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 81366276538376) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195149) (lf 8560280123490093989908) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 79172890886160) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 12818186248) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 909828284765110280) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1098987168514752548) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 963875879145439256) (lf 100617059360903) (lf 100617059360903)) (node (lf 860169) (lf 1098983322371915796) (lf 860169) (lf 860169)) (node (lf 2072813) (lf 1098955282677268492) (lf 2072813) (lf 2072813)) (node (lf 3383707) (lf 1098986069003108400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624369291) (lf 107214061633582) (lf 7453376421863937851452) (lf 13624369291)) (node (lf 1089973376418857106) (lf 7896044225443127574568) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 945864779774967878) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419804) (lf 7231925398996240449556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 117108525670533) (lf 6198808649475800924176) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 1135009369001230394) (lf 12886417590) (lf 12886417590)) (node (lf 1126020317460381850) (lf 91262015537160) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391773) (lf 801734195516096548) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 783712100156669976) (lf 221207) (lf 221207)) (node (lf 614467) (lf 129755190755336) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 936856480001851400) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 1099008059235991588) (lf 3408207) (lf 3408207))) (node (node (lf 57727112241161) (lf 116556286296088) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688581) (lf 120959097602084) (lf 51132458688581) (lf 51132458688581)) (node (lf 130857723298000) (lf 7674674273965792755724) (lf 130857723298000) (lf 130857723298000)) (node (lf 89619861962768) (lf 1062977062656868400) (lf 89619861962768) (lf 89619861962768))))) (node (node (node (node (lf 1335435) (lf 113262784528408) (lf 8117459203021131530290) (lf 1335435)) (node (lf 10994736881380117200906) (lf 7895990175650529263644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 103360468844592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 8117477196528920117260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 927848738507571264) (lf 8707773037675025088580) (lf 9731956875)) (node (lf 7852236821) (lf 1134999473396580392) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206549) (lf 1098992666073096272) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056863) (lf 7748479269057321205780) (lf 1056863) (lf 1056863))) (node (node (lf 1677893641) (lf 756683910288834576) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029098) (lf 116556286296140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 1098969576328445960) (lf 139103053717661) (lf 139103053717661)) (node (lf 3309867) (lf 909824986230177828) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 1134999473395925016) (lf 4362346513) (lf 4362346513)) (node (lf 56630687883271) (lf 1044912086343999500) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257833) (lf 1062970465587003400) (lf 15638257833) (lf 15638257833)) (node (lf 3514795) (lf 6936777505910978658346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 878307490923020316) (lf 9003056040948131495986) (lf 10000375941)) (node (lf 129754989936780) (lf 963856087936237596) (lf 129754989936780) (lf 129754989936780)) (node (lf 5436465169) (lf 936846585403932722) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 801722100888141844) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 13087211596) (lf 9003056051943247773766) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 8043708253324154880046) (lf 100617327796375) (lf 100617327796375)) (node (lf 712789) (lf 666609712007053320) (lf 712789) (lf 712789)) (node (lf 3187075) (lf 7748542319452104507412) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 7896044212248988041232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 963886876543598676) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 828760191729549320) (lf 1925349) (lf 1925349)) (node (lf 3522871) (lf 1044938474622779428) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 1135007169977434136) (lf 1368103) (lf 1368103)) (node (lf 860231) (lf 891817739512496148) (lf 860231) (lf 860231)) (node (lf 9224444023324234301610) (lf 747674506507878412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375481) (lf 882808885621522480) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79790579942186610048679940) (lf 837765199141748782) (lf 8560226100085774745656) (lf 79790579942186610048679940)) (node (lf 35737416622097) (lf 6862972514117985091624) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092909203) (lf 891820491177246788) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 756683904919994384) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 864793391090106426) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357895706) (lf 801722100888010760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375377) (lf 9003056024455457079316) (lf 3375377) (lf 3375377))) (node (node (lf 103914654638221) (lf 8043708236831480463376) (lf 103914654638221) (lf 103914654638221)) (node (lf 96716463925156082222497824) (lf 101161445556232) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 1062950674377408520) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 1098989367538040868) (lf 3293509) (lf 3293509))) (node (node (lf 8486285992611741450374) (lf 113254932774936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99739700883462732043010058) (lf 6375735332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958119) (lf 891789696731316236) (lf 1958119) (lf 1958119)) (node (lf 3539327) (lf 1062958370958917680) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9887797105876965343236) (lf 878307492667850806) (lf 8560199080687033729084) (lf 9887797105876965343236)) (node (lf 3825623061) (lf 864783492532666408) (lf 3825623061) (lf 3825623061)) (node (lf 7852499029) (lf 1098987168514957382) (lf 7852499029) (lf 7852499029)) (node (lf 114852565098911132447113276) (lf 8560090972305744085012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 116558232961156) (lf 7084252365015470014480) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 8043708263219759530048) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 101158828146696) (lf 51133398229021) (lf 51133398229021)) (node (lf 3522845) (lf 97859890708516) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 85767007469592) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 860268902083624972) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1062957271447273480) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 909818389160394790) (lf 3162451) (lf 3162451))) (node (node (lf 31338833158153) (lf 1135024762163740696) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688525) (lf 129755190755364) (lf 51132458688525) (lf 51132458688525)) (node (lf 15839592656) (lf 7231970430594467725324) (lf 15839592656) (lf 15839592656)) (node (lf 963877532305375248) (lf 7231952437086679138354) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875928) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 6862945485923151052828) (lf 57727649128457) (lf 57727649128457)) (node (lf 59929625501773) (lf 105014769352746) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846332147) (lf 7305793435686459179020) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 864793393975787578) (lf 8707908141265799938108) (lf 10537246859)) (node (lf 3422855189) (lf 981877083783921704) (lf 3422855189) (lf 3422855189)) (node (lf 64327672045637) (lf 1044946177043005514) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067049149) (lf 7453313349478921994260) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1677910023) (lf 702640714760290320) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 8043744292016778559552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718491165) (lf 114354578292744) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178789) (lf 111055640854564) (lf 3178789) (lf 3178789))) (node (node (lf 1269903) (lf 1134992876326060056) (lf 1269903) (lf 1269903)) (node (lf 125908377182341) (lf 860285394758287372) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257863) (lf 1098987168514752520) (lf 15638257863) (lf 15638257863)) (node (lf 3342675) (lf 7231925408891845099558) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1089541) (lf 8053350424) (lf 8117477217419641045042) (lf 1089541)) (node (lf 12550758539) (lf 819740902141902876) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 115455096930352) (lf 131405666967751) (lf 131405666967751)) (node (lf 112434676557187077582389332) (lf 8560226075896518934540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 107215269593152) (lf 9002956971651933814852) (lf 11745222791)) (node (lf 1499191) (lf 837765196256067630) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1044956072647655516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056439) (lf 7453367392674450538516) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 783705505100316688) (lf 3959660571) (lf 3959660571)) (node (lf 4362575931) (lf 119854821228620) (lf 4362575931) (lf 4362575931)) (node (lf 14832771233) (lf 101158828245000) (lf 14832771233) (lf 14832771233)) (node (lf 3211569) (lf 1098976173398310948) (lf 3211569) (lf 3211569))) (node (node (lf 1581217) (lf 954858784151683096) (lf 1581217) (lf 1581217)) (node (lf 963883583311200390) (lf 105013292859412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 666609713080860684) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 9003074050948594499626) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 89620667629596) (lf 9002857885863061717048) (lf 4765048839)) (node (lf 61026049810471) (lf 7896134290838605381660) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 882810542673657912) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 936830091722522644) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 963886881576763476) (lf 8707854105766852788298) (lf 87970662170764)) (node (lf 9076653869361651826838) (lf 981880384332185646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 882782497342062600) (lf 8120885273) (lf 8120885273)) (node (lf 3293443) (lf 8117504222524730900500) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 7822284257551779889168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 1135026961187274842) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 945853783786012680) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 990899676335603748) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 963872580610506776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436383241) (lf 945837291984273428) (lf 5436383241) (lf 5436383241)) (node (lf 1639378441399517260) (lf 846753699786424332) (lf 1639378441399517260) (lf 1639378441399517260)) (node (lf 3375485) (lf 891820483057057840) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597722763) (lf 927837191689322542) (lf 9003074058645175894072) (lf 9597722763)) (node (lf 1466419) (lf 7895990182247599030312) (lf 1466419) (lf 1466419)) (node (lf 6241820755) (lf 990899676537126980) (lf 6241820755) (lf 6241820755)) (node (lf 16846315707) (lf 891794094777827348) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893651) (lf 79169937670160) (lf 1677893651) (lf 1677893651)) (node (lf 35737953443865) (lf 1135009369000869946) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733373595) (lf 909808493555515400) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293461) (lf 846767993437601828) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730837) (lf 9298113855443775946768) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 111063492804616) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693605) (lf 936852081955274760) (lf 7315693605) (lf 7315693605)) (node (lf 3244363) (lf 1044950569250865188) (lf 3244363) (lf 3244363))) (node (node (lf 31338833174565) (lf 138546787221528) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 107758515421220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 1098955282677366796) (lf 16040911055) (lf 16040911055)) (node (lf 756694357259911184) (lf 1098989367538040880) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1335429) (lf 107214597963800) (lf 7674728338052042227762) (lf 1335429)) (node (lf 127555698237606) (lf 7822176177757792567324) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458639373) (lf 990896932791222314) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 981886984287633466) (lf 7674737355146901635140) (lf 702640716170477700)) (node (lf 4094107669) (lf 8043708250025619996712) (lf 4094107669) (lf 4094107669)) (node (lf 134705007206611) (lf 1098989372571549770) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104127525053) (lf 8560117993903508357140) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282159251) (lf 6862945479326081286160) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 954876376337989708) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 91262686642184) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 127550328537124) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 864783491727163416) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 909832137485139980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1098989367538040840) (lf 16577781959) (lf 16577781959)) (node (lf 3473755) (lf 8560172046994641551398) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 138549404860440) (lf 8117504239017405317170) (lf 4630585349)) (node (lf 12684976269) (lf 9297996768450533867548) (lf 12684976269) (lf 12684976269)) (node (lf 936862535504150670) (lf 860288695843356722) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 138554908754148) (lf 8707854071681992327180) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187857) (lf 113262784528460) (lf 8707908145663846449220) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 1098999268176199772) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023615) (lf 8707745989688981749780) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 783705508053106704) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 8043735292514105196622) (lf 8389107771) (lf 8389107771)) (node (lf 1704096) (lf 111055640854536) (lf 1704096) (lf 1704096)) (node (lf 3375413) (lf 936849882931986468) (lf 3375413) (lf 3375413))) (node (node (lf 352291) (lf 1135002771930857496) (lf 352291) (lf 352291)) (node (lf 5436399685) (lf 81370236190740) (lf 5436399685) (lf 5436399685)) (node (lf 15906726091) (lf 7231790286609372577804) (lf 15906726091) (lf 15906726091)) (node (lf 3260781) (lf 936846584397054000) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355901063) (lf 819747502097350696) (lf 8560172056890246201400) (lf 13355901063)) (node (lf 96218744414351) (lf 8043735265026314502172) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 891816086688284732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131065) (lf 6789149498030877360148) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 8560280156475442823248) (lf 5570207763)) (node (lf 3825655849) (lf 981884780365316150) (lf 3825655849) (lf 3825655849)) (node (lf 991257) (lf 1044912086343319560) (lf 991257) (lf 991257)) (node (lf 3211529) (lf 8117513229723985657876) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 9298023783451228373008) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 81370235961352) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 846777889042399240) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 909835981346619428) (lf 3440961) (lf 3440961))) (node (node (lf 127005338443943) (lf 105558217064472) (lf 127005338443943) (lf 127005338443943)) (node (lf 860241) (lf 1044916484390510612) (lf 860241) (lf 860241)) (node (lf 1941739) (lf 990868890009763852) (lf 1941739) (lf 1941739)) (node (lf 3506557) (lf 990899676335603760) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11476787339) (lf 981880387217866798) (lf 7748515319844572790844) (lf 11476787339)) (node (lf 837769598262853778) (lf 7084369471799921393704) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 1098986074036666436) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 1098959680723877908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5704491029) (lf 981863889643962384) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719529) (lf 9298113878533520130106) (lf 106115288719529) (lf 106115288719529)) (node (lf 990912328639266970) (lf 1044916484389896200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424537) (lf 1044926379994693668) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 9298140877041540218896) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 120952655151112) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 1098981670956531720) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 1098999263142838308) (lf 3375437) (lf 3375437))) (node (node (lf 26940786663433) (lf 113257751363608) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 114355585286180) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960209) (lf 9002812825677532119052) (lf 16040960209) (lf 16040960209)) (node (lf 837759150552727568) (lf 1098992666072973360) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 1335431) (lf 10939367448) (lf 8707746006181656166450) (lf 1335431)) (node (lf 1400875) (lf 6862972507520915324956) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 105015306240048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224480056519836713138) (lf 8560181039900245147660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 105564055633984) (lf 7748542345840383574084) (lf 5301723147)) (node (lf 7852204053) (lf 963862687287787560) (lf 7852204053) (lf 7852204053)) (node (lf 134704470319253) (lf 1044949469739343952) (lf 134704470319253) (lf 134704470319253)) (node (lf 1139544861982818492) (lf 7305757411287486660628) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14429905047) (lf 7822176171160722800656) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1135020364117164108) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 936839987327189000) (lf 16980353237) (lf 16980353237)) (node (lf 3162411) (lf 846774590507466788) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 963862685005709336) (lf 4362346525) (lf 4362346525)) (node (lf 6912860231) (lf 990896930777956364) (lf 6912860231) (lf 6912860231)) (node (lf 1908841) (lf 1098992666072973320) (lf 1908841) (lf 1908841)) (node (lf 3244381) (lf 846770192460939306) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2483200005) (lf 819744752848519196) (lf 8560280139982768406578) (lf 2483200005)) (node (lf 12617859212) (lf 864776898415689756) (lf 12617859212) (lf 12617859212)) (node (lf 1712209) (lf 891817741525762098) (lf 1712209) (lf 1712209)) (node (lf 138554908639444) (lf 747678904554389524) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 44531361882121) (lf 117660831105100) (lf 8560280150977884684358) (lf 44531361882121)) (node (lf 135802102669491) (lf 981880382318805038) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254360342678) (lf 1099005860212703327) (lf 135254360342678) (lf 135254360342678)) (node (lf 8658067521) (lf 8707754996888236507156) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 819734305072136208) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 981897976518230094) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 127550328537096) (lf 942187) (lf 942187)) (node (lf 3408183) (lf 1098979471933243428) (lf 3408183) (lf 3408183))) (node (node (lf 1466531) (lf 954863182198259736) (lf 1466531) (lf 1466531)) (node (lf 663623) (lf 860290892853379092) (lf 663623) (lf 663623)) (node (lf 16846250187) (lf 8559955859918876213260) (lf 16846250187) (lf 16846250187)) (node (lf 3482023) (lf 936849882931986480) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1677860873) (lf 981877088682983464) (lf 8560181064089500958776) (lf 1677860873)) (node (lf 1071961176664227982) (lf 981870488727535644) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211795902611) (lf 1044940129527726140) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615707) (lf 6567806583544469602324) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1135026965952036954) (lf 9003074071839315427408) (lf 12013707411)) (node (lf 66524816023607) (lf 1135007169977974838) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961290) (lf 747678904554258440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 8707854076080038838292) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730843) (lf 1134986279256686608) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 6375735304) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 936849882931986440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 990902974870536228) (lf 3178821) (lf 3178821))) (node (node (lf 127005875364007) (lf 981890277923356696) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 105014769303588) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 9002758782482003574796) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 936857579513495600) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13624500363) (lf 1135002774548742190) (lf 7674737350748855124028) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 8043618178033072422952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 990900776048754758) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658419772) (lf 7305712375291212873748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85771907383428) (lf 6420169578360718196752) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416630952) (lf 963875879145537600) (lf 12416630952) (lf 12416630952)) (node (lf 1810525) (lf 93461307228168) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 828755793682972708) (lf 3440925) (lf 3440925))) (node (node (lf 778267) (lf 819740897712504856) (lf 778267) (lf 778267)) (node (lf 680003) (lf 129749620613128) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 945863679390810120) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 828753594659766310) (lf 3457359) (lf 3457359))) (node (node (lf 31339370061861) (lf 1135023662652096536) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710789) (lf 120952655151140) (lf 59928551710789) (lf 59928551710789)) (node (lf 15973843176) (lf 8117396131735627300876) (lf 15973843176) (lf 15973843176)) (node (lf 927831143100301328) (lf 1099005860212703280) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1597579) (lf 116561319460888) (lf 8560181060790966075442) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 783712105122873372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 107758515421232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389599349) (lf 8560199054298754662412) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956871) (lf 954870336271843392) (lf 9002920942854914785348) (lf 9731956871)) (node (lf 7852040213) (lf 7084369475098456277038) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 990907373118521426) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007735) (lf 8560136008302017871892) (lf 1007735) (lf 1007735))) (node (node (lf 3825410069) (lf 9297915697060171284496) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 1135023662652096588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 828755793682972680) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326251) (lf 936846584397053988) (lf 3326251) (lf 3326251))) (node (node (lf 12953329821) (lf 837765192095219736) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 1062954524816015372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241449) (lf 1098999263142838280) (lf 15638241449) (lf 15638241449)) (node (lf 3162467) (lf 7231925411090868355114) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221601413) (lf 89620667269148) (lf 9003074055346641010738) (lf 13221601413)) (node (lf 129754989936780) (lf 981870486714155036) (lf 129754989936780) (lf 129754989936780)) (node (lf 5436448785) (lf 990896933328093234) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 828743699055018004) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 138549404860492) (lf 9003074066341757288518) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 927837188803641390) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120885333) (lf 76968229961736) (lf 8120885333) (lf 8120885333)) (node (lf 3195139) (lf 8117477200926966628372) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 837748703581650960) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9298122900026426048596) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 882803388063301640) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 1098981670956531748) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 864793387331960856) (lf 30239724216359) (lf 30239724216359)) (node (lf 581641) (lf 909832138022010900) (lf 581641) (lf 581641)) (node (lf 1941613) (lf 765688905285795852) (lf 1941613) (lf 1941613)) (node (lf 3424633) (lf 909830483788398640) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2885787659) (lf 864786796906020910) (lf 9002947957855609290808) (lf 2885787659)) (node (lf 35737416572945) (lf 7084333443002902364200) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929188018558074372242) (lf 891820484734795844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599019) (lf 801722100888240148) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 783705503086870544) (lf 12013756563) (lf 12013756563)) (node (lf 8120705081) (lf 9298023806540972556346) (lf 8120705081) (lf 8120705081)) (node (lf 121510733439179) (lf 828743699054886920) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408145) (lf 9003074038853966594068) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682637) (lf 927820696129224720) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 107764957872136) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 1098979471933243400) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 990906273405468708) (lf 3342661) (lf 3342661))) (node (node (lf 8486322021408760414342) (lf 116553870311448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 105015708942372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958095) (lf 909804095509233676) (lf 1958095) (lf 1958095)) (node (lf 89619861536784) (lf 1098987168514752560) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 9887797112474236461066) (lf 954870335600754742) (lf 9002920938456868274236) (lf 9887797112474236461066)) (node (lf 7852204083) (lf 7822284270745919422504) (lf 7852204083) (lf 7852204083)) (node (lf 6241820693) (lf 936859779543466058) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792886373586534460) (lf 9002812830075578630164) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 954848892909928580) (lf 702640711807500304) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 927847084408291392) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 103358119837704) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359007) (lf 101158828245028) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 927827290380009496) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 666609717040283660) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1098986069003108360) (lf 7047274535) (lf 7047274535)) (node (lf 3195219) (lf 936839987327270950) (lf 3195219) (lf 3195219))) (node (node (lf 57728185999397) (lf 119854821228568) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 129749620613156) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 7305757406889440149516) (lf 1990771) (lf 1990771)) (node (lf 981874338628845584) (lf 7305739413381651562546) (lf 981874338628845584) (lf 981874338628845584)))))))
set_option maxRecDepth 524288 in
private def p25756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e863d085388f3f1e7c29c47058f4e14e2381c7a50a7105ee381817a8e031c140bd46ff8e0205ea365c6ff02f5001e36580068d8f1b1c00346c38d86001a35fc6bf000d1aee35d8006a32f010424d839086070d341814307869a0c1a184c34d0611136e29084da8837149420d441f8a4a107a1eec37507b90f861ba83e087b70dd41ed445186ee1142767c4831d9d17361bc85cca3030d548c050df86f2437a8b9c1b522e545c61bf9170a2b316a48ac513786fa44da885c371221544ae0d0912aa20f06dc8835131869a44c2873c37d21cd0e361bc838ca2030de488050f986b243e2129c35904a50e2e1bc838a87230de41c8438986f20e221f4c37d07d10f9e1be83e685870d5c16142c786ae0b1a164c35705910c8e1aa8322863b0d5418e431b86aa0c6a0efc1b303bd076e0d981da83c306cc0f0426f836e09ba139c1b704e5118e1bf846283b306cc0ec43ab86f60eaa160c35705810b161ab82c484ef06dc13b4271836e09c213ac1b704e908b60da822c875b0dec1d643a986f60ea21d2c37b07490e9e1bd83a687d70df41f543ed86fa0fb2230c37f08c10d9e1a98366a24b06dc892510d86ae44328cac03f21d9172e0d985ca871f01041c751938bc217ea377c7c10ddd464606c80fea31f151c31747398f821ce28c6c049032117462f085f68b9b15dc1c841398b9a17442ab4101827204028c5c0a7014600928c4c5170a55461e235848509023aa28c2c127028d460e2b785a08dfb1d5437e51818cc60c728bfc5890b4145f62ee85db0aad1efe3e087be9c470fdc2088e22a14f3ac423690a6a2f71a9c348517986fe0de425351778baa1a4a7f8cfd51cde11dc7f8517593ca01ec478517386fa16ec2ab431f86aa0c7a38fc7490e3d45c606c84608b2316442c686b288bf0dfc06c845e8da31e6c368516f836616240ed516d8a72072436687a686430d54190516b86aa198c190416d826205b28b4c6b50c3e19e212bc35904ad459e1a9819f06cd459612991638bd217942ab5161835e017c10e4dd9824204746d540bb8176376470683f71c5d376605d8dd907ea38426ecc3fb0177388470e840d1c1102de05d8d27016e376205dc0b90176330a8afce61023a349a72ccd1f023a3962364c3750b521b248ac515d87fa0fe4855515b806a45528acc1af00ca08728abc6310c12128a8aac56507091d763cd875c8dcf1e6c37351538aea1a2c31746e98e921ba28a8c5450a8e19ba8a7c53d0a7e19ba861c59321854536077814686d30d4c0d38368a297069c1b551498d6e0d7a0d1c1a306d5451e38b8706a28b019410d5143834e14ba8a0d1410ad6159c85951419e96158c7a6513f83f207bc77451399e0607a47bd42af869e0aba390c7d50e41393671d81e91c991bd63e586f48cbb197c32e85569eff3c247bf81e91a6107760d981dca1cf01b41f550c38366439a84acfed07ee3f82714ce29214a44e484a4e29a1860fe41fb8e28a187430c2088e1aa27b16dc1f583e7003a19942ab436d86a60db289dc12909b944e61ff83f71c151ea605587a8a26f01b41f651358b6e155a899d133214a103c7145133881a104c70550a19c4a434420890a0a263196c0978306a25f0d54335912d8bb61aca895c5190a5544a61aa866d0d650e36020838ca24f069c1b651258c2a038c13946cf8e121f1436751238bc217e2890c03d01ed447e06b803d02c603da88ec5c722371eb43855119840206ea88bc6730826172288ac1fb0375444e2d285c4a223169c2e2510f8eb21eb63dd87aca21b192408b82c48ecb1d943e18756a21715a401c848b070944262f686b2a20f184c3368274a20b192408b84b6a2071d943e186d2a20300fc1c650ff8282104c04150fd8bbe17e287dc18102fe095c35682c6a1f3178412b41018cc213c207dc101001a03ea87bc37d21ed172e2c4820b057201340ef45c78b9614c42e350f5a1ea03da87bc5bb00ee0faa87ac0d501a60642879c3790aee0e323d4c5eb08611c561bc8421071a14f41f5425586b20952366c6cd0e291d8e3cd87628ec31f0c3b246bd8d7a1d823b8c7b70ee10e3e1bc838e8e2f1f0c38b478387f63f3a362c6c50f051b0636087a88d930f7c364871ca1e317243b287c30f551c4e3e28712a1df15c42b98f4c871f15e41c750ed86f215cc1c6438f893e0e3a128c35904a100be017802d0052009c8768dc90ed70de41c646c98d921daa876cdc90ae63742388c7c30e211c6e3dd871a8dc31edc37050eb82220454012410f8226043c012436b86a60daa874c09304ba0302873c05103bd18de39f87d50f8d0d861a583608c6318dc29f8630959b2b3416f82cd05b629c2566d0e7159a0b3c54150e785a60b8c5375051a0a2439c17282d31361439e8288acd05a22762828c2df059a0b744dd504b881a3642804d00920b21044825500987fe0fe4828500785660bd20ddc1ab037538160d9854704da0782142c2852012401a6f4cde91b8e0a247025009a1ce3cfc13d9008850b0a141488279051a3c9a872d0e505220a3478950e784fe0a5478b50e39e020a247d55007a1c60a16803828505363c52803cf370502401a872ceff05363eea871cf291ff60a2482350e1809201340c850df807e0e4286ec03d01fd3b3e234847b1d9d369e86e90df005200b46d350dfa1ba33540198cbca1bb00ac0188037197d) (q (ReplayFast.packedGroup 6 0x4ae62c9805103c14ade00981e0a56b16bc89b52b38ae60e32958c013011d4abe38587ad0b894ab6030870d0db20202955c42121ed4aa60308080a1bf15e424c90dea54f0d541ab80e30c2a09da952c57321bd4a8e3d685c2a54315bc3b5529f8c1609c2906d20d01014a7602f8080a537006c07e52998b4e458236bc6d70e154a5e2b88632a52b059486e52938d1218d2948c68f06914a3e1a9835705e94a362c383aaa517180c068844ea5130d5c1a99050980b0d5c1a982f520a23012943c671027e0d22942c60922e14a0e1ab835305e14a06220852ea4ff0cd43e147a3869a19643d151d9a3b206ea22ec5470752117293ec1b50366094a22ec45d097547f630991fca4f7196433d5231804a462c918527980f606540a452778af2440293ac25504ae08940e78556a4e70694222852ea403026c90052718d5a17da04fc13b0cda13c204ec09d013e0092937d1a106c549b60938659060d18fe32382c8821b18fc08682b0a4d71d043d352699402431c4e552679fea36840fc8f70a38307f478750c786624702799d0c724ce3ccc0fc8fb8a4cf081c1008efea18f349c6ad81fb19f9426608b84ba81c302ec3e590990822431a06ec0e101ba0642932c19b066a1adc16e835ea24f0d5c1779126a4c717ac0558432a4c3492c142524d893e18ca37fc10d0c7e05ec39d82ae8167114c25b40b1824e0d340ca80b3028602c405a86ff0dde048a059c6f70de61bbc36580b3024504de926813704dd497e2ba862ea3bf06648ef525d80860722921c5eb2485496e0c582c8a49b44949268270a4b30d0c8a5525781d2064c0a352558cae19ea929d235028d49461448d3aa49f0cec8a5524d8c2613c20b6c33f02d944c61349130a497035c13747d3822e12e239ec73d0fa5492604a8093157d075612b81cd03aa0bda923d18b04ad49161bf837d09dd490e0558256a483005407b523f8c4a03bc76c523d8e021dea91dc6590cae2bca91cc2ef06d948de8df8148a46b1bec3a351c1824e19648e08148a46746fc33c523184460952917c7490e8d48b60e5825304a21ab40c582c6a457114c88251e9867647a289fc0ab227d48a636d875ea44f1b1c38e52258466448a911c1a10a5947fe1aa91fea443111c253521f81ae03f284ad0951f9548760758144a4370d8490cc149242f1bec3a852158baa448a8f4c22106d605f40c091e8a427069404580c6a423085c8f3c1270662479a907c78d0ee9483636d87b2a417378c6ed83f51bbd48261108236a40f0fe47e952058c821aca901c3d92403176420e51ff8cce0c7c8fec60f0d65067e0cf836aa3f7176412451f9a3f2103c1fe8fc8a3f33f3c1fc8fe2a3ef16e411651f58cd60c828f9c6610a1e1a528b5c2212386061c8b551f1824e0ca40a451ef866e1adc1b051ed8126097405f51eb8b3e17da8f4d1c30d520c828f3c659061147962bc8390a3c71adc1b0867b23c31ed43a651df80ae03028eec03f0715476e0d3852aa3b31c3c3af51d78a1e14aa8eac65b07b213728e9c2250b79474604d841ea39f10dc29451cd8cda13d28e5c5d30aad472629f8272a38b097404991c4a38f00f404751c586c2468405f51c3844209528e0c67b237f1bf43e851bd845a08ea8ddc217047546e62c481dca36f15dc1c451b58342146c29651b3834214ba8d8c13309e546be02c80c0a35b164c1d551ab8cae13728d4c7490f9d469e0758146a34b1ab425c51a38612085c12a51a18dc61d428cfc51b22b546760509144a33719842795199872a107a8b2c1a50a551bb637a86eca2bb069429746f18de21d428adc1a10a5545563b986dca293028411091458bc2095289fc5eb04a9092e2ec824aa27b161c2d04ff1a30e3fc289dc573071144e6362875aa26707d4787512d86a6449a382c71f0e09445e36387028beb177c2fa51158cae1eda87fc5e104a543ee071861504e943a6004801501fd429e3da867ea1430d648b247dda30e429a3edd13f22711f6601890fe8faf158c88b47d5a26642823e5c3ff22b91f26208915a8f8b197c89646c980ca1b223e1c34b22911f061b891548f7716a48a247b78a4244ea3cec18321f51e6e1be913c8f23158488a436386960d8a124c351049108760d7821c843f06bc10f421b835e086a1f1c37507c51d560ce90e885630d3c15841c9835a07220e3c1ad038d092e1a8824a87bf0dd41ef42ad869e0ab2155c34f05550c161a68304849b0d441264219835e08621afc34b06bd0d761a5835c870b0dc41c2444f86ee113a1cfc373073d112e1bb844a889b0ddc22644d98a42136226ec52109b91076292841c89af148426b47018eaa1c023a9c7550ea51cf63aa873c8dcb1d54372417b8f3a05ea37dc79d0df51de63ce87788e931e743c846e38f3a1b8a378c79d0de1001e3a480068e5b1d24396470f8e921c3a36dc7490db51b1e3cd86c68db31e6c36c47858f361e123bbc7b70eed1c8e3db87228e671f0439947b58f961f223c6c7cb0f191d063e587408e631f2c39847a38faa1e8a365c7d50d951e2e3ea878a8ee71f543b9473f8faa1cfa39ac7d50e691e663da87988f2f1eec3cb47678f761d9a394c7bb0e511b5e3dd86d68f131f143c447278f8a1c9a3cfc7c30f3d1aee3e186ba8efb1f0c3be46a58fb21a923e9c7dd0d491e9e3eb86a48f4b1f6c35247a38fa61a9229cc7a30a71) (ReplayFast.packedGroup 6 0x33ea6e2c3ab19c9370e2568ce49b7f0e1c1c440b9817234ea637c56103760a1c14981e303d635346af8d1d0566442c2a381de987716bc1f543998b760fb21c3c03f0082009c00585790aee0e1c2b981c908da0e62619c5a507fe17125dcc06107fe01f21ccc399186522c60fc8e6c87330e642358cf2873314f42ac8399116211ac76283eb07823ae421083d31d9922c6458846b1dbd22c6458846b1c9522c61ff85a504024abc0dd439988d636ea0e4c00d187607241ea83988e0b1c1c0dd46cd861609d235fc0610b4a43c21ccc37719e233546798cbd0c020e622bec27505fa0c2c94c8cd8873306ac29f855905120a6c14a8cdd19c2337c139827505660bf41858cd719b215fc2d387052531072629f853d0ab214ec013800d0016002406781c90c021afc14f8d0b197e0a7467f83990f0e1c7c1458cfb04ea0bf4185929919ed0e661bb844f08a212ac26983ab07da340c682857d00c216941ff88b10732445a35fc53f0ab21afc366829f0c02033c5dc828b07a614f429d8f1f1b7e1e043b38dc307fe3c741f5842118dd370e1e98f1f0a760f0478d83a9185e106478e80610b4a0f7a6dfc44f09560eac637c3c11e352ee61458f248d9b0a7c3668601019e14fc29e85590a760a748e4827503ea08241e0837717721c743c2844f08a212ac26983ab07da31ba5dccbb905663cca366c53b0ab20a7c30080cf0a7e14f41bb829d052e09cc13a86cd0f0e113c22884ab09a60eac1f683c118df0bf47968f391ea63d3c159830b07fe3bac77d88b10afe4b4a366c2fd054e1c7c3668c6f17720acc79a8f2925320c2c77b4bb985fa3bc494c8ee706163b8235fc60106ee2ee435f4dbd8566077a637c57f24b92ee614f829d052e09cc13a8dd31b8e371415382b3061636f46df81ad0afe07d402185a722d91afe145829f1b85072629f8559004e003435f8dd519a607241438dee839337541498dfb040209cc15382b31bae15fc02181c9177206ea35fc0cf0a7e009c006837718de3dd46d281ab04020a4c8338287207e0a64139827521160a9c159830b1f2a3e9c2bf804300be072438986be98df14fc2ac8027001a0f546868287053235346b7910b04ea347417e830b03d631bc691510b852609cc1598d5ea1e30ffc1ef4c45856609ca61dc53f0a7600340048c3b1dba39246778c45075642661df8eb498df169c0dd914722c131162239105051209cc73e4c3b888e30ec1d59105188a3dcc143827320793116145829f04e63c8a61dcc3b1ea20a7c85e4c3b877e368c14f8d08986711b42358edc9863192484c4c2f8a7a14ec21083a917e3004c1f54b8980c216941ff90f107bd0a060c18b8705022e245db852a979315b401d81ba978b07940dd4bb98e261c225dbc35506a6059c6374bb589be45c25d8d2cd17ae2ed45d88281176d2ec65d8829918612ed65dc8bc5259a2f5c5e4846517e2442c11a8bb497e32e1c1438b7c979330ec6224bb5a49615b401d8bc9070a1d7c3878c2f176a2ec25e4cc2f179210345e84bb997724b325e2d2cd178a2ee65eb8c33050e2ee25e2cbf1259a2f5c5e28b7d17ae0a1c5c34bd587ee2e7a5e2cbc508f62f142418bc9221612045ea5137832e486a5e2d137178a31165d8829f188944de5e28c3b85120a1c5ea4bc58ada00ec5e28c3b1762442c5e483f5070a1d7c3878bb4987744dc143823518852f165e28c3b050e2efa5e2cbc5046a492e5e8828718852f162b6803b226e2ec45da87070e1a1df43ae8385081a2f240b4868d0a3e134c26f8bc50c0703443014bb58ada00ec1ab8353037609ec0f182f3176944de8858c2f850e15b401d835706a630fc20683850ebe1c3c0dd829303c60bcc617510b86aa0d4c0b48c6f8d1a0d22301c60308a12fc69668bd717e230c45dbc287176d30061fb85a50b912fc69668bd705320a045d843638d720d8a5f2c40d0f812f865d3848b18012f5e63792d917024a9c5f88be506aa0d5c1ac835304de492c13880cb00362e9c2ff854d0c1608b46008bd717c244dc1a48169046a442c5fa867317f944de6008bf117ca2e9c338910b846a2ff42d3910b0f62170a885c4770f0a1d74228910b09a60fdc89b8bea97c330045d3829d17c14b6e38881c6a5b331bc96c856917c94b66637835506ae4a7c60052d7801a006c04752bb870a443c2e24c6f98de317495d829f186e0f2c5bc52bb87962d32637cc5d04ce2ee414f8c6e98bb0d541ab924a980b2d640de820c96c7153413847d78b4e1f5a5afc7b10db231e25accc0516b22d8c95d8c5d077e2d7a5b1d2bb07960ec45b152d5848208dc2d8822ca5a716a4382915898d331a42b0855f17c931a6634856d17f14b460b380f8a59f16bc87352938aea4a4a966c35706a62f7e8288bde988f0d5c1a9905105ea311a965c54d0c5d2f7e17a8bdea593002400a80fc98df0d541ab8c6f253e30ca963c06b04594b160b4823898f3017c03e4b718b7601dc1164b59980a2d642b992bb16e20efc1ea8c7896e32d8c1de8b70a587279495fd2bf15a14b062a283eaa57f0b5495ec2d915f12d666028b590ed530de1aa8357253d2fa60678601089d1b3e36781ba977b149404d817a96b34aec1aa835706b20024006804103c2151c2c4827716b22ef45f48287186d2d665ac8bcd07822d325acc35506ae09dc1df8b51050e2d6295dc35706b2))) (q (q (ReplayFast.packedGroup 6 0x367e06b82748d9b182c36646c38d8a1b0a67bc5a507f613541ed4cd78aee465a637c3f907092d3630582748e3700ec8ec83848c270b2417a45ff8c1618ba2cdc09b23f515f61fe8141147914e61a386948a6b196c93591308a67478433c45158d12127431845138b5e0f9a215c66d02760c821cdc337066226fa1b2c5a50aca4aea10cd1f9241507166d48e6907f239920e1c051235902e60e2804119aa02e46df81c3052e33f414e8cff16f2033c5a8860108ca00340058009088e12941cd8d0507d60fb426984e70a2a139428984510f0e1c7c1b282fd061633dc02f821919f244fc1228cf505663814139436584de0d2415b82b506ca064421586b28737010466a829719fa0a7467f8b79019e1804013800d00120ddc03085330f0e1e04362871f0ece14d468585630b4a1afc1cd81ad035e33d467b82b31bae09ba1cdc419000e0e6c29c4535846233dc0d791590f7633e417e824504de0acc67a45338082335414e8cff16f2033c3008465001a0ddc227853318de12b467a85470af6340c0d682750b0e0bf41858d0919ee1574969439b8af60e6c6fd4533808233540678465089e31bc25685931a050e7622085fa838b02e414f81c4843f011c0e341c5817201045bc80b90082071414a8cde838b010410f80b90ad618046df8465004e003400481c503761c1c384877d0d82113c25584ad19ca0eac2bd858707c233ba0e2c1e3073a36f40e2439d8a8e09cc15981c5838a335a10fc0b90082009c00480d1019e337410f87070ad60a5466f81bb03c6336c3c881e519de335c1cbc5891b79087e00580410386033c0688cdd017215ac0d586011b7e003400483770e2e1d843be829b19c2087c678857d0a8e0e741f68ce70b4a1afc3cf841907520e5c672439d8c021194020800909a6112c25583ab1b85087e067804101720a5414d8ce101a200140208cdf0e2e2d3466e856b004e00340048231043e336466d85470c1e184c8848cef0f2207ec38486c1073a0f86326859a873b14d42bf821b19ae090c15981e0843f08c413a827319b2336c17e82b30432091466b41c381720104013800d0b4615340e180d1019e337466a821f0e0e1c5c14d827519c20bf4185916119b1087e2b5854d052a09cc66f82b319ae06ec0e2c1e519b5070e6df80b907c215342d1860108ca0104013800d00120ddc0e28cd519ce06ac2b58061043e1c1c5bc829b052a09d41398ce119be0bf418582b319b2335c8b081bb25a61c740e186c6843f15142d183770efa1e7c35d844f09560e746e241c59b7e02e4145829f0a661c6c1f085450b461804013800d00120ddc6858d0519f616c40308cf718de1e1c3bf87850e3e001c3c485ff1b3e1c0c0e2829719f907162a685a304ea09cc17e82b3043e071467a4d9f8b5a2d442a684650aba34246cf811f19fa09cc15b91089b3f18842684c6f88ca00242ff844e8e3706ac0d78d0b0b6233da299c533053a1534006829f19ee33ec3668cfe8a67017c0d780270ac615342d1860108ca0034004829f19f61c6c29947a18e820c1a1f0c009001a009c020838708ca0f822ffc4ab095a17fa38dc5450b460ddc38e871b0f0a1b1c3d0844f09560e742ff43e187c22de65bc8289051633525bcccdd053e33ea1f0c5bb0b5e15342a2860106ee09d413982fd07c233546858cf7019e0a5c0d7805f253233f438e82b30f0a1b1c67a844f008e12ac2ffc3ab1a050f862dd85af0a8a168c0d5829f0ad60a546788cd919be4a6415987170e36335c38387a1037615fc0f185a119dd02e61c38041004e00340048cf31a1a0f846d2856701721c1c0dd8c6f1b46078c8bf8d1d03ca34ea05cc04119e6033c6868dbf08ca0f846d282991ade02e46c7800d00161c5c3be82871a9a2de41f684d308a217fc7754b798a9a16ec13a8d2305fa4a621f0c0b91b1e34340208cf3019e36fc232800d001616bc1f684d307c21c5c3be84510c0614dc2ff8d4d053235bc1188d230a67458417e827487c336fc00580b91b1e16bc1f684d31a1a06ac0208cf3019e2de42328387004e003c006800906f20ddc3838287053235346b79107046231bc79c8d231b4614cc02f84510f0e001c79285570c1e44221efd1090b0a460a05ccf2d1b4a018468681ab008233cc0678027001a00241bb828705320a4c6a68d6f1abe02e41f98d970462348c2d485f31b46158463787070e2e458417e827504de17fc1598ee11a3902e60058d0d008233cc1438d4d053235bc1498d5f1e5a369403081ab019e36fc2328027001a00241f08c6f1e72368c298853301720f7c36940b980120034013804119e634347968da500160a1c6a682991ade06ac1498d5f07c231bc6d1806100fa17cc05c8d9687bf0ddc3b0877d0d760f7c2278f25083212b41d48d8687c301845bc87070e1a1c5c3b086d9010201f409f8141015e367c34782311a4616a48b087bb07be0f8417e82430832134c1378349027a02b415a836503213ce61438d4d16f231bc0dd8da30bda47f469d910b03ca3472796c04119e634341c38027001a00242b38f2d0e161eb46194f2d80c20ffc2b380cf0b4a06ac1bb8c6f0376368c0f185c50f561aec2d08f258b12161c68e80471b0d3bee2d292ae9dd709d417e830b1dd53bde2c383a89dd74a646914ee18b521c5c35d879f038a1eea6fdc3a91a05375e1858dc78516) (ReplayFast.packedGroup 6 0xfaa9b0d38b26c14e56358806980d2019c0c853938012002c056539180960ea29c7c4bd16052c0658484c916014e362c881e0a717160c2c68212a713273c1c189d2a70f274421c89cea70b16cc8735383837a09329c0c4a309521824317537f81b203da9bec4cb12c94da632b84ff02524da29bdc4c913a54de62628a5490fb205416c887c8fdb1fb416c87e0a16b1ab485a910d022e46b491c84baa6ef1a2c31a5375a4ca480c3bc87509ddb345c0fc8eeca5c3162c9705373813646629b8d10107714dbe0cb833306bd4db60d9820c8c2f116c30b536b8872480a9b4c147237f46fc8b44e55848a39529b3c147028610241fe9200a6cb0b14161811303b94d8e19680b088ab115425b536183c2084a8a6c127065a45329afc6290d214d7687d9104a6b714142f3d25d0662049c92945e38bce178a9acc117186218541645219a4320d7a9abc45526ab12dc259811507514d4e1bf837b096548e60db837f0c2a155a3cec2ef2472072c3ce53518c1218ca9a7c68d0c614d3622a9104840b08141018f32a4430394910534b815a06429a4c7cd0f9e1efc3bc8653077a47429a3c6230c3e2a52989c4b9262612ca9a2c62316554d0e8ea920f24054d0627a818509754cfe8df8146a67b1ed43ba533b87ae480299cc5010c4a19fa68cc1fb03ca346299bd2e104214cd620583f10806427c8738e129ddf081c0f781f91ddd4aee31592baa66717bc8a146ed8dda048a39ec525021218f439e533185960852155c73505554cbe00d932d802a02b2995c16723450aae39f82ab048a0c12994c11705914c9e03d80bca64b07e47245323a2e239141e08b78a643131c48c473d84d2196435a873d241514d61a78534a2e345b48b8931f1ee5468e8d18f651c8e4b961458f1e96f32de4972531f85160a7c7914d4b9a120a246a5531d81d2446298dc6e101794c660be84f0a62f145c254531585ea083a989c11108c14c36986820703f6341a988c18505914c3e084920aa61b3d840fc8d92a2e345b47244e45a2e23912985c50f09e54c2617a8214a60f00ec1c2530588864572853c0df03214026853874c9be340246fc8df107ee37ca981c21103960bd2980c5710ae635fa97fcda11b160ffc6674d818762360297ec3f70f8142ee1df90baa59b4b340dd52fb822e0b1a96dd2db0e0d4a8e951870aa59b4b34383421f8b02087a97cc17f0a5d4bde8648e3107f242ba97ac7270e1206ea92ac197066e1f0a63cc0dd08c11b5e0198c790dae06ea849c129246e49526c2d0931b0a0ec46be509387960efc84952f381d2048a5bccb7919e60a1c6a6414b829605bc0a652f1806e06ea7aac3a9014e094267ad2e900a217ac8d641ed840607b467a49f1898613244f84e459eaa39141458f1aa5df14348ed52eda1f60b227adcf4b1ba60fe47ad52eba5d60f441e18d00a5d73d141e58d0680ff01fc7ad8f4b07ea3db2974c05103b94b9e67a81f11a114b965bc8d0ca5771aa495d4e7f81de39fa971c5cb0321340e1de8d029e833d0468083b11a053d061df83cb1e814b86213805107514b7e0b3915a9e9f3d041fb8f4ea5bb00ac68052d99c6602d46d152d382ce03ea966c7170f754aee28b86909e8f037423140838db22ee203fc07f1e8e0fec7a1407f87ee10347ab40018106000403f4dc9a5763d0c1ff8dc8a57710441fb8dca89ab018426a52a7a16643341fc8e34a543036c13952998846439a942c03506c91b3e01686ce89ab06c426a527586ea4b4a918d27d24612f5e8b192748dff148c37f41d5814e0752140cbd705013bae2b18eea86cb0fdc1b251c5833a471291fc505247d49b601981ba98df00d46374c018aca30025dec3511779480e04d9202a3ab04bc8ea51ed833a47b285ac113216937160168dc4a4d700fc950525d866249b28f7c19723dd1f261b887c88f7706bc3dd524b892e4a1241cd24b1072224c194884a90730cac19b8838a497221c45483311075468621d8095033a1f0c8d080bc840b3ccc0fb82051a1148f602f85a7043548a626f83ec8fa719243e9521b8b061614359520b8c7a0aba8fdc221085547e62889222a3e301ac0338254a3b30a4c14b8d0ca3931ab4354861722f9470602783a688bb0054088845ca35b162c1d451618096064285ac1d1058d0eee101820923810ee68d683b9216a0f041dd43b9a35a45846ba83b91af546b68e490b5235a0eea8e4d1611ae146b685a83d3211d0eee1dd90a2a16b0f1c85a41c78afe071a8d1d1a3050e0a7c81851a39d9a0a2473d5171a2e20a241438eb8a2e339dc14f9020a2db45b481e829f1cf945b614482871db942d61e683b521690eee1e983bb212145868b08d93076636028b0c3c5075e360a367c1e90d9e01725aacb5903d207945aa5159a3fa09d2411c8211046155a8a3c197033a066c46d51318f2e1e0288cc98501da294288bd11701de03a44e9511792f603b4519510b84d20a92869cec71ebe0a7c86945e38bc6155a884c07509ce0fb2878c6a90d2103260d284450191422e09281872345419e0cb91f09ea715e424c83909e73451c8ac4f2d856609c2792c5772201189e32686269dd719cc3134ee1803603da702c0d701ed37ee019879081030e1491480809baf1d8435f4dc58ac244626e1c56103751b0e34686348c0748f420e44d586ea135406886c289ab13543014dbd8c16)) (q (ReplayFast.packedGroup 6 0x177c9ce892f01362c344a683370d6e200429288a703261ab41af87510df6107c21b93cf22fa03a41a5896b0a5e14a427b814702fe04a425b845b12d90d2e1a58193021605ec26081290a522594286896c883f49cc586894d066e064c35b835f0ea21de43a786ef0bbe4e74497809b0bae1ab420f839301d20e544b584b902060efc091539d92be2afc12e8afe961b2c344b8539b8cb21ad431e82690f4e1d0492e5399a1f630c29a0c5d7083e10741c983d726814e5e5b8823aa34f14148d352118e7e48429cac0e902120b64134812726c64c3c35187a18f421cda9bdc1931ff703a47fd537582fe14aa9b9c26f002a4f1a803c32d065e28e24edc9af04ba276a409c8f311be23a447388ef11c6054e27d934280ff01fc9b0807f27e201fc4098153200d4dc64aa894d12be24bc4b8937512d946c628891b08a73175429c53618bde46ca0a9c21502a6061c9cc500780fe4964409930880ff4ec403f4b4386724da203fc07f24e64f4c5a185d526c2401c9ea881525764dea803c07f200e4dae26793e8a00f204c93992b10bbe46b496b9121200e01fa9b0c813168617542fe843700fe177c03c85d7033a09749b093d512ea269435c82df26de02543a886e30ef202f41df841ea6c301fc12e881324e64b5c89092b10bbe46b49b0900727d2131c3e98a1ca53303a49d1500781d2015c67783bd19c92d0e93992b10bbe204c8d68b430bde174c9b84b43902649cc958936116864a642ef91ad12f6276c4e7850700fe274421d8195275a268403c85d7200e04940a486f30fa61dcc9b989d49687177c03f84cf16854a662ef807f24e62d0c958881300f2097435c82df099e274c4ba89af13461d349cd85070c3e4d843da92190cfe04942df9006968701e49f493eb24924f54586819501d2141c19c814d0df21bd4370874d24ca2bfc21d8057017912fe28384fd0a062d0a03fd3a124e64b5c9588813272e17542fe93df0bb64a6421b85df00f21aa49b093950d2a1a44192834124ee2d3425f88e511b6237c47488e711c61ae48a393bf00fe049c3a89219273a1de4143920107f60fd480b44bf8d521a4493b92b1235a4b5c89093ed0d521a54192852b0fa605f498593f5097e4efc3a88779098e4daa9fad35f08c6128a9cad2b10bbe46b42ea85fd00f213dc28b850f0a4e1f4c25f86b9272a236c477812924314e5695885df00f24fd49ca81250d7248642668902a7eb085415c8210a72b1ac49ca934aa74349cc9cb85d527a623c49bec8a726fa4aee28b92bb26be45f29cbd27327be177c2ed80790d52439c9d093f511ca236c47988e70d72451c9d493bf0a0e1d4490c86fb024a04a40a688ef01de13cc28688eaa00f204c354821504224e64803822f272d4e6610a823900d64e629fad27300f2133c9d053f380d608e29b0c2f526c14e86483895511e225344b8819301d20ce428393a124c94fc60b4915aa7df0a6476653ed8336064c47e53b1a4e644b4177881325624ec282ed05d0c9a417a8c6c34522953fee13491db09ee179a0aece811ff60a1c7944153810e057409881530b6a08e20aec2110572021c35893990322057411c48a7914e200a026c6b1009a46340f053eb95f2097455c53e9946e097450f4b0d9592097458653c7815a4f1a9f3d2d722414f964af843912a94f8e0718460a7c3143c34853dfa7be253417288e4a7bf0b7416f88f0a6b7160c12e89a8a16b160c2cf85db0bbe42d288cd119130a27d450089cb032a09a49ad53dd8c3e188c4b3536b9256256c4a8936b12d14f6628c9222a7530cd4199890893a709740ce93bf12ea0cdc4d748a7914e097443a452d82fa14b2406c81504ba2032409c5830d5a167c2f885df22864ea49ec93d51352097440a881322fa132426189d327b74d5c4ea49a98bbe1ab4406880b22fa132426189a726ae26a29ecd3a90be2167c2c184cf2286177c35684c527b2097445288a71612132c8be935716054f662ef86ad10e621d4561917d09964d5c56053a98bbe167c2c192730d5a4ea447887e10fbe45f49ebc4c9098623ac9ab88eca753133c2f8852f02fe450c2ef85db0b3e160c93993a9098a25aa25fc947097e25229eac9d904ba26b29e9c00f003a023a0e8c21127a2074405652b180124ac29afc6a926bd4f46358823b042a084417a82b927a206429a0c6a90d5a4d029e8c31100e54f3e2cf85d30bf94f364bd82d712ed4f2e43e82d7101d4f2645382d511054f1e35890a781b6429a29cc6a90a3614e29e2c4c313a94f0e28689d680e701cc2da53c1a20a0bd29dfc6b906bd4ef63198690875b162c1d65399a7320acc108531d87f23aba364c2ff0d91446698e9118a7331aa4117831f0b69013602693988c27082c30953bba7720f241ea8d60a77341c41e58d6aa76f0ce458653b58a1a27c64f884c5099e132c59e49f193e227d425e89fa8b6b16d411651bd801646f29d9c58b07494ec69cc8210a75f26f413489cca75b25ec19c89daa63b4c7407789f4a757188c30f89f6a7531ab49aa84b9247246b4028861304194e9e44e843911314e961938333066a28ba9c7c1b504752c0658084c3271d4e8e199936f2743485c0a64af38252049c579539f8c5643c29cec19706664dbc90b814294b70ccc19a8a5aa433065c1999218a7370ccc19a8a20a7331ac4354938ca72f0c8c1a4538b8b66) (ReplayFast.packedGroup 6 0x480c99e9168829b0384026925900fe4f540d085dd04ba046c0a689a881c301349b08227099e054a05dc0bb01c21f2c209840f2139054e03f804d0a7249642ef9273161a4e7420f93eb1562046c56e839b02a62c2a113c4cf009a01fc12e853924b2177c93985d7161a4e74924841f27d649943a88779083a0e6c1ec8ac680ff013429c92590bbe49cc03f88e711e623943f088e9044e16fc2f7922323f213dc477826d03a2238a113d27300fe177c474804d0a72239c08d84390736204a03fc04d0a7249642ef9273044e253c4a287f3129a250c35a807f0b7e17bc91193d923f213dc4a3894b0c3a195c33a87cf0e9247540e8893880ff013492c9273044e253429c894f0fe2250c3f985df034217742ed807f0d5a046c30f84c3237a05344a4876b0aae44ac22e89470c6203f407683831d61089e2678226873714448ad4227809a14e492c85df24e61aa45868227273909b635b832b23aa46a493d4227925e066c9ef93e524fe4dc43a891b10ef24cea0e8c5d30bda013492c85dd0bb601fc3548131067e0c7c98d855704da4c2208dc04d00fe0cfc120404d809a463403f804d0baa4e3c2ed81d1044e4f5439e880d257603ec1cd811b055646f409383910982273c88b938900f636ba260c2df04ba13044d18503134d130612e86b9134601ec90c439b8bba167c9e79309266e09363e989f0844f133c02685d50bb601fc08d91bd03a24e3c2ef9273114e4fa495d80e901f6089c1c893eb00f636e46d7840d07ee36d46d8850f07cd089e2ed807f237a4f3c0a6823b0a4e2dc41c593eb00f602ea0a6c07f029a13020e8c07f009a17549c7927303a21f8447892bb099223aa0e8c4cf009a175403f938f24e64df20a6c07f0b3e08ec2da806f27a1046e03f804d0baa0d0412040738a0e4022026c1d12666053403981d1224e452c192833b225a0b2c939807f034e0134113809306a2177c08d85dd0bb6175c356938f049a0e6c35a9143086e184c4bf880912ee25e429285570c7a196426185350d4a26044c1877708b64d02309c6ad0bb617742ef835101260e6c12685d70c261bfc40e88110c76203a37fc5df0bba176c2eb86ad0aae4d5c07d86312392116c28f923f13d226dc4e2863b8a4a4e6a309c3510c26149426189c7273626e2309c9b5138627ac291939a873709344c38831137a27340ca93af0aae049c37f89fd26ae03ec31889f7275639fa126c82d130a26ec4e58557032a4464134812726ae1bfc4fd42278bba26a44d6404d8ba601320e8c14d00e6177c2ee85db00fe276c9ea86eb0e7a20340e8834907364c6c2608557049a08f42f79383044e09744e7424d93b60aac32c834d0dd6025429286b50e7a175c35682170b6a479c00987450e7e1d048d687230e961e9c31d863d0c2626844ea89b1049a06f49ac461385be274a260c5d3048107460a680730e7a06549ea89db0d6a177c03f81d1098216fc2f7822704ba4eb49c389cf0c3e01ec2838e2b1c4a424c9e1863089830744039814d27aa20342ee85db00fe4e3c2ab84c10bfa2244136822704ba4f1435690b5022e184a448d3d513b6177c37585dd0d5a0bd4828935b087a187c82f84c327b618c2260c1d100e6053440685dd0bb601fc9c78557098209b42f88073029a4f542ef85dd0d5a089c12e84c313aa4d5c07d8631266e4c8a260c5f12611089e2ee89a883a301fc2cf85d3048208ec11383112662167c2ef807f0ba608ec87b8241064a17749e79337086e4c24039814d27aa276c35a873d0dd61aa42eb81d104ba273c30f850709824d248b4865713ae13cc28687d316011306039814d0e7a276c12e89cf0a0e01fc2e98241064a177c375809527aa1a7c31d916913aa1f1c39084c083a3177c03f823b21ee09049848073029a4f544ed86b50e7a49cc35489a1134601ec283921903a204a429384f313551cf64bd825d12e91bae4d2825d13a10aae4df825d133d053603985df24e6175c46d88df11e223cc47483510a4a0534893914b11c20cec9cd88e2829b49cc03988f10fbe1f842ef85dd0bb61ab40a693d70aad0536039927311e623948a393df24fe1d2c39087510ef2177c47488df0136175c9e784c1086e46644764073899e01cc0a691271092211c8a5833b034e177c2ee807f0d5a13142658a5514a2450c9ab85ef009a45f2039c4cf00e5046e137801b26e501ce0a693330bbe0534893914b067644b416580730e7a03a49248325034e17742ed807f0d5a4e3c02682ab0a4a450c074819922960c9421b91db09ee1bac0939363028e042408d86f915a21b8499346eb9122155c26284cb15e24d5c57642ab83322afc56a8aeb00ae042432c826902460aac375473d81d22cec56b8af50a4a04249b14073829a44b4165914b0676449c2ef92730bae01cc48388f71212240447c88fb06a21cf2039d2730bbe0534893914b0676133c49b404d8bba167c11d8073009a084249bc193125e25c44af8937127e0d4404d85250212049c134817b0e8e49720a6c14d24e64dac9d1c4cf120d37d66fa80b51aad4e861ec8e1aa70701ec21d8e00a63706d411b414d899e0532260c07f0bae1ab42cf85d32612090411d81170692085c185938305910d2e19c894e829b0d2c93985df161a4e7420f80e9067249240c993eb00f6141c0a686f900ae4c6a20fc43b27d50d2e93993df24e6)))) (q (q (ReplayFast.packedGroup 6 0x6e411a835b01ce432c12180e704623e943dd87190e4e4b6413241b9a29608d47b98dd503720f248798f4c8dab30ec87b8261814609520dcd1db04c206e4368c48d236d09867b481b907aa02e20dcc3c91e99039e6fd81fb0e161ca4130405d83722b742f08af1224611043d990bf00ba3dd46d2824306b615b43af405d86e644b4121835b216646542b987cd1c6a343c1c68045005202d487b8edf219a3dd403081ab03f20984392872b0d761b44073805c837306e42df912308822b7489685e104860d6c57090ef1e9a343c8ca838d21ee1f346ea8da71eba02d45dc82650e4e1b52570c1b915ba090c1ad85670ebe1f369808d7f232a0e243b58cd30172366c24691da8ebf00b43af41b98b7e448c2208445034e06e429547b39dee161c9c8805121f11d7e0fc872da5ea098231bc58903bd06e657a84f715ba452c89685e104860d148f492590c6e343c10b90f70f9a06e4711893b1382015c66984cb0ebd06e6711914b064a0d6c0dc872c8ebf00d43e483650ebe363c7ae870f13491cb627b8955165606548f387470df6453458e850d168d06e627b83251602171c3d9872d04c2078c570846503711f362f0912d1a1e43dc711914b064a33d43e68a2a9a1f2bac1294cf59c4629023e6c5970596178457590f904a6062c05390f71dee388c52186590d6a45a43e687bf0ca6130c31c84b9147918de2df84f7064a167c11d821721ee388c57084650a1a06e467a8a2b148228fc32c9169025e18dc1844cf5968e24ec5718ae5032a4da407489c0968f049c32c91e716021d1c59389550df61d240ca8149250a1eda0dcca8b0b8e1ec43ae87c10f9206e46ea4ae189ee0c945708cf5168e13245204cf589922b925a3c4f709922cac4aa91e7032a1d1c37d914c96031ad432c91e70c6e19e2570cb1f14762b8458e865923ce18dc8b44af5a29644b42f0835302d20d148f4822f2562094c77b820b0b12077c15d87d30d662bac9da914e95bb2bd489185d108822c0429e85730ae23f547898ff90076476c56e850d08ca0f9c1b28fe6960317840d3835316022c3431791890c652c0669d8af5224611042e883cb1faa1dac0048ef7077e3f7a57ad14b0bc2090c1a98af10bf6110457a8255014630ec2e98b010d162cee3178b0d8c0e18143594b0ba5de4542580c5d31fee3f9c7cd8b0107923f52580cf130ac23c941c68d3b1b4e08049664af58462452a578c5f322852bae105917e95bb452c2e8913b269e2b5e7ea83cb1a752b568db83890ae61742563c25f033a10f48d7424b8136092a050d19d088a48940504a27833a289a08bc649022d2afe28b852894ab2ee488186be944f49bc06049fd8882177c2fd40c9803a0fb2050c0a1019127de2b9839093d700541d449db874a4ecc4ebc58f0d65271e29e854d138d27569a389c493a7454490d49cd8386095c2f593b2938f197c9de49c59526189454e49c3833a0d824dfd26f017d26f62a3939093730eac02584308a6701041c54171866a1adc299926482df16dc1f3411b82e205bc08d407f8e9e1d2c39c873f00fe0aba4dbc6a90bed26d635489a90bed26c69ae910c822f045c3e9910512ee4bb211ec079047926ae35485f8935316742cf865c934b07e44bf40cd819e0334808455f8ada157a39ec1650e791a962df86a488ab190422a499f8cc24c2a4c3c2d9261d260e2ec91d092ff159c93649798c924bea4bbc59325d1180e29286028b1b163467a4427884e46b2477c8ef0d29251620583f11be5240671488eb91d6100c20583f11c112036406894512022be24a2c2e905da273a49bc64f0ca23fda480c2e713c91d163a28481090639ba477d0df048123ae47583f3080a4272475ce1107de38823eec7dd230e120c2348ed28de30fbc7de435d8de20d723acc7970eb1229e7e18f0103d63de2408c58d03b51bfe40886fe912334e41008f1083eb07d47c88f7103d236820fac1f51a1607ac68d41f5840207d243ec4870709204e6638cc90766333a080c101187520467778d1925cd20364c88a8905d629f20facef103ea3dc23e7c1fd1a1d1f2e2b58ff88abf15942af8f708f4f15842b3856d215d1e862c681dc8e8b3f542428e648e7b00f424891908dff1cf469b86ff19f11cf639e91331dc51cf610081e91f011c8e69b81ff19f11bfe10081eb1a1d1bae1e983d1078634aa1e9cd3107963f2a1e2c3c51a623fac1e68fca878b1bac1e283d31a551bae69b83c71fa11b3e02186ce8c2b18549f146d78ad61b5a352c565228119ee33d8fdb07623f4233dc3bd07923f1a33ac6751a6e0f2c7e8467587aa0f24695463b87e2100c7e446139bf20fcc82c441f883e0bac9e641538c26054a16bc2d705d626ca309d3cb05d621f22edc193243914e607184a686430884098833f064109b627d826c88bb1964093845c8a6b08841a08238898301e411b445da67e19ea20fca2705aa2612155c19b032e2612113caf323ce0c2432d8b4683a303dc2514153a79220b2039c33500e64dba0a6d3eb12a9046e3d0920a81c3482c03fc175060d01362ef804d24b214e403f80e113b64f54375880d0d6a046c2df85ef244647e427b81d10c3e0aac197867f0f9e1f443a48753029a273c8ea89d6829b067416f927e823701fc026925901c2177c37593d50a72276c0a689a1139e4e1c08d82ab065e19641cd89d709f6) (q (ReplayFast.packedGroup 6 0x4e48e78969893205da4b1d2370cf125868f093be863f04ec336831e8ff70b7494c43e58a0a48cc8d3421d8ae218b20bbc579071104e621b821d145a04e4297818112c205dc4f98a4a82ef258421b852f030606040bf81390a5214348ae8963145a0f9421f88b5116605da1f2c7fb0ff205de0bb83e50d5a178c22d84b687cb199435984310c820f942ab4961827210dc294850d22ba14944b08959087e2c3a4b0c21d027210dc294850f22ba14944b4843f12c125a6294850f0a4a2c5a4b0c9610c3a257a0bbc5470a960e840bb4963886e1494291915d12c6256c21f8b1092c704e421b85290a1a4574291896912c62c624b4c4370a5e060409c85290a1a28b410e838912d2292e2ef843093e727cc4b44a49890a2f3a4f9c4650722010423e8a4b09be12142358bc693db11f45254969890211f42358c6709be319223cc00b1dc105de2f1842d08660f940c5865b0aad04e609c85210a4610dc8ae8968827310dc57a813925f212da09cc139086e450c356852922ba46cc29784f7030211e4218817688f32bd421b852f02fe12d41bd86450c821ab451680c90b5e17e20bbc5250a4205dc0b9869d15fa29244ae8b1313da2cdc59c82eb066e49e490b835e819303242ab4139886e2bd4516821d0a422afc8da915d0a5e05fc5908b47096e0dec35686410c8a0e2409c89f3099e2d0209cc479165204e42fc4b218a42148c4b4c969087e2c825a3c5250a4214bc0bf818109721ab42198b2f166e13344f64af595ea10dc1bf8a2d0a42148c8ae852f03062d1c2ef860d086210cc5da843f164222e45c44bb58c1a0dfc29085230ffe25a45c4c4af074244d43594b478a4a1484589843f12b92bd621b81810a5d11e623c8c6509162f1a23cc47508f22eea4cfc13b239919a6292852115e914b6287852d133d199633286690aad2cfe020839092c710fc4b14b3d8c2a4432594c00f004203e2593c5850c82155a58bcb170c3a2c5257acb370c3a2ce2579c03f00da023a578c47d18cd1da61ee81410ed22b863cc850a94af0e342524a4d890a2d3a525c485179528be292852100ca16a41f14a2d92de15cc1e783d116e51d1e1ed874712d9274e3128b8887bb149429083dc938b12445da496d8a4225b2284c5210a46180422544718a42148c30084710a1244c422545098a4219cc238850892df0f0c1e88b609283148429184750c0225043e0496d8ce614224a0d13908950f6e29285210b4a0f6a1eec06107b91f360a0850a8f2b148429180cf08991d7e1ee87478ec21e52395c57707191c9e24d8532843b0f445bd40638e2e018c10e812b0d751bde2b68bc48ddf1c1c6e244e98b9e472a1ccc077073105e60288726824743840f040e789d20a7c1448e7481230664074807b02961bdc37c86ef0dc2048c0bc80bc80bb0d4c2f0912d23d2452c04885d10462094c39585fb0882095405387270ba6039c02e824306b64c8c1c687cc8e5747f479647278b260ea2392c3b11b05196e32284b889d3390c1458f18844f151429e85a08123178489681a725021ecc8ed80e700ba0d6c1a991e901220bbc2cf822709b747f413842278486089c3e64309876234b2113d19701bb0c245bc40918bc244b40d380dd24b247a48a185f323b60d4c04891950ae60e243b5823b0a1a002c0069159027a1c9c2b9912d0316093c11382f686130efc72242278c7e168206ec53d044a343a048d25922960d142f0912d034e4a043d991db01ce0d4c04885cb0b12037428f82270322029c12681de844f16242e584e309d212d435982bb22fe14fc32540dda25a172c92c91e922960d148ed81a706a614341138223049e064409e80d501ba129a113c58906a6095468780a7229e077c0a3c2bb0d6502462f09143034e4a041309259229647a41a287b323b613dc2f9843724e6039c02e832504860d6c87c82530122085c11789c50ab214fc4e9850d028e187c91d82270e4a25545728b2723ce2bcc395874701ca1d24253844709b5089e113875f1496295c5708a2c844f25b44af893f120e47549178226828f051c517875f12de25044b0865b02520c22517ca2f14b2293432d8ae1825e0c268ea922f06111d7e0ca807b15c20a7c0a586f90dc202f43af80be95c337246e9414794862ca44ab8ae7032a049c32d83090e8e1bec3a481472442136a4e9cae10c4a274c9ee897095c3274c9ee896495bb049c8f3923524f1274e4ea80591e820a24396824d04e127162f081a7250209844e991db22960d1492c91430a3e49cc2f08253045e085c87c818b23d2069c94087b309ee17cc073805d064a0d4c2d085472436161427084b915ba2b848c38d9f1e8213244e28971051201643964ae1967e130c5a24add8c4a06e430f896515da2cc459e8a510e560e5403d829f1e9e38624e9d14b23d20d148ed83530a1a274c2d047cd9e8215ac144872d0ebe0f2c7d6472d9a820ec469f472b832a049c92991e68c471cac466862311b11cae312861f11951c9e97190f884c343dc13083ea8e4b187c520460d8c22183435942658c821acc30884ba83732c7c30f8b1c81cf17840d38353161a039c2b89297231218ba073c3530bc22c348a591530ba1017656e914b04860d6c02e85d123b608d40dc80e71c6607ec2b082651c2600ec396426599ae369c39640e784862b7402e85d10bc217ec220914b0daa) (ReplayFast.packedGroup 6 0x1044209901308021c7e28880fa82df13940b7444b8b7608ea200c411008a34fc20880450826404c2489011093a406430084650816403c1ff900d077e402c95584210b0e3e7c77b8179074a004c7c384ab07d2134c22587871f5a1c7c1584387877e402a022c41307fe01144ff8387077e10021c3c38719ba0e3424d8573206d27fe1de8401808a102c1ff8413080227fc0e4902f0e4e39ea4ffce770e4e4072200d0270e4e39e20e4cc2f08421dac004800b25820ea2022c3ff0816011400581c901ca1dac2bc8b3d1c8a30bc8d141c988020a7c0e44401877e33ea0e4c1c9080212641df8d4c8e2b15e43b5440188260efc6a440458392102c1ff8413080215145008045091a409c817871513fd0116200854507fe28a402290251a8e406c38acd430e29351e1df8a00808b2804200853d0a8a07241ff8413008a1dac00483bf1a8e0ea42109027093240aa6a3d01d09324082022ca01019e10040e4846500620ffc300829f1a8e3c7478d85bb1dea06bc02f80449a8f14f42a2876b1e3a350e0048d1988420ea2514c1c90816104c817849920620a7c78f404586ee011425680070f0e113a500c1c90826100429e8d49091a12646a380b90ed510060e48413080228046a4848d1a8d280620081c91452123420983ff0816280481283eb08420efc80d4a2988260ffc20584011402409c1f5842113fd100620583ff08261004813902f07d610846a489ff877e4072200c1c90932039420591a3039212644ff876b01720efc1ff8a29053e40ac200902094533c742008f1a93ff102c1ff85790ae627fc8159031207a30bc51449ff8ae6102c1ff829f1e3a3c7c61789fe967b3c7414f902a94530ef481049ff9e460ef478d41c9839200341c541c9967a28a44ff80e50b7e01e489d838902ee0e2c0e483d5206528a668c8a2913fe0ffc4fa913b07aa40a268cc9ff08260f5489d9036967b28a41ff8413090a11b459e8d1913ea05dc8154d1982ee40ea59ec177206928a629f8388940340bc8119229205927fe1ff8413070d27ee30489f589be11821c3c389071614f46a48d4300160e1c9148d46939715c42b99018936b0a2414d829f1ce520ae0e58256904f141c86381490b7e1bcc90882388293049c19881488b8313fc8494393a7324432182d1570c5d0ac6122923c85574e948038a2884ef059c948405380ba014c4cd89d904be028447840e18a8e14fc2d0405380a617542f08359105a20a44da87bd01c206040518277161a19048bd851713e109de90a84410baa26d42e8859d167a08942de91d707d1038602985d50ba2485422087b313de20a441685e100ba03844da87bd0b3e0d6412b91c317ae072c10589cb23fa19044dd89fb04d20e547ff4175868a0daa070c5d501c20894158905081c30b2c916905080a70aac0ba89cb0b7e02844788a010bc2090c02e85f913b22794220825f0b8227bc4cd839304a6072c11d807900a501568fe827680a726ec4ec832b033a1964413882b1b064144134874b23421cfc02a8053060a03841834393940201744ec832b13ca085c1c98a01130a346456e42ab814223c4500805d13b21adc0ce825f1336279415589f5130a346419b9175212649a48fd89fe967b155c27491ea93eb01741c989d8855701744ec8a0105560e4e0d0839285570c944f288f113b2067450086b70bc226148ba8d1924d2424c11091c313fe094c0c3866d225206f40e59051064618e44dd8d8304ce0aaa29ac12706050ac62f08359136a17dc359859d0b3e190c2ab42ab8e9e1ce41564175855605d44cd42aba3d2276412f914911e105d611091e913b216fc29a823914020c9419f8985055617848a4825311e206f40e589bb1b0641443a787510e721bec4f28d1924f205d409482b113fe18e48944393a2b644ac940927313ca13dc28889f513de23c421d89ff012a0f640ce8657072627ec224839509ae483c20d439393fe195c1c9874b16790e4e1ec87730f16480c20d841d23aa135c4d683930bae272c22391c3031612d259ecd8324fe44141658b3c9b070d6c828927e9a37072c17d4d199402141c4c24d0f96b22d440f78bda99eb1adc09484ff226d334e17d82c68f070fdc3c14c798d3e0c1a5e2c1790fa52ee61458f1280ff0cbc03f4bb58c1a31e20f3c1e703d2349a3e7c7cf1eed2e2657c8b47899e273a0dcc1b90c4a4d1258ccf09163237025a0cfd51bce10147f748199132225c01248179032205c0124b2185be0b744f244098812101c7084b1987e610147a14b17939e4af4565428185022e02151c40305452bd60739019050e3ac2525c53b07551f1e3e9897712f11ef61ac85e10d650a9616f83350c3e0a923a1c57322791cbe8be85f68dcf1104911407d816a01f22e4c567255e25fa041c0830e19100621083ea85470e043ea8405080238ba096c5a70b9104ae01f808e82374b6c0dd40e1825604b4913821a80ff0b4c134863d0cb21ad430f80e10e5e1ef43e3910b0546194c33c867708fe156c03f874324ba0c1c0958599006e06ec38686e7099e03c203fc61f0cb21ad413482d301c21f1c33c84f70c7a1ef4329872f054601fc08d87c3054e1ce4156898703d6292c0de859723b64c52525d1db131d046e16982690235038639a873f01c128b64bb80ab02f117a61ac85e90d6527ce8be85fa92df161c1d2413992de))) (q (q (ReplayFast.packedGroup 6 0x54e16581528a3b1474311c4cb099220b228ec8cb099e207a25dc4f706f20dec1be837f064a12ec28e8c3126a612d435381850d8613d4311868d094e21fc465881f1192261c39d86fb233e210c09492568c47154c2a0837906fe18bc253887f1196207c46488cd0c46261c32b86b50cf21ed439b451d8976147446384c5103d14762a985410d8614748bc46c382ce11ba28ec68d0c5d12ee232802306f200441bf84bb25a21f7225dc4650aa61504361436782620c6a0a9c36702a511ce2b6871a88df008c00880f6882f03a440b434d9e7206ea0a4c4a70d1a128a099c6a70d2504be0a488ab0fca0d340a488ab025e04cc44e434d869a052445585d508e50d360a488ab003e00440478417113e14741a64417829222ac09f851b08ca11ba0a4c149107a105c28c84ba882f204c0a4c14924e61fca0a4c37f06fa1b2c097889d1142267c44480a110c2026c2df88990a0e065403d843b02921bcc37c87730dc21dc44c180bd076a105a450c8a31132141c050886108320f6488a878f0eee4e9c90146cb913204fc00f837900220df43658901102b49cc04746cb81422184097889d01362264283813f003e0de4008837b06fa0dfc21b84450fe6023c0ca807b01761b2c1ec88a3133e1434444889f02920e0c37c8e070dc20efc05e412f86f60df42ef844108590286050812e8fcb069429585170977227c265881488e70de41be80bb113104be02e812e8893154c2a0837906fe18bc25043219ede3c8413f8f3082db0d14120412f8bc211cc44e87f306fa0dfc44c812f1112267c45183d902da1b2c03d883d067e48220b6c473113a04bc444816d11320dfc1be899f11460f6400f837900220dec04791c30a320c840c5889f0d4e12ec45084490706425a365c37906f60df470a83b11c1105b644c837f06fa267c45183d90fe610ec0b6834d0fca386a1a6c01f0022456c047416d80f201ec41e81a102d904be239889d025e0d3445587f3113210ec57a86cb102720f4895846e8fcb0de41bd837d0176385470485f30766387a365c8990fe6007c1bc801106f60df409f807b011e02ec2f9881500ae204a1a6c12f0fe611cc44e8899003e00441be865922b620f4047819500f6141c19881491c3a1bcc1ec873f21164914451412f8fe611cc44e8899026622ac3f2812e82671fcc44c801f06f200441be851b0a1e145c41e808f1146227c03d83d907063822097c4f7069a11cc44e80950a4a0dec1be837f0cb204bc41e812706620524379873f0f161b2c8ea81031146422c27a86a7097622840858814825f13dc1a68473113a10ec04a852506f60dfc09988a307b24754097878f0f261c043bb8103083612d459e414980f6052259ec39511412bd644c87f3003e00441be91b50a5a20f404788a300f64e82099c51102651f960cc881488e717ac1bd837d015610d2237caf500460de4008916522b61f9440480f900ae2cf42378d7908ee33b2237c47308de338a59ec37906fe33ac6cc84891aed04ce099924495eb456c42148b587f222d256fcdc91eb528b65168254955745c41e480e69287108461d4425884a2aac12d8942955b0d945f54a7d8c1a1182494c929122528a62fc85fb140f161c8c14a05940e284c03f8a0494030cac93d49ff88220fe464549fb93f6372c01a8f4293f700cc01d8e08862716e4189822c93970f24623421f89c219ba073c0e7043d16ae2d585ad0d6524a653e825d14c1213642987e704ba2132493c06926951e9e99088dc84a7490c9c582528ec714f496540e3873e038c8824253a1ee094a38cc3490481157e3d3855f1e96156c7a447138686459a35ed24321ed086e19c8ade838f3ac423e8eaa800709142d381c70006086a324c40307e2426a30ac61504b609644a34615955a097c4944581893a4b4a272c4e51dd207c47a444e583f607947c7405f8a9a017a212c25f04b2249a211c5e1009910069f9824087cf175411c43ad8bbe0eb21c5cdbf07150e7e324932886e73ec41438e6e843f2bd47a641ad89be185202fc2252141011624789fa806301142088fad00be3e1c01881ad1bf63c620d6c0310822102c022900f07fe4034383871705623e7c95581ac80bf00c41ff8411008a4034205900f00be06b61de900a819b16dc27283ec80bf10840bc4031808a10440188f87080239d480a805f04163c641498ffc80bf011420880311f0e405420085891cea16844e5829f1e3100c60228411080239d4018840b201e104c80983ff201a06b410f8071084a28a41f590f709be15147cf80cd20224e4402f83772016011c363871d13fd087e20880451402402c023821f06e63e7c1ff900d0826404c2dd80772452404420c85811f5a3c640f2897f0e0e1af4256839e86e710442058045201e0ffc806821f08461064500900b008e16041b981ad080239d40188c470826404c02f8fad05621c743b186c7073e032c06684ab09be1834231421f88220114500900b008a10441ff900d21ee3e7c02f804706e606b42008e750062405420990131f5a0ac4122871d0e321b1c38980cd043e137c0f1822707cd28060228411202a102c8078c470826404c1ff900d08423bdc009804f07d2139c29381908803104402290150816403c1ff900d0802280480584211dee004c1f44a2980e210941f44a01882201141df8d3e93ff0ac47d64401808a) (ReplayFast.packedGroup 6 0xc6c098884b003206fc0d188a904b206cc1998f78847b06dc0da831b0262068c11e846f066a20ea2a4d2b51ef9136601a929c88df0ce411e40c9800e15542a185510a96032211ec1a3003208f426c81bf08dd08f60db81b5063604c418e86550a8204ec00c887b1102213c41b8259032e13fc11e44d9836615040d1846f059e0bc47c4446f836e06d418d81310276214c42b88330d6e065c237423d99ea08f48f141a3834613622a0c1b7036606d418e831b0d4e4c4211ec5bf047914760d9851b9e023de40f48d2889b3496419e42ff836e06d47d782ff1f3112f678f8f2f04fa391a25dc7f700f6210223ac32b1385006600c8467836606d487f4445803a1544007844121e60fac10c40198032217c0da8467106a065c222847510ee1adc19b823708de01e443788630276209c42e4475888a0f9a237c1b5047208dc2df80790b811116431846708de001c25d844522ca119c41a8555036e00842a185510a96003c2ea85170d1a143c87e886b01fe0e4443780c908c2219c07780e707b23b1423a8ebc8977119c9e984bb08df21dc41a8019069211bc09d886e897717549c7446788ce12b627b915a88cf0d9c42e84ad064a0d1c43b865908ce1d343da916910e512b61b3885d08921fa400388630032217c2aa85430aa2152c007915b0a32146c288886b072221dc43780c9065610fc1c1906d20d611041ec886688df006442f812909fe04bc405446d8aaa150c31744678032217c932880a86cf06dc0da833f06cd1126045931a87cf06d41f34019834e00640ba88768033006492c88348033202c0c9844910b600647fd885c8893202c0db81b3073e21b42638872886b31e4157436f83261bb40084019836e06d400c883506de03a4405436f836e06d400c833b23020c6c0be8187089221dc1b78835067210d2224c353001e43d221ac5550a8618bc751436f906a0ce40db8021001e202c07b80e9136a390209dc13b06dd105e33f86990cf90dfe0b2837d80da471a1bdc5ef16190de61bd8379078636021bdc3791ae20edc6ba4379877e0f441e5908e86df06dc0da866d06450d3e0cb81950fe10cf69e9931a86530cd41998a5283a3377c7e484111fc906c60f387ce82a7198c1a0917681a33fcc3c18fe281434a9c711909f07fe384a011c4230bed007e71c8e570512397200cc33d06cd00461989184800f0dec1bf8011096a05fc003852a8023001c2a985410a9e152400c88230022467c22480a08023001c011837900220dfc0e88019108a153c2a485410aa6208c003802306f200441bf88c701f203ac7678eab08ce3aa2003c007027e105a003c007003e004440a40a18996231a04cc3951305025e120823b067608b2003c0070033130c262882c800f001c0118019003e004440b84cf1179001e1bd815326a61ab41be837f096a062c21a81850d4e13d433c834f02fe040c61880a109ee105c2979273086e188c04b881f104a20743f08517032a001a04bc15306f60dfc25a817f0c464d4c297843724e6028420b8679069e062c08186ad186213dc0c980970132001c28b84cf119502661bd837f096a06141be93530d4e13d426788d4800f0de41be83d913f6001a04bc37b26a61ab41be837f096a062c21a84cf1185001e094852106de001c3c787930eee1d4c3809201012a1fac40187ed0651001e09481b10f6e136435080d12516180c3c380970132001a20bc623082e133c4048519103d105e46585191091054e20b815308da234446986b5064a13dc28c850d108a22dc4678657025249cc3fe819500f6187c4b1446d86f20dfc34686c3094d054e0a9851711a5054e28c88450142099c45b867111a2154c2a0837906fa18bc19c861f1bd241cc1fc907e825f0cdc92b921724c90286050812f02a6211428c8417918e154c2a0854f0a92132c4114153825e054c26284bd103d054e28c84c5101104be09784c3025e028425d85530a82153c2a4815311a6145c46384cd1045054e0a992730ff9054e19c88b700f60de41bd8dff076237f2097c0a111a2054c25d8333025d054e25d80230032007c00881530a3a1b841fc846d08de127420b837b06fe12b2236c13f0dc211b445a8152895b3a5c2568e9c88db008c008837f08ca11b423480ff1d3911b61bc837f08da120c837446f86f20dfc253813f08dd1b861bc837b06fe41bc25690688a3b0dec1bf8dff095a380a0a9c37b06fa0dfc83a84ad20f5028625d837b06fa0dfc6189353096a18e435386ad020606140bf818b09ea10d40a98679055e1cec39a874b0dc220b446a88c30df221240c98129177a21d405092550a3a236237cc82d0a32132c46546e189764d4c1bd837f096a05fc1be81850d4e13d401180110a3a1b8437c851f01fa05aa37cc519099e2022370d35306f60dfc25a817f0c7230c40a981030cf20abc39a874b0e7606141be86a709ea062c35686e106f60df421a80230032007c0088817117622bc0c9812906522ef4432451d8a2e1472370d35306f60dfc25a817f0a5e10dc31c8c3102a6040c33c82af0e6a1d2c39d87790e92062c1be86ad086a061435384f509ee1b8441288310d962072370c37b06fa10d41bf84f503260ca437086f924aa04be8a5812e8df3231490188d68653028492a93bf0652470c44a46e190f221a443886cb87b2445233cc37b06fe30c440784cf1105)) (q (ReplayFast.packedGroup 6 0x11c010800f27a6026c07c8103115a12ec40d80f701d236a2081c4370042005c00e800f0876205c55f8529117e13dc286812f025222e207cc8b30876230204dc551003a0fac00c825d0116155401080170a86003c23280ef01fe0e440e2809b0fa2040c40b409b8032097421b8021001e119407780ff0aaa06dc71d8e5f0bfa0a2494b837280c7007c0238841087620fa00fc0630fc603e440280190aaa06dc0108543036606d400788010c5e1f7c07b861f01d2040c72a801e80c7018c04d83670fde1fc407c88050fee011c21b85430aa2003c9ec91f908da1fe41c887f50ffe189499a826c81371f8c1a787f103461f8c07c88050d6e00643fb809b008e04e4045832506a200742a883eb0fea1f7c09d87f90a1a1ffc31c81290f1e1e4c3bb86fd0ea61c049b3811906bd04ee9e987f509ee1f8c4028543001e119407583910a3e23ac09d85bf06361fba0d1d1cf008d03e6023843701f22afc3fc40f98fee011c21b808b0042150c00e8551001e11941f587f5072246d429687e327a603e43ff87df01d6140c47583d90d1e3afa081c1b701d201967378e5f051238ea031c3430115011e023801d001e018c2ea808f271d018e023846d036e040c00b854b23460ea4722800f0a861dac07393d3271e17cc1d99170808f022c2a1800f068e11b402387f50ed64b7c0db80e7070644ac3fc404781160d1c23683430366011c032938f00c6068c2f982108347022c0db932b2445018e00c81b310a61bfc12d806280cb4fc404540478032022c12e804727e2022c1a388bf0aa200741f5938f0346005c2a1854b001e17cc3b583a90cf5018e2f98f7e808f006412e819d0aa200741f5808b067e0c9435b91c5138601e43a8874b0e9a1b8c3bc87210e7e1ed43aa8029008e22349c788ad0d6e022c19285bf2672188c46084f7088a4f62023c07901160cfc09f8325003206a490089830b36092c1ba80650b52011c9c785bf0caa222c94e86590da6018c35d826b060d195600c92010d6e022c192920307fa49ec8f1888f0caa46c23e8c57526ed1f3e02791608f8741f41fd90848f4702a40124771811a021c33b474992ee1ea40bc4083816a00b404189a48c8312cc3e9864104e5114606784508e5f152c2a185a0862b0c541a440b38a1a14ac0bf80b281fb010406c849501f9162e2c589d6800f001c923405f800e017a332c0070cc91c6e0038b268df3001c39746f7800e27ca378c007135113a600384e88ddb001c95d45e3800e178a370c00723911b2e0039230813b001c04e46c3800e2f5a33fc00722c519f6003917c8cf3001c850465d800e1972087c007021d19de00390ea804b001c0124557800e155a21ac74f0e961ce439f84348cdb19cc2e3466397723bf20c4c1890d6518e627d86ca8c471adc5004603868245aa151c4370545079e0f281e68b9b00ec37b45c1812a2b1a123c641048d154e5aa8d0e8a9f1784415454982722f0a2a0c1391849147609c8c628a3704e45b544758272325a237c1391929117609c8c3c889304e4606441f82722fba1f3c13917250d6e09c8c98867b04e463f432f8272324a195c13919390c7600382430032462a18dc33108b901ce35b807286030cb49ca42ff86b6107a154c19b0ff5091e2a39356847b06bc93a41f3864e401a0dfc1b11dc63bfc0f98cf88347022c007922327b211b40b385cd038a2c6414f8b4082f7405c0188dea8207008400780f6819313f49a1408b87ce0324081936d0042003c0d1808b10960ccc07b882f01d2091a045d31b00320d9c0458893100a0c9c12e817b037d068e19a931b034604fc35b82cb036a08e42df817b0552196433b87d10ea608f43e142a9a636022c1b380190fde09740dfc46d1f8905ee0bd8019036e06cc0da82a883470b2c19a81bf02f606d411c8019036e06cc0d182a9a1c60a2477c82451dcd068e92a874d0f6a1adc2df8073034619da123c019036606d47318e5b048a39420dfc335003215542a181b3036a18bc0df8846847b06740cd87df0116201a0d1c1b7036a195432c831d1115040e08181a3115200642aa8543036606d4452862f037f187c7e28f8b048a3e820bdc019036e06cc0da8f9d1f5609147c241318272314a081d31b034622a408187f101160ce441d4103834622a4081832f110d040e057931b06ce4f4a064c1a30262032408188a9110e0cbc0d18853036605ec0df8ee703f2344a0dfc019036a09140f28ef882f706d411c931b0346214c0d988a7112e17cc93586f11f81040e09881a3003206cc081825902f64c6c04588390a3505ee0818131003209640da82390a3a0cd41958893100a10fc00c825903660bfc2f986fe820704c40d1801906a2090c0db81b3036a2164428831b0d6e06fc42687e71ef230747cb8fab0126067423a824706021d443a5817b0f46040c15486390592213a0dfd31b00f21adc04588551066065c41341a587f635e2064c131034606fc0d2883b0346214c00c84490fe2096c0d981b5019106960d181b3036a08f40d288390636032698d82390dfe17cc8fc80c90a923c1c0f48d2e834b068c11e801d0aa20cf40d28fbf25020faa19ec1a3047a06d498d82391f7e4b3c95a93d30a221b9a195c8bf0656222a18dc8590656214211ec01904860964426931b011620ca0dfc13f24e60cf2098c23d10b2150444281b7036a) (ReplayFast.packedGroup 6 0x41223f9c7f30c891f8e1ab87e2897312e49038de489730fdc1ff8dda8223133c4c84045897212cc088804483d707ac7e84861926e3ee43268fba8bc7178c21943b3a08641141d9904083d73dec0f58f0290bf239c4aa84c712a1165615991fd0b29217612f825b15622abc26389a082d705fc0b5412d8ace04b2003d27d000d017e29e805e90b7141c42d46c388ce1b0a33cc4670cf1118626f848d0a7a0fb400d853f08c116460de859087cb064c1f2433186622c0242dc33115b916562e99273002e13a433e8594884b109449447fd85da25320ebd10d03ae48e23f3c29905363a4a23fc47b0fcd071e23f81c68ff349cc00b87fc8fcf12043fc46158c2a1f9a42ccfd51e060a7c73247e794fe245c12e8a648edf064c3f342c18ede06cc1604857847621441164855a76e28da429cd5703f23cba428c23b06160902427d0f70475213617482e713dd212e5828339146513d661d85130036441a279c4f5091a13ca0a4c34121f60522424c3bf2091211e30684b69017202c4f24845868208b2421cf291f6607e46a74841908210342078b9e908332ac2088b96826b04d43f2483f950629bc539807f150920f66a884111ab920ee1ff8f56907339a41ff8da88297485c0a546538d6a187c329421b80f21b9c8ca8bb083e707cc10d48378cee12da3fec67d0ff920d641a8ccb07ee334241ac41107f23632419c317046d18963c9862490631bc435946458c8a1aca1b9c0e506e5079e0448eff19fa07bc77241b187ee3bea044c1b103ce07e40fb8d1080eb01d41f44085810a0224012482f861e4562416cb0d252d1a56354869490572d7c88841ff905607fc79e81fd1ad507fe0ff820919fd20ae8228f290402353a3f8c6a70fe120a66b583bd1ac50ede41483d1076d20a66b383bf20ed20969cf88248b232d642c84825a6be19f231fd1c112ee18fc1d2411982320e7a411ccd305f10a061408bb090430f546964205840a3cca132c2650cb6155a16dc2e105b60b8c4ec481f86aa064240ec7db1a55206e1f88e1e876f0edc6b148198cee043c3254613928a184a40bcbc5073d20564c782df1335192e2c2864a902733e41e38f02901f33e478283b51e05202e4f389c100fe26ca404c9cf15f2131c57b47cb807238ea16bc5670f950b5696182d505ae273a16ac2d5257d201e08f812119b5039e07383cb16f110c69aa818b08611dbe32182c48e5f1dbc39745cb8316172c12b480580ae23d2401c0571239200692d90f88fff190c16447fd8b7a155a091c12304191a962b4856d0d4a3dd2335c3230ccf199c33547fb8ae22cea3fcc47f1db1048e2c481228fef2c3430684a68feb161c32d479386aa1acc89787928fe71abc0c684b88fe316f438d47ef8fde35f41e18d948fdf0f2c1e890a48fdb1fb46a883c31aad1fb61e583d1209918d635385bd0c850dee2ba837b0c691fae586925e8fd313bc33747e781d22d0a063c183031e031a3f2c0c5018606423f1c6430d651f86353830f05891f7e02481de8f6b3cdc78a828b1c7d1c8e79a87231d2103e689280f8838b13f40e247938cce155a322d2050c8a155a3c7d017050e3aba335c66b0aad1dde090811f19e11dbe6ec811f19791d566fc8df307f637da30bc6650c2d1cbe6ec8cc285ab0b543974753a63a3b0a3a6cdaf1b720fdc6d8472f85b22b2a23fc483090a11fc85646478b160ea2321c6470c86155a2dbc5b70d651c8e14390048e030f541de8cc88b6316c42ab44d58086135237ec6f10d291bde6a79041076a410a037c06f01591b8637086510c9e4222373c6b10bed1b86823864d20891b4e87b89008d7706f45ac91fd057e16ac2ab468f82be05540c84663a08e0a7c740465581ae15422aac5552105190614b8f3e8c7704a432b896286e70dcc331462f85260a5c78944ed8cca13b2316c6ad0bf118961a492d4862308ec188824086e70a7c1b94623a23619b2303c677096917662d285c88b531b842fc459b84ba299a2aac29f1d3515468fe827289e71994279454b84b6097c55745438b42089c90d8355045914b6359869106aa0d22278c4f1052609ec73d44f19d120a1c80044dd892605da16ac2d505d62b421f7d0950c763f941f78fd289770c2c87d446d8d661f3c21344458ada4c1a20ac58d145a25da1ddc49d25290e760cb82dd25e50e5e1f583e90b6e13c21b3c62d0c0a181c2f886b2840b0b2c1dd82050e450d3e093865912c50d1e12c825b12910c6e3068f4685531f3c1d4426d86860bea135c20b072d092e004924084932c8457c82e5139d071609483d9082a1dbc3b9878b083a1a8426e41a9812a176412e8248834707fc0fe92fe82774f3c33e86f70bf2167427441398d6e141c03d82a8823325dc3e94103819e11dc22740f98c82044425a40198ae217fa00bc0170bbe0064397839c8137104c7e940198032005c9b682f50882450a00cc1b3036e0e7c00c80170136200426787de8137026c02b88290986208204dc08b036e00840078b7901ee059c3734047853e39c200fcfbb1dfe0a247d44019802e177c220808b0aaa454c2fc4017808e007c00c801680c733e49288d24802f10dc00b91431135005e00e84370042005c007843b2286206200cc063003e006412e8047086e022c2aa80210a86003c1a393d923f2488c236839101f211840b38ff080c7007c00c825d00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa4417411f823e048467442558cfe0952148c66311b20a443208e4085230a441478e4a8cc7198c3f38f37053a38fa327d05d0c9e194486a48d985260a3414a8ea291af0f3c1e88d6a8f530a7c67c442d8f5225dc21648d599b639b41e08e6691a71b2c24685288d974be425a41cd839a1b2a468c1790f5210ba467c6cb03c123365fa8141174d10ce15b830f0d650296052843284a30d5413742238446094218ac34906aa0c5209ac3550269232e33c92b891930f2c84d430991920f2c18448c99a560efc7e3431583220c54359463f873e18fa33cd13f0cf1029e4e680a701560e9a33cc67902f214ec7aa48c79e263e0c0f48d3a81e7056407948c583de079468346bd8d7a2dc218eca051421094618e8250918719e44bb48c1940601ec530489b942201ec48e47e5a6060bea07ac0f511351e8689080d5a7ce034c06a87e4885f070c88292b8885b10bc21680a90f410ae687082b9269519e689f81790cf226f412848bf839608423b1c7630ffe0bd245ed30d1e123fac1008d3091670d5c1d2863f13b647041d38547009622ca42ac4c516450e1e1e583868d0b1a1442a83c911770f546ba48558d0a428c1e58d928f47133c261898083130ad415b88b30312064219cca5b10a90aae54e8339142107ce15593a503e5029605287a291730124219451394620cb456c41018202144a45bc8a1096d1a161e883c3079e35ea308c00b2535087e3428611043d22d67a28f8d03d235d208dc57f023522ce0c883190fa9141645985050a062a2a459ca130a02282a27cc5010a0613e452c48af8d4e1ab432248a18d4e1ab4357864481b7036c13945558b16155a204c4090aaa3d9414e8e46909b0fe420890c885cb2ac417289a085db213457f82ed114122b60af8155124d227e1c18424911302d452a45e9a3fe227c2f448778cba1a4a3fac7cf03220aa405280248bd347fc43b42138bd2084c3fa888891570e941d3854517e122a64548ccf0792331a454c3cb07aa383a444c8890bd308342f482eb8bda17cc514837885cf0b9c17544c9899613244f246fda4e6005c37e48a79abe0f2c82948a58de21a421d7c3af19c9228e35c91c490ff0c5c43f434b82ca471a17fd3a9069623f216cc83d19850b4e17f8a2312f60b6451b40f381e6053c3e78024859f0b3c16945e9841a17a244ec9dd1306268a2f4c7f50bd22222447c6290c56155a444c889209e0f546a8488987920f2c6ad487980d2023a32dc89d11b917a632d857324e6005c11380e10b4245fc33e8585071244043b585e9001608ec12085438626150a2cdc59b1501196e32d87f5a25a0b6a3f6d1891111196e3f6844124e6196c437912d13e2076c0448879111e16f426486148cb744ac32d87ed088244b493987f510df1ecc42447f59146212477b8c2f256237c232dc7ed01c2089c2f89273002e168432d89f10b0e16143fa931309661fcc0bf84e10a55196e3f685f1044e03842d0917f0b0a17a42c3927310de196a2f4d0ff0bd2095c11081810a564624286866e8cb744b404487a7111e196c44e80571aa1228e212888e90df1fb42d085870b0a17c43e987f5096605fc0c6852b091e4494437484783b6022238dc7f50aae1c6c42347fd9abe0a7c66f421d961a0872173c8a305ce1ff2451c8e505d223c2450c84d13a11e9e3d3891c845708ac047486f90de0f2c7fe8f2b0512414a44fc2290aad212632d88491aa122764c7825d131116f6541825d14d508ae036822b0b7907de0fb82031a0d226e07986ca913315cc59f46238ace188c0dd4897937225ba44ad2a30375224e1c7886090e70054439488f9a4e0f2c7da488d9aae0474744488b95be0a5405048898a1a4542443ccc1017234ca3e3c5790f8e476a442c5c91981201e403915e91073ee41ea8d2691030fd47f2487f8b7219ba43cc91d1097245c26688dc88ff05e443c41fd87aa35c20f6d0e508fe212c7e241e7961a49320dfcf091a6207f47db4089837e079c04481ec816f02dc6fa8fb690f7486c2ab42c78c860b1a43cc979074a47042c782c685d7237448e82eb122121de8fa855690eb15bc8bf4873802604f487042c38c860b0a438d36522dd12e6133910c85a712e44cd82d3131512e617284b890df33f46af8289053e34f432a8cde8f8f12641c4465b87960ec46a941db8f8e07644bb81db022a196a436c27f1df9198e3318f2890970a5478047d5a14e09d223fd0e51f650b3e17082e3059d0ca6194884a838f11fc0e3455585364fba204c5551e750a8e3ea82a3081242ac2058e0c861b2c5458884c713b903b607780ed12f9061615a830d032105ae0c2816a903f057c958478f8116058c59446358d5a18d23a9c53b231d00c6018878e8e9b1d343a983ff08223a9a06fd2290a9a27d206dc0df01b6207c1384867a2960bea317c62f1dfe398414f8fba8b6716cc1f642cf859e26ea25cc2e105a229c204dc4b91bb6026c7e744b9897210342078de489733fcc2088de283a312e40e845b79dfe39841438fa88b6716cc2db462f8c5e38ec14a8e6e902b219c78742db85b6205416e82e5150521ae11083488a73035c29c486990a209d2433ce6d06e70a7c7fb406586e60192432c50d027909968d2826487e7219443383f31bc9219e20583f11bbd21966f08fe107fe3fb21f9c3f31fc9218e431904f0762415a431c3bd0792) (q (ReplayFast.packedGroup 6 0xea20cdc19b06660d741ce44a1805a00dc67443cf87a20f3c69b445b8482211411d445599e639bc22a8dbb016a00a422d8edf09423ac42598e5d1c96020c1e383b51d8a3b349558eb8896710442b2882a894333cc25083bf1d711286737845b1dbe11546dd8cf31c96020c76281c907a23b3222ac4a11d6200fc67990ed08a912861e58cf288b733cc00e845587aa3b7213dc27b10f510c621092ce87bf0ffc86043ad803a1a120dbd10d036e25e2162c18b058a1f7a193c40d11010c56043847885d7179432f418da56246e20c1d28f05d60d541ab85ad0306058c0c686b1031e1abc1a9852b062a462496942eb85d60d5c1a982f905d60e3c62383cb024a2d6a175c35706a60bd46024081806a0202164c3ff222601849064189a3fa0622132c2b704a104ee2898333064e28aa05bc52f030605fc8d9914324e6005c05b85d30baa173c45b88a104ca1b44164851f08aa13a409d859307bd0b2622d84e1075902de00e9193228649cc2fd85dd0bbe0e9405b8663104102de00e9273002e04ec2fd85470846177c1d28820803b17cc164898105d6167446285f30bda15bc93980170b9e04ec30691fd161a02dc1db89f1115e185c36584310b66007410643b794ae128205bc3b7016e0bac164859d0be617b42598555041912ce2ce820d0386498c45c43b78b9e02dc88485ed118a17cc1759273002e04ec58691fd0c1a0b242ce856f115e1c6c30b85b326aa05fc00e9243024502de46285ed0be60bac9398017027618342e7856f096615bc2f982eb0b3a17542f6927322860b2444b87a71e4a1dac004820d03c2414405b91b30a5e0bfc0c0914504620eda3d3c5f305d616742f6889706f112ce457843109650b2616482eb118a17cc2f6856f24e6005c2e7813b0c8647f497c82c4859349cc00b85ed05d623142f9856f0416173c09d864323fa4be416446cb915e12ca1efc82304250bae17585f30a5e3c940bf9143118a21d41ef86a70d96334c17c8acd016d1b2e43a85f324e6281c29486d10d961f9c04487a68fcf17cc3f348c58be6060c29744318b0e225c218871a912b45fc10941b18ace06c42e6487b9a9a21ec1ea903c90f7353443d83bf204121ee6a6887b07a240c243dc87b20323ec444a8def1a9a3c9c0e4902b010617cc81f489590f6465480c487b87963532425c4df07311dc63b88da3079235fa3b8c3cb07aa42c21d5c64507550e4e4bc89770725197e32f91d285cb0b9416f82dd135905ae045877102d51a064b185f68caf1a0432b469393561a4a408c2fb04251e9602b89128f3720448b785f68eb3159c44a43858eb20e123c6c033255a49b23bac033005a3302373c527095106260c480da8caf2c3443d4137a24a027c09b4639a4861eca2fac44121f9175e4628f7e89f7361436a83bf079642341ff8e0689af12748ed446d888217d2223c1650f410d4688282f6824b0d4c1ab8acc819327fc5ea8b8e81673ed42398efe814b2bec5578adb160e032451a4077909e0742038d273123a17dc2eb927324e226dc3de890b0bfa244c220891500e224643738077123e029448d80b31095029635a83510a4a10dc1ec84fb2406195c3ba87790f4a1e3431e91ab0c72135c486812511ea111c61881a108d901de93980170dda212a038d27309561e9a00ec56f003a16bc2c4855700e201dc00d8013001617cc2f69145119e18343f1842f014a1e6a4ddc5871a3126e62868453016614ac3539318936b1acc15b84da88c71834322846291734ae445c81e0913f286c47f825d14611c961e483cb0e49185644f86148cc7198c26784c516122a5c12c8ac28cc7196c42e86628fdb1fb40f0421f8952087c25349a9a38e0d2c8ad4145832a01ec0a248eb93520ef41ea8d868bd720dc4758d08828f490c2f58146935342f41df8da28c7f25dc31f499f82c61e8242ac4cf10a90aee35982bb2719262e58e84cf13bd261e27d84bf149d260e525876a9303450c17a497b9a120474724496f8566036a475c3bf1ea1208647583bd104121fe8fe887f0d65258e3548692918b231477643ab8b160eaa4a8c3cb0792342241acadf03f21b5641a86d4877325dc1dc412382460852352c6a5228125260d98051004925161da8eb2926f1a1494683789253103423944f19b2e341c1448d4489cf070c4b78210897b13c425e407589ce01d2426c84d07fe426a488cd0107aa3d22313c55d0c4d23ae69b83bf1fb5236646c8911077e23aa488cd4b1b4523ae7a890bd0512407a46cc3bd07aa20dc6a082891b0d214e4288b6310ad20de1ea8d02905320a41ea882f877e41e240ec22904711f6e0b293e686370c6c99784628f53045c17b41e5903a1f6c68081e51a2906966be81a51ae51b566be8d7307fe331a22bc01b08ae20da07cc7d301f116ae0e592428aa3336c3d48d3a84a309442a845558daa16bc95b83ea89df0e5c27743ad8b561552089c6ad073e0b2408983ac85a7050416941f783a60bd20dfc1bf03ee214a3f8c25b15611f9e8a182fa8d77365c71580b51fdd19fe0c09188863f0c7c0f94199833202f2331c8e504b2237a2d8c3471255093e0fd820719a901be127806e800707c400145ada4c20a4210fc5ad043d017e233805e836b06d42d84641a4e6005a31dc6ad0fe113ce33284f289ff13fc31d41b7836e1aea1b3c57106cd075e0eb89788243) (ReplayFast.packedGroup 6 0xd541ac807d010203240638b9b07f203bc64340c9818e01f406440ef96e208da040c07d010203bc60980c717360d641aa8b71190e315c1a9855317f231a43c6813f027503be06380c9803a0902063c0790b290206040821700fa13045d84081842e01f40c1823680fb16b403e8081019200741ac8bb100f2031c1a9842506b20d545d8807904762dc4623803503c603bc14084650c6209da140c473155a2ff213bcb5917c214ec0d88bbf0916323a077c1e306b20d545d8807904762dc40638c47006a2d641a98671233e09dc346889f119a17342b684730e1603bc3d68bd118662efa13bc27717fa2fac5f0836484ef2d642e6911d0a75032603e85ad176201e400e8c4706aa0d649cb80c8810301f45d68081186e30ac14f8bda8103305c1438bda80fb16b403e8081003a30a2040cc470b5a01f45ed856d0aa6060c5c2803503761c2c3d6835506b20d4c2088081180e2dc4610878d250e3002040c56d006a06ec38587ad0a8d01f60c18c5d188e1aac1aa86b10d5e0d641a98553050201f427b85b3003a1a94296813f04762dc4158847b08e602040308bea80fb0a0462e8183188e0ac403e8411080a0d5c13b8289193617cc65c427797ea09dc5fe435798ba310c13b8c3e85632e1c5c08289174501f61408c5d00fa09dc5fa8caf051230fa13bc35506a609da03ecc470502154c0c1835506b20d4c35282b102ce0d2411d867116e20d5c5fe8beb180201843d886d900fa2d421abc47308ca4b4a158c6ab06aa1ac4357835906a614b45fa813f0f1a08ec5b88c828503060c6238b5906aa0d642c0828106ae2fd42e6856d0e0e1c3438587170db21eb42d984d919560ac46078b711866320a26cc35506a608c43458c0f069204fc26c45b3803a21021abcc470502154c1ab8353081e16cc2398bde8b6711ec62345ad988e16b42d985e5176e329c2078bf90aa617a623d84728bcb2fe465a85b318ba0a2462045b397f22f342d98cb5186e0a1c62045b397f20a7c5e645ad8b2a2e6a140c2810b2b060c5d845478822444229dccb9053e2f4225bc58910e1128675b81411c31127e249935088c305046ce444780b2016c47343df868a0bea1e3c5f10ff50eee3468018875f2acc542825b129d0e960cb8362869b43e4212427384e60f1c4a24273875e33a203ec02900f909c62508e470056341a0f5c1d90b3e195c25b418599b607ac2b9818483d707ac0c2ce6d030a38ea0f5c1e322fe39320c2c20119b504d61ea8cda81ff035420980ff026a25a485b4135819e035420580ff082607244b490ce81ff035406784130816061409a80ff03d61c9c85b41eb83921c9c8674185a1aa072485e41358816033c14f8f6103923d4207fcec903923ad206ac0d51ba1037e230848d0722002c00680de81ab03fc71384071c5a035409a829f1b6d04d607f8e27080e1c9c71640ff819e072406dce17077e333a067c3df07ee0ffc0258e0f026a033c06d87271b6d036e14f80d592d238ca025c3df07ee0fc402590a3188e04d4067856701fe42c406a8ead006e0a64143829320e24054827822f0c163e8c0f580c501861f540c280da83d7182c0b492d7169a311417e81eb069903560b280d5077503fe1ef83f70096033c07f829f1d5903fe1ef83f707e2012c85180cf188e0a6c4cf907080970f7c1f8813521be012c86a80cf23ba126c14f8ec8809704d406785670096437c393845521be368c08e829320ca440429f80e521be368c07f80af018a030c367916d12de3e4a07fc53f01ca437c65a803f053245b4844816925ae023c139827500ce149c0c240f18802023a025c0ff019e159c09a80f1074a44048ee853f08ca12347688cef009612ac88282710c021c1c3be928b089e39f406582728097440429d8bcd00950e9609a80f119de04d4078909884e300b445881ba81e300fc078413587be0fec06783f1219e0fdc85483ff1c5a329c09a838f21b2267c14d87c2826b0f7c1fd83ff1c5a0fdc854813524ee436209ac3df07f63b5407fc29f019f033c1ef83fb1ed5033e1ef83f71e920f7c1f88f611a120f7c1ff8dd1007e033c078c49b0306059406a80fe819f0f7c72483ff1ba2437c223853b0a7e3dcc4bd83bf1ea24c7c86f8f7323ba12347b38601019e12145fc802b009612ac882844f0f0e1ba4078813f04e609c4950813525ad012e01f8983074a013c025868f260a4ac2223c3ff220237421efc3df1c3e104c86285bf109a111c24d838f25a6432c2ca8f58888f16fc1ef8e1f109a104c8628ec11eb225a422343df9b1623241ef90c10a8e3b047ac91dd093e432c643899f0b2b0a6c83e45479eb249dc223c29f21950f7e324843707be111c8ee4457891a4772223c3f10c92101c86290df2196126c760829f1eb10f7e1ef840b10350f7e1ef8e2684cb317432a42558306111a0efc00d08ad076600e86fc80df1ab41324049809201ba090c6ab024106ce0ef8547036614ec12a81d88aab17fc3b144e5856e165215cc357057103ce01e80f283cf15e40f3421b8306086a0f5c4e503d5144e0c187a0896f022c43b44b38cc24f8220ec59f0b3a17a20a9c59f0baa0d541a081530dfa207432b43d98bf600742fc4145812a04a41ec81450de61dcc3c5841d0d421eda24ac9b724e6005c34886290df10e7601e816310f10d76020849523210cce25b84b50b1e))) (q (q (ReplayFast.packedGroup 6 0x13ec26d41fd83fa0efc1de8d7a83fb07f484844db809a0c2226cc42307b1135622085df07b113062cb86fe894313dc8b2449f9582133c4d34467894242e2231c7e304a1011e3da804708aa0a1c43d40478512011a230ccf108c233421e3d379130901f603e83c6873b01f41ce443580fa195a1d5c07d075510ce03e899e884b01f4231440580fa26d20c4c07d0311051e03e8146857701f415d43b380fa21fa091c07d02450e4603e8432863701f418d40f380fa03ca1bdc07d0e350d9e03e882c843b01f410e435f80fa22b21acc07d0d1d0d5e03e87f483cf01f40f3435580fa21ca1a9c07d17690d3603e84e4868701f41bd433180fa1912183c07d0fed0c0e03e87fa85f301f43f542d180fa191a166c07d06cd0aa603e82a8856301f43e742af80fa162a153c07d09b50a3e03e8926850301f453e405580fa01520e6c07d22b101a603e8068837b01f430641b980fa2c320c8c07d2435050e03e91fc827701f487a412f80fa1aca088c07d0321014e14a84548037002c00d8006809b01340888053117e01f4026811100a6072c2a7818b00be1784233859d0b3e1ffc8fe855680a7014c09781b88237002c0e640a38ac2046a029d2730222013423385e1054e014c09d85ab03960a042a7805f21fe061c0c580a3037a01f427b86430ffe43ec277887e827701f402984f7009a17840888467037a04ec2ea82b10de21a444168b0d0cfe1b0a09dc28f05ea050c08882af08820a3c16a82a702760b34107817906920eca166c143055e1104026828f054e1ecc16a813b06921bda0a1c111037a0a3c153812f028506f62cf85d30045050e8808215003a1c62097c28f05e9014e1538111009a014c0978281099e013408881cb21fe085c4be89c113ce187c198412f854e04bc4be89b3037a2702097c4cf00a70134153828f15ca29040298127025e050c568412f851e2be4088804d050204bc59542af809a0ab62f083d8854f0444026822121fe073c0e585e12386061c23382a10ba2167c11d866b25ae0942150c5cf0ba617842338221238643fc0c381cf0aae1e4c307866a8503072c02f84670bc20ac4140859f0c8506f614782a702860a840de82cd162d0a860cb89ce837b049c196828f02860a84134804d055e1d2c39f8303060e085c34f82ad037a43fa157c32d051e050c02682af277e014a157c28f139d0a86134828f0e6e1cd43a0874b060e1a641af89ce828709a419681270222078c0c980e902120b4421a82a10e6e050c3a080b10d460c1a150d20b055e2be434d936e828709a419681270e761cdc37d87310e82050c88582a10dae0c0a147d273022201343ce91e922960d0c1a282f9051e255c5738b2b15a60c04521428f822201343ce834d15a22894147876f25de2b3a1a6c34d15ca4dec520434d80fe28ac147876f25de2b8a17cd14b068a013408891e90f3a202a0dcc04d0e26467c088912b042a083489d81cb05aa18c40dc88a684470a041a441cd8036088a003c1cd000d05362b9917e81130be404441118222013402e814d24e60d3412f8b46869b133c4734111822205360268a8924e6255412f805d15f101360a6918d069a013493989571576096c545434d829a46340a69259069a0134939895714862cac8a5912706762b4c1808ae6869b01340a6918d13cd0136026814d24b219c49398353069a239c47f828f0ede4bbc4a9434d809a0d4c0a692590ce20d341aa825b14360a3c3b792ef156d0d363388a0b13220a3c3b7834c809b053492c92732296449c026833b07b211041ab893512aa01fc49d43578ce20534405914b064a44b4165835715a229045728b15021203a429280b086af19c4267880a86ab49cc4d1825b11cd0d4e93989551512096c55c434da5de2a1a147c13f01f603b431881b908a903b609f80e901da277a0a6d273051e05344e7428fa4e60a3c0a6c4cf02990ac62ea927105010a3e4d1825d11cd0a0603e85d5106217da0f5c07d0b3a007493980170f8a07aa0bfc07d0b3e1dac004913b24e613743e384990a5614a40bf81810be211041998b0d1dee202442f86c3050209744d184c515690a0603e859f0ed6003400e9101048208ec366838d078e09242db8281051b3f741df8d38850315cc00c838f041616740f19273002e19c432e88ef0d1a0d0424f92771b4e08ec1408465111e168c2dd87591e0e37047868ee319f23c2c26a8efc850301f42b98391105a002c2f085b4803301f42ce9273002e0064305865d0cfa054c4da4279884222aa10dd32519dd04d609a8e6c8307060c1df83b11ac1060e83483cb1ac504960c18e9f04363a548ca8dad19c239040928ea104f22694731427984f20f4474d427984363a5438587ad024a3a847208567077e3a5c0e48c331d3109de38b87110005086e1e58ce0831f375c383418387aa3382092cce1003a0f5474f411d80823812077c28d04f20a3c71e40c9a27637c2063c04b1ee102068ca824080fb2d640de807d251e083203ec35924e601f41aa80c90b9e43cc395800b045a0d641a980810aa6031c32d40c9a4e602045ac81bd06a6063c1a683590192154c32d807d06aa1ac42fb823b25662dc40778b4916ce0ffc5ba40ef810204745d38b7d17a2020c5df40c980fa3c9410d40c78aa602045ac83592506133c0928a6b048a3962040d289251e306a03ec9cb188e) (ReplayFast.packedGroup 6 0x8d40988525038e12a41ae8254883f2dbc2068b7686bb110c2678b3084ab149422189e8846b08d41ae841f17760954098441f86ba00141edc29f17cd0e2e1e583b116e62d94210858700ea0aa21aec13106ba0f2c5b483c916e60ec45b28421137601d429382b086bb0f2c00d8b7707ee01345ab423581ae08ce0c78b8a835b0f6c3b292fc831f0f2c5a541318262035c1f38005031e147411991dc831f0f2c28d4131800a006c1ad846f0b1604c428e840d12da05ce3cc875b088a107a098c0d707ce44042b980df88ea0f5428d40d781ae001400d835b01be11bc20f8173065e11f42a987990f5e0a6c3eb82890262112425d845c81bf035c002801b06b6107c06f807909c60cf40b9832f053e152414484910359037e0b9832f01be0cf420f85250d7e1db436d83ff02e60cbc019829f255208d42a4417382e614740c7846f06ba08ce24d823286bb063c237841f053e0a6c2a492d30261063e209847082e700d42d640d7800a158406b8035082225042d58561031e035c20884410a81035e22980d706ba063c2b08005090a03f40b98ba91796154c3cc87af05361f5c1448125175612ec5d94173800a0d7406b8453090a03f40b9838b039231dc1df8b6e8717063c2b0801b000a148c33984130aa61e643d7829f0fae2f641cc84b30715121606f848d227632241ea8b6888a7035c1ae818f0ac200142298c810a121e043cb8553190a1c9c0b94453803601e4220884e87172c7c2298b2481af00145f38561031e0d74630853101ae31942098c6700f2212c00d823a81af142414f87870efe2eec387878905120a6c14a897f186a313462480d7024201bc1c5864d18d617c4097438b8a46134402d8b6086bb00142b085250d7e1d843d583ff0b4a158c2e24235827e0d720c7c00508ca162c0c7848113da14cc633418f88ca158400282350902063c393838b18c227142a6861124510e2e292856313a5063e2328481090a14945dd913b01be2ea45248bc1149a063c6e242358716120411a45ad882225021c5c4650e4e12141c545ab809a309a2cac3ff082231821c5c38b178d162e23e800488570184292852107fa1d7c215456180362ddc00d856118da006c1ea8cb30ae600141c68bff053e2f4a2b0c01b0abb0f2c5bb4553882625b22a7c889183d150629285210a462c445898453161d14c60268c1e8a2301342a044e387ce14742b48481043d10ae29083fd0f990f863ad814115c107de0268bae817314845b48b6f07fa1da200dc00503ee0f8400d90f30016110461d401b83ee001400d872b01722dfc1f1c29f170502e60fb80050e5602e40b9cbc1053e2fb205cc1f7000a05cc8db90f3009a0ff41f180b916da12345b743e3809a0ff439591b708ca0f8c215848d17960a7c5fb442b978e0a7c5f943e380c2149429085090f0e1e043878767145e0f8c298842b175207e4936442b853a0a7c5f1823117b10f862bb838d0467152414f841e843f0fe41ee876518dd07de0fb8173003600142e9804d0b9e087c1a985ef0be60f841198b8a87c349cc00b842b07c231aa231c3d516c10f862ae8be7006607ec6e187070e121df4360850918ca06f42ab857b07c110ae026840f07370f24654435387ce11bc207851c843f087c28e832b8792007423a421f8036087c5c585f3003608ce1e48b9c843f05cc0fb85f3043e01342ea807b04650a461e48c88846708cc00285250a4227f459c861f166d08ce29289fd0a1a1444522421f8a4a087c93989fd0a1a256210fd2730a4a14844fe895c83ef05cc00d8005090214745c5821f046649cc2f9801718d60a441188be7181200cc3c887070ec228bc630829f05122eec0fb8c34852300142408265989a0a6c5f3423588d63192119c0050902312414a8be6843f00142408af082e749cc0b98004835b06b422e4173802e05cc5ee41f78bde174c2d780d704ca0d34231842102dd05ce2a0829f175e0a6c60e82891832174c06b81210b9e17bc231401b800a006c11a8bdd0536307200dc32b1e4a17bc9398017000a14942908523088208d42e985cf0baa452c0b9895d16662bf4198825d04be19a455e8a8f165e006c15089a9043d05ce2ea85cf0ba608d41958441009a08cc03c80050a4a05cc34e852308560e6c0fb8a4715d2209c59a41f7a4e64b5c8a585f30bde005c4dc83310cca0d4c86e829103ee0852148c2fb05210d4e2f986ff04222752195c005046a107c14d8130800b001465d8353174a08cc60a8c030656001465d8353174a30b47928c7116f607e41da8bc918fa1c1c2188761145e32421a9c35319222dec2a78c7109c62dec0028cbb0656250c21080131dee0f3465b454f86a6324419581c918fa0efc5bd4353800a32ec2a98c710e5646dc22a846518060d4c1fe8cb10da232943ca82990f02316c3b382310a9d154e1fc83528a9f28bc60a4005800a300a271c3b518f900160028c7107962dea1edc3f707b511360fc81ba800b2dec016856709c62e948ca8cb704021c141959195196e149429085230ec21df41e08c7d039232448ee85a507b60f8c23283fb000a32c4226848d1949138e5bd84e3077e31f2271cb7b06560724648808318590d4e0268c2c850301a42718281265a0d4a271c51109c64ac414745479aba355c2058cc28a7706744df452da58a08ea277c04d0ce907f639281fc89cb)) (q (ReplayFast.packedGroup 6 0xa493b8c5e805300a45b0802917ce0f54635804f0b0e00142b8802b0a3a17cc2d085f118da078c32081b90aae168c3ac867100f9013e00d8005009e01a493b8bba80d3013c00d8315000a01a41c7851d0a26006a034c0690036058c0b2808b01e60392034c045018a0012027c045003600140278609018600f424b845f013a0214034806b0962313c0b19190810b006c01e8005092e182422f8085002e0364964802480d7006c00284970c12117c01e80450a4a01b4035921f00d212c439e8c3918ee302c63983f50d9102760d09190810b036401e91910f1e053c0ac8085013a0454088404f81860f2c1e4809f24e602e40274101885e47c44a4404f8076011400d8b730a362d942c3804f13762da40d6801d16ed013e0098017238e013c00a803d029e05641ab40b988d22db204fc3cb16a501161d88177005300142bc91010037027c05c801b0a4e00a41e4838a80370114014801b01870f2c5a7401b803600a4080841101721104061804500520e042928b0f0a82128a080c02902020e6c8ad80c30052006c2908523081e050451d8a3f137228f2080c0b9005217cc2ae40c3808a0404014409f808a00a4061809f0203120c23d8bca813f006c061813102020f743b08757008a00a4222809f175104060618131008a00a400d8521190a2f040b781410a161e643ad844517d9030e061850d008a00a400d810107f201340b98483175d05ce00d802907f202e42928441161d040605c80c30a1e143401481010009030e00d8029018602e4292852108822c4a0b7c0450052120c5e040c388220fe4646801d0521011605c8441008a0014061849d02621494291816f13722c420b7c045000a030c24e81310a4a148458941318052006c1fc840f1909030e02280b90052006c00280c307f210442078c8d190a1a24080c3c9059a3222061c0c30e3e0392061c52102610116061804501cb456c07d40dfa6ea12d2061c04501ca011406f80c301721494290844113722c4a06fc045000a15d42d780df092e49cc00b80e526ea22da072d2730172006c29285230882456c07240df800a16bc2ba81010c12117c92580df09d6022c33e8330820302e4002804502de04041a1416f888202e2022c0b90882001424e816f02e643dc02286052526160411f416f817201d603a816f0a4e0ac41684173805214942918b2d07062c42061c029003610442078cac8173006c01480b906b6104428840b9800a02e42a485150185037e24b86090fa1030e014838106a6144205cc01b005200d429080c306b6104405c846f09120f845f240b98052120c00280b9065e123c00d802901860d6c20885650a42087c19e84df1635030e00280b9065e1824061848f2525030e00d8029070214841a9846f091205040b9850a8173006c01484770f2a1b143ad87c906560d6a04fcbf708562fb2014c09f01be00a400287c7071e15e4061801b013e0e2424c846509ba063c05c910503ee0f545b78b4f05a62d720fbcca9179e0b4c625418f805200142bc83890932456a061c01b0052027c0028579071212648ad80df000a1f1c2bc83890932119426e838f278202e629180b916e632a45e783bf0afa31ec13c8c8881730f541de8b4f16ca09e405c409f818600742258005005215e4061801d0712137424c90ed00160fb404f823b07d6177c35e858901fb06e48b940c38052006c0c780c3067a308c07e85f3191903f6002838f178225a4642814108262da405a80010db21c344d28bec818700141c780c3175e25a407e8bca81870014292896901861194249842b193e1e543c087670d7e28bc65682311821063e00280290af20e3c00d8969071211940c7823308560ff40fb42339782314414c8bec831f2fdc5e5829918a900a62318c6b0052319c28e801b0a62104c2f98c6c81fb0ff402640298a3a00a463685f301f904ee2b881910b4100a600d813b16c200a41ea8c6a805314740148c6100ea05bc29383bf03220aa462f40298a4a00a42a7413b803604ec28e842118be05de1df8b60827731842ca8be70a4a1afc3b087ab0ace444a098cb1b0996278a07ec46318d503965238b1100f6256a06bc413009903161c78c5e8037001400d8b7f031e0e3c5c5401b8466031423283e7000a149424c849317322e543ca87810ece006c5c88cf717422d2c1ea85f31739006e00d83e6818b08cc061c1770009006e0e48b8d077e2d2a002c0d701ca006c5bf83e30009006e06b801b01ca2e840618005018a2e5430080fd08ca126c2848b990efa19cc3dc862725662e7207ec5330185039607280c3232a001407e83d5179e0a7c5fd40fd800a03945a7829f16a5039609880c3232a00140728bfb053610cc62c40e58186465407283d5000a1804061801b16e62ddc235864d0a121df43dc87271dd62dba072c0c301fa04c40619195003600145b68ca319420f0463a81c90e4e14cc6408c9f08ca0392062c0fd0187001411a80c3018a2bc2061c0c3018b0f2c06240c3800a006c636823518ce039463080d71716030c09d837d02c6099209dc00507b62eea062c0c516c103961fd8746818b0014240823516de006c5bb800504aa00ec5a940c3846a030c5b0801b06b9030e072813101ae0f2c5c58bbb018a030c01e9213027509562b48254870b1034026435d96ae107c0264255881a0e144b640e581ca) (ReplayFast.packedGroup 6 0x5ac046808705520d641bd86070092017c1404025800e00742fa8077003a17d400d80070b3e43b41c6913b09321234004800b0a1a3bdc1f48887004a20e41df8f05053e3f7a00dc0070b3e0074939852922b6110400d809b21da002477b828d004e34d41df8fd8804f104c66083bf1bb900961df8fdc8037440400cd2b11dee0c22003c01d000e08ec0ee801d004a167400c90ed001217d41d440198032007400380a50e9a2b7c36a83cb000e029400e801b050e00c200dc2871bd5006600d820b004a18e400e80070482029400c83bb004e1d3456f829f0141009e00e90ed22760024005800d251a214c9a68868804b00740038241014a006c211802505de05b419d8303054e0372012c01d000e090411d80a50036082c00c842324e6005c01286f102a61a3420286bd09f643b400480fc804b00742fa801d000e08ec87b84fb2276007400d8007047643dc27d90ed001a002c0048241014a082c00c8423093200942e58313004e03f2012c01d000e08ec87b84fb21da00340058019004a027c939804f2726143408883110279027e29384d8809f0074003823b048221ac012c01d000e08ec00d820b04820cfc35e801902ae05842ce85f50a320aa489d84fa800f006c00c804f010e023400e852d02be05a40aa842324e6005c01280150562001c20e91f7258e04bc2a6881906b202a48958281096a27c2012c08d010e496400e919f0b3e44041059273002e009417a810f01c6155403787ff00be17d41af406f8a7227c2027d273013e4b5c958859f2202452c052801b0032013c211859f003a167493980170162147c33285f5025e0ea4037831f030502c600e82390846167c2ce9273002e136403e8307094e155c11485b903e604bc0c184af2519013e00e80190846013c28b8366813f49cc958859f22020294211801d0b3a078c00b80c901be3d046c280b10ace4bc438587ad017219c437885c30b46155c3f9809e8173167c00d927325ae108c2ce801706921e4c03780b881bf006c93992b10192108c177833b054e02e2064c01d017717d477b40b98b3e44040528f4101620a1c1c3872c8163053c1e583bf1d49029600c92730fb616742cf801d084600641c685f90476014487b852709f609040b38ef70552004c00a90e906222192028c01d0be9006e00d859f2202014204fc30713e1009e09780b902dd006e00c801d0bea08ec87b8241003644ec9a7888b0191006e00c84d90a4e007411d912d0482108c2cf859d24e6005c28c85170692199c110822906221f8c09140198846167c00e859d24e6005c05d90ed232a0e3489d800b001a0064106823b048217d4294915b0a56476c0b9817921ee10dc0be84f3004e22941a084930036037c058809f27be0b9412e80a5098613144ec40278b3e1674939801700fa0d241db86670452109200cd1db003a02ec8ca824121da08ec10580090b3e0e340d681a1003a02ec8ca823b21da009c89d859f071a129400c84a5003a16740f19273002e07bc44785bb031e40e47b682871dad063e0c7883b1b9d06b600e80bb232a08ec89d859f071a06b425281d903df01f429441d9817644ec2cf838d094a43b40138009232a00742ce81e324e6005c8cf888f0b7613b40ec818f08260fec6e541d985ea441494681d9078e11841df846683b3133c26187a309fa27e20d6c01d01764654120823b041643b4004859f071a068626e84bb01fb0bd41cf928d01b9027e3aa87230826027a05dc0bb01fa108c2cf8367034206b418241a18846167c00e859d03c649cc00b86f1233e0764447862909b24ac4115822f004e1fe44dd8d85031e3d0205dc01d034202ec0f5c23b03bb17d487b41a180a206840d6d27322b64f9a0d0c4a913e2007493985f522b6476c95882f51dee1f4a028c213003a17d402840fd803a03f411d4149803a17c42ef8148831f49cc00b8671111e168c3ac417784a20e440e64173828621a20b7c85100a9014e149805282b30564026801d1fda3c242cf859d03c649cc00b9195071a44ec6f08e6b08ca17244bf85370b4616942d387070aae3f847cc877d0732134c22c84511fd1056602683d2829313642fc938507dd01460bc80510b3e2bac7a0884902920a4c0a7cce3076233920a4c3cb077e0a4c752412d9be20132028c051113204b42cf8aeb003a27c489685f5048208ec0bc814f21ee212427d82d480a304b42cf8aeb003a014207ac59f07190146120823b225a05249398017038605e402885df029e4ae407a822504422284111414fa20a12ec88641498bea0e3487b84e482671044239412d825a04c693993e6825b05948ad40fd803a16742b8809b0176108c07e411590263c22079c56910f903962de825f0fe103160fc81ef1c6d030e887812c81730adc15f820c813b02741a0929e813b02e404e862b13e1027604e860b0c660d046de8148817344141a090fa81630e5c175409f9ab20efc82a409d8c160d0413a800d0e2902162c881dc800b0014058406b8d0604ba034c0690f963c0a034c03b006e3992027c963026607ac3404045a0c23cc4144900280530ccc1d3401b8ae206e42ab4005800a027c0144005808a01ac0348b730b0e00142b8851b009e00a42418039003616842f9927303c62ddc23981ad083e2da44dd881f071501ae1e48028808b01145b28069879600a6022801b000a)))) (q (q (ReplayFast.packedGroup 6 0x2b4007807705f5003e0648147025a17cc05687e5025a028400781470b9e174c32180c90bde175493980ad007a002c08c81d30f264b541a4815102b6110415c4147828e052401181198082002408c4149825a051c05080ad1a35051e03b80ad05f604b208cd1b912ee07f206ec8690a9a215a056c12d01420bbc01e800b015a090411d833b01ba089c04bc05d012d03762fb85d10b6902b609680a124e60bbc0648041001600242f985ef03fa11040d3805d015a062431f40c980820eb401e812d0142010400580090482055c0b3914304760904064885104420374342893704160e7a06ec119126d032606e8157069208b40648687028d04b6896812c827b0104004813d042504b60ac8041007a00340ae812d01c20524434412d8082084c0968159077204b48c9415d825a02840208009221a24da096c15d02b20284020803d05b6057c23f84210259057e020884882bb174c02081590142052416d82130bde218c23f81c3074206da0a4c56f112903762dd80dc814305240508159800e0852050c14900120bd48a59259231a450c19d80fb014201742f7807703c22c2c15d40a185ea496407d84d7001a452c19d826f008200f411d91db0a1a0e640268adf0daa02841e5828902f505260a482f72259052617880410012084c31b90c303f901160a4804482af0a8c02640b7816e14a2011c0070045004632c91bf002105560268fc282a7013407e414f8ae201ba0a6c12502ba0a4c13e8f16813b02742ff40fd8dd634c41ea8feb0ae60efc07e8fd6823f047c446414b81f6445c04141498596023c190413d800e01248dc404b8b1201ba01cc04b1db500de01c803725b904ee13b8706825f111c3d289908247151429e806e821f06440374081800e043c2f985730ed6002c8ca80490102150c11d410f8be64654120857300de0644003858515d617cc3b5800d00164654090823b0626200402e82f281fb161c0374029885200a2013c027087e10e44af84cf11d102ae09780a3861e0732021c1f51b4a3dd486d8ff91f4e3e540168043048a028a047c29504f501be00385a0809f00fc0478f2508010126027801d00de013c93980fd01560124959821281fb001c87c814d003a001c07e85f502f22122080c04d1a4d03f602e82da80df49cc8a2823b047206040c5839c809f01bc003927301fa04041098589021e061c0c080ab00921f7c162836d221a1a9c191801d13e24c5c027410f800e007489180fd020217848e1810f06da0b6c2fa886e821f001c109810f1362430c1678848821f1b9c4f841018ae203f4003889481fb01bc00e80070bc249cc00b8573232a0534040822701c2168411d825724860b0c2c281910442061c0c090f706da2b34023806b043a25a424987e880df001c2f0806f04a2003400a863721da084a037c0070bc249cc00b822700de095c109818b0ae60b1a037c007003a17848bf814d057a0afc2b8812f00de08843f0823880df26c403781cc819725cc46e899d10b62632060c09301824554900408381ae03f4741808312d21152041c1231d2238fc73080fd1d06337c0659195010636aa065c1231d22035c0808e8901fa3a0c747810f1b56115c065412382023a242f98cdf07aa3a3a07ec3cb19bd035e07e8dab1d1a38fc73080d71d1e07ec0918e83081e17a2091c0fd1b56398406b8e8f1d1a01341fe81231d0d035e0808e8901ae17cc74840d79cc203f46d580d71d19048e66f81011d1207241e08e8481fb048c7418e8d02023a2407e8cdf1cc201341fa8e8708620ed474240fd9d1a048c7418e91081a03f2091ce8d02463a1c7928e9107f603f2091c1011d1207247429195077a3a3a080c3d119bd032e30c8e9119be11541e08e851c7e1bbc71f81ab03923a1c2d291dd08ca3a2c3008377007e156c3be879f0afe393c97081c30956113c06581008237046c1294111a4720b02087ce8f01fa0ffc208840b1d0e3a0c74481c9077a3a1207ec04d1cc103e6003813a8107020c1df8e871d0a0724026840b1d1103d631889d501f61152071c07b0099037e283814b23dd014e06f80530ff9037e67e91d919a90376480804c81b7093c10d40c98da60132040c01d010102ce16580b3042a02e616580070e260b6a059d25905b502c62b982128153001c2ea85f7273e1252052c0070bf9027e4be84cf148102367e987831f91021e05a87d880ef001c108405f83661bfa027c239069214b48ad4031a35a3bdc2fb4025804a0f2c1e48da0804b42bc1ea8d7c8037254448840198e02036a003c01d00320094003801b225617d42ce84db04960ea2012c0f50033001c0268007003600c403b820b0596007400385f5225600942cf859d03c610dc2f8805f05de476c28b807d009e0064032405f8bea49cc00b804f048e155c2d1805f099e255402b8cf9110a34e202fc8e713ca27744e7897d0d720e9404a8a270ea20efc3bc805f1139013e42a804e80ef001c23281e3225a18bc0bf82490165013e4f284c313c100c600e80070bea167c939801702b20f6433e8247004f217c21e830c804b001c00d801d0b3a167c88092730bea44ac95883a90611006e264898a803303e44f58250800f00742cf8025220217d4939801922564ac477b8007061100669398025003a167c88081490bf217d400d8527000e16744f88019002e05540b481650a5a) (q (ReplayFast.packedGroup 6 0x17cc0038077009201e48dc801308b501e6040821300ef001c039c3df025100a6039802924b244ac12682f480e701cc0bc807680e7026c00389fc8053026c2e985cf0052025c00389fd24e60e3400b824b01ee034c06c88b7074e07f2014c0b700f217bc03985cf0baa174c93980170136001c01482f9014227f41778643102e035c79290f300ee002c0e9862481af4e0437384a70a1a035a03bc0770135028603c85ef00e6026c17a914b034e476c19d80770a1a0d543f682ba80f3173c2e9809b005201e402e82f480f349cc00b864303962002014c5ef24e6005c04d8007028613a403c82a103aa073c87c82a721f6062c014834c80f317bc03c82f5249e0a9a03cc09b000e27f42f780730b9e174c93980170c861f8c1a684e7004201e4792814880f3174c93980170b9e17bc3f181430baa01cc04d82f9000e27f41a684e7137219bc18c82fd0c86008409083b309d20e8c27a82b505de15ec373828f27760ce417f87710cea22a405a829d0c36188466c823d19cd01ce0ab80730baa0d0c2f791b724e6005c04d80070fba06f427481c70a3e138415781fc80e7262c2ea9273059616fc0ad807912ce240c4a3896527ba01ca03cc15702b61754194898b068617bc8db85cf0ba6026c0039273027a13dc03c80a113fa04dc12e849f05420d249dd4137802e019409b87e3220e13d496b8218827b055c21b815b0baa0ca44c5834301360b2c2df816102be11540b3807b02c6445c09e849f00e605720b3ca531466105c0ce896082c70ca403d88a3222d05864c585d5013616fc5288b03168a065403d86b7218e471457682a1093d057e4c585d50136187c5828a530d7201ec8e2813d093e057609382a115dd056e04d82ef0baa055c1a185ef236e001c8a5833b054e2aaa0abd1b70136001c26c83c481370bdc05b844105f6069c1b585ef0baa17cc19d805d022e0be4459834d11b1023604690e70135054605b85fc8293048441981cc81a325dc86181c303ae4412046c08d01a1051631d86350c950236193808c827b1ae416f92188253001c43340d5817e013203cc4bf00f102be06a8e30813343c42fb4047808e026414a80ae817f12b409e80bf0a0a283c2838a94817f128427b91db09ee04a428184fd017d04f609484fd027a04e44dc8997098601f205fc13d017e29fc4dc898f098a2a0205fc13d017e245c03d843f23ae14a44ca817d0302110402b919b151a0f5c87b809503321b743b99201228a127a05fc197027a26e409c88dd132e10fc03d91d70a5205f40c084412336264c1eb90f7012a0e5420d877b0dca02fc8a2865a827b266409cc4cf00f904a603e84cf12e504663a985850b0601aa02fc1e300bd03ee448820703f6342a075c163033e0bea06fc65100f900b6016844c804300840ef40d7837a0c6a062c2dd033503062b88434817b031472640b38a9616c2057c27f052e38f204cc45510f609f4023409391ba01ec4b9407d80fa49cc48e407d815e024c04c82ab1422266c54e807d034e200c1b68a89059610fc048c5070121026692c807c8127463403eca8324e6247403e8a11233e2a7404c8a6b01ca0cd4939891d0126467c54e86b7133606741b087510dc646cc21b91de813301f4508919f13362a2493981390166200c8958a9315aa0e0c6a8826d1ac101f6541813f01322a74544807d0232266a03ed273027e226c19b807d01bd02665448a8324e6247409e81291522026427b85170a1e2a4c54d814501d6266a04cca8302522a44939891d027a04fc44d85d5017a174453591ed0dba1dcc04c9203152e2a6c4dc807d05b60bec07d80d6817b048c939891d150604a45488095033a04f409f889b0baa266c40184c5017a2a5c36f86f5029217c404080c104c2180c0d28a790706419c54984fd13722a6a060ca83033a29ac07280c11a6a0fd469541498baa2a0c939891d033a48546c88d9514d603941fd80c0825349cc48e813d027e226c220921514d647b436f86f50a5213dc28b850f15262a6c09485db133504f62ea9273123a10ec2fa8a9082732a0c19a8a9c82332a745418a11009a49cc09c891c80fb266c0748a1080f313e44c38a5280a3014403c834500f901e603c807da296014203cc07913ce014493989e50c3e01f4893833b101501f6026812f1a7501e6028804d0f8e450c03e867480a3014403c89fd13b901e64e789e50d7249cc473819d009a106404a813d0192009c16583630e961c8421e853b00f201444e792730ba208ec10b8118827b13bc028c9cf000e203493988e7033a01344f283630ea21b8c4c885c100a2277208cc8e7134606a44ee4027827a009c02680fd01020462013c4370292190493981190a5e060421b85732276038446985e3004d052609e8743023104f60038119809a04644498215040a2a2208cc04d042a081408c40c981920204026813d225a08544068882827b0324040813d04220134220814782f2208209ec5770ed60034004838d0192020402682fb0f8e452c410842702ee0192096d1db05f5046640389908193013407e801d079d02b62b5856721ad01d621080748143028428385031609028651c85011465025e08c80a1024602b401e80c90016025c17d4119800e0282064c041001e007433a40ad827a0286020800f0ce9023e7818cf9079a3c3a00fc01f011e21b4789400f825a) (ReplayFast.packedGroup 6 0x359a025ccc508160134694401780e6005a020c8c70aa20a7c05e401782a2005c29381750012467c93992b10082145c8ee85d1136e02144084041802e145c8ee919f24e64ac4004846d004600c433d40178012005c34a85f70096010400480170d2e15c493b88948097002400b86970d2a022c2fb40418012005c34a80070bed005e0208007001249cc8cf80a90bee4ac49f389c70bbe108c00b803100a9005e0048041000e17dc2ef9385045e012c01f801680ab0024003808d013e03b446a404b8082001c004809880830d1417d92730012467c958822f0082084c01f8af3002e1a448ca89b6802f49cc00b800923ca15e441286290df2051403540418012012c34180410109012e004869100e626da020c5d10116012201ed12d034e01740008441224e01348a5817524b20cec1928139059600f412d84c500820244022c117143901062678ac8807b0b2c939803d099e25c201ed273274600ce2838033099e24fa019c19301d200441b785e70216099c40b896a805f00249384021839220a200ec01d00424ee46b581c9105d007600e90450052421c0678154803b007409282931e79007699882cb03fe4ee41c7801c8043235c840401d8dc201f200cc3812775002e06187c08003002c00e800102a200240529273135618b412085d70f7a0632005c01d02a2002c04581be8017002c00084088017002c0a880b900320024052816501d6416a00ec151000200740108009014a49cc07e802f0116012402a402f80020074204402182520da200ec0010012090400e816524e600f4000800901e10076083806f00320f2c6c8401982a6002405280bf008210347b18009014a02fc020840d09ee026a005c009048200060a880210012002c03c8019008a00047b180ff1ebe341c7b2802f0cda1ec436c875d01e600cc04380fc8003054403c804500320024052801d015a0104936870d0db2012c05f80330282000414f86ba809701e400e8151008a012c00590d280f3002c004809302a60f2c03c409b81fa002405290d1017e07e46ca409381360542019c009009609c4020800b1d8e391c765862308a9002e01980fd0126002c0049273013a3654674804b06fe0e046c481b106f2345c39e88d0813b00cc0a883cb0137465403740338126002c0a880090032011400e8033015a010402581bb1d961c2c3d68c3303d63aea049c00b1c8e012c1c092ea8017054c0a880090016024c0228f63053e435a005c00b0127054493981692562002404980bb06f1024e8ca8150801b1234952400b803210440a8806f0ae60114156800924e6005c89d876b091a002c00680dd0b5100760a88093000e0074156809b053e09cc4bb80b08137001c04983810012006403e87ef0ada49b438587ad082204cc30e85c6803b00740a88093808a0f2c6cb401d803a054430c80e105360f2c00484f11ace367c185823a80ab047c32d40458ae20024120809d01160024316809b256612f200cc019199900862cb8150803b002405240198796012c6d980191c560a7c6e640199b9a012c6d98287053237b47008e0b0af20272004c00924e600a40ac80211e4a46dc064801d0032081403e912b099e024a010c009075a17cc0fe4009801200a400e8214801302dc2f785cf0ba600a406885d5004249cc00b82131e4a43cc8db8045046e0024005800d028606d41d5858f062e0ecc96a80552456029a010c01d02a2007401080a30052070c10740a38bde49cc00b80290ba6173c11888c304261dac0228009001a028c1d540218042007408c8111220a03ba010c5ef24e6005c01485d30b9e2284068833112f2084c8db804500420c3c02a4119805200741074111803a12c42c980290ba603bc2e7811081df00a410782311195011e35483d8808b00741c080290242011402584bc808b03bc19280290192081410a80bf0232011c66b8044823317bc08c40ef80520a141c780ef0299048621b815081df03bc041829905063c5208cc1b90052454c0f3814c820f0e040254105820a041c363410f81d20cb400240ff9b9a3d8c2098f5e81f701d40fe40f781f6499a06cc3d5077e03fc83140d3819e4bda025c06f0082034c07b80d9071e012c32740f781b2012c06b40d9809600a42fe404b8ae6012a06bc21500f9034e020806f01a64acc2fe40d3871e4acc014864f041e01f2060d27315e50106060806f117a01044fb849b0a51030606081bf0052448a060c0c101fa07e445e81bf19d2022c14f8d968183078c72380c11ec206fc2eb808b22de3d9415992e48183165c45e40b199d2391c0f48e5280df02c4060858701a601bc2b785f50f65034e0608007016225dc45a813901fa02c44bb88b524e6450c32d40c19176428a058cd75077e423a00fc62f223e007a050c72f023e102c3bb409b800e022c1098049096d022e091809b011615c403785830ea603048ed800705f5026e2b8811900dd025e504825b11f901e68258d9480db040400e8d5d00f202046a8840d07ee35640368d5480f3355c6ae8547080e100c6ac90df1aa101b62f980811a4e013441e8cc300da033407c4077906a0132039c077000e01cc90a897722fe15cc1bc407780e6001c00e80790bba053c34983df00ed01e600e80730bf101de00e8073135602c40874073800e01cc03b9195042601dc024919f000e49cc0c640778246))) (q (q (ReplayFast.packedGroup 6 0x2a9c170810f0212042c550811715850046007800504b60b8c008833b004226bc5548301021e2a8c08581171589008619d8195000a0c9430f86b50042476c27b804d13e201ec28684cf09fe0d3c4e440218676045c17b88468023001400782fb108e2172007c005004a004404d82e3004202c435a800f067602b49b7874f0e721efc17d8033016e18f432981f1098204340ed80b28067026c17180b1015a1ad49b7874f05f61ccc04e80e9098e0a9425c80b2801f02c4192800e804300148c6834100420bec04d83930146131c04e402181360b8c8c680ad0d724dbc3a5873f068203c400b8009064a02dc13491bb0a69004600282590022008402a918d014d008600282590022133c010402b801201cc2fb4021809e46340434011800a09640128009064a0044027833b01220b842fa912d05ee013402d80328023001412c8025064a008401580e90326131c059833b01a20044283804c8057130c04c4021800a008400d833b019201fc08b80928043001417180250ede00ac19d82fb029626e4010402b8ce20d243d4912c804b001405c8259012e0cec05c8259012e463401d805d00f201fc035806f098e045c025400f81e21964093809d0d6a187c3b783e50186131c24f89b901450016002800f0052467c19f80248053280c504825d01d50096007812105f600dc015865900fa187c02680bf02e220fc1c984c70051003e002918d24b20cec18e897324b200242fa8a0d01d604a421e803c800b0014896807d000a04fc00485f502420b6c07484c7010600a4007802508f2092c0798332800b001417d4037950a29b412e808c805729cc52e825d019900a62cd80ee800b0bdc1658325231a0cec014899d011a29ec07480050216045c54c40298676463409f807d005226343b780e9098e29dc07a89b914e900a603e86b50c3e00a4192802b01d2029406a80e3069d00ae03e8029064a03540084029832606540524025801e4dfa00dc05504b62682006c009086e10f489190fd14c5000e9f880f90262000c006801b232a440493b82110a7e3114032401b801a19d4098800d000603f4014808b0612078c3528069026606ec386875d0e8a1bac4dd8859079634e497e8d2e801b000c01480228007000c8ca800d000604c407c82fb06760de404585f1039a039a006c003005203f405d400380520034026812d0262000c0fe80c1007e3d4c475801b106e0f541de829f19c9006e06790bb1b41000e014800d009a00ac054812d0262000c00d80391d92072407d401b8262000c09680fd07aa0f2467191dd007e260c2468350800708bc014800d005604b433c8977009a01042af803700361a1401281bb00ea033c38383d507921c5c3888d2100063452020c04d018200fc7a991010ab2010414f80c70c9a01f2020c043019e0f546918d0d1a3a04ec978402b801a04b4098822f0dfe036c20a85eb03fa07e40fd803f1ea6368c37f802901ee013407e80c10256033c033820703f6017c1598dc6801b003433a802b001a04b4098803f1ea604d404783d506e500368ca8309001a00ac098806901f203f409c808b0082023e14f8d3a808300a404582d703761c1c3be8ad7251a12ac04583cb008212bc3758287084e02ac7d640419f9a3fc45f4402b80564654099402b99f20f54787400d825a010400681371e25003609880411c7608bc07e800d005604ac047402b8dfe019c02f82b30279003602081311c7608bc779812d01fa050400691950055003667c800d025d00ae78183710c3233e405e8ee300523c442b185a7035e38ec785860100561c7438181c10f763c1c08d84a7093d00ae7818cf900561e143ae810325fa12ac407811504f23c1a0a0c26b027b0a2c77e404181fa04c40968137008102f605e81e50916231a020c5510402010209cccdb0796399209bc08b21be19d2099ccf9025f0f2c7814041808220541358064815310e421f85f5015100ce9398032812f49cc04b412ba4e604aa094d2731009032e93980ca824b49cc1d74123a4e61852059d27301650486939865a823f49cc0974119a4e60b9a088d273068d041e939837e81ff190437640fda4e64ac207cd27325ad03ce320867681e349cc49140efa4e62462076d273121503ae93988f481c349cc49c40d1a4e624f2066d273121d032693988e2818749cc49640b9a4e623da05bd273124102c69398930815b49cc49240a9a4e62452053d27311e5029693988dc814749cc495409da4e6237a04dd273125d026693988ec812749cc4704091a4e623c2046d273123d021e9398970810b49cc4994079a4e623ea037d27311b501ae93988f880bb49cc4834055a4e62392027d2731299012e9398904807749cc4844021a4e6252a00fc01f03d9007600485f6803300646b0801d1ada00a42bb8d4f19fe0e341498124803b017400e855b0032358401d8cc5009634a467f8dfb0e161eb461980208033017400c403b80ba012c0048d6d1a5200ec6b4804d009e35841fb80fb1ac9013e01d8d6919fe49cc02790df02ca015201dc0091ada0174694804b0076358402683fb004300846b2403b9a5200241c28d6c801700ec3398487001501760048d29048246546b084011ada33fc939804d081a0fdc6b48d65019a0d2c07c8055824a0a7c6b7404b809635841e18d668097012c0048d6c8097359c025919511ae) (ReplayFast.packedGroup 5 0x5c10480de802f0044000801f0006001c00480170102033c0578ff5040602d403840178006001c00480d3002e0742008c003003e002400086d5010200640d180030012004468540198006007c00480010daa020497f800701bd000600f800700421d241bc801f000e00842168529225a00040018009004e1c9c00c86128043007c00180070012006c0a88049000a0fca00fc4d521ee000c004823a80330004001800700120464050843b05da264a001c0190006452c00382fa803300640108213005216240a7801e80330064014c0210cea0096003802f001a008e3de80048043001c0109195040a465401f800700fa1c544304021800a178400e8019800e005a008ccbf07fe3412003c00713fa00440a38210802f0124002400b802e33f400c8d57001635440408205001635440108cc3007e1c540128d5b1abe193406b4021804a356c2b3897f0e161eb40108022804b00646ab800b01023542010c00b1aa200640108d56804730cc6aa402183920ef46a940198202002c6a880091aba10dc20383f10a8e35646aa90df020e357c041829f19f9002e005801780123572005c0210046356467e800b0032005c494829b004a357a00bc02308f63562005ccfd004635641178d1f0016357c00b83c91ab5008e0108023020e35541fb810080430e040104023870233f46a8808300463564244892900a6009600b8204804733f4011829f1abd008e6a8801702020fdc2018d5501f6355a010c5bf05b2040200dc0270425002e206800a802f022c03640118012008a007c0090c59003600489b6800b00148a582fb001a0014007825b06d20042007c0052296003c008c07d099e0482007c00d04b2003c02784cf00a9003e002914a801b0014006800f013600441b480ad05d20da405680090482005c0588335108500460028866801f003412f8005229626840088977001e0034002914b01ca131c3e980b2802300148a5800d04be006c00780e5098e02cc17d8978801f00148a5800f01120032007c0090f3500360768005229600242fa8a63012a0034026800f233e47cc0158029118229a407f81230389003e002914b01da297c01b898900ae0cd400c4005800a003c92c919f067e004412c825b024a0384027807f010a045c002801104b2003c92c825b009e0444263801a8023003c002833f233e4964008809b013a1334895849e80230bec12f80e5024a2a9400d807f153e131c1c980b2801f0014007825f04b600448c6801714320394026807b00b216640398cce80230014007825b04be004450c8a21143e0cec4ba8a1700fe131c0228a1480230014007825b04be0044558833b135a)) (q (ReplayFast.packedGroup 3 0x36002800d005e1ef2005c025000b002c00f8003000e00240028081001e011c01183f2800b00040458009000608ec10b82410016007c00386d503a22b7c352800500ee00b4121822104da01cc38580cb0e52015c131400b80a2002c5c4804d003e001c08f8003001234e46978cc119f20dd42d2806103561dd42b385c50592031408287b080170144026801f0006001c004811f1a7234bc660800b1a5600d42658364801701340048007023e34e400f8d2f0006330492c809f00a233e42ec80e9030a04741c7806280030004220800b003605e401384da8017007c0088001000600246f8808101b2002a008c0070022) (ReplayFast.packedGroup 1 0x5003a1354006800b0002001c17b882100060024003858d0062044c009801501b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25756 : (runProg 6 (evenMask 217) (s25756,get4 s25756 0) p25756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u112 Z3298 112) 120) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4042 u124 124),Z7571,(R u1 Z4 1)⟩,⟨Z986,(R (R Z5056 u76 76) u124 124),Z986,Z986⟩,⟨Z1935,(R Z6230 u82 82),Z1935,Z1935⟩,⟨(R u49 Z2920 49),Z6985,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4450,Z7715,(R Z272 u22 22)⟩,⟨(R u26 Z1293 26),Z5262,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u44 Z2150 44),Z6607,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3209,Z7107,Z3209,Z3209⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4760,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1464,Z5732,Z1464,Z1464⟩,⟨Z2365,(R (R Z6754 u68 68) u82 82),Z2365,Z2365⟩,⟨Z3463,(R (R Z7204 u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R Z4915 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z6034 u82 82),Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z6849 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3701,(R Z7317 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4098 u76 76),Z7604,(R u65 Z31 65)⟩,⟨(R u86 Z1051 86),Z5101,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,(R Z6370 u88 88),Z2004,Z2004⟩,⟨(R u26 Z2980 26),Z7014,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4532,Z7750,(R u79 Z334 79)⟩,⟨(R u26 Z1309 26),(R Z5441 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2183 u108 108),Z6663,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3238 63),Z7126,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4800,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1497,(R Z5802 u102 102),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6783 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3536,(R Z7223 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4955 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1808,Z6095,Z1808,Z1808⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6881 u68 68),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3769,Z7443,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4158,Z7633,(R u65 Z70 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5163 u102 102) u124 124),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6438,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u127 Z3056 127),(R Z7042 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,Z4622,Z7800,Z378⟩,⟨Z1388,(R Z5492 u124 124),Z1388,Z1388⟩,⟨(R u44 Z2246 44),(R (R Z6717 u68 68) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3320,Z7149,Z3320,Z3320⟩⟩,⟨⟨Z689,Z4848,Z689,Z689⟩,⟨(R u86 Z1535 86),(R Z5845 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),(R Z6809 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3591,(R Z7248 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z924,(R (R Z4993 u76 76) u102 102),Z924,Z924⟩,⟨(R u36 Z1828 36),Z6139,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2761,(R (R Z6903 u82 82) u88 88),Z2761,Z2761⟩,⟨Z3861,(R Z7515 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4328,Z7684,(R u1 Z201 1)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z5213 u102 102),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨Z2134,Z6539,Z2134,Z2134⟩,⟨(R u127 Z3153 127),(R Z7083 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4738 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1408 26),(R Z5673 u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2327,(R Z6737 u68 68),Z2327,Z2327⟩,⟨Z3395,(R Z7173 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z713,Z4882,Z713,Z713⟩,⟨Z1630,(R Z5991 u68 68),Z1630,Z1630⟩,⟨(R u49 Z2545 49),(R Z6829 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3642,(R Z7275 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z969,(R (R Z5023 u76 76) u102 102),Z969,Z969⟩,⟨Z1896,(R Z6190 u82 82),Z1896,Z1896⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6952 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨(R Z3976 u76 76),(R Z7539 u88 88),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u76 76),Z7587,(R u65 Z19 65)⟩,⟨Z990,Z5062,Z990,Z990⟩,⟨Z1939,Z6311,Z1939,Z1939⟩,⟨(R u113 Z2946 113),Z6993,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,Z4472,Z7731,Z284⟩,⟨(R u26 Z1297 26),(R (R Z5283 u102 102) u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2154,Z6619,Z2154,Z2154⟩,⟨Z3220,Z7111,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),Z4767,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R Z5741 u124 124),Z1471,Z1471⟩,⟨(R Z2369 u48 48),(R (R Z6761 u68 68) u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3489,(R (R Z7208 u82 82) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z749 79),(R Z4922 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6058,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R Z6856 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3726,Z7332,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4114 u76 76) u124 124),Z7609,(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),Z5127,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2010,(R Z6394 u88 88),Z2010,Z2010⟩,⟨Z2997,Z7020,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z344 79),Z4550,Z7763,(R u79 Z344 79)⟩,⟨Z1357,Z5453,Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6691,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3254 127),Z7131,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4806,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z5810 u102 102),Z1503,Z1503⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R Z6795 u68 68) u88 88),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,⟨Z3547,(R Z7227 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z4960 u76 76),Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z6103 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6887 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3794,(R Z7489 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4184 u124 124),Z7643,(R u65 Z126 65)⟩,⟨Z1153,Z5167,Z1153,Z1153⟩,⟨Z2084,Z6455,Z2084,Z2084⟩,⟨(R u127 Z3063 127),(R Z7050 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4656,Z7815,(R Z403 u88 88)⟩,⟨Z1393,(R Z5508 u124 124),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6722 u68 68),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3326,Z7155,Z3326,Z3326⟩⟩,⟨⟨Z695,Z4853,Z695,Z695⟩,⟨(R Z1549 u90 90),(R Z5954 u68 68),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6814 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3613,(R Z7254 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z941,(R Z4997 u76 76),Z941,Z941⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6154,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2778 u22 22),(R Z6907 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3874,(R Z7523 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4340,Z7688,(R u65 Z225 65)⟩,⟨(R u26 Z1236 26),Z5217,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u44 Z2138 44),Z6558,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3164 127),(R Z7087 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4743 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1412,Z5681,Z1412,Z1412⟩,⟨Z2331,(R Z6741 u68 68),Z2331,Z2331⟩,⟨Z3420,(R Z7178 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z717,Z4889,Z717,Z717⟩,⟨(R Z1655 u128 128),(R Z5999 u68 68),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u49 Z2549 49),(R Z6835 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3666,(R Z7282 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z973,(R Z5029 u76 76),Z973,Z973⟩,⟨(R Z1919 u102 102),(R Z6198 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6960,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3990,(R Z7546 u88 88),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4076 u76 76),Z7591,(R u65 Z23 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5071 u124 124),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1943,Z6335,Z1943,Z1943⟩,⟨(R u113 Z2955 113),Z6999,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4508 u124 124),Z7738,Z300⟩,⟨(R u26 Z1301 26),(R Z5290 u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2169,Z6627,Z2169,Z2169⟩,⟨(R Z3224 u128 128),Z7116,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4773,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z5790 u102 102),Z1481,Z1481⟩,⟨(R u112 Z2378 112),(R Z6767 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3498,(R (R Z7213 u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4928 u76 76) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1763 u102 102),Z6071,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6865 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3739,Z7395,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4120 u76 76),Z7617,(R u1 Z40 1)⟩,⟨(R u86 Z1111 86),(R Z5139 u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2027 u111 111),Z6406,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3014 u90 90) u124 124),Z7034,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z356,(R Z4593 u102 102),Z7767,Z356⟩,⟨Z1366,(R Z5462 u124 124),Z1366,Z1366⟩,⟨Z2230,Z6699,Z2230,Z2230⟩,⟨(R u127 Z3261 127),Z7136,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4812,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R Z5821 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2510 49),(R (R Z6799 u68 68) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3564,(R Z7234 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4980 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6118,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2733 113),Z6893,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3816,(R Z7500 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,Z7650,(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R Z5176 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,Z6503,Z2108,Z2108⟩,⟨(R u44 Z3091 44),Z7057,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4688 u124 124),Z7828,(R u1 Z426 1)⟩,⟨(R u26 Z1397 26),(R (R Z5623 u102 102) u124 124),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z6729 u68 68),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3357,Z7160,Z3357,Z3357⟩⟩,⟨⟨Z703,(R Z4870 u102 102),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5962 u68 68) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6819 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3618,(R Z7262 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z951,(R Z5004 u76 76),Z951,Z951⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6162,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u120 Z2790 120),(R Z6914 u82 82),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3879,(R Z7528 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4352,Z7694,(R u65 Z233 65)⟩,⟨(R Z1283 u90 90),(R Z5245 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,Z6567,Z2142,Z2142⟩,⟨Z3177,Z7095,Z3177,Z3177⟩⟩,⟨⟨Z481,(R (R Z4749 u76 76) u124 124),Z481,Z481⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5696 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2344 u111 111),(R Z6746 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3437,(R Z7186 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R Z4903 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6018 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6839 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3675,(R Z7290 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z977,(R Z5036 u76 76),Z977,Z977⟩,⟨Z1927,(R Z6210 u82 82),Z1927,Z1927⟩,⟨(R u120 Z2891 120),Z6972,(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨Z4006,(R Z7556 u88 88),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4088 u76 76) u102 102),Z7596,(R u65 Z27 65)⟩,⟨(R Z1044 u22 22),Z5091,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1977,(R Z6351 u88 88),Z1977,Z1977⟩,⟨Z2965,Z7007,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),(R Z4520 u102 102),Z7744,(R u15 Z318 15)⟩,⟨(R u26 Z1305 26),Z5302,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2179,Z6647,Z2179,Z2179⟩,⟨(R u63 Z3232 63),Z7120,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z568,Z4778,Z568,Z568⟩,⟨Z1492,(R Z5796 u102 102),Z1492,Z1492⟩,⟨(R u112 Z2387 112),(R Z6776 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3519,(R Z7217 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z763 15),(R Z4932 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1774 36),Z6087,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2667 36),(R Z6870 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3746,(R Z7404 u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,Z7628,(R u1 Z44 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5147,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u36 Z2031 36),Z6415,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3018,(R Z7038 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z369,(R Z4602 u102 102),Z7792,Z369⟩,⟨Z1375,(R (R Z5479 u102 102) u124 124),Z1375,Z1375⟩,⟨(R (R Z2240 u108 108) u111 111),Z6710,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4838,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1519 26),Z5831,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2524 49),(R (R Z6804 u68 68) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R Z7239 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z878 26),(R Z4985 u76 76),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u36 Z1824 36),Z6130,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2744 113),Z6899,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3842,(R Z7509 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4250,Z7665,(R u36 Z160 36)⟩,⟨Z1187,Z5186,Z1187,Z1187⟩,⟨Z2115,Z6523,Z2115,Z2115⟩,⟨(R u63 Z3128 63),Z7070,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4732 u124 124),Z7850,(R u65 Z441 65)⟩,⟨Z1404,(R Z5654 u102 102),Z1404,Z1404⟩,⟨Z2317,(R Z6733 u68 68),Z2317,Z2317⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩,⟨⟨Z708,Z4876,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,(R Z6825 u68 68),Z2541,Z2541⟩,⟨Z3635,(R Z7269 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z964,(R (R Z5010 u76 76) u124 124),Z964,Z964⟩,⟨Z1873,(R Z6175 u82 82),Z1873,Z1873⟩,⟨(R u63 Z2826 63),(R Z6947 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3884,(R Z7535 u88 88),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z247,Z4368,Z7702,Z247⟩,⟨(R u26 Z1289 26),(R Z5256 u124 124),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2146,Z6590,Z2146,Z2146⟩,⟨Z3200,Z7099,Z3200,Z3200⟩⟩,⟨⟨(R Z507 u76 76),Z4755,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5723 u102 102) u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2353,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2353,Z2353⟩,⟨Z3455,(R Z7191 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z735 15),(R Z4909 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6026 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6844 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3686,(R Z7309 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z982,(R Z5042 u76 76),Z982,Z982⟩,⟨Z1931,(R Z6222 u82 82),Z1931,Z1931⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z6980,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩,⟨Z4022,(R Z7566 u88 88),Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4044 u124 124),Z7574,(R u1 Z8 1)⟩,⟨Z987,Z5058,Z987,Z987⟩,⟨Z1936,(R Z6231 u82 82),Z1936,Z1936⟩,⟨(R u49 Z2932 49),Z6986,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4464 u124 124),Z7717,(R Z273 u22 22)⟩,⟨(R u26 Z1294 26),(R Z5266 u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u44 Z2151 44),Z6614,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3210,Z7108,Z3210,Z3210⟩⟩,⟨⟨Z512,Z4761,Z512,Z512⟩,⟨Z1468,(R Z5736 u124 124),Z1468,Z1468⟩,⟨Z2366,(R (R Z6755 u68 68) u82 82),Z2366,Z2366⟩,⟨Z3465,(R (R Z7205 u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z745 79),(R Z4916 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1723 36),(R Z6035 u82 82),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2621 113),(R Z6853 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3703,(R Z7319 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4100 u76 76),Z7605,(R u65 Z32 65)⟩,⟨(R u86 Z1052 86),Z5116,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2006,(R Z6371 u88 88),Z2006,Z2006⟩,⟨(R u26 Z2981 26),Z7015,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4536,Z7751,(R u79 Z340 79)⟩,⟨(R u26 Z1310 26),Z5442,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2184 u108 108),Z6667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3239 63),Z7127,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z586,Z4801,Z586,Z586⟩,⟨Z1499,(R (R Z5805 u102 102) u124 124),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6792 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3540,(R Z7224 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4957 u76 76) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1811,Z6098,Z1811,Z1811⟩,⟨Z2700,(R Z6882 u68 68),Z2700,Z2700⟩,⟨Z3771,Z7450,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4164,Z7634,(R u1 Z91 1)⟩,⟨Z1129,(R Z5164 u102 102),Z1129,Z1129⟩,⟨(R u112 Z2065 112),Z6442,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3057 127),(R Z7043 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z383,(R Z4644 u124 124),Z7801,Z383⟩,⟨Z1389,(R Z5497 u124 124),Z1389,Z1389⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6719 u68 68),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3323,Z7150,Z3323,Z3323⟩⟩,⟨⟨Z692,(R Z4850 u102 102),Z692,Z692⟩,⟨(R u86 Z1540 86),Z5846,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2529 113),(R Z6810 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3593,(R Z7249 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z927,(R Z4994 u76 76),Z927,Z927⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6143,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6904 u82 82),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3866,(R Z7519 u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4334 u102 102),Z7685,(R u1 Z211 1)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5214,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2135,Z6543,Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R Z7084 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4739 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1409 26),(R Z5675 u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2328,(R Z6738 u68 68),Z2328,Z2328⟩,⟨Z3397,(R (R Z7174 u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z714,Z4883,Z714,Z714⟩,⟨Z1631,(R Z5994 u68 68),Z1631,Z1631⟩,⟨(R u49 Z2546 49),(R Z6830 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3649,(R Z7276 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z970,(R (R Z5024 u76 76) u102 102),Z970,Z970⟩,⟨Z1897,(R Z6191 u82 82),Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6955 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3978,(R Z7542 u88 88),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4062 u76 76),Z7588,(R u65 Z20 65)⟩,⟨Z1005,(R Z5064 u102 102),Z1005,Z1005⟩,⟨Z1940,Z6315,Z1940,Z1940⟩,⟨(R u113 Z2947 113),Z6994,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4478 u102 102),Z7732,(R u86 Z287 86)⟩,⟨(R u26 Z1298 26),(R Z5284 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2156,Z6622,Z2156,Z2156⟩,⟨Z3221,Z7112,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),Z4769,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,(R Z5745 u124 124),Z1478,Z1478⟩,⟨(R Z2370 u48 48),(R (R Z6762 u68 68) u82 82),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3491,(R (R Z7209 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R Z4924 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6063,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2632 113),(R Z6860 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3733,Z7352,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4115 u76 76) u124 124),Z7611,(R u1 Z37 1)⟩,⟨(R u86 Z1059 86),(R Z5129 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2019,(R Z6398 u88 88),Z2019,Z2019⟩,⟨Z3008,Z7021,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z346 79),Z4552,Z7764,(R u79 Z346 79)⟩,⟨Z1362,(R Z5455 u102 102),Z1362,Z1362⟩,⟨Z2189,Z6694,Z2189,Z2189⟩,⟨(R u127 Z3256 127),Z7133,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4807,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1504,(R (R Z5816 u102 102) u124 124),Z1504,Z1504⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R Z6796 u68 68) u88 88),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,⟨Z3550,(R Z7228 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4961 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z6111,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),Z6889,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3810,(R Z7490 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4186,Z7644,(R u65 Z127 65)⟩,⟨Z1154,(R Z5170 u124 124),Z1154,Z1154⟩,⟨Z2104,Z6483,Z2104,Z2104⟩,⟨(R Z3068 u124 124),(R Z7052 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z406,(R Z4668 u124 124),Z7816,Z406⟩,⟨Z1394,(R Z5599 u102 102),Z1394,Z1394⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6723 u68 68),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3327,Z7156,Z3327,Z3327⟩⟩,⟨⟨Z696,Z4854,Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5955 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6815 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3614,(R Z7255 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z948,(R (R Z5000 u76 76) u124 124),Z948,Z948⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6155,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R Z2779 u22 22) u56 56),(R Z6909 u82 82),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,⟨Z3875,(R Z7524 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4342,Z7689,(R u65 Z226 65)⟩,⟨(R u26 Z1241 26),(R Z5220 u124 124),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u44 Z2139 44),Z6559,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3165 127),(R Z7088 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,(R Z4744 u76 76),Z472,Z472⟩,⟨Z1413,(R Z5685 u124 124),Z1413,Z1413⟩,⟨Z2338,(R Z6742 u68 68),Z2338,Z2338⟩,⟨Z3432,(R Z7179 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z718,(R Z4892 u124 124),Z718,Z718⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6003 u68 68),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2550 49),(R Z6836 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3668,(R Z7287 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z974,(R Z5030 u76 76),Z974,Z974⟩,⟨(R Z1920 u102 102),(R Z6202 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z6961,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3992,(R Z7549 u88 88),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4078 u76 76),Z7593,(R u65 Z24 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5072,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1944,Z6338,Z1944,Z1944⟩,⟨(R u113 Z2956 113),Z7000,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4510,Z7739,(R u15 Z308 15)⟩,⟨(R u26 Z1302 26),(R Z5296 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2170,Z6631,Z2170,Z2170⟩,⟨(R Z3225 u128 128),Z7117,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4775 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5791 u102 102),Z1482,Z1482⟩,⟨Z2380,(R Z6768 u68 68),Z2380,Z2380⟩,⟨Z3500,(R (R Z7214 u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z759 15),(R Z4929 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,Z6075,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R Z6866 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3741,Z7396,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,Z7620,(R u1 Z41 1)⟩,⟨(R u86 Z1112 86),Z5141,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2028 u111 111),Z6410,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7035,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z359,(R Z4594 u102 102),Z7768,Z359⟩,⟨Z1369,Z5463,Z1369,Z1369⟩,⟨(R (R Z2236 u108 108) u111 111),Z6703,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7138,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),Z4827,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1512 26),Z5823,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2511 49),(R (R Z6800 u68 68) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3566,(R Z7235 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4982 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1821 36),Z6119,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),Z6894,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3817,(R Z7501 u88 88),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4210,Z7651,(R u36 Z148 36)⟩,⟨(R Z1177 u88 88),Z5177,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2110,Z6507,Z2110,Z2110⟩,⟨Z3093,Z7061,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4692,Z7829,(R u65 Z434 65)⟩,⟨(R u26 Z1398 26),(R Z5624 u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2295,(R Z6730 u68 68),Z2295,Z2295⟩,⟨Z3372,Z7162,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4871 u102 102),Z705,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5963 u68 68) u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6820 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3619,(R Z7263 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z952,(R Z5005 u76 76),Z952,Z952⟩,⟨(R u36 Z1837 36),Z6163,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u120 (R u86 Z2792 86) 120),(R Z6915 u82 82),(R u120 (R u86 Z2792 86) 120),(R u120 (R u86 Z2792 86) 120)⟩,⟨Z3880,(R Z7529 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4362 u124 124),Z7696,(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),Z5247,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,Z6571,Z2143,Z2143⟩,⟨Z3194,Z7096,Z3194,Z3194⟩⟩,⟨⟨Z492,(R Z4750 u76 76),Z492,Z492⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5700 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2345 u111 111),(R Z6747 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3451,(R (R Z7188 u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z730 15),(R Z4904 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6019 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6840 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3680,(R Z7291 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z978,(R Z5037 u76 76),Z978,Z978⟩,⟨Z1928,(R Z6211 u82 82),Z1928,Z1928⟩,⟨(R u120 Z2897 120),Z6974,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨Z4008,(R Z7562 u88 88),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4090 u76 76),Z7599,(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z5093 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1999,(R Z6354 u88 88),Z1999,Z1999⟩,⟨(R u26 Z2969 26),Z7009,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4522,Z7745,(R u15 Z320 15)⟩,⟨(R u26 Z1306 26),(R Z5305 u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2180,Z6650,Z2180,Z2180⟩,⟨(R u63 Z3233 63),Z7121,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u44 Z574 44),Z4779,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1494,(R Z5797 u102 102),Z1494,Z1494⟩,⟨(R u112 Z2390 112),(R Z6777 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3521,(R Z7218 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4935 u76 76) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1784,Z6090,Z1784,Z1784⟩,⟨(R Z2669 u56 56),(R Z6873 u68 68),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3756,(R Z7410 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,Z7629,(R u1 Z45 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5158 u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2034,Z6418,Z2034,Z2034⟩,⟨(R u63 Z3024 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z372,(R Z4604 u102 102),Z7794,Z372⟩,⟨Z1376,(R Z5480 u102 102),Z1376,Z1376⟩,⟨(R Z2241 u111 111),Z6711,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,Z7145,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),(R Z4840 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),(R Z5837 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2525 113),(R (R Z6805 u68 68) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3578,(R Z7241 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4989 u76 76) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1825 36),Z6131,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2745 113),Z6900,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3854,(R Z7511 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4318,Z7669,(R u36 Z161 36)⟩,⟨Z1188,(R Z5192 u124 124),Z1188,Z1188⟩,⟨Z2121,Z6531,Z2121,Z2121⟩,⟨(R u63 Z3140 63),Z7071,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u76 76),Z7852,(R u65 Z446 65)⟩,⟨(R u26 Z1405 26),Z5657,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2318,(R (R Z6734 u68 68) u88 88),Z2318,Z2318⟩,⟨Z3380,Z7170,Z3380,Z3380⟩⟩,⟨⟨Z709,Z4877,Z709,Z709⟩,⟨Z1606,(R Z5982 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2542 49),(R Z6826 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3637,(R Z7270 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z965,(R Z5011 u76 76),Z965,Z965⟩,⟨Z1892,(R (R Z6178 u82 82) u88 88),Z1892,Z1892⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6949 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3885,(R Z7536 u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z262,Z4426,Z7706,Z262⟩,⟨(R u26 Z1290 26),Z5257,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u44 Z2147 44),Z6591,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3201,Z7100,Z3201,Z3201⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4756,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5726,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2356,(R (R Z6751 u68 68) u82 82),Z2356,Z2356⟩,⟨Z3456,(R Z7193 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z741 15),(R Z4910 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6027 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6845 u68 68),Z2594,Z2594⟩,⟨Z3688,(R Z7310 u88 88),Z3688,Z3688⟩⟩,⟨⟨Z983,(R (R Z5045 u76 76) u124 124),Z983,Z983⟩,⟨Z1932,(R Z6223 u82 82),Z1932,Z1932⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z6981,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨Z4024,Z7567,Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4046,Z7576,(R u1 Z12 1)⟩,⟨Z988,Z5060,Z988,Z988⟩,⟨Z1937,Z6246,Z1937,Z1937⟩,⟨(R u113 Z2940 113),Z6991,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,Z4466,Z7727,Z275⟩,⟨(R u26 Z1295 26),Z5267,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u44 Z2152 44),Z6615,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3211,Z7109,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z513 15),Z4762,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1469,Z5737,Z1469,Z1469⟩,⟨Z2367,(R (R Z6756 u68 68) u82 82),Z2367,Z2367⟩,⟨Z3467,(R (R Z7206 u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4919 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1737,(R Z6046 u88 88),Z1737,Z1737⟩,⟨(R u113 Z2622 113),(R Z6854 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3704,Z7321,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4104 u76 76),Z7606,(R u65 Z34 65)⟩,⟨(R u86 Z1053 86),(R Z5118 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2007,(R Z6375 u88 88),Z2007,Z2007⟩,⟨(R u26 Z2984 26),Z7018,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4546 u124 124),Z7752,(R u79 Z341 79)⟩,⟨(R u26 Z1311 26),Z5443,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2185 u108 108),Z6671,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3247 63),Z7128,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,Z4802,Z618,Z618⟩,⟨Z1500,(R Z5806 u102 102),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6793 u68 68) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3545,(R Z7225 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4958 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1812 u100 100),Z6099,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),(R Z6883 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3773,Z7487,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,Z7640,(R u1 Z92 1)⟩,⟨Z1130,Z5165,Z1130,Z1130⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6446,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u127 Z3061 127),(R Z7044 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z394,Z4648,Z7812,Z394⟩,⟨Z1390,Z5498,Z1390,Z1390⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6720 u68 68),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨Z693,Z4851,Z693,Z693⟩,⟨(R u86 Z1541 86),(R Z5852 u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2530 113),(R Z6811 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3594,(R Z7250 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z936,(R Z4995 u76 76),Z936,Z936⟩,⟨(R u36 Z1830 36),Z6146,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z6905 u82 82),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,⟨Z3868,(R Z7521 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4336 u102 102),Z7686,(R u1 Z213 1)⟩,⟨(R (R Z1206 u22 22) u56 56),Z5215,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z2136,Z6547,Z2136,Z2136⟩,⟨(R u127 Z3162 127),(R Z7085 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4740 u76 76),Z459,Z459⟩,⟨(R u26 Z1410 26),(R (R Z5678 u102 102) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2329,(R Z6739 u68 68),Z2329,Z2329⟩,⟨Z3399,(R Z7176 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z715,(R Z4887 u124 124),Z715,Z715⟩,⟨Z1644,(R Z5995 u68 68),Z1644,Z1644⟩,⟨(R u49 Z2547 49),(R Z6831 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3661,(R Z7277 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z971,(R (R (R Z5027 u76 76) u102 102) u124 124),Z971,Z971⟩,⟨Z1911,(R Z6194 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6957 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3980,(R Z7544 u88 88),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4064 u76 76),Z7589,(R u65 Z21 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5065,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1941,Z6323,Z1941,Z1941⟩,⟨(R u113 Z2952 113),Z6997,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4482,Z7733,(R u86 Z290 86)⟩,⟨(R u26 Z1299 26),Z5285,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2167,Z6623,Z2167,Z2167⟩,⟨Z3222,Z7114,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),Z4771,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,(R Z5752 u124 124),Z1479,Z1479⟩,⟨(R u112 Z2375 112),(R (R Z6763 u68 68) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3495,(R (R Z7211 u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z752 79),(R Z4925 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6067,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),(R Z6861 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3735,Z7355,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4116 u76 76) u124 124),Z7612,(R u1 Z38 1)⟩,⟨Z1075,(R Z5136 u124 124),Z1075,Z1075⟩,⟨(R Z2024 u111 111),(R Z6399 u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3012 u124 124),Z7031,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z349,(R Z4590 u102 102),Z7765,Z349⟩,⟨Z1363,Z5457,Z1363,Z1363⟩,⟨(R u44 Z2191 44),Z6695,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3257 127),Z7134,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4808,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u26 Z1506 26),Z5817,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R Z6797 u68 68) u88 88),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3551,(R Z7229 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4964 u76 76) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R Z6114 u88 88),Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z6890,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3813,(R Z7491 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4194,Z7645,(R u65 Z128 65)⟩,⟨Z1155,Z5171,Z1155,Z1155⟩,⟨Z2105,Z6495,Z2105,Z2105⟩,⟨(R u44 Z3085 44),(R Z7054 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4672,Z7817,(R u1 Z414 1)⟩,⟨(R u26 Z1395 26),(R Z5606 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u44 Z2258 44),(R Z6724 u68 68),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3328,Z7157,Z3328,Z3328⟩⟩,⟨⟨Z697,(R Z4857 u124 124),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5958 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6817 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3615,(R Z7256 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z949,(R Z5001 u76 76),Z949,Z949⟩,⟨(R u36 Z1834 36),Z6158,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u120 Z2781 120),(R Z6910 u82 82),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3876,(R Z7525 u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4346,Z7690,(R u65 Z227 65)⟩,⟨Z1274,Z5221,Z1274,Z1274⟩,⟨(R u44 Z2140 44),Z6563,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3166 127),(R Z7092 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4745 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1414,(R Z5691 u124 124),Z1414,Z1414⟩,⟨(R Z2342 u111 111),(R Z6744 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3433,(R Z7181 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z721,(R Z4896 u124 124),Z721,Z721⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6007 u68 68),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2551 49),(R Z6837 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3670,(R Z7288 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z975,(R Z5031 u76 76),Z975,Z975⟩,⟨(R Z1922 u102 102),(R Z6203 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2886 120),Z6964,(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z4000,(R Z7550 u88 88),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u76 76),Z7594,(R u65 Z25 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5089,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1946,Z6347,Z1946,Z1946⟩,⟨(R u113 Z2958 113),Z7001,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4512,Z7741,(R u15 Z309 15)⟩,⟨(R u26 Z1303 26),Z5297,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2171,Z6639,Z2171,Z2171⟩,⟨(R Z3227 u128 128),Z7118,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4776,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1483,(R (R Z5794 u102 102) u124 124),Z1483,Z1483⟩,⟨Z2381,(R Z6769 u68 68),Z2381,Z2381⟩,⟨Z3506,(R Z7215 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z760 15),(R Z4930 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),Z6079,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2645,(R Z6867 u68 68),Z2645,Z2645⟩,⟨Z3742,Z7397,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,Z7622,(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),Z5142,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2029 u111 111),Z6411,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3016 u90 90),Z7036,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z365,(R Z4596 u102 102),Z7779,Z365⟩,⟨Z1370,(R Z5475 u102 102),Z1370,Z1370⟩,⟨(R (R Z2237 u108 108) u111 111),Z6706,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3265 63),Z7142,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4829 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1513 26),Z5827,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2514 49),(R (R Z6802 u68 68) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3572,(R Z7236 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4983 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1822 36),Z6122,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),Z6897,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3823,(R Z7502 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4218 u102 102),Z7656,(R u36 Z154 36)⟩,⟨(R Z1179 u88 88),(R Z5181 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2112,Z6519,Z2112,Z2112⟩,⟨Z3124,Z7067,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4704 u124 124),Z7831,(R u65 Z437 65)⟩,⟨Z1400,(R Z5630 u124 124),Z1400,Z1400⟩,⟨Z2300,(R (R Z6731 u68 68) u82 82),Z2300,Z2300⟩,⟨Z3373,Z7167,Z3373,Z3373⟩⟩,⟨⟨Z706,(R (R Z4874 u102 102) u124 124),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5974 u68 68) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6821 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3620,(R Z7264 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z960,(R Z5006 u76 76),Z960,Z960⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6166,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u120 (R u86 Z2794 86) 120),(R Z6916 u82 82),(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩,⟨Z3881,(R Z7530 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4364 u124 124),Z7697,(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),Z5252,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,Z6579,Z2144,Z2144⟩,⟨Z3198,Z7097,Z3198,Z3198⟩⟩,⟨⟨Z503,Z4751,Z503,Z503⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5707 u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2347 u111 111),(R (R Z6748 u68 68) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3452,(R Z7189 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R Z4906 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6022 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6841 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3682,(R Z7292 u82 82),Z3682,Z3682⟩⟩,⟨⟨Z980,(R (R Z5040 u76 76) u124 124),Z980,Z980⟩,⟨Z1929,(R Z6218 u82 82),Z1929,Z1929⟩,⟨(R (R u120 Z2906 120) u128 128),Z6975,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z4014 u102 102),(R Z7564 u88 88),(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4092 u76 76),Z7601,(R u65 Z29 65)⟩,⟨(R Z1048 u22 22),Z5096,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2001,(R Z6359 u88 88),Z2001,Z2001⟩,⟨Z2977,Z7012,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z328 79),Z4524,Z7746,(R u79 Z328 79)⟩,⟨(R u26 Z1307 26),(R Z5312 u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2181,Z6651,Z2181,Z2181⟩,⟨(R u63 Z3235 63),Z7122,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4782 u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1495,(R (R Z5800 u102 102) u124 124),Z1495,Z1495⟩,⟨Z2393,(R Z6778 u68 68),Z2393,Z2393⟩,⟨Z3524,(R Z7219 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),(R Z4936 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1785,Z6091,Z1785,Z1785⟩,⟨(R u120 Z2680 120),(R Z6879 u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3763,Z7412,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4148,Z7631,(R u65 Z66 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5159 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u36 Z2037 36),Z6423,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3025 63),(R Z7040 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,(R (R Z4616 u102 102) u124 124),Z7795,Z375⟩,⟨Z1381,Z5483,Z1381,Z1381⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6713 u68 68),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z669,Z4843,Z669,Z669⟩,⟨Z1529,(R Z5841 u124 124),Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R Z6806 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3579,(R Z7245 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z4990 u76 76),Z917,Z917⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6134,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2750,(R Z6901 u82 82),Z2750,Z2750⟩,⟨Z3858,(R Z7512 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z162,Z4322,Z7670,Z162⟩,⟨Z1190,Z5210,Z1190,Z1190⟩,⟨Z2125,Z6534,Z2125,Z2125⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4734 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1406 26),(R Z5661 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2319,(R Z6735 u68 68),Z2319,Z2319⟩,⟨Z3392,Z7171,Z3392,Z3392⟩⟩,⟨⟨Z711,Z4878,Z711,Z711⟩,⟨Z1627,(R Z5983 u68 68),Z1627,Z1627⟩,⟨(R u49 Z2543 49),(R Z6827 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3639,(R Z7271 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z966,(R (R Z5021 u76 76) u102 102),Z966,Z966⟩,⟨Z1893,(R (R Z6179 u82 82) u88 88),Z1893,Z1893⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6950 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3886,(R Z7537 u88 88),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4428,Z7709,(R Z270 u22 22)⟩,⟨(R u26 Z1291 26),(R Z5259 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 Z2148 44),Z6599,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3202,Z7104,Z3202,Z3202⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4757,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1447,Z5727,Z1447,Z1447⟩,⟨Z2357,(R (R Z6752 u68 68) u82 82),Z2357,Z2357⟩,⟨Z3458,(R (R Z7202 u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4912 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6846 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,(R Z7312 u88 88),Z3697,Z3697⟩⟩,⟨⟨Z984,(R Z5046 u76 76),Z984,Z984⟩,⟨Z1933,(R Z6226 u82 82),Z1933,Z1933⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6982,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩,⟨Z4028,Z7568,Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u76 76),Z7577,(R u1 Z18 1)⟩,⟨Z989,Z5061,Z989,Z989⟩,⟨Z1938,(R Z6294 u88 88),Z1938,Z1938⟩,⟨(R u113 Z2943 113),Z6992,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4470,Z7730,(R u86 Z281 86)⟩,⟨(R u26 Z1296 26),(R Z5280 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2153,Z6618,Z2153,Z2153⟩,⟨Z3213,Z7110,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z517 15),(R Z4766 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,Z5738,Z1470,Z1470⟩,⟨Z2368,(R (R Z6757 u68 68) u82 82),Z2368,Z2368⟩,⟨Z3488,(R (R Z7207 u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z748 79),(R Z4920 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1758,Z6050,Z1758,Z1758⟩,⟨(R u113 Z2623 113),(R Z6855 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3706,Z7322,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4113 u76 76) u124 124),Z7608,Z35⟩,⟨(R u86 Z1057 86),(R Z5125 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2009,(R Z6379 u88 88),Z2009,Z2009⟩,⟨Z2986,Z7019,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),(R Z4548 u124 124),Z7758,(R u79 Z343 79)⟩,⟨Z1341,(R Z5452 u124 124),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6690,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3253 127),Z7129,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4804 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1501 26),(R (R Z5809 u102 102) u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u112 Z2495 112),(R (R Z6794 u68 68) u88 88),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3546,(R Z7226 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4959 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1813 u100 100),(R Z6102 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6884 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3774,Z7488,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4182 u124 124),Z7642,(R u1 Z104 1)⟩,⟨Z1142,Z5166,Z1142,Z1142⟩,⟨Z2083,Z6454,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z7046 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4652,Z7813,(R (R Z400 u68 68) u88 88)⟩,⟨Z1392,(R Z5501 u124 124),Z1392,Z1392⟩,⟨(R u44 Z2252 44),(R Z6721 u68 68),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3325,Z7154,Z3325,Z3325⟩⟩,⟨⟨Z694,Z4852,Z694,Z694⟩,⟨(R u86 Z1546 86),(R Z5868 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),(R Z6812 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3595,(R Z7253 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z940,(R Z4996 u76 76),Z940,Z940⟩,⟨(R u36 Z1831 36),Z6147,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2777 u22 22) u56 56),(R Z6906 u82 82),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,⟨Z3873,(R Z7522 u88 88),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4338,Z7687,(R u65 Z221 65)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u44 Z2137 44),Z6555,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3163 127),(R Z7086 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4742 u76 76) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1411,(R Z5679 u102 102),Z1411,Z1411⟩,⟨Z2330,(R Z6740 u68 68),Z2330,Z2330⟩,⟨Z3418,(R Z7177 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z716,Z4888,Z716,Z716⟩,⟨(R Z1653 u88 88),(R Z5998 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2548 49),(R Z6832 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3665,(R Z7280 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z972,(R (R Z5028 u76 76) u102 102),Z972,Z972⟩,⟨(R Z1918 u102 102),(R Z6195 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6958 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3982,(R Z7545 u88 88),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u76 76),Z7590,(R u65 Z22 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5066,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1942,Z6334,Z1942,Z1942⟩,⟨(R u113 Z2953 113),Z6998,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4494,Z7734,(R Z295 u102 102)⟩,⟨(R u26 Z1300 26),Z5287,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2168,Z6626,Z2168,Z2168⟩,⟨Z3223,Z7115,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z550 79),Z4772,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5789 u102 102),Z1480,Z1480⟩,⟨(R u112 Z2377 112),(R (R Z6765 u68 68) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3496,(R (R Z7212 u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R Z4926 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1762 u100 100),Z6070,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6862 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3738,Z7359,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4118 u76 76),Z7614,(R u1 Z39 1)⟩,⟨(R u86 Z1110 86),Z5137,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2025 u111 111),Z6402,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7032,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z353,(R Z4592 u102 102),Z7766,Z353⟩,⟨Z1364,Z5458,Z1364,Z1364⟩,⟨Z2229,Z6698,Z2229,Z2229⟩,⟨(R u127 Z3259 127),Z7135,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4811 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),Z5818,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R Z6798 u68 68) u88 88),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,⟨Z3563,(R Z7231 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1819 36),(R Z6115 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2732 113),Z6891,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3814,(R Z7494 u88 88),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,Z7649,(R u65 Z129 65)⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨Z2107,Z6499,Z2107,Z2107⟩,⟨(R u44 Z3087 44),Z7056,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4676,Z7827,(R u1 Z415 1)⟩,⟨(R u26 Z1396 26),(R Z5620 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6728 u68 68),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩,⟨⟨Z702,Z4858,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5959 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6818 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3616,(R Z7257 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z950,(R (R Z5003 u76 76) u102 102),Z950,Z950⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6159,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u120 (R u86 Z2783 86) 120),(R Z6913 u82 82),(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩,⟨Z3878,(R Z7527 u88 88),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4350,Z7691,(R u65 Z232 65)⟩,⟨(R Z1282 u90 90),Z5236,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z6566,Z2141,Z2141⟩,⟨Z3175,(R Z7094 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u26 Z478 26),(R Z4746 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1425,Z5692,Z1425,Z1425⟩,⟨(R Z2343 u111 111),(R Z6745 u68 68),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3434,(R Z7185 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),Z4897,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,(R Z6015 u68 68),Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R Z6838 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3671,(R Z7289 u82 82),Z3671,Z3671⟩⟩,⟨⟨Z976,(R (R Z5034 u76 76) u124 124),Z976,Z976⟩,⟨Z1925,(R Z6207 u82 82),Z1925,Z1925⟩,⟨(R u120 Z2888 120),Z6970,(R u120 Z2888 120),(R u120 Z2888 120)⟩,⟨Z4002,(R Z7551 u88 88),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4086 u76 76) u102 102),Z7595,(R u65 Z26 65)⟩,⟨Z1023,Z5090,Z1023,Z1023⟩,⟨Z1950,(R Z6350 u88 88),Z1950,Z1950⟩,⟨Z2961,Z7006,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),(R Z4518 u102 102),Z7742,(R u15 Z315 15)⟩,⟨(R u26 Z1304 26),(R Z5301 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2172,Z6643,Z2172,Z2172⟩,⟨(R Z3229 u128 128),Z7119,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4777,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5795 u102 102),Z1491,Z1491⟩,⟨(R u112 Z2386 112),(R Z6772 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3517,(R Z7216 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),(R Z4931 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1771 36),Z6086,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2647,(R Z6868 u68 68),Z2647,Z2647⟩,⟨Z3745,(R Z7400 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4138,Z7627,(R u1 Z43 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5146 u124 124),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2030,Z6414,Z2030,Z2030⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7037 u82 82),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z366,(R Z4600 u102 102),Z7791,Z366⟩,⟨Z1371,(R Z5476 u102 102),Z1371,Z1371⟩,⟨(R (R Z2238 u108 108) u111 111),Z6707,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3268 63),Z7143,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4836 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5830 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R (R Z6803 u68 68) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3574,(R Z7237 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4984 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6126,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2743 113),Z6898,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3830,(R Z7505 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4234,Z7657,(R u36 Z159 36)⟩,⟨(R Z1180 u88 88),(R Z5185 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2113,Z6522,Z2113,Z2113⟩,⟨(R u63 Z3127 63),Z7069,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4708,Z7832,(R u65 Z440 65)⟩,⟨Z1401,(R Z5652 u124 124),Z1401,Z1401⟩,⟨Z2316,(R Z6732 u68 68),Z2316,Z2316⟩,⟨Z3375,Z7168,Z3375,Z3375⟩⟩,⟨⟨Z707,(R Z4875 u102 102),Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5975 u68 68) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6822 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3632,(R Z7268 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z961,(R Z5007 u76 76),Z961,Z961⟩,⟨Z1871,(R Z6174 u82 82),Z1871,Z1871⟩,⟨Z2806,Z6931,Z2806,Z2806⟩,⟨Z3882,(R Z7532 u88 88),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4366,Z7698,(R u65 Z239 65)⟩,⟨Z1287,Z5253,Z1287,Z1287⟩,⟨Z2145,Z6587,Z2145,Z2145⟩,⟨Z3199,Z7098,Z3199,Z3199⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4753,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5719 u102 102),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2348,(R (R Z6749 u68 68) u82 82),Z2348,Z2348⟩,⟨Z3454,(R Z7190 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z734 15),(R Z4908 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6023 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6842 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3684,(R Z7308 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z981,(R Z5041 u76 76),Z981,Z981⟩,⟨Z1930,(R Z6219 u82 82),Z1930,Z1930⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6978,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,⟨Z4018,(R Z7565 u88 88),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4096 u76 76),Z7602,(R u65 Z30 65)⟩,⟨Z1049,(R Z5100 u124 124),Z1049,Z1049⟩,⟨Z2002,(R Z6363 u88 88),Z2002,Z2002⟩,⟨(R u26 Z2978 26),Z7013,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4528,Z7747,(R u79 Z331 79)⟩,⟨(R u26 Z1308 26),Z5432,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2182,Z6659,Z2182,Z2182⟩,⟨(R u63 Z3237 63),Z7125,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4783,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1496,(R Z5801 u102 102),Z1496,Z1496⟩,⟨(R Z2399 u102 102),(R Z6781 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3525,(R Z7220 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z787 79),(R Z4954 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1791,Z6094,Z1791,Z1791⟩,⟨(R u120 Z2686 120),(R Z6880 u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3765,Z7413,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4154 u102 102),Z7632,(R u65 Z68 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5160 u102 102),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u36 Z2043 36),Z6434,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3037 63),(R Z7041 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,(R Z4618 u102 102),Z7796,Z377⟩,⟨Z1382,(R Z5486 u124 124),Z1382,Z1382⟩,⟨(R u44 Z2245 44),(R (R Z6714 u68 68) u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3319,Z7148,Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4847 u124 124),Z671,Z671⟩,⟨(R u86 Z1534 86),Z5842,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),(R Z6808 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3589,(R Z7247 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z922,(R Z4991 u76 76),Z922,Z922⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6138,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2753,(R Z6902 u82 82),Z2753,Z2753⟩,⟨Z3860,(R Z7514 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4326,Z7672,(R u1 Z200 1)⟩,⟨Z1199,Z5211,Z1199,Z1199⟩,⟨Z2133,Z6535,Z2133,Z2133⟩,⟨(R u127 Z3152 127),(R Z7082 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4736 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1407 26),Z5662,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2326,(R Z6736 u68 68),Z2326,Z2326⟩,⟨Z3393,Z7172,Z3393,Z3393⟩⟩,⟨⟨Z712,(R Z4881 u124 124),Z712,Z712⟩,⟨Z1629,(R Z5990 u68 68),Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R Z6828 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3641,(R Z7274 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z967,(R (R Z5022 u76 76) u102 102),Z967,Z967⟩,⟨Z1894,(R Z6186 u82 82),Z1894,Z1894⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6951 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨(R Z3974 u76 76),(R Z7538 u88 88),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R Z271 u22 22),Z4444,Z7711,(R Z271 u22 22)⟩,⟨(R u26 Z1292 26),Z5261,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u44 Z2149 44),Z6603,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3203,Z7106,Z3203,Z3203⟩⟩,⟨⟨(R Z510 u90 90),(R Z4759 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1452,(R Z5730 u124 124),Z1452,Z1452⟩,⟨Z2358,(R (R Z6753 u68 68) u82 82),Z2358,Z2358⟩,⟨Z3460,(R (R Z7203 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),(R Z4913 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6031,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6847 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3699,(R Z7313 u88 88),Z3699,Z3699⟩⟩,⟨⟨Z985,(R (R Z5049 u76 76) u124 124),Z985,Z985⟩,⟨Z1934,(R Z6227 u82 82),Z1934,Z1934⟩,⟨Z2912,Z6983,Z2912,Z2912⟩,⟨Z4030,Z7569,Z4030,Z4030⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25756 ok25756)
