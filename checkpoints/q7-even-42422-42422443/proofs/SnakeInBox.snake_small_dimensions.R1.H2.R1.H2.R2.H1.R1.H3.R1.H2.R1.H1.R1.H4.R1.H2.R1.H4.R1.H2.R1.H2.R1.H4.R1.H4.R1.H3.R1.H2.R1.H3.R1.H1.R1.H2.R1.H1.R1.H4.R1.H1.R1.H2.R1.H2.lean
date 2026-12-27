import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 7748515319844572790844) (lf 57349)) (node (lf 6509830173) (lf 8855446047466539712540) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 909801897895477256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 909801896888844296) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 11745419407) (lf 12214501430) (lf 11745419407) (lf 11745419407)) (node (lf 50033618214931) (lf 1004411579695415334) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 6936723450620822208532) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 1008926176385433690) (lf 10805715085) (lf 10805715085)) (node (lf 4362543145) (lf 8265006136212335362102) (lf 4362543145) (lf 4362543145)) (node (lf 121510733439179) (lf 103360469073980) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007679) (lf 801731998506172454) (lf 1007679) (lf 1007679))) (node (node (lf 14698111123) (lf 9298122862643030704144) (lf 14698111123) (lf 14698111123)) (node (lf 17248559293) (lf 9298167931624653324364) (lf 17248559293) (lf 17248559293)) (node (lf 106390194929471083827036192) (lf 122609640210514) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3277077) (lf 846774591849726002) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3424599) (lf 945859281747066940) (lf 1335435)) (node (lf 1466531) (lf 16912449576) (lf 1466531) (lf 1466531)) (node (lf 5436448781) (lf 1004400582834143244) (lf 5436448781) (lf 5436448781)) (node (lf 13577380161132323209296) (lf 9002677717688710758412) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 117660629778496) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 1004410480452206634) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955257345633878072) (lf 9002812830075578630164) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7748434236364146507923) (lf 918813493921382416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 9298276008120105762874) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 122608700555332) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 8117414160427787976742) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 1134992876326158364) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459212463387459588) (lf 9150566958536455831630) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 1098976173398556722) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 945863679793578052) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1135012667535654952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 1098955282677751820) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 7453313345080875483148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918820095555379338) (lf 12215148598) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7852154901) (lf 119860592590926) (lf 7852154901) (lf 7852154901)) (node (lf 64327672045589) (lf 909824987639660594) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 8117414150532183326740) (lf 16980599019) (lf 16980599019))) (node (node (lf 1499287) (lf 7084369458605781860368) (lf 1499287) (lf 1499287)) (node (lf 4094124061) (lf 1135012667535818816) (lf 4094124061) (lf 4094124061)) (node (lf 105181121531399715726917660) (lf 108858631249990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17249050849) (lf 9003001991155533185062) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117288054694580748428) (lf 8264979100320919928860) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 1135026961187029076) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 6936723444023752441864) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 882806687940509752) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 115455700910160) (lf 13355835527)) (node (lf 10994736881380318601226) (lf 138546787287080) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 53331750412305) (lf 945837291984273428) (lf 53331750412305) (lf 53331750412305)) (node (lf 138555110105316) (lf 882782499758440460) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892968591) (lf 105564055699520) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 131956025983066) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 122607895183416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 990873288056635412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101165808402580) (lf 9298077826646756917264) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551351550108) (lf 963882476215369804) (lf 138551351550108) (lf 138551351550108)) (node (lf 1135030266232406172) (lf 115455096930384) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3457287) (lf 945849385739747370) (lf 3457287) (lf 3457287))) (node (node (lf 1319063) (lf 8265069172313467502620) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 9298276023513268551766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 828737103596027912) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 101160975990840) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 90119) (lf 3260753) (lf 9002893916859104002108) (lf 90119)) (node (lf 1319069) (lf 11677319208) (lf 1319069) (lf 1319069)) (node (lf 5436448843) (lf 1004418174752014344) (lf 5436448843) (lf 5436448843)) (node (lf 16175194319) (lf 74773770665992) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 136351656640566) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 1004418176765280294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440295513) (lf 747678908983590932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570207763) (lf 6862891436130552741904) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 8043744286519220420662) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855771) (lf 103361073111100) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 7231952430489609371686) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 8855446040869469945872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 981897974504915022) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 122610311200856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375389) (lf 9002857882564526833714) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 103361073053756) (lf 1409359877)) (node (lf 30239724216359) (lf 1008906378532012072) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241755149) (lf 1004410478438940684) (lf 6241755149) (lf 6241755149)) (node (lf 7852679219) (lf 747674509326467084) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474035109892) (lf 1008895936393117712) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 102816619585683) (lf 136352327729216) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 122606955724842) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 7453313349478921994260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046450943836164) (lf 1080943082922639376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 9150503900445091135552) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767885) (lf 122608700686404) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067577) (lf 882796792335859750) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 105563585773596) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369543813) (lf 9298167932724164952142) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 630578719991365640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 7231970454783723536440) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1098986069003272260) (lf 1543577607)) (node (lf 7046766631) (lf 1008918473160097832) (lf 7046766631) (lf 7046766631)) (node (lf 131405532717255) (lf 1004400583371014164) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 8117396131735627300876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 13825761358) (lf 3154255887) (lf 3154255887)) (node (lf 499733) (lf 138552290541646) (lf 499733) (lf 499733)) (node (lf 1761367) (lf 1004418177570586674) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 7600923328666862616592) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 8265123235300205346880) (lf 8389140541) (lf 8389140541)) (node (lf 139103053766861) (lf 111057050402890) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018049) (lf 7231952432688632627242) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615890572) (lf 7527136358968959959068) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1622212) (lf 1117024657037197396) (lf 1622212) (lf 1622212)) (node (lf 66528037642281) (lf 747672310840082440) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 7453376419664914595896) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3260781) (lf 120953259130960) (lf 1122313)) (node (lf 129205167022219) (lf 1008926169741606952) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843418129) (lf 990873288258060308) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 945832893065330700) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 1080969471201927232) (lf 18143082815497) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 122607895380024) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609606975708) (lf 8117513229723985657876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378259) (lf 8855364976076177129488) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 1117004865827668044) (lf 516143) (lf 516143)) (node (lf 778327) (lf 120952655151184) (lf 778327) (lf 778327)) (node (lf 3178765) (lf 1098971775352045610) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 963856087936303132) (lf 1269911) (lf 1269911)) (node (lf 129206509478091) (lf 9150666047623862812768) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498567338) (lf 7231970428395444469768) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 945857082723811384) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 9002902924058358759484) (lf 1106053)) (node (lf 1319057) (lf 13690830888) (lf 1319057) (lf 1319057)) (node (lf 6241755211) (lf 74773770788872) (lf 6241755211) (lf 6241755211)) (node (lf 16040911055) (lf 990866691792273416) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 119859250413626) (lf 16174669969) (lf 16174669969)) (node (lf 120410953375891) (lf 91266445205542) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305946681) (lf 765693305882492948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 8264843985735028801552) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1004411581708681284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 828753596807315494) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569877) (lf 10469310492) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 1135020364117213262) (lf 1614019) (lf 1614019)) (node (lf 1594336947366314050) (lf 134155384815704) (lf 1594336947366314050) (lf 1594336947366314050)) (node (lf 3359007) (lf 891810588123512882) (lf 3359007) (lf 3359007)))) (node (node (node (lf 106501) (lf 3490139) (lf 891820483728162884) (lf 106501)) (node (lf 10847144907794660253702) (lf 918836583665713192) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793800333) (lf 122604942393356) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 6789203536828359393292) (lf 16846332147) (lf 16846332147))) (node (node (lf 112710479093899) (lf 864776894858919964) (lf 112710479093899) (lf 112710479093899)) (node (lf 1089971177395601554) (lf 117661435084876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133264076869) (lf 1098971775352168490) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200461496) (lf 828743702276407316) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1237015) (lf 113259361976336) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 8265069192104676802624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 1004413780866187334) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034801) (lf 91265371340838) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914654638221) (lf 117658213859356) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504854511682) (lf 981902372551442516) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 6789068426640514777096) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 846777890921480248) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 1098987168514834502) (lf 2617434119)) (node (lf 3825541129) (lf 113255335444520) (lf 3825541129) (lf 3825541129)) (node (lf 999912930287337614) (lf 1004406080929234964) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681428) (lf 846753701665669132) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956875) (lf 14631067738) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950966112276) (lf 16107044948) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103367511432038939215151126) (lf 1098983324385181746) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615733) (lf 9002893894868871446548) (lf 8389615733) (lf 8389615733))) (node (node (lf 12416376981) (lf 9150449830861283524624) (lf 12416376981) (lf 12416376981)) (node (lf 139101174472891) (lf 9298167925027583557696) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890863261) (lf 111057050468426) (lf 123709890863261) (lf 123709890863261)) (node (lf 3162371) (lf 8117396148228301717546) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 8855301932278463594524) (lf 778273) (lf 778273)) (node (lf 1622152) (lf 8855419057754612645974) (lf 1622152) (lf 1622152)) (node (lf 1621361844068098088) (lf 6936741458422261956616) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408193) (lf 891813888269008952) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188972292462395396) (lf 3375473) (lf 1098993765584666706) (lf 1188972292462395396)) (node (lf 1053944578863022218) (lf 1135043453861691432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716465226540220432) (lf 1098983322371915796) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130803) (lf 1098955282677628940) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389073414974177288) (lf 981897979403911246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 138555109113976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297302) (lf 1004410481660166204) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1139548161054572732) (lf 81370840498196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959644179) (lf 1008885487811330064) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 8855401037858544992332) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 14966128720) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 7305739413381651562546) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 1116978477548601372) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 1004393985495842824) (lf 129206375243915) (lf 129206375243915)) (node (lf 200119438671978) (lf 7748479262460251439112) (lf 200119438671978) (lf 200119438671978)) (node (lf 3162443) (lf 990893079266000952) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 103359999246396) (lf 1138823)) (node (lf 15100813457) (lf 14630469672) (lf 15100813457) (lf 15100813457)) (node (lf 5436448837) (lf 666609717040283660) (lf 5436448837) (lf 5436448837)) (node (lf 1974385) (lf 6936642381429482881036) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 138550948364346) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 1004400584847409194) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943288) (lf 7231925398996240449556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 9664004112) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817037) (lf 122608700489796) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056383) (lf 7231970444888118886438) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 85767544438812) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 945853783786258482) (lf 3178789) (lf 3178789)))) (node (node (node (lf 565253) (lf 3277149) (lf 107758045757508) (lf 565253)) (node (lf 127005875298439) (lf 1135009369000722472) (lf 127005875298439) (lf 127005875298439)) (node (lf 120960038027404) (lf 990868890211549196) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880243) (lf 9002812825677532119052) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479093893) (lf 1008895937198424092) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852204083) (lf 136353133035596) (lf 7852204083) (lf 7852204083)) (node (lf 48933972254741) (lf 1004406082942500914) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 7453331363877431509012) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 131951059927056) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 981890277923520576) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 108858027212870) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 990883183661350950) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 136349911810076) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 1135024762163740756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 666607518621007880) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 7305793459875714990136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 1098989367538090058) (lf 10134560903)) (node (lf 1400875) (lf 117653516222504) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 909808494965243924) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135043461982863588) (lf 7453367388276404027404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 16644333688) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1004410481391730744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566525) (lf 909808493958610964) (lf 8389566525) (lf 8389566525))) (node (node (lf 12416360585) (lf 8043699229632225706000) (lf 12416360585) (lf 12416360585)) (node (lf 138551351550138) (lf 8265069198701746569292) (lf 138551351550138) (lf 138551351550138)) (node (lf 1008927827197264028) (lf 111057654505546) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3252619) (lf 846770193803214890) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 8265060165114212745244) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 9150593984532266614870) (lf 58829979639883) (lf 58829979639883)) (node (lf 876619) (lf 801715505831755784) (lf 876619) (lf 876619)) (node (lf 3547567) (lf 8117477220718175928376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 3506545) (lf 1098999263142936668) (lf 1122437)) (node (lf 11142328850567594819598) (lf 123156980039726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 1004403883113906214) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 990868890815528972) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 119857706909780) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 1116988373153251374) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 103359462236220) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 765703201487142950) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 8043744265628499492880) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 8855419052257054507084) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095537232) (lf 122609640079442) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522833) (lf 8117396152626348228658) (lf 3522833) (lf 3522833))) (node (node (lf 1826959) (lf 8855401011470265925660) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 1004406080123928584) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 9003002001051137835064) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 882808886963765308) (lf 90117)) (node (lf 4362346513) (lf 9150593952646429409308) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1004413776705437704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 945830694042075144) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 16040452263) (lf 117659958689846) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 1004413778718703654) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 7231871355800711905300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 1080987066810892384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120705081) (lf 9150449851752004452406) (lf 8120705081) (lf 8120705081)) (node (lf 138003542139091) (lf 122608163684412) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 801732000116785190) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 8265123208911926280208) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 9150666036628746534988) (lf 12953526433) (lf 12953526433)) (node (lf 140752589668572) (lf 1098993765584724050) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293461) (lf 846774592386596914) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3178841) (lf 945859282820808764) (lf 1335443)) (node (lf 335877) (lf 837769590141796392) (lf 335877) (lf 335877)) (node (lf 6241755205) (lf 846753702135431180) (lf 6241755205) (lf 6241755205)) (node (lf 17181843694) (lf 6567788564747913576460) (lf 17181843694) (lf 17181843694))) (node (node (lf 81000833945388945089052676) (lf 10939924496) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 93464864358442) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554745) (lf 6936804515414115024916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 927820693310341136) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 7896125303430559924288) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 990899676537126980) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 846767996390572070) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 95667980976156) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953868503918561476612) (lf 9298140911126400680014) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925283) (lf 6936606350433440595976) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1098976173398622258) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 8117513256112264724548) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 927853678659469352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806795) (lf 1099000914021089292) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 828739302619283468) (lf 2007157) (lf 2007157))) (node (node (lf 918820095354028164) (lf 12483584058) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499769) (lf 123159127523406) (lf 499769) (lf 499769)) (node (lf 64327135043605) (lf 1004413779524010034) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 846758100785922068) (lf 16980599003) (lf 16980599003))) (node (node (lf 1761431) (lf 9150404794865009737744) (lf 1761431) (lf 1761431)) (node (lf 8389107771) (lf 8043744292016778559552) (lf 8389107771) (lf 8389107771)) (node (lf 123709890977997) (lf 122608834904134) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050817) (lf 1098969576328986662) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939732) (lf 8855274910680699322396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 1080987063388209236) (lf 14430036103) (lf 14430036103)) (node (lf 1108016365720617126) (lf 7231871349203642138632) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359035) (lf 8117450199120411656248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 120952453791824) (lf 11208417415)) (node (lf 102816082649227) (lf 981902372551442472) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 1004418175557320724) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 909804095912099852) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 981890282822516800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1004418177973239864) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 81370840432660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165137297544) (lf 927820693713305616) (lf 101165137297544) (lf 101165137297544)) (node (lf 532543) (lf 981896874993287244) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 122609640030288) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 93464394596394) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 8855364982673246896156) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 8855446081551400173658) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 828737104132898824) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 990893079265935416) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3293521) (lf 891816085681651772) (lf 155655)) (node (lf 10805813393) (lf 12214255656) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921869) (lf 74773166751752) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 1098953083654373384) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 105565599039546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 91265841168422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122649) (lf 9002758786880050085908) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5570224147) (lf 7084252365015470014480) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 8855401025763917086774) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 122608163815484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 7453313359374526644262) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 9150593946049359642640) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 1008919572671791182) (lf 581699) (lf 581699)) (node (lf 140752589668512) (lf 6980100184) (lf 140752589668512) (lf 140752589668512)) (node (lf 3391773) (lf 882803388868755506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73733) (lf 3293529) (lf 1098981670956761148) (lf 73733)) (node (lf 25841275035655) (lf 1116992771199516712) (lf 25841275035655) (lf 25841275035655)) (node (lf 121509793849541) (lf 1004411577950584844) (lf 121509793849541) (lf 121509793849541)) (node (lf 7718199347) (lf 747674509863337996) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474236461060) (lf 10940022812) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 133603213631667) (lf 138551351017536) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 1004423674591936554) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284664) (lf 828743700665794580) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 1116971880478474256) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 9298077853035035983936) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057749) (lf 1098986069003329604) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067569) (lf 882796793409601574) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 112160655638556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 9150666037728258162766) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 630578721601978376) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 7453331383668640809016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 990899677141106756) (lf 2617319431)) (node (lf 31338833174537) (lf 1080976068271767592) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 828743701672427540) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 828739304229896204) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301739535) (lf 1335380) (lf 5301739535) (lf 5301739535)) (node (lf 958525) (lf 14362001492) (lf 958525) (lf 958525)) (node (lf 48934106587207) (lf 122607492595762) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 882786896731209748) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 864770298930003984) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 9298140903429819285568) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 122609103142986) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952545) (lf 7453313361573549899818) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 7600923335263932383260) (lf 270363) (lf 270363)) (node (lf 13289160840) (lf 1135039055815114836) (lf 13289160840) (lf 13289160840)) (node (lf 1621361844068098150) (lf 8117315064743311228936) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522875) (lf 891813886658396216) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 1098999263142838352) (lf 9740061023700435124228)) (node (lf 837765199679471754) (lf 1080987063388209192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1004423673115541524) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896951) (lf 76971720179724) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361882121) (lf 927853684363739212) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 138553498501216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498068) (lf 1098979471933562936) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153060609606975676) (lf 945837292588253204) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378251) (lf 9150512881256066826256) (lf 1946378251) (lf 1946378251)) (node (lf 1581247) (lf 1135019264605585484) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 122610311200848) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 990885382684606506) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 981870486714220572) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 14966128703) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389533803) (lf 7305757404690416893960) (lf 8389533803) (lf 8389533803)) (node (lf 3227975) (lf 8117513249515194957880) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 909830484191166524) (lf 1138821)) (node (lf 1581217) (lf 13825065000) (lf 1581217) (lf 1581217)) (node (lf 51132458688525) (lf 122604674154504) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1098953083654569992) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 16174817425) (lf 123157785346106) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970954113218) (lf 122606687420454) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621024345) (lf 765693307493105684) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013707411) (lf 8855139796094808195088) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 7600923351756606799930) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 909834883244310596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8117396146029278461990) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 837755296490520604) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 8043744299713359953998) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 120953259155548) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 9002902918560800620594) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 909834882237677636) (lf 4630618117)) (node (lf 10847144912192706764806) (lf 981886979388424232) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120960038027460) (lf 1004418175020449804) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 6936777489418304241676) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 927831143905607708) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 119860458373196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672078421) (lf 1099000916034355242) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 9664364560) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029082) (lf 8855365002464456196160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 108858027147334) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 990883183661285414) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682637) (lf 119857237147676) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027664488512300269574) (lf 1008923970718318676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 6936642379230459625480) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 8117414170323392626744) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 990900775847395398) (lf 4765048839)) (node (lf 7046897705) (lf 1008919572671741992) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998050958) (lf 882786897200971796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 8117414146134136815628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 15033720928) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 16643981396) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 1099000916571226162) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615677) (lf 891794095449096212) (lf 8389615677) (lf 8389615677))) (node (node (lf 12416376969) (lf 9298023783451228373008) (lf 12416376969) (lf 12416376969)) (node (lf 139100906021021) (lf 927853679062138956) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218653) (lf 122609103208522) (lf 139103322218653) (lf 139103322218653)) (node (lf 3187075) (lf 828755796904312874) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 9298023790048298139676) (lf 221207) (lf 221207)) (node (lf 1605768) (lf 9150566962934502342742) (lf 1605768) (lf 1605768)) (node (lf 1925227) (lf 765686708812726280) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 9002902921859335503928) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188972292932182020) (lf 3441009) (lf 120953259130968) (lf 1188972292932182020)) (node (lf 8633913991695749628042) (lf 105564793733166) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771728) (lf 1098959680724262932) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 990868890010189836) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512728588) (lf 1008919577168183374) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 864786791604420654) (lf 1515577) (lf 1515577)) (node (lf 1549304248956297300) (lf 1004411581171810364) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1153060609204125884) (lf 1098959680724205588) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3959644171) (lf 1080943082922999824) (lf 3959644171) (lf 3959644171)) (node (lf 11806208975238779568160) (lf 9150548943038434689100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827023) (lf 134148203995216) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 828760193340211250) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 1134992876326518812) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1004396184519131144) (lf 129207314800843) (lf 129207314800843)) (node (lf 200118633316428) (lf 846751502642413576) (lf 200118633316428) (lf 200118633316428)) (node (lf 3195211) (lf 101162049798200) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 990895278289190972) (lf 1204359)) (node (lf 15101075617) (lf 15033172008) (lf 15101075617) (lf 15101075617)) (node (lf 44535388872717) (lf 1004384090159480844) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 666609716033650700) (lf 7584211049) (lf 7584211049))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 131954281660560) (lf 112163071557696) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 1004403883382341674) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 801722102901522452) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 819734300642836496) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1008908577555513402) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 945863680263340100) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 846767994779959334) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 963856087935942684) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1459212463857246274) (lf 9298122896727891165262) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1925351) (lf 134148204068959) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 97862441107506) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3342685) (lf 990899676335702084) (lf 9463472261)) (node (lf 819750800901554310) (lf 918839882200645672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 1004423672578670604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 6936804511016068513804) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 1335336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 499763) (lf 138552156323916) (lf 499763) (lf 499763)) (node (lf 64327403610133) (lf 882803389875388466) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 846758099175309332) (lf 8389615675) (lf 8389615675))) (node (node (lf 10256777044238822162438) (lf 136349106503696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575931) (lf 1008911876090396736) (lf 4362575931) (lf 4362575931)) (node (lf 68725718491165) (lf 122608834773062) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657838145) (lf 91266445148198) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730837) (lf 138548935098396) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430101703) (lf 1008926169741606996) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 7453367412465659838520) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 990902974870650954) (lf 11208302727)) (node (lf 1342130966965370923) (lf 119852807913512) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843434573) (lf 1004413777510744084) (lf 62127843434573) (lf 62127843434573)) (node (lf 138555110105330) (lf 882782498147827724) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706443) (lf 16644595832) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 131955757547606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 1004411580903374904) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389369917) (lf 909808495569223700) (lf 8389369917) (lf 8389369917))) (node (node (lf 12416458889) (lf 8265060158517142978576) (lf 12416458889) (lf 12416458889)) (node (lf 1135012671898730652) (lf 8855365009061525962828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135030266232520860) (lf 122609103339594) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3285391) (lf 846770195413827626) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 9298077833243826683932) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 9298167937122211463254) (lf 50033081278475) (lf 50033081278475)) (node (lf 876587) (lf 801715507442368520) (lf 876587) (lf 876587)) (node (lf 3178821) (lf 909828286778523704) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187977) (lf 3539313) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 131953073193006) (lf 11745452199) (lf 11745452199)) (node (lf 47834460741651) (lf 1004406082137194534) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880247) (lf 1098955282677825548) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 123156241842260) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558569) (lf 1135002771931168814) (lf 35737953558569) (lf 35737953558569)) (node (lf 104575551798932480008470554) (lf 103360469008444) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007735) (lf 765703203097755686) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 8265105194513416765456) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9298140910026889052236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106389051217826615441096736) (lf 990907373118521426) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178773) (lf 828760194950823986) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 8265123215508996046876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 882780300131205128) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211051) (lf 7453367386077380771848) (lf 7584211051) (lf 7584211051)) (node (lf 3359055) (lf 1098979471933636664) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 8117450201319434911804) (lf 155653)) (node (lf 6509830161) (lf 9298167905236374257692) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 74773166686216) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 74772696924168) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 123157516910646) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222141603906) (lf 91265841102886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 747678907372978196) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 702640709391581200) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 9150512902146787754038) (lf 8120639529) (lf 8120639529)) (node (lf 121510733373595) (lf 990895278490615868) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 9002812839971183280166) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 8855419019271705673744) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 9298276018015710412876) (lf 17248559289) (lf 17248559289)) (node (lf 123709958095008) (lf 1099000918718709842) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326229) (lf 8117414167024857743410) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 9002956967253887303740) (lf 7158066364012550996100)) (node (lf 19596115972) (lf 864791188308672552) (lf 19596115972) (lf 19596115972)) (node (lf 51132458639373) (lf 1004406080392364044) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 6789149493632830849036) (lf 1990771) (lf 1990771))) (node (node (lf 9887797105876965343236) (lf 927831143100301328) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7718002739) (lf 123158187999296) (lf 7718002739) (lf 7718002739)) (node (lf 51132995625029) (lf 122606955659306) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283577) (lf 7231952420594004721684) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329107) (lf 79170474672144) (lf 1946329107) (lf 1946329107)) (node (lf 138001394393259) (lf 8043699256020504772672) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605901) (lf 1004423676336767044) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 9002857875967457067046) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186381) (lf 100066027552796) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369609413) (lf 8855446074954330406990) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 7231754255613330292744) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9003001997752602951730) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 9002956971651933814852) (lf 13221666949)) (node (lf 3825541159) (lf 112155823800360) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 1004393986301149204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306159701) (lf 7748461250260765179916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 918820095555379332) (lf 12886237248) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 466965) (lf 131955220676686) (lf 466965) (lf 466965)) (node (lf 102762974726248130400632852) (lf 97862910869554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980598971) (lf 9002857866071852417044) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 7084387473004291375120) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 8855401031261475225664) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1098987168514957382) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018097) (lf 801734199140040746) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939724) (lf 9150422815860589019164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 1117015860944044116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 7453232278088559411208) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 882806689014251576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 6980042832) (lf 13355901063)) (node (lf 129205167055019) (lf 1008923970718318632) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 81370236518420) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 8117477196528920117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1008911880586788928) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 138553095848026) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 122607895248952) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719037) (lf 1098959680724140052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101165808402568) (lf 7896134284241535614992) (lf 101165808402568) (lf 101165808402568)) (node (lf 516155) (lf 1008918473160163404) (lf 516155) (lf 516155)) (node (lf 794719) (lf 6376063056) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 990885382684540970) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 9150512887853136592924) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 8117396129536604045320) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 101162049732664) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 891816086218522684) (lf 155659)) (node (lf 12953329821) (lf 12482723880) (lf 12953329821) (lf 12953329821)) (node (lf 5167996997) (lf 122604674023432) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 990866690986934280) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 12953444497) (lf 112162668904506) (lf 12953444497) (lf 12953444497)) (node (lf 102158438020456222074355730) (lf 122606687289382) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077785) (lf 6789167512429386874900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 7600761199080276983824) (lf 5570453523) (lf 5570453523)) (node (lf 16711688377) (lf 8265123229802647207990) (lf 16711688377) (lf 16711688377)) (node (lf 8191345281055680184474) (lf 1099000917242314812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 828753596270444582) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 9298167898639304491024) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 1080977167783460942) (lf 614467) (lf 614467)) (node (lf 876647) (lf 14966128728) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 882803390479368242) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 9003002003250161090620) (lf 4630585349)) (node (lf 56628003282983) (lf 1135007169977434152) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 909804096918732812) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395719213236274) (lf 747674510937079820) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86321394720907) (lf 10469531676) (lf 86321394720907) (lf 86321394720907)) (node (lf 837769598262853778) (lf 113263388508236) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 46734814781461) (lf 93465468461098) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905708437688) (lf 828743701202665492) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537312389) (lf 105562780467216) (lf 10537312389) (lf 10537312389)) (node (lf 138001260044443) (lf 927847081992372288) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 1099000917779185732) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 9002893904764476096550) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914654638229) (lf 113260167282716) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 846777890384609336) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 1098986069003403332) (lf 4764803079)) (node (lf 57728185999399) (lf 1117004865827602472) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 1004403881905946644) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 9002839847275296391180) (lf 8121131093) (lf 8121131093))) (node (node (lf 3154239495) (lf 688195) (lf 3154239495) (lf 3154239495)) (node (lf 7852236821) (lf 14630469716) (lf 7852236821) (lf 7852236821)) (node (lf 48934106587159) (lf 97863514972210) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 8265006115321614434320) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 8855446067257749012544) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 945866978798223434) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 828755795293700138) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 864776895999770652) (lf 270359) (lf 270359)) (node (lf 13289160840) (lf 1135043453861691476) (lf 13289160840) (lf 13289160840)) (node (lf 1621357445551800360) (lf 747672311913824264) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3350935) (lf 891813887195267128) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3342701) (lf 134148204068944) (lf 1188959098322862084)) (node (lf 1053944579064422562) (lf 1117015860944044072) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716473473078771788) (lf 81370840555540) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798647) (lf 990868890010124300) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035172900632860393480) (lf 1008918477656555596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 136355548954736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977364) (lf 1099000916973879352) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445872513900345000124) (lf 9002956945263654748180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 963849490866536464) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 8043744298613848326220) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 6979977279) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 6936804531906789441586) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1008892084881096732) (lf 1564827) (lf 1564827)) (node (lf 129207314784459) (lf 1004379691844468744) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389533773) (lf 7453331357280361742344) (lf 8389533773) (lf 8389533773)) (node (lf 3260743) (lf 945857083797553208) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 909830485801779260) (lf 1204357)) (node (lf 1843361) (lf 688168) (lf 1843361) (lf 1843361)) (node (lf 5167996941) (lf 1098953083654496264) (lf 5167996941) (lf 5167996941)) (node (lf 16040714415) (lf 6124985642184786214924) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 12886327440) (lf 131953878499386) (lf 12886327440) (lf 12886327440)) (node (lf 981902380672499858) (lf 1098969576328912934) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 9002776801278559600660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 9150287701274697891856) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 8265006138411358617658) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 1004413780731969604) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 828753597881057318) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 864776894657396764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 8265105228598277226574) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 122610311299164) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 909824986633027634) (lf 3473695) (lf 3473695)))) (node (node (node (lf 172037) (lf 3195229) (lf 8117477227315245695044) (lf 172037)) (node (lf 100617059360903) (lf 1008908577555300392) (lf 100617059360903) (lf 100617059360903)) (node (lf 990904631520952460) (lf 76972190007308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 801717704855011340) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787525) (lf 89620667334684) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 123158993305676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 1004403883919212594) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615731) (lf 7231970434992514236436) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838659603) (lf 117657408552976) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 9150512907644345892928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 122608834707526) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034753) (lf 91266445082662) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719763613) (lf 123155772080156) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736546106338197510) (lf 1080981565829988436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 7231790284410349322248) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 846777891995222072) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79187223900077411688054791) (lf 3342691) (lf 990902974870585418) (lf 79187223900077411688054791)) (node (lf 7046766601) (lf 1080977167783411752) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998018190) (lf 1004410478975811604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 846753702739410956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745239183) (lf 15033172035) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 16912449620) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 1004406083345154104) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8658067573) (lf 891794097059708948) (lf 8658067573) (lf 8658067573))) (node (node (lf 10805747849) (lf 7600977371862391160848) (lf 10805747849) (lf 10805747849)) (node (lf 139101174472861) (lf 7896134317226884448332) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053652125) (lf 990902975072010314) (lf 139103053652125) (lf 139103053652125)) (node (lf 3219847) (lf 9002839863767970807850) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 918820091528314908) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 909419) (lf 765686710423339016) (lf 909419) (lf 909419)) (node (lf 3506497) (lf 909828285167910968) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 1098999263142838360) (lf 9731907719)) (node (lf 1433647) (lf 112161863598126) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1099000914557960212) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 76972793987084) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389081661512728584) (lf 1008919579315667022) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4362543159) (lf 927837186387722286) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 909830485197799484) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1098959680724336660) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 1116971880478834704) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 9298122895628379537484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843297) (lf 134155384815696) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 7748461271151486107698) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 8043744272225569259548) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 1004400582565707784) (lf 120410416439435) (lf 120410416439435)) (node (lf 200119438622796) (lf 8117414143935113560072) (lf 200119438622796) (lf 200119438622796)) (node (lf 3244363) (lf 1098979471933505592) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 103361072988220) (lf 1335431)) (node (lf 1368227) (lf 16107044904) (lf 1368227) (lf 1368227)) (node (lf 6241787981) (lf 1004393985764278284) (lf 6241787981) (lf 6241787981)) (node (lf 7584211025) (lf 666609716570521612) (lf 7584211025) (lf 7584211025))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 131954281660560) (lf 113262583201856) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076883) (lf 1004406082405629994) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643491687329514818043960) (lf 801722103438393364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161240211) (lf 837748699420753936) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 8043744288718243676218) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 1004418178778546244) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 7748479278952925855782) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 981870486713860124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953868503918561476612) (lf 8265123242996786741326) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990887) (lf 134155384815720) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 990889780731052082) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 107759119499332) (lf 10000343173)) (node (lf 1035927981531652258) (lf 1008911876090232872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960037978252) (lf 76972794044428) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846315699) (lf 7231952416195958210572) (lf 16846315699) (lf 16846315699))) (node (node (lf 7526974222789667537028) (lf 548904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 417813) (lf 13825114190) (lf 417813) (lf 417813)) (node (lf 64327672045637) (lf 1004410480989077554) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 7748479269057321205780) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237139) (lf 138548129792016) (lf 1237139) (lf 1237139)) (node (lf 35738222026781) (lf 1080969471202066496) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983244) (lf 990900776048754758) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249050873) (lf 1098969576328855590) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 783712102706954268) (lf 121508719730829) (lf 121508719730829)) (node (lf 15503843527) (lf 1080983764853276756) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 6272640657369000624136) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 882806687403638840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 990902975675990090) (lf 13355786375)) (node (lf 1342130966160039946) (lf 123151745450024) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 44535523155985) (lf 81370236452884) (lf 44535523155985) (lf 44535523155985)) (node (lf 136355885498596) (lf 882782498684698636) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745222791) (lf 16912769148) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 136353804124246) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1004413779926663224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 9002920916466635718676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828750302433935496) (lf 8855355968876922372112) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1135012671898730652) (lf 9150512914241415659596) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9298167940976811278492) (lf 1098989367538212938) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3293443) (lf 882798990822244394) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 927827290783072284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 9150666042126304673878) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 9002920936257845018680) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 105565330604086) (lf 11745452175) (lf 11745452175)) (node (lf 63228026200147) (lf 882796792805621798) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781975) (lf 6567788569145960087572) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 1008923975214694486) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023607) (lf 8265123225404600696878) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 122608163618876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 6789203551122010554406) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 8855401004873196158992) (lf 14698127515) (lf 14698127515)) (node (lf 12953559225) (lf 8855446073854818779212) (lf 12953559225) (lf 12953559225)) (node (lf 106390194929471084095537184) (lf 1004423677276291154) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195157) (lf 9002839868166017318962) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 8855419025868775440412) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 1004410478170505224) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 882780299124572168) (lf 7584211047) (lf 7584211047)) (node (lf 3408207) (lf 7453367414664683094076) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 882808888037507132) (lf 548869)) (node (lf 6510092321) (lf 9298275991627431346204) (lf 6510092321) (lf 6510092321)) (node (lf 44535388921925) (lf 122604673957896) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 990866690986868744) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 131953610063926) (lf 131403384971407) (lf 131403384971407)) (node (lf 102157552558725185994768402) (lf 122606687223846) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528440393817) (lf 747678907909849108) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1543675923) (lf 85771570872336) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 1008906378532257846) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855819) (lf 1004423675799896124) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 6936804525309719674918) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 9298140877041540218896) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 963883575726997582) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1153045214564941984) (lf 120952655151192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227927) (lf 846774593460338738) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3227993) (lf 990895278289256508) (lf 872488965)) (node (lf 1368103) (lf 927841584031383592) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 882782499154460684) (lf 5167947789) (lf 5167947789)) (node (lf 7852679251) (lf 6936723446222775697420) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797112474236461066) (lf 79170474893328) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 63225878470707) (lf 131954281152576) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 1004418177033715754) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477940) (lf 7305739396888977145876) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5704491029) (lf 1008885487810969616) (lf 5704491029) (lf 5704491029)) (node (lf 102816351084699) (lf 8265060184905422045248) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605853) (lf 107759119622212) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 882796791798988838) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 13758931077) (lf 9150593980134220103758) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 7453115184498247565320) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 1098976173398753330) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3490145) (lf 107759119564868) (lf 1105927)) (node (lf 2751782921) (lf 963882476215304232) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 1004396185324437524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121131123) (lf 828739303156154380) (lf 8121131123) (lf 8121131123))) (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 958521) (lf 136353267253326) (lf 958521) (lf 958521)) (node (lf 102762974726248130400518164) (lf 122607492530226) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315739) (lf 882786896194338836) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 9297996761853464100880) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 9150548936441364922432) (lf 4362575901) (lf 4362575901)) (node (lf 123709890977949) (lf 1099000917913403462) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 9002812842170206535722) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 9297996768450533867548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277897) (lf 1135030259721961556) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243881) (lf 747672310303211528) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440955) (lf 9002893914660080746552) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 134148203937872) (lf 13356032135)) (node (lf 129204361715851) (lf 1117010363385823272) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750395921) (lf 122605479329812) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147479) (lf 909804097522712588) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361898509) (lf 1080969474624847936) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 131956428636256) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 1004423675531460664) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664395965) (lf 945837291514511380) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101165808386184) (lf 8265069165716397735952) (lf 101165808386184) (lf 101165808386184)) (node (lf 516151) (lf 1080976068271833164) (lf 516151) (lf 516151)) (node (lf 778331) (lf 14965997648) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 93465468338218) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 9298086840443081441308) (lf 1826977) (lf 1826977)) (node (lf 120410416455883) (lf 9298167939321234718810) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 828737105206640648) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 1098979471933440056) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162451) (lf 891816087292264508) (lf 9518817189505810874372)) (node (lf 15100813469) (lf 12885426216) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 1004423672310235144) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 74773770731528) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 16174817455) (lf 12482936890) (lf 16174817455) (lf 16174817455)) (node (lf 133605361377491) (lf 1004423674323501094) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 6936741465019331723284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 702640712344371216) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 9150593966940080570422) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 891820484734795844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 7748461264554416341030) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 9150666003643397701648) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 1117005965339295822) (lf 680003) (lf 680003)) (node (lf 942183) (lf 134148203995224) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 9002893911361545863218) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1098981670956892220) (lf 1409392645)) (node (lf 10847144912193109426215) (lf 864793387331960872) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 121509793849485) (lf 76972189941772) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 765688907835981836) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787531) (lf 864780749122306076) (lf 112709673787531) (lf 112709673787531)) (node (lf 1089973376620322978) (lf 13690896460) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158293) (lf 122606955855914) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477880) (lf 8117396136133673811988) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85771907383428) (lf 112159850332176) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 8043708263219759530048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057741) (lf 909835982755938374) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067521) (lf 945847186716491814) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682645) (lf 10469670940) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 9298276019115222040654) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 6567707497755597504520) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 7748479288848530505784) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 108858631127110) (lf 2617368583)) (node (lf 57727112241161) (lf 1135019264605519912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 846758100181942292) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389566549) (lf 846753701128798220) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301985295) (lf 14362632278) (lf 5301985295) (lf 5301985295)) (node (lf 958485) (lf 15033172052) (lf 958485) (lf 958485)) (node (lf 103367511432038939215151174) (lf 122607492726834) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 882786897804951572) (lf 2072701) (lf 2072701))) (node (node (lf 10134659209) (lf 8855301925681393827856) (lf 10134659209) (lf 10134659209)) (node (lf 106115557187741) (lf 9150593972437638709312) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218701) (lf 1004418179181199434) (lf 139103322218701) (lf 139103322218701)) (node (lf 17248821441) (lf 828755795830571050) (lf 17248821441) (lf 17248821441))) (node (node (lf 270351) (lf 8265006121918684200988) (lf 270351) (lf 270351)) (node (lf 13289160840) (lf 8265123247394833252438) (lf 13289160840) (lf 13289160840)) (node (lf 1621361843598311464) (lf 9002758780282980319240) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3375425) (lf 8117459206319666413624) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 990907372917162066) (lf 9740061023700435124228)) (node (lf 1053937981793255562) (lf 1135030259721961512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396644407632502292496) (lf 122605479460884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 76972793921548) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 1080976071694614604) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 138554572243056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486510676) (lf 882808887433527356) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153060609606779068) (lf 990873288056700948) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107144219) (lf 981863889644453904) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 8265105227498765598796) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 6980100176) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 7231952437086679138354) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 1080949679992766492) (lf 1826971) (lf 1826971)) (node (lf 120410282221707) (lf 1004384089891045384) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441600843852) (lf 846751502105542664) (lf 1639378441600843852) (lf 1639378441600843852)) (node (lf 3293511) (lf 9002956965054864048184) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 945859281344397372) (lf 1335429)) (node (lf 12953329809) (lf 14362001448) (lf 12953329809) (lf 12953329809)) (node (lf 51132727140421) (lf 1099000913752653832) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855513644349823500462) (lf 6789068428839538032652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 16107700398) (lf 136351925076026) (lf 16107700398) (lf 16107700398)) (node (lf 1089988771729391762) (lf 1099000915765919782) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 6936777493816350752788) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 9297861653864642740240) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 8855301948771138011194) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 107758515519556) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 9002839861568947552294) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 918820090991149084) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 8855401038958056620110) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1098999263142862940) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 9002920932959310135346) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 909834883848290372) (lf 4630683653)) (node (lf 127005338427527) (lf 1116994970222805032) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713499443340) (lf 122604942458892) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880275) (lf 801717706465624076) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479126669) (lf 981874339434151964) (lf 112710479126669) (lf 112710479126669)) (node (lf 466995) (lf 131955086458956) (lf 466995) (lf 466995)) (node (lf 64327403610181) (lf 860290894866645042) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615723) (lf 7305757411287486660628) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838659591) (lf 123154966773776) (lf 5838659591) (lf 5838659591)) (node (lf 9224227823600260169882) (lf 9298086860234290741312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 1004418178912763974) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969249) (lf 1098969576328790054) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386137229) (lf 131951865233436) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504384708614) (lf 1117010363385823316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 666607517010395144) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 9002857885863061717048) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 111057654382666) (lf 9597689991)) (node (lf 57728185999369) (lf 1117005965339246632) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1004411578487455764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863588) (lf 9002857861673805905932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 16107462768) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 119861129461846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 882806688410271800) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566557) (lf 9002902902068126203924) (lf 8389566557) (lf 8389566557))) (node (node (lf 12416458901) (lf 7896125277042280857616) (lf 12416458901) (lf 12416458901)) (node (lf 105565801365660) (lf 8043708269816829296716) (lf 105565801365660) (lf 105565801365660)) (node (lf 1135030266232520908) (lf 1004423676739420234) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227907) (lf 7453331375972059414570) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 7896125283639350624284) (lf 778267) (lf 778267)) (node (lf 50033081294923) (lf 8855446079352376918102) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007723) (lf 6936777487219280986120) (lf 1007723) (lf 1007723)) (node (lf 3522881) (lf 909828285704781880) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3482023) (lf 134148204068952) (lf 1122439)) (node (lf 11142328850567594852366) (lf 117659421818926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1004400584578973734) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 1098955282677694476) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512712200) (lf 1080977171206242382) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 3825655849) (lf 963865983540953134) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 1004413780195098684) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 6936741474914936373286) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1134986279256752144) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 8265123241897275113548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332555800657) (lf 115455096979538) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490065) (lf 828760193877082162) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 8265105201110486532124) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 1004403881100640264) (lf 129206509461643) (lf 129206509461643)) (node (lf 200119438671948) (lf 846751503716155400) (lf 200119438671948) (lf 200119438671948)) (node (lf 3293515) (lf 990893080071340088) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1098981670956695612) (lf 1204363)) (node (lf 1400995) (lf 16643981352) (lf 1400995) (lf 1400995)) (node (lf 51132727140365) (lf 801717705861644300) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584161873) (lf 666609717644263436) (lf 7584161873) (lf 7584161873))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 16107700368) (lf 12885590080) (lf 16107700368) (lf 16107700368)) (node (lf 48933972369477) (lf 882798991828877354) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 801722104512135188) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 864770297587630096) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 9298167921729048674362) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 107758515585092) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 846767995316830246) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1008892084880736284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459208065340948484) (lf 8855419053356566134862) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1892515) (lf 5460866824533992112136) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 97863514849330) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 1098986069003206724) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1116998268757737512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 122604942589964) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 7305739392490930634764) (lf 16309182643) (lf 16309182643))) (node (node (lf 918813498284261508) (lf 11678277678) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 958515) (lf 117661569302606) (lf 958515) (lf 958515)) (node (lf 51132995510293) (lf 1004411580500721714) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 846758099712180244) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237127) (lf 783705505637187600) (lf 1237127) (lf 1237127)) (node (lf 68723839311931) (lf 1116998268757901376) (lf 68723839311931) (lf 68723839311931)) (node (lf 105180088500219139439820828) (lf 1004423676470984774) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249050865) (lf 990883184466690086) (lf 17249050865) (lf 17249050865))) (node (node (lf 6936696433977169445004) (lf 7084387479601361141788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893165191) (lf 1117012562409111636) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927)) (node (lf 3473719) (lf 7748515317645549535288) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 1098989367538286666) (lf 11208351879)) (node (lf 1342130966965346314) (lf 136347495596072) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62128917192783) (lf 122605479264276) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754148) (lf 8117450174931155845132) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706439) (lf 927847087293972544) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 101161445752888) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245789) (lf 81369766690836) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87970997764232) (lf 9150503874056812068880) (lf 87970997764232) (lf 87970997764232)) (node (lf 138551150198940) (lf 9298086866831360507980) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135028616763637916) (lf 1099000918181838922) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3318163) (lf 909820588586516522) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 8043708243428550230044) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 9298239994716249522262) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 6936804508817045258248) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 945857082321141816) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 63228026216531) (lf 1004410480183771174) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 6789149498030877360148) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1008926174237950042) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136297) (lf 7600923349557583544374) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 1004418178241675324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007711) (lf 6936777503711955402790) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 9150548910053085855760) (lf 12550627475) (lf 12550627475)) (node (lf 12953559201) (lf 9150593979034708475980) (lf 12953559201) (lf 12953559201)) (node (lf 106390194929471084095471648) (lf 115455701016658) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227925) (lf 7231970451485188653106) (lf 3227925) (lf 3227925))) (node (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 1004411577682149384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 882780300735184904) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 882808886426894396) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p31641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2992715ce871e3e063471551dd8c0e18142d451db86de050417451d98aca1ccc8be869723af210c444c88b111141262b282010a5a15f2822ced12092128c82251d58e161c4c37444978c7e125a8e2d1c51371474e2b8867d0782137a8e8c571147e46dc33e84dea39f31d46c284ad1a5947367629025095a40228e5c21502c1125e08f8496a393159439d857d225e0de28e3c3950bce16a28e2caa9067a2a5a8e1c04121a9161e2b682150e82161a86fc04321bd0cce1b68332a383077c0f4815c90ab176c040859104ba21543d6c7cd0f590eae21583aaa37f08240f481c2a37b045424c51bba36646da8dcc70d0ddd46de02d8240a36b15bc2b88492a36716fc2dd8724a36308240ae51af872e045424b51ad8d8a0cca891c73f224546ae3a18386a3530e5c24b51a780e2469642f8765907a1d928d1c21102c946860a082eea33f032413c519d84160d4c2aa9198866b0db419a519b86da1b1419a519982f607128cbc5e7012e09c28cac7290c961b728c9c6130c1e16a2277c4cb09dd0e761c4839ca323020412f458b8e96162a732ce652322103472f51918822399673284231cb1463e85f8768a31b1c4c38486aea317050c26e518786da18c431a8336a15b0e342ee90ad230d0e8e01983a2a313077c0f4815ea30f021412f5185884e176c1c480810066097c3d383a28fc720f43f1518383be07a40b24783907a1e0a8c0c6e70cb51e163e68784947f170451f517f824e065a11bc7190e2a08dc145517d89d215f2229c56d01ae114a8bdc36b0e9e086c1c351798e9e16228bbc7430ddd45d63008369019209da8b9c72f06ed45c62b2873708d615fa8b7c38908320e7a8b6c08110cd45ae36c85f4a2d3450c39e8724a2cf0e4c2b98571078945863a79160a2cb021412e5163956a17b457551618ada086c2c5515f8422059e06b810282c7058c0f08166a2bb047c24d42d986ce0b628adc02d073e01b43b1c7630fb944ae1b1912aa2b300b41cf51578726018407083c4847f08740338283047d455616e8a3ea07340e42138e6aa2a702341fe515189222e224aac46b08be25528a7c7cf0f5f22743d7514d83ca07dc08141958aca15fc0ca914b9082452644b878aa28f084c8a2c14302c944a63349128a2871b0435f85a8818b177c30b40c18182004c0625141843a08fa89fc08d07fd28fe10e8a3ea27b398c89b90329cc710342138e62a27707540794a778d8615343774935926a0a3453b513982de13fa89bc415081a396a379c57301c21bca89ac08d080144ce21184291cb539b67368427207544c62b28207225615fc897c7d5108f2124423512d86ce0bec895c20706f544a61b382290c0209e40ec82daa24f0504109830902c9449635e81750631448e3028724a24318fc08f82b0839318bc2d486730cb9071e0e381df039143fe2c890ff0be9447e2db8053076d44761088102a237091c88cc225222f01bc88ac79b0ec722443b1511382261e9602081b7025d1d4e3a987a5046144460268070a21f039414c46b18d8a1c92356c6b10e161ab2886c73f0dd1442e07280bea21343b43ce510784aa0892882c6d7085217d2433c027084203ac05247598fbe187c3ac88670be5440e3f387daa203164487fc863111e213287ec5d90be543ee01d80ff017d43e62ed85f2a1ef08240b050f58176067c0d581faa1e70c8c0fd50f1873e17d4877c7df21db221443350e78c320a6207ec1b101fa02ea3d3d0e70f4d43ae20c8fe0a1d31a040a682ec8fe31fc4873c88f0fb543960c780a8a1c700cc11250e182aa053c0fd50df88620eaa86ec681029a13723c0c86f0f01436e3f8888f0ed143660c784290155435e361850ea1ab022c05d50d38ada162a003c409000d43361ca90cca1a3055c0a881faa19f176420885f4a19b179c04b83fea19716342e650b1811609ec137410f8222043c0fd46f38c2a114a22bc5730c2a115a378c6f10e121bca849c2212125001e0038003216143262b984528fdf20f43f750c784f60a62854d0a90f4d431638386211136227443850c3911e1fc2860c39107551f9e3a987e6a14f0e4485350bf911e1e9a85ec01f025d42ee3f487f2a173000c85bc5db04b920560a181fa8eb71d6c40a50b5800e000442cc5b307691d563aa8858a167173c2c786508fd31d543f450b18bb20f82857c7f5110a204a856c3e10ebe1eaa855c5f50fe242a64478862a14f16ac1d547f7822604ba3afc75f0fed4296398869aa147223c3d247a9910a1ea2850c115025d427e422877590ee1dd284ec1470296009284dc149028a009284cc13f027a0092581c6c302fa143a51fc067048128ae2b783e708a50de61b183788cc3044c158465b8cc2165c32d4a25944a0c0c17a8301145528965128b0305ee28fa512c2f9060a2892548d09906762a445498517151d426654f8aa30a2e2a9284bc97512e2139c4b65095a12a12742588fbea12b3f042528fe8a127044c31a82b0a12308240a08164a11b05e40be8400a1131c4438781a3035e07ea843d089211a421a842d08505860adc7c0508f9c660afc72b508d858e0adc7c4508985864222845c7110e1205ec1995087a10e422616582bb1ef9421e7b682bf1f6d42167b982bb1f59420e02f806303f541f6021907ca10301040974ee9893e12c4774507f871212e41ce507d885a0eaa83dc20706ed) (ReplayFast.packedGroup 6 0x40a91dc6b909fd135625084d4a4730f9c288515f80f6457a91bc3eb013148d61f386f2a4670f9c918c1870d9a1442917c3bb08aa1c6c26f522d83fe1ce41bc522b8c5e1972914c07b0205489e3bb87d4a427154c90952258e760de2911c12302bd487e39d921f06f148860b18141061d487e897857ea43b032c222521b8eea03d290cc08d0185485e0cc914b0afd485610c8588a427083c2c4521182de1ae4907c47709f9480e4238878a3d7180c13c51e581ea1de431051d98eb61f828e8c6b909f946ee0f88164a3432144420519fa256427c07a517d842a434a8bcc20f21a545ce21e843707ce156a8b2c05700b207ea8adc00f0f0d1de63bc887aa2b3182422a51398c12188a89bc3bb09bd44ce06580f4a2631f2c425512d823e18fc15951298022006c097428986e20a2287ac04121e943c61c490f0a2470874901511b8cce47aa86cc4e923b142c61b791a0a15b08748dd41958402065283fc38922b541ee17f9128a08b00ac88d4e6d843a4742450cecb2089227e399917c913b00bc86c489b86c644c244bd1331cd922562b391e48747109c1d143a1805a0e82448c6c12245223e04290ac87570e541d5488b86d2467a442c56d22f1220e1b1917290fb0e248ac48778bba459243ac567227121661c5885890df1cec8964849881244da07ec03b01f920f610f90b086f70d8c1bd427786d209da1f2c38d07c915fe2b2857e87630e2c1d843b787160eda16dc36705b509e61b4827887c30e341f042d786ce0b5a18bc365062d20c61b1907a86ef0d8c1bb437586c60dd21b9c36306e50e7e1c4839e8fb300dc83f439b87120e6a244c38f09110ece1c583b2876b0e2c1da43b987160ee2242c38f090912361c7848c890f0e3c24344fb8ace13ea27fc56709fd11162b584448faf1f643eb47cb8fb21f2a3e0c7d90f811ed63ec87b48ef31f643bc41dd909207723c6c8490f19200642488008f9b2124418477790921dda3d1c7cd0f451dbe3e6876e8ecf1f343b3400f907a003a415c83d1055202e41e880a8edb20f43b64817907a205a02ac87700a9214e43b88748fff21dc3ff47b190ee1ec240dc88b10352086445882090a3225c44a482f912e20ba40cc89710311f1644b87c48f2f22743cb475d913a1d72416c89d1059207644e881c8ff722743fd47c3913a1f0a3dcc89d0f71213e4378882907321bc41c482990de20a241bc885106d201e44288068feb22143fa476b910a1daa412c8911049201644888048f23223c3c84751911e1d42407c88f101d1c1e4508706909b227c383479791361c1a316c87d0c59164642885908f2b213c2c84791909a16423c3c8530b2107763cb81dc8ec31e540ee475d8f22077209dc787027501563b08054801f1d7400747578eae003a3a8c751001d1e2e10085650afe210444b878b02da065c44a86bb0dba20fc44e87c305820c62906c43d080147f602290c086330d9418c431b86ca0c6a27ec56709f9133e2b484ce89a315a426844d58ad21352269c56909a5111e2b5844687bf0e341ef43e3871a0f8a1eec38d07b9122e1c7848a8afb15942be45798aca15e22bdc5650af53ba625c8ee8a3bf087c8fe5041840e41028e3c36d23bd435e2b790d68b1715b42c551ab86d646aa8dcc715237146de10e91b6a1bf0e4486f518b8ae2462a8dec21f238d46b61b691aca33b02dc8ce5171872e46f28aac5c122a944ae1029170846f1cec89540dd81ba08da8a9c39522a5457631f915ca26b0e5489a512586ca449289fc395227d447e1c5911e96071534581428b86e20a2a135c21f04d509be10f826e84db087c136507d872a41f2285c56f0a15100e1ca840287fb0e541fe43fb872a0fea330c2210cc111462b98450889f15cc22744558ae61152175c36f05d50bbe1b782ee85e30dbc1784493872e124a19bc36d066d0cc61b68330865f0db41974241843a090211ec21d0479090e10e824284e3087c13842ad84420ab2158c2210561126e1cb849a892b0e5c24a423b843a08ea270c57109c1137e2b884de89bb15c426e42e986de0ba2176c36f05d90ad611082b4855f088415742b384420aca139c21f04e50f161c983c487ff0e541ff4401872a100224cc397093113662b884d889b715c426d438786d60e1a515c6091455144e2b785128a1f15bc287450d8ade1432288c56f0a2142361ca908c8b0b15b42c245838ada160a2c4c56d0b1147e61c991f8a3e70c2c8f951b5872e46d28cbc21f232d43762b890dca243088489050e986de43a2905c045214d482651f83ce847f170411f47938f260772903ce871d163cf425c8f2ca40b167432c5203828647440af47bd91161ef2900c17b037d47fe0ac83d2a3fb09f4047826ea3f7016c03383ce85131c9414481faa3f3019c2e083c4a3ef037406c8024a3eb0e241d051f386de19dc0a082eca083159439d857c92ab11944aa4f29a3ba188a765cecb094212ec25b8ec89dcf0cf48f84ecb9dce12bc2558eca9dcf3b9c2619040892f0e5c24b4e87a3e63ca42618e86a3e712ec25b8e82a3e314b48e451ef8286474a8f6c16d032d47ae399856923ca11dc416882f113a225c41f881f22fa073426851e98e6613a4296904923cf080442581970f1f1f643c751c9840e47228f2c1750d7a11dc27e51e380f64786108815ca3bf1b1419845818aca1602532c4e909ca)) (q (ReplayFast.packedGroup 6 0x61c19a53918bb24e429f4c5650a56192444f93e7a3ae1a6a9f2c7450d5d1ac639f86b0a5834b042e6424d8d2a09342e7523d83be48f2118c05304611f163e28318a6bf020c2ec935ea7c7168413853e18f0604a29efc7450d4e4f7638d8622a7b744049e353d986fa0d629ebc68d09d54f56361850aa7a719442f685caa7a309ec13793cf8b3645029e6c5e708014f2e9c693c9a4e608929e3c4210c3e17ca9e2c27b22810296041841501494f0e2108db6a6e3176430f9370a7830c7415953bf857e3a6a9dac0830bb24ed29dec5b3009a0ed29ddc2dd04814ee636286ea846716d411953b78b66173a9dac41507c14ece16e82b0a763050c26d53af884e0e7a9d6c095012e0cd29d5c3c500ba0f4a855c0830bb2105485583e0a75300c40158da4a74f0104097801f01854e9631993a38a0245c29d0c73506ee223434d539fa4921d743e7529583fe4a529cec10d0c56122a9cdc40d0bb217d2446c7d711194d662179358a733108c1ce5397880a030a9cac015003e02fa9c9c015003e02f29c8c39d21de17ca822c04b208901ae072806aa71f176c8825109a21217ca99dc7230e224cea9c6c5b32717187c2e650bb8152149c86750b58882001c85d90b4a71316cc2e652638b66187c2e692630be54e1e85d83e0a68f4d1c9c2c7ab0eda4d229c1c63323514e0636b90f0a6ff00b48fa876300dd4df63f2876700e14dee3d3839ea6f314042495377855e0ab42ce801b04854dd604080a4a6e71d542e65371881217ca9b7d2c50b9d4db62ed8790a6d717741f053698eb61fb288ad11500e14d9e88a8224a6cb17040338242a6c7006405e5361808206e490c535f8f321e843ce90c30eda43b41f080a508c617ca949d293032d4d7604187a10eda02a29adc5b307614d662809134a6af020c05453558b56437a99dc37106d64cea9a9c6330cad4d4602190c0a69f43b42f85345a68a029299fc36d06e24cfa9a6c2fb13214d2e31a82aea69302040545347862646462ed9190a68b1dac3ce5343a1920f129a0c1b921014cfe045826aa67b18ac0868488a677188c14b53398c6645c299bc36f06e24cd602d823aa6670d9435d8796a66300e41cd9261a4c2089231cc63d0c714cbe75582cf1fcd48563a59214a65b1c2c26f532b8432162a994c14302bd4c9e0488087086d4b8e10280cb25c61602992c0b704160712991c04b005a01c43b1839ca643061c366850ea5af1cb496b531f81a2034c012529d842a1d0494e531da44e0dea98dc16d110b1aec18c421b8436221298cc72d0a3615fa1ebc51907ae116482a53178432434a948c20508c24a4298ac53303314c4e3de87c6a2c7458c57353118a4e148c5e34e1d8322064c70e530fa61a2b9428e89baa61b146c29989b2a617199c34d530982ee06fa81ace65082a109c81a4119823a04640fd53078bda2bc2982c52f0a6214a44f9530386da05ec0fd52a581be1824952530182f60cd297fcb8f08c225d297ed2fd17d2263c2308baaa5fb4bf42358463174d4bf64c5845f12d54bee30a80e108a948de06d9236a5ab04e496a52f986f21f143e8528786a64a1a912c2072449494e35e9252a473152491c52f5a5ea262c4c7846512bd4bde0bd91aca5eb4bd4233846b17054bd65f4846916fd4bce31a865ca5e305bc291917ea5df07ac8ef8334a27707f43bb878d22754bb604f81fd08ce49ac84f80f2a5134a2407952eb807602ea972d2e503020ab2119c04b04654b9689092e5055d4ba62f28270a5cf1f240cb52e58c7a143a971c4450fff1ffc42252e185d219ec15952df8546449296ec11305594b6e0a684dea5b3050c26f52d78afa46868d086dca5ab19bc16c52d387de061428852d187ce1c2438692cf8a2207ac86447c98f1a1f22966c04101751e2e299878aa597050c89b52c982de13f2963c1eb0a214b163aa879482d31dbc3f2400f84be012c00787aa824b04940b452c38fea1d5a960c7550fb9499e1079266a57f035c30492bd8776115295dc03d22ca009295cc3bb089d4ade8158ebf0986400a95ac74b0b054ace1df8450a56328fc1e852af82820582956c74122f94aae2ca85a10cb94aa610481c2a54f208442152a5877e1152951c73f0ddd4a8670482491b8d4a7e8cb84328b0f14542c3529d8a9e162294dc82f10814a66107855124cd4a5e2ca9134a52b0de40cc92938f1a1f52948c0cb01e54a3e30c829ca4271d04909431b82da0c6a946c17702f2009218dc34506354a2e31991aea5131dd43b047fd905e1ff2943c17b23354a162d5865ca5071c2c38986eea50302a42fa927f8ede21b293ec6790e4949ee1eb8603088918e631c8724a4f3180c13b5277841a466293ac5cf24e71d543cd5271a41a10ea937c7d5108e1602936c03301511b2e3658334a4930d2c924526b8a6649a6396857e86371aec18d52678e96162240ac5711029499642887d0a4a304b492852398d8605f491c521f840e487a931c75510c949863d187e4a4bf427c2c0525d8f5e1dc227fc6bd07ae13fa92dc0cf088d4966366851282d305a40cb52578ac2144292ac66f0272134a90ec14105d922662ff921c8f1f1e3c44c525382ea13fa928c12b0049493e0f181f102bd493602d9140a27744ec0cc524b8c16188a924c72f06f1491e3a5917ca48b05f428852438bfe1112920c551247f083c2c2523d83d6) (ReplayFast.packedGroup 6 0x4ed2160c7811ab6176443d8d29081a0f6c6ca82c11b0213dc2528a8310e63674313848b001a00141f187f107392a0e20685d910261d6c3fa87e107c6000c1ce487390e631bc43d8d2907b636541608d81094a1e046ad84f7081a176401c839d0fb61f7c861880f21da0f8c9ce8085199e32bc31a811305660c7468586db0be921ce43d8d2907b636541608d81094a1e046ad84f7081a176401b8109073a1f6c3f290c3101e1e141f1939d091604a40428ccf0c4a062c0c88caf1a160c741ab82af06120b1467442c18ae215bc16044f980ba459a1edc5150e421c3c2b8856f1ae2188c541928107b613e46c082c1872e45749fd93f7199e36741608c6e89f321ec69487811ab6103427c848108fe21cc6098d430fb60e6a6a1c87b1a521e046ad840d0bb20e3486183e10882350c02e91670b5a1e42439c87b1a521e046ad840d0bb20e342b88573005a21f43ed90c307c211046a191f91926012c3a843db950621ec69487811ab610342b6857300120f6c5c58b8d0c3a21cc4b1907f00f6304a541c87b150634a243dc87b28423634914c7170e1e15b42b784310aae15640de86ea9b1b1c8438786231ae250646c084f91b1a11dc3c08d5b03f215b40f3857324522e2c5e1844108c6350ca118970a4531c8438786231ae250646c084f91b1a11dc3c08d5b03f2079c914844108be11846a1897328470f1c081522983f2079c2b98b8d08d648a44b14d8da832360443d8d9d250212846c652818ae615bc5c4856d17761c843878d710c464a02a10d4191b0221ec6ce87811ab61c5c387856f1b2a1ba425384f70dae2f02a0fc5d9082213dc1ee54198ade15c443d8d9d27ee31bc1c8915d0582333a43dc87b1b1a13e42b885730996350c8fc8c93078e304ca05c04b048e4d9e015936700e14a0622f8bbc987f103c1ce49358ae215bc2b983fd07f6007c2d0849a8f0315c42b787811b0215cc49a8403003e125249ac7811b0216848da478189f215bc2b98781187e454c046842d0806166c2b885731b1a4eac49a52038ada15bc4f98bc10a3a2f1a5f5c56d0ade156a3c0d41d195e02043c08c6f0bb61c5c2b681ef0ade00c490183352832502c3678beb0ab2101421590f11a512fae367818b0aaa2fac940540ba832342c018856d0ade155c2ad8405031604ac9a3940b282a333aa0ccd0b01361c5c38781e703de365437781c50db6064c4dd540b9a160b2c6ce52038f0231bc2b6856f240610142148d9503761562901c0310f0231bca0e8caf0102176c27c85710ae6502c0c581bb015236543b7876d10da1e842fa9105044a1b3c6ce865b283205646c68c130996480aa0cc70f0e3a1abaa05c78118de507465785db28161da43b790bf10da46442fa8311283150762b785732837025c2f38402a81700c43c08c6f26ea502c694941b182603ac6b8541b89f2363426583c71a85502e1c7856d0ade506c25284ab28163652a0dc5db074646143ef831121da17d4a0cc6cf06b60df467482c7056e367466794178226505631a82b2a82710ac9914781a82600bc0848123071e13e40fa81e71b1a057c26584a31a8604a43c083c70fc20e8c69454138ada15bc0c5818f031a365468582cf28173674a04c6e70ab5501e367855aa807006405d4beb8ada15bc2ab85590e2e1c3c5f58d292646356c20a8c3f037a4d5437553238ade15cc1fe83fb002616548604beb97d610346ad5279863a0d628f1c5710ade4fd25b6c31d06ad25f6212839c92f3091c99149578c6a197a49ac4cb1a85147e067927889f31c84387856d0ae215bca0184f91b2a255c5e7851f126a2dba4abcd950ae215bc2b985290a2e14b45b68b9313ea255c05b897908c235c24abc5711b2a145c2b7852d13ea079c0f781c127ee360424e8d8c89f313e4390870f126b188c6b8856d0ae221e4a038ad890f315c42b9940928162e5c43c846112f913e6a0184f903ea15b42b785570ab224d46948d7112ae478c38b870f0376482c3754935926a15bc2b6855919d21c3c2b881e7037206ec61f8387084e2c8c1808a46a80715c42b68bb30ae62e1c83d94031769504610088710afd2a0e5418935926a31ba541d3f715063632a07c4ed281b20943ee44f9a0f613e2901cd43048e47e4649507b8e421c3c3114beb8ade15cc8a98427187d255e2b685710ae62fac4bd895708b225925f5c5710ae62fac230846716a92fae2b685710ae62e5422e8b6e9507127c6c04935898612b46ce887ba7f6360243cc1f903ce48a2439c73708d644ac438d2030c4113e61798beb0ada15c42b1856f0ae62b6c56c8ad7157e1cdc2ff845f0c4221cc43c887110f61ef442388010f5e1f5c11b8aa106120c3450b8a8315ba19a483d8797126a032c89584f90889502e0fc857103ce15cc22f846b24522592a04c1f90ada15c40f38573172a2f5c231922912f5501e6b884050ae215cca038d95086210bc6948d5b2816117c235896500f650241e6540b8ae215cc5cb8461088225f46a1807b281347e46098c93009641faa03d4050ae2145c5da85710ae6117c5c354058ada15c42b78573179e2f4422f8b92a807117c6b85401a4ca1b729ffd36700e54ff608a849aa7ef15c42b793f6a7f718cc8da53f9837e15629fbc11509294fd61cb915ca7e706ec2ad4c2b985647e460e53f180f60a7a9f7c9f327db146c4f553eb8d9a))) (q (q (ReplayFast.packedGroup 6 0x15bc293853317c52d56160941d27ee25f46538cb3193210ac65084ab2662094c12a8b55193532662b6856f0ab1304e2b6856f080a10a42ac8caa980700c4a0e856f0ae6304c3d0879d0eda43b4054807d0806174c6014c1380622fce112825317e6326a601d41d18252ff6018941d0ade15cc0c58c0303762ff46558c9b0852094c11287a10f3a1db487680a900fa100c2e98c13a78e3292601d41d0e2e07bc19a8c9d05960aec659941719312ff60c58031283a15bc2b981bb195610a45f987a10f3a1db487680a900fa100c2e985950b4217d488286cf0cbe32ca5f9c031220e2d560ac8bf28c8b2ff40ac8cd88b8f15b42b78ae70a3a2b821d7c4410ead05a60b480a881472d541d780a30c8a10542ec8083071a00c416093f716f2089412982491806171c6678c1302b2338a667cd7518de31169b8844110c6430c9da4c138c4e0b2c60945c7882a17642d985c70be621ac3f1839f199e0f1c0ac8cda982715b42b790ff27b61b3c9f98cfc9807441c9fb856d0ae215bc2b98c09182e2fc431382cb23f22fe45ff81bb0b66156c36790fe96ab0ebc0518645082a1764041803116aa2de62b6856f0f421e743b68b7896ab0b04018910712fa191420a93f70e421c3c3118b550e1e079c0ac838727e1191601882c1182625f460186450449300e16093f71a9e026c390870f0f421f8c6228c03275e34541e38d311aa6188c6a584cb10f131163cd87551a7609546224c13858234ec6098c0304aa441c3cd8755188b4e2c6a54c1382b2357c1638cdc96f343b405485f50316501a5aac56d0ae2300c6048c070106176430f937110c621ac861876d276a0f8c0528461178611dc5eb49858d2a4bf24bec1bb0ada15bca04487386fa0d823afc2ed0475191612982491825155e103873b06f644bc820440b82d20e7a051cc5b0146102c62a8033081e0e7c3ed90c318be11049da448b86fa0a7a241c56d0ade21cc373855688170e3416087810e421c3c2b8856f0ae6317c20584410906188c2ec861f276a2e7c5cb87f321861d7c1d2875510c61e1c5c685cb0bde189423f86450d0a1b3c8da86571dd9120e2b685710ae62d545ac8c6709c62d4a051cc5b0582315c4be80a318aa15cc2b891f9188a0f1c5f7804b049e009c2458c6301060e343c085d908fa215c9c58c5e88fb1d4424187908147316c4be838d05821e04019840f073e1f8c2ec89850f0e1b3c31291b518c611f405149858fbe43b420785d90bde187c62f40a3875e316c160840f00660e743ed90c301060f843f2876f0732026c390870f0ada15bc3118c5f086e187c2ae80a316f925f662b897d18aa0f1c5f7809b05821c840fc870f03ce15bc62f81030c4603ac30f898492fb020c019840f073e1f6c24dd0c3082717641f143af8136079c0f783af082631ac0e0849a8f0315c42b985b50b6631148fc8c56893731d4160870f0ada1c7463386a70d1a12cc4be8bc50a3a27c2209c3af0826126c3c08ce927ee1c3c38e856f0d4e2de467b84f7093a2efa67bc56d1b0a12cc5e285771ac52de62b78d911af2129c5bc4ce988260ebc24d878127ee15b42b8856f19ee36446c2849d19d133de04d82c10d1a35e42538cf68f034fdc3c04d3b8ae215cc2da85b3190647e469840a3831611840514d2988c2032c102925f01e9333e2b885730b6a16cc606cc7f23f234425b3c3ad0799126e20983af05821c3c38e86a7093634546968d210d1a12cc4be84f727ee34724bec56f177d126e38e83af0e1e1a9c20982c10066333c4be87db0fce2d9c24d868f0d1a33946948159181a093c025937f01d6359a694c2c11a16354c0ac8c0d277a11046b34d0b8ae215cc64691f91a752d9e1608d910066333c4be8d5f0fca1d9c38e870f0d4e126c34a8ced1a162d9c2ce8d2902b2305c12a91109a5315c42b993ab1a8d342e6c8856d0ae215bc6c28ce989ee2eec2738bb0999f12f42588d9098df15c42b98c9723f2351a24dc49b1abe364425893f70ade36145bcc4f7177d2d9e2b8856f27f9126e01987170e1e15b42b784bd12fa1f84427849b177e2f1428d851d0ca22f344f886250c52189c3768353195e332224dc4bd0ae215bc08a849b0c4a120636b86508827355c68593f71afa0b04390870f0ae215bc20a8d6b0c46187c5bc8b7108ee2d9a1eccc8f23f234fa1d7c09b19d234a46a184131a4a10d4207803327f635f4041838d0ae215bc2b98c6f16c22d8c5a9839d08fe12041ec87db0ea21e4402383af199d31be20793fb1afa15c42b78ab308ee2ac2209cd430826356c6b88033073e31bc3ef4d7188264fec2b78d1d09ee2aca6adc09b0869350e9fd8d4f1aae34542528425013610ec5574c6f8fea1dac6374d29a416342e04d843899ef13dc0fc856d03ce15bc2b98b89177633dc2bb844108c234eca11896e99ef15bc2b88bb1058215cc6b384cb1a6a47e41e38c87180e093c52d4781813607e42b6857103ce353c6a98d571a9612742bb8bb3099634c41e381030f02300a674d3fb0136079c0f78c6b18b6070463184f70ada15bc56689b30a5a2b7a637d0ed18dd333e2d691671a7d32be08982b298df020c2ec83e3010642ea609ccf70576320c66e8cc310f70b748494873a6aa15b40f381ef0ade482c9fc478181d625c23abc0530b6e0ed2245c5710ade12548da801b0b3a459a1edc7570fea) (ReplayFast.packedGroup 6 0x366425d8d8896f3130425a8d9088f311e4241c4b5095235e223ccd7d094636221d0cc1b0b8e0e849fb8c468743306c1d08c6f057e0b2c6158c5487430e3c60d84790146300c2b685710ade15cc1d08b790b562fac86f907b090647e46418c8f190e342c27b85771775120e5f98bf1005609542b784831a6234d427b861f17790e8660d847917e62fc412a8bff0ae215cc1d087dd0eaa30348fc938b1a6930365f98bf104aa2ffc9c58c8696f315c42b98c0c88f3171c2b8857327ee311c5bc91f908f2326468844798146300c2e393f7188e15cc2b88b7923f232741c78bf317e200ac12a8bff07322fac2418d3120f613dc69a85d9280a4e2c23c92c4993b31bc25384ab1a7e48a46884b798b8e4fdc6238b7918de12846854b798b8e4fdc62380a318062de463f8c99893e342a5bcc5ab21be323c24e8d0a8907344469f848326aa504c2028c031a62089404185d916f13206015910698f70b741874c1b97e6048c603c1e703ea057a5f9cbf31a6a187c390870f0c4615b42b98ae7158a118403d893897e701ec64085c70ae615c48fc83c718fe342c25c803723ea321c3ef90ed0fca1e8c60d859b17e6300c1648c7b180e507464c4c078e4207e414590e304a6301c1be829497e72fcc64cd371190532062b9857123f2321c1e38c7f1a16306c2cd812327ee028c6238c03093e2fcc01c84190c3e4e446414c79836e4b3260dcc7918aa326460384f91902306c16180a30b8e33cc8898c0298f313e4640805b03ea1c741508c7905da090263cc2bd18ed2ffe2d685b50b662ffc5f884f918f2171c64e8c55056e05646034c9d8b5a16d42d98bff17e213e463c8c99193a301a64cc4f9193131e62da85b317fe2fc42d68c8118370af41628c5518f2301a5ffc2550b6616d45ff8c55057a16b42da85b3194e32048b3801b17fe315405185c718060aec60d4ca780d215c42b991f907a12ffe03481f503ce059403481f503ce488c5ff4ca585ba0ac400d93ba97ff16cc2da85c700563294637909305ba32045ff87a104492ffe2d6876517fd32962da85b3059630aa62ac5710ae6315264ec5b30b6a028c2e38c03056e0b0c65f911319e5326e15e8cbe9933320463cc05b277531de0ac85c698bf1f7c62dd0ed0bdd315665f91f918ed311e2b88573191247e469b4bffa2ce011c0384bf18ae215cc5ff91f917e130ae2e381130c86028c601870f0e3a0b1c6038c1b190233cc5fbc2dd06fa2fda60dc5710ae647e43d28c7a980f15c42b98cdb23f231e2601c5710ae630aa5fec02b22292fde353830e96ab022c13747878f0e0adc1618cb88f0f335415d8cb48f032e242958ba2880f355c2038d6a8c530b7415745c78146306c2b7857316aa171c63a862918b6454c5f58405085e31546358039270118a62e382c10146306c62f8b550f0231d4314838d0b2243b43ca87550812187c2e585ef0f0e1b5c62a922918d5171e5aa85c697e715bc2b9808d08052d562ec85db18b6507462345c78b8e028c60d82c10e421c3c2b6856f16aa31549aa8c6b17d6316c27b862318be187c5f1857718cd2fae2b78573085a454a5aac56f0ae600e45aa8c5b22a6101462f87598eb20e7a5aac039081a0e7c3ef90ed26e2317a3c3c5910f0e43b43f185ef0c920e6a314c5710ade189c3148c6327ea312249ac8570b951d7e15883368c8b118456445c7a7f6318a2aec5270a662eea23fc5eb0b950fee2da90fe81472d5416085db07f61e040518c6318be0b04390870f0c4611fa051c3fb16aa028c160839501361c84387857103ce07bc2b7915d126a3124202855d18aa10ac62f8c6b0382187c31185c7136d15763c0803107120e7c2ed87db217e1e44152919088ff0e3c2b8856f0c3e4f6c56d847f15c10fee5aa80a30c8a15bc2b983fb0b360ff400c82c10e421c3c311855d085210842138d6b282634622aec5db006215b42b78beb0f421e743b690ed26924f1c2fa818b17e61b3c2ae875f19f92fae2ed8031044a441c129824917ee4f1c5f54bf78102218c85f825d04ea45045f8815918f119165aa85db00620b04202864503164d243b7876d10da1e849e38225220e094c5f5cc0702b23382322c40516aa176c051803105822ff432293490ed21dbc3b690bf10da1e848c893c70bea089418886cf04a633f4670837d06b51916051864516a91d7e2ed8081006235ac5f5886310d621b485f876d0f4609749ba875f04492fae2ed856d0ade17d429385330a722eea3afc27501ca094c670837d053919165fe84050bb6020401882c119321d7c2158beb0d9e17d45bc886b044a441c3f18253073e19123afc4050bb61d7c9e385f5180635aa3afc5db010200c438b81f50e1e1c74431886d217e1e8c8c8825d044a441c188827504a609241ab835f06fa1ba463c8bf7282e016c3af4c998e2e1c3c2b6856f19321bbc6838c0315d614745724c99880a10ac67e8cf1278e304e877839e980715b42b78527261a2b7a5fec405283a1c5c0f78339066a00c416087210e1e188c5f989b705964d1c30f8d75282e331a5f9c5db0ada15bc0c98bf3278e17d4a038d6a97e7218c85f834123212d56051941d05821c8438b870f03de311c5fe8b55066a32743118ca50c3e26dc1a08a9496ab507401882c117fa304c5aa8cab18061c843878623194a187c64c85f710da1e8c5f94c998ada)) (q (ReplayFast.packedGroup 6 0x445a3a9c7530f31500e1a986eea4c300e4930534fa69e1e729fec86310da42fc3d190b9044903be84f80ee846316dc11853f982364e42930d2611ae9067622f8a1a8337066c0e5819ca7e700d411253ef82da049c8f453e98a6636048a5819c8f171cb43c553db80020e7a9e5c92912464f1e22f8926a77f018c120534781124d1a9ded12d05e14ece1a792eaa66f15243744b4d9706139c5b8476380ce4502039c76300e52626031933692d325a44c4845912b92cce599846116994ea61bb869f911a1a7a9d3c64b27ce16029cec6691a614e4618f82b2a7031ca4325869aa6ff0044a01535f8c9642aa9a3c1a5017543be877839ca66f0b8c120526f840e49ba98dc089034a030a98ac7e7076d4c460de80c0a08341048978830a4df1cec9378830a61b2b543258ad28157007c05d40a78156000c05352db805a4b6a971c46115894b6e037876310f94b168eb858095334b141a4833b15314b16545834315554b065078a21067e2832940c08b017d49ee0dc93a6a4d7193c3268af0a4bf045c1585249807602fa914c20b037d488e960839ea423006413751e3812609ba8e7c127032946d6204935e8b4b19e42d24ce1840633828b3c031279534c63948d30a2bb10349c8511b88c24b8a88ac2012629444e273911a8f170d0c3c550ada66e42b2888c4b723e932a608d8ca890f3147443c510781fe4baa871c031044930fe0198c3e8d630db435850bb8a3a4c4285bc0cf24f513fe0ba84fea107148c908489f8aca227a119c24f0465367601c93a89b2b0d1498d4d8d83fe49226c0c20124d50e8e10a914487130e241d148318e7620c2649c0d722b12c0e2b78b0289df13bc6494d7580720e7a6b8c35906c205ec19b4d5f808610b490c4d5b948611845244d4f810242da6a3c4b923e9350e28084008b4b169c2d2909d004a0f0c26f4d3b821e04ba69bc3eb01b6114269ac68125b534c627493e89a3319a416c4d158a8e499a3ffc57f0ffe111a685c17d0a1d341e0f481e1038133de2ef840299d301840fd4ce585920aec74e4ce186e6453c4454cdb8416034c0fd4ccf999e0af41678fa0999f4efc7724cb3a366420c1204ca983de07b4653c639056511e62738478906f20dc4094bd98aca15a45ec42d185460b42646c60d0b5116262a183e725a216240ef81e30a221c54864489b8e76226a618c0950a0a1002601c08b04e12fde38687150dd12fce39e86a6973f08341c34b97894612ec25c8c8d1a5921e60b78201033111e6399930a8743212c3eb823684c30e840f381ef17ee2e5c1308c370146048c23c88790382028c6c4818f0e421c3c2b6857313da27746b3862308be27ba43cc7210e1e15cca098d530c4621e46b34261972e2fdc9fd83a10e421c3c2b98b9f04c230cc6be80a3282611e46a786231ac621e6220861f171909861d08b970996098409180a320f621e4618426187422fdc1cc83ad0b8e09841e84b9f87422e5c5cf849d099614542b6857103ce07bc5f989e90382048c0518bb30aee30c25f9c49d099615b42b88ca70a3a2eca5cfc515172e4fec2b681e703de30cc051818f024611e40e08bf31ac52e5e5fb93fb173e0e849aa8beb0e421c3c2b885730c46300c6b58d7d1aae187c22084cb172d300e390870f0c4615b42b98ca91966353c6018d62996715c4265849d09ee2ed430f8d4a9953329c390870f0c4615b42b78d630c3e15dc5f14ca78ae215bc265849d17612e7e5fb935517d64fec1d0856f0ae6354c6c48d7909ee41ec6b3861f08822e7a650c4cb2679327638b81ef0666321c19b4c998612058252cca5909ce297264bc635276532369fd8d1c991318d432c4c87836e470a641d3ef13d931fe1be8c7a98df2e345e1846112e530ae93091f489df13bc6464c1d800247d2277c4ef17ef0e841d683c889df13bc60e8bf7191e306e9aa922897ef2fdc64183a10ada15cc83d8c87180715dc30f8441174913be051847917ee320c1d0857109de4fec644907b0996321c30f8bb489df0e84387871d0ae61a9c2778b8f0882321a5fbc3a1075a2fdca0983c897ef0e841d68c03183a2fdc0514c0397d60f225fbc3a1075a11e41e48123191e15b40f381ef17d630740e0818f190e2fce2bb89ec89df325c3468c8c84c31c3c38e82cf05920b1415e8261192e34346768bf719a5098615e82c5059211e41d0856f0ae6300c5f98c7f19e2336465e805b05ba4eec8f1863505620abc11d859b1a3a007c188831d04ea100c6508d15010a17741be8261061e1eac342882b09dd2fce2d5847907424fec61590df28262fcc2658c1a98574fec1d084790e421c3c2b68c1b099635f46b185770c46187c5e14c1b8ae22b2a601c2bd058a0b2401a8479074215bc2b98ce5191a340c665805b23c618d416e93bb047635e415882af0b3609d4084801f06220c742018ca91aa6177404282610f561e0c094818b00f64bac6014c0d8d0a460223ccc0d27f611e425c84ad1af111e660693fb08f234742518d20981b11e460682cf1a59303623c81230ae215bc26191cf072e45745f8c2bd19a511e61d084790b2e46d42d58bf12452504c5f984af181911e61d0847921be504c60184bb09462fcc9fd8c0d9abe333c6214c039aa630dc6228d6697e730cc6a78c451ac52fc65f88d99095e35f25f8c4c1095236125bcc7ef0f4111e623c93fb16f2) (q (ReplayFast.packedGroup 6 0x53de0108400a9eb1824a79c73f0c4553c63298bf2a9df19d426f54ed8e8e160aa73c5bd0e4952162ca85a129095126a2494e6a9d746240e054e9825a04ac1b891f703f605e492854858d825212a73ca5f0c9e29c281ac21d05150de610183788f774c74079415d8282057234fc6330925073634f837a839707340e587ba85b31f4c3e787bd0f8640d416c54e58e2a1c2431153bd829a34d486e87632779098613082c0a9c70854a45c74721a5504639b941096270cfc4c949cb93962c4c1a28b369a8f26545208345145d2c7e58f948a93fb14b428b89fc805300a46a351138a2e444a92dc60324b544460169110a9c31d1c98b543b8d8650ea3b1c5c10ec54bde1a992f688fb0e3c23e54df8c2a182414b487190e25022a6ec03722b9536e7f982491e21536612982451e7544f621084091c812126424913ca9af3f941248f0ca9ab535420c84211c79535672184271f79534e399857c9f7710247dd54d182fa4c92a67c2451e6953361248f16a997109420b8e42a9933c4c1248ff6a98f00ec90cc42f24315316232845b11e5530e5568ab508be2ada546ca9b151a26aaa60c2491cdd52fe798824920c952f60a981fa9ddb228476584b9093e3bb2a5dd02904923c7a83cc05b296906760ce8a1c9d7b189c75e504da05e09247924f419e3209248034f2da09a09247964e839d0609247674e599e4e092481e4b0fa0f209247a04a3382de05b45194b0196020bec1838b0e9b97372c12a82471e7d16ee2dd823c9b93383c1248dc8833b067450948499092108420c8e58a31f45b48c78d4e96032d3c17f8b00a97312f41ce536b810a4daaa5bca9f135e0cf45474dcb9b960924708515b848e38b2029c05322b536866d082491b553c565688acf08be2af26f3d09923c1373637593550ddd36fe78a8dbf04a609146e64dbf9b7e379a78ac25104aa091c78a54b58b7645026eac5bb050645026dfc2491b7d0f8e3ed90c307c536f66ea82491b7952cea598df704923702a59c24704aa3c8aa56c33d295952c6a588dc784a2371aa58cf0d048e3782950c4492541371e1228dc68313008c11091c703113bee12a82471df5112612a82471e69031622480c4a95f42640b2407390fa00b403954938c7e524a6dac0351b6921c639b8870a95b05b494a500da01a406481491671ca12a3619e8a8ca957046424a53a98cce4ea2a54c0170042030aa53c73906f55296103873b0b0244bc9125463a38e518c8d6513183c207c408144cf8cce133a58fcb1f067e0d2c4e04b1f963e0cf45024b218d7205bc29384fc940f3604898831a938b281c19f834b1389281e503833d16411f261a091250f924bc29d3c733274d4b1639984e7258a11e2a50c7c512a54b5e0f481f1013242623ddc7bb1a311f2e1b2866905f20a8c38387c10f96485e68c903583a60c62485c2051215399632484e90a564b5a4a2ce65085240d2485c09f0a62485a3e2d4a112160d144a247bb8f8a1eea8e9d1d30b51274e1a0834313a524261a3833b1211528e3c28860a9430cfc1a58908a93f11745d2549d85923b92a4dcfe50d1a3f9aa4ccfe1292f419c3479064a92b081c2c040ef81de15faa49c11f093152463cb86d10d2d501e39687fea6c700449b153918e461c8438d82f103f64e443918721022e501aa47ce4b084e3f12a46c73506ed522e4e78b15068a2d42a44c2bb1f41521e7c082bf203d521632e86e8a90716e41e24b178c6a0ac24e8c0d708a1270e4e18b17068227429d4c735275144660159118a903018c1214b0b8cce19a4585547f9db2103476349c786760d1c1a489c6a8fb044c84049c3868e0cec4e142438e461c54390870d048551ee2ef83fe9ab7022404381fa9247356ca3d8922a1e71c8c3909471170a43caa3dc459124151e6008801301c551de2f0826ea8eb0a8c96a54738a622912a13c09303f5090e8d98242a08314b482053e984024fa29f3c4e927cd485627394268aa7154c90a54478c961ccca2354718bc209b2a37c7150e1a1baa0cac531032951b64468830a8d70d1c97853aba7560f22a34c33b1419519e08993408c2f16742d08616a8cb078426e50b788b242da175c3470676269a0a4c2ed05d605248a051e38662478c1995463830609baa2dc7150e360aaca2d82f0a8c3509c49e478f8a721e3aa2fccf7086d51760b6834122fd516e0f48336a3af087411082ea8d3b475c34e5447a88e15f2646c611191951664db834b15dd515e1a689a8a8ab08841cb863f0b51236e46c88db0b51514e0a0830b23451a86319865c8d3b1a8437b869ca8a3192436e544f8402242a9f3c7330c9a14a49f3544d8a921442a25c64f024e1312a24c64d0c962982a23c84310822224428869b0df64652a12c4df284a13625c2c08f04dd1ff63268b8489ff13fc3fe90b6a88b1ae40b7878f8dba1e3c0cb5443a6661e22a20c34b13694f9e9f38578a87f1554377543d82fa152c288543b8a9a4912a1cc7330b0150de00f801b01c550d635d92d6a867053417853e9869a4fa26adc57508ce356aa18c13909a150be386871b0d4d479e8f3857ea85b11ac22f8930a8570d4415954298e5a14ac2be54278a660d2c8205425828e1262a11c1e905e15086288850b030246a2a0cd1712315502639b858085b71ef416d53ff80564ffaa03c11b03f550160c3817f0931445e0158c81009a) (ReplayFast.packedGroup 6 0x354404680bd03720b3c63248378ad615942368803078e1f9c9ad8d38906b15ac2b28405085a11b46a8880321864f12419c68d0ad21594278454d8ad215949eb449b8c3e153441b856b0aca11b44048839031620cc24d8834906f108420e8c39106b0b2c1678c2303763062419c5670aca126c61c86d70a81153624d83a9059e153460c480d8b664d6c34687e71269153615f812f0226307a24dc56b0aca187c210846d100a202c432885f0be617dc2c6864b0b9511be3d685a508de30f41d2849b059e0afc6368ccd008a1fda24dc4210936364c16782cb18da06ec684449b831600c42b585670aca1b5c85585411ab220ec3b79349059632b4684919706a62aea237c7ad0b4a11bc2028431085a364c6ac86d7278a430c43190ce88df1eb402185a50ace1594406818b106e15346c986d708de150403e808d1066126c6ac454d8ace15940de854d1a121b645bd8547170111be2b585670aca1b5c2a08835100a442c2374837883a364c0dc82cf18d920363d680430ad6159c2b280c300fa02346ac85d908120f943f988052a2611ba3d6c5a518964df43d684210812309c6898d8f059e314c02092188f5b4df462585a50ad6159440688371006218c237846d01ca18645fd842f1a2617648b58cef037a4f143fc87ad059e314c8e18c9f1b3621da5fdc0e51b1e030241bc5952186203c9e28d1326b220dc68d480d9896309c62585a50b2e15ac2b28bfb08de20343b78031059e4dd416582bf18a6327c6778cbb02264f025fdcc4b0b4a03ac5fd82cf058e335c62955298c9e42aaa89c0e501814df62d28c4b1a4610742b485651a3e12cc620883525b720942764ceb811a010405f43df811a02fa001c7eb0fce1fd43ed83df00060e7a2a6c5670aca15349098b76996315ac2b38cb09897169420c8ceb101e312c2558d969897106486193c50b2e312c96d839b26fa1f8296dc4b7097a4b6a9bec839105215a42b284ed18824b6e6c38d77274635426cdc275053131062b385651881312e20c8d9b2a2a186416582cf058e313c2458c4a9b37039420c95129b2f159c2b486270909363e0dc81bd18a60b3467748378c4e159c2b484850942347a253c5670ad2189c2538d8f106e12126c7c5670aca1b5c253853c9b0702340124cd782b2335a695c08921c131ce04580248fb3159c2b484ab0c4e1f641ce4c418dae14f23ecd1d9090916963ec85a5083234aa2d2c5a518e631046c18d8f1abb15a42b284a309da32546a2c80f104531063ec8d450b2a108420e84091882365c9ac8d5c9a8b1f642028d4526a231026a2c4210fb1305641487ec913b021c04690c88fb31f6469585a518e615ac2b3937d182a366c96d8803101a1f9c861876f26b63514a968c4101d654a444e8cb11ab92276215889d1b2d54b69ad8d45278a3574216952984aa290e2b5856914860eec52353c58ad6159c2ec83dca6fb366c96d88030fce1f64695935b078e35129adc56b0ad24d6a96dcd9b0aca15ac9be47d98b4a31cc3ec8d8e99d71f6c6ba47d98ad2159425c940f0fb132c604183de992b159c2b48109090d16966cd85a51aba4b6c2b585670bb20f74861886326e1169696d8ceb1a5601142b585650b4a0eac2c9952f1b361e6c432861f08da200c3f38c952a52310264ad0e3190243e41248c1519623254a9693c48b4b4b6c6758d2b008a0e442b38d970b4a43042cb85991b36187c6c7953316c645c424e8d82aa67365c2b585651b1e54745b28b5916fa127495283f51b0654c608a80248b4b365c6758d2b008a0e442b585690aca16941f783ed07ce54744798b8b172a42746c7849d1b06123c8e9c391074a474a2d2d51d1b2e33ac695856b0ace15a42b28bcf173a2eec1f580451b1e12746c181150b4a45c2a97d2db0ad61594402846d0c3e366a9cbc04d07654b6e2048d5d0842310404692db037210746cb52db99d634ac022939699d715ac2b48ceb182a4b6c6a2804d07661f9c3ed841910f9544e2b585652a254b6e20c8d8f19d6305496d8c9500ce0e4c10e856b0ace15946ba87db0fba430c407880508de03ac62080412a5e009403e808d07be3572a97c5670ad2041408a8d83093e121a675c4190ad215946ba87e1105205646758d8f09e21a546cd552d8ad615a4023805d07663512a89cd752a2611baa8ac56b0aca5452a95c62b091954a60dc9218a6fb187c23652db8096091c96d80e501d631049be8405082e54a4060537d805a4df41cf55298372365a96dc24700964b6c202841b082e310493d8d96aa4f1a542e8407580ea468aa92c7a31901134ea0492a709a5548e39b857eaa43194c32a8c8caa3f0dbc33b8724a79b025c9e6551d842a1612a8dc67d09bd4ba619292e8aa3318e415752e782da4b9c18d46378c7618dc392551796d6192c5b455159aea544c23647c985461f22a89c8070fbd18be318862f0e49468636283368af31cb4295864f0d7646842bc51eb819e47aaa88c6030452222aa87d1490fa20dcaa86c6730ce216a2a80c2032a01542e7f48ff509563f02a84c30b2161541e33a9505877644dca81c1f108a9436e05290db2769540698e80f4a9ff0eec1e854258d861afc3898bf30caa50941e09142a9f31cdca7c54fd8e7a1ba2a7dc3bb25f51a5e398846b29f2210c422888910a61a5c381c7030c4153e6102846b0b01029e2fb927f014d))))) (q (q (q (ReplayFast.packedGroup 6 0xe442b48565174f2ecc24788fb13a129a61fc82cd126a16945348ba6975320345d94ba78ad215941e88b9d87762eca534c56b0ad20f1c97d8d411afe365c40887e90762447c2d6924d192124d649a85a508de052c1fc8a69059a2e746c584bb18d92e7626083910ad21594022811521822e745d783bb077e23f401286c725a52e7608a80450a9604ba57ec70d089d24d62d282cd173a0b346c544c187ce430402284c1126a140457e84bb095e35da57ecc6509423182534c3f9029611bc1de8611089e0f9c2a6c54d21810fe62b5856508de0b345348afd07f22e2c2d28d8b182235642598d9321be30f4075802721b52e762508d7e87f315ac2b283f9171523d60c0802487f32bf4534856b0aca23d44798569172a052c166846f0b4a362c1e884a107860f046bf8491091e14042d483f9004a01142608934961b2c3425b84b30942348c2808d1a961b347c25584bd1aee14046c34afd87a629a62d2846f059a052c534856b0aca2e2c1e5c3cb1b1529a62b585650ad22e541e3803f1b162e2c86084b31b2615245d4814329de19245d349d1991a113c22a83f303e2546c2d444a783d6112c289414b8ad6159c2b485650296129c5e78b9d0936203626d84d903e21c6c22a44a78ace15a4253880d0ad2159c95684a717aa2c342d244a7a55a052c2d289d114d22bf41dd84a695fb522c33a946493a34ab40a585a515fa137426c81e129160eec4e84afd8ad6159c385871b21a6078c57e90c917112bf60a5870b21a6078426d83930b0645e433e86750cf24ab42378afd0b492f96a7b85a895fb159c4e8855f11f2302a0a5c5670ad2052c57e8be5255a2f525f2c14b0ad2159c57e85a522fa1d1c5e98b0d8c922ec257ec14b0b4a29a41dd8afd29c6274257ed2ad029529a610a948b21a61c2c386874109be540c4e8c56b0ace129c5c443cb896e349a0a5c5650ace2eec2b285670ad62e7424d92fb15fa15a45e78d35161a11bc2d2814b16ee0f2c5f184691306274406b84550e36177c26f84012902004c8608a690452322c25b8c7c879715ac2b38565173a15a45e786092a0e19345f2414b8aca159c2b58b9d09364bec57e8569179e34d458688ff072e34dc60c81f1213a052c22a83a704860f2c01e8a6904523a1a60cd51b226e1c6c33c844f18170fa42d44c01889e114438d8bd983e213825d7c44f08a21c549634b5f830e4962404c56b0ad220224c0c96d08d22ed2364cb7316ea19245b044a78ad6159c25346c78d8e1b242d448338c124322413c41d0832348a406d4e317a520265c38b990c922e6a401c9810c9225fa3f7cb5f0c922d72253cba10c922e8a239c27b0ec50b362d28c4f0c3e11bc2b58565059a2ebc2538473100616cc9ad87eb0fde217c40385cb08da1a342108c0b1a3d200e6878d2f0756153601f83d0894f187c2b58565083a11b440188090fce20e49ad8c41096634e2239cd87101a34f2166c5a5189e187c2b585690aca20cc23982cd17b210742538d770d1a12cc2368c2309d511ce2b485651a3e346c34684a1180213aa166c8330c3e11bc2d2856b0aca2ebc2a68d771aa210ac8fe8c65095e365c408880508da11cc166842101ca340461a81bd0086023405e454d8c3e2ebc23785a50a9a12ec2508c611a9a10ac8fe454d8b4a187c237856b0aca15344118827101e201c6cb846d080a47f41678c6097b3361c6bd84a1183120ce2d2861f17b215ac2b28c1f08da20244148832983f187c5d785a5189e10742108c1f1a26348c613850126b216848b882cf18a5307e210841d0c3e2ebc2d28c59187230b42809493057e307a62cc40508de4d425eccc4f08de347c5ec841d0842361c605d0df18692f666278d1f17b20f1c6054bd997b21692627c61f08325452001c56b0ace000a625c8390a7d308e40388269833361c6bd854d180335146cb493598d212ec6c344c1896613046324835900e1faa3d6c03319621fc41cf43e58ad6159c04285dd07c9126e2b585670ad215945e783bb173911be3d685a508de20d424d89350c3e2ebc15f82cb059e30046af81b9037a313a600ccc119ea31640de947c926b187c5d789351aaa0b2c1678d0518d206dc6af4bd984aa187c2b5856508da2014405886510be17442e6864b0b1a17ba5d7c56b0aca10249e2846d16e320143f949358c3e15ac2b2841d0dae11b4402880b10ca217c2f7858d04aa4e2a41ac46f0b4a1eb430f849b0ad6159441a8935080a10c4216846d100620248618829278a15342598d54926b1eb42d2846f106a24d4346849b013615ac0eb86f916e21d2c8b0932b0c46160c8bc871b0e2a182428a93110d4e1bac5d789e5166a1b6494a4b718b4a1eb42378835126a1a345b8856b0ad215945ca8bd917f718245d2c7450c452dc62d287ad08de20d449a868d093616542b5856516e20f1c5bd8ba70c12456431181f126592dee3a286750d4d2dc62b5856507a20eec89f8b590812300249ac46f0b4a1a343d6861f0936164c2b585690aca0e9449a8b7117ae53fc5d24b7180860f445b8942f29c2522c3a381e3041e1a9c05e93630cea02349a14b718ad615a45d594ff17b924d623785a50d1a187c2b58569126a2dc45ad8b83285e541a49ac5a50f5a11bc24d841d081220dc6aa80ff26220b2c67a4837811a43ea41ac49b0c3e010c60580ff106a20dc20e84091b0e) (ReplayFast.packedGroup 6 0x1e6c3aa82c1271a35aa0edc46b14a5075e61d8031044a1e843f1838903ae36649fd8d7d093e36220ebc4c30956075c635406f987601bc6ab81cb006208943d0876d283a32ac8b68d6a80df30ec2b8857300de091c64791f91a7e01a461d81f90ada15c40f3857303b635ac0818d890882259c4b284e312c501be1688031044a1e843b281db00dd0b462b88573009601341ec41db81d635aa0ebd3f71af9072e160825304aa09246738c0f04c23664167815918d505ce232952282e310b402180bc82671d4c112405585f20a8c33486bb0e52192c16c855f03961edc443889311060b449c086990dba00d425a851502661f1c6ca8319062e07540e981d702e205cc2ed8d190f961efc3e0861b0b5e076c12a824902521dec3bf877d21da20942f9852f09da0b5c3c887510c5a132c02a42d791aa086c45888e9041f083c2c541db806a08949f087a08267192c35d872905460be42af88930dba145433488870d321edc1689381006a048c16c81cb11060b4c34287bd05ae346412485b50262076c09987cb0bf2186c37b861304360c3c8e546f7896a14cc09494a30b99184e5358a3d0e9a188a0e5c2f90546072a2afc7b90f86485a2a8d4f9225e529a2a7c5211129130629192c8894f0d448d6446f8dee1bd423b84d109fa105e417881e83ef0dc4309872483a315142d585850b06077c3a393530e09052e20b87ef082e4ab40e8814b0b5622342b3856b03ee105c2b48b9308de430401f920b094e157a237c54f042a434ca45870b1006195a0e8c41722c207dc0a586430dfe15ac2b381d703a21be42b4882717262cbc446851509822e8c10a948b17422e24237855113be0d2c3c7880d02460bcc0a191ca88df07dc2b5856708dd130620b81f70ad6159c2a7846f96ae11bc8a984c0911b547420b4827882e1fbe2a287ef0295151e2a3923e8fdf538c32d45458e8215142c147058a1e1c242c14185830a23d22d2c03b1b05138633a92d88983108420c8c26894f050c229c20902bd105e0fb856b0aca2b0a0fbc1f707f21384253858903ee1d3c3a08747082e052c32186ff03a21be42b4888d08a613045918b752a3a14542a3865713ae16ac1a5880d07920c1c52144c1911a129c0fb874f0e821d2c3a38417029615a432b85ab0982209c2a387050b4a2f7a382c14b104e140432186ff03ae074437c85690e0a17b420c89f9168a346c68f834b09461e3a382c5690bda2ed2229c88d094e16240fb87410e961d1c2b48bdd08a62f82253c1f7126a1d3c38284a7082e159c2b487ef05e6240249ac1f70ace15942b489348e0b07dc2b385690aca1c1449ac3f9179d1c16253856903ee1d2c2b3888d17a21d3c3828b42911b0fe40fb47058296190c38281d10df2187c44649018e16050c10a941902c1129e0fb83f90ace15a42b28bcf0e8e2f4a20bc1f7094e1d3c3a08747082e052c31a870b0c861bfc2b381d10df215a44808bd516862f4ca8e8515126a203417982fd243a2c2249ac5670ad20ce41a5833f13ea422c58e480d8dba4994a4644a78aca105c2b381f70e161c340a586330ad22f3c1dd880c882f052c31981f70e1a1c2438585690aca129c1f389350a1e342c0f4898113a2137420b8bb313ee14dc6bd84a3093e31a49058d2293a326040fb87090e1a052c31984a707ce24d428781eb08aa15a42b283bb16dd26060fb8709029618cc49a850f03be161249ac1f702961b8c384870d0c66129c1f38901126a26043a2865a894f113c25390c8930315a42b28bd717b617b45b7493583ee052c37187470cb524060fb814b0c661c2c8c5480d97b211523f7cb43060e298a2a6c18716be125c2a646c9a18221222b1c1870a9b1b341994507861a084c1c341f7a2fa07dc270c5690aca2b621cac675226d07de0fb87ef03e2052c2b38565072a240447f83bb126a30641e5c54d07910e563f781e321a507de3f783cb130213844068507089e14041f9867d03ee158c0a5862f0aca0e5436489358b560f221cac395002e166486083c8911b0dec4468698872b0e540a5893513a1105e0a58d87082e107c68f8c350b5641f2406c3cb0fde138440685078e26135c25344e183ee07c42b1872507761384283844e93030f2c1f392b8926b16ac4134809924e11a453548038c66462a3f7c3cb25791b261ca86330a0216a42c188ec8b4b106430f8d268983052c2d5846e87971c6c96542cd891e13720a5c2cd22fa0b34a8e814b059a0f2c3a0874b0ad6150c2608b91171a17b45a944c182960b342a183cb0e821d2c3a385a50ad61fbc26085ed159113065d68649175511be20484191a250f2e1e583f98e1a1c2ca8243cb859a052c2b5856907960fe43a3874b0e822e645f08bdd0b12114e2f68b7287f345f416643cb859a052c23785a50ad615a41fc86c90c920f2c2c190d30a8a078c5cd84c121910f2e2d286c90c920fe4166814b08de15ac2b4874b0e822e6c2c48b750796114c260c4c116191b262b58569170e052c16685890ad22d848be874b0e822ed42f68bb887f31a14166814b0b4a15a43868583262e150c2a286c9101218244c083cb8d0a1924401846917bd0e5e186829c859b169449a8397059a0f2a1cbc3f90ad215945ce839707f215a42b28ba8872f0fe40a5846f0ad215941cb8ba707f215a42b28b9c926b0fe40a5846f0ad2159449a8a69173a)) (q (ReplayFast.packedGroup 6 0x4c5a764c0e10c2a18b220bc66f082d3a761248e549d2f40b415f8f84995b149c6564e8788ca14c490f4e5d9e4a091c6fc4d77830e35da6cdc30d0cb5366639a95009b2b0e44108812d24a24c7c05681029b270aa419b4d8f8c2a51ea6c5c333065e17945aa4d8987221d147944a658b1a317a52cca6514b1361e2da82490b9d31862358465125d228676588a11dda31826c1c72f28020dd26bfc73b2a0135f61a489da8b6f14cc44d4053871616dc086805297cf148c29c852d17cd35ee10081ff03fa25326bbc221043e1b3419b4d6b872207c406d80df02ca17d40b04d5987f244e26abc349068e27ca6aac30d053d3546294889a9a9b1d1435343a18e760e82692c66f1a49200640090b69a8b4be48924d418e921d1414d4d3f86c605bc9cf4d3d8e5a15f269cc34f173d34be10983090e860d441c341d389a2074c8e84d278cd20bf434d44179a4a105c2a74d2588ee50c262cc45918b10e861d094949a4751b49854d1f868a47b268cc709070d343e7748ecd0946410a684c49d1d911ee61a587b896472c8c25b849f1fdd341610481bf1a0307a40b04cf58e5e5402677d025093e4022673c7cf294d335e25184b9200133369498378998307fc0b78196995b1ae439786dc995707bc3924c9188822afc3f893b4991f05ec1974c8b8ad2159c2464c7d85960b247794c73a2c2156a636c02b22120892635c5d9081a17ca634c2471e75319688191f487c702142ee83e298c33bcc256907098b3146427f4c53840a03ca458c53304021cb42719083253615f2446c8b11119313e06584630bfe17248f24c3d85ca090261dc3550a0d30e612a915a8f1f0d442834751841a0d548d5447b881a41521c9c1270c9e1e3a09ac751026a11ec268439187220e4c1e44c358c12113a28fd29124ba147a22bc0e108ad30b6a0a912d0236435a31dc63b092530ae18592ae984f08249814c238a72276260fcfe70586407a60cc30923b5304687081c0981f080428e91e6981702542014beb8a5e14a45304be18c66197a5efcef3057e3a725edc2c7058640aa320c7090c812f6639e86ae97ab14042ad4bd38de6186a5e8c1b9247d2ed649c92e315cd295652a846114d52eb63fd925a975324d408f90dc974f10347ea4ba38e7a197a5d0c147137d2e7631984989737023c04885e897271c6c38686ae87ef036c1fb4b758ca619542d44b6b807230aa5abc79b0b1a4dca5a9c20929d205825a2d2b7168a3ad425b8ec4968b12e425d900896870dc406c809503f52c661a68b1894cf13a42718a66965f1d0c9dc4b239f7e12847e34b1d84de09ac586c5e506652c260dd812e8b7b16f433a83c4957f106c019839e94d3087c02e8393007631ca529c41914a5298e1e2859b0805294e20490369487117452949f9923e0bf448d43f787ee43224fac6092905275606b883293a3050c4dfc67509b92606102943892cb05049df49358d0250ca480c501292523d69c2919090ff084c0ae479586860a8c96f931325a909362da824c8497012c125461b8c3647e2118c2490461092e1258070876f109c21083b71f151e0e04b85e704dd11fe31b8498876f23d43c18421082a10a42028f9d1d363e548fe920b0b2e3e847cf93a31f323e6c26585b307161a34250862710fe002c1db87ed0fce1fa442788570f2a11fc32848f58842101421484150f063e7c7ce8e9b1f2a3e448fe920b078e165c7d08dd91f36095434690e30f3e1e6c42787550ba217b485984a127463e6243fc6270b66132c34684891022203c3aa887f27a51e0e2108415085210143c18015003e43042ca89008f0723d43c1490b8b56197a47ac8f51216108420a8429094624d47ce88d51f2924d62108f98921710142108415085216842cb90c10026240647a878309463e747ca8d431f3123d62108f9a8f0710847cf88f5005e320412a87a127fe1e0c3b2809f00e2002c09448f5824610846ec8405084200fc8538cce91d318cc46ac501093122c615f82cb059e3a5a446c88d057a0b247c4488d9d8a0aec750488788ee1bf426048838cee542242ad22701e1209e0b683450331141e3a48506903f1d0c1aa943e903316542d0865e901b095488b480383864d540df47fd938e274c4df47ef8b6a4dba3e5c43123f91f1e1518f6c8cdb15c493e466b8c720ad218dc7c302da0c6c1a29333222a19ac33688548f830a048a045f5807a54c20e7c5d9081217d207bc27b279e20f2078c0f1039e03da3dfc57d098e206442047b98e5e05bc29392948f6f0fb4a1047918a2a086a3bfc6c522ed1df6233890a8ef7164c2ce865e847b08f411d859b242101561a180548ea709ac04794268e8f0c1c11b4705a4ba03d237fd5170c9e1ff237cd0390842106472e46f7a60e2bb2316c21f2069186e86e8a3e8c274a340df455fa212438a203c5b50b990f661b6836f05590c6601e8d3b0346438218bc5db0be90b5e4ea8b6b0a662d920fcd27f2691072e040875080df35ac16081cb1a4a07e469f83c7181e32043ce90ed00de2fac9b88d5685a3119456141f9839634940378d6b17d6355c2b8857308822afc03781cb1a4a2fac6ab8d6b088215b42b98ac3039634940378d6b17d6355c22085731b12138c55e41cb807201bc2b78573039608943d087e3073e10148a9840683af118c561406f839601bc6078c3b03ae34941e38d3f21c6) (ReplayFast.packedGroup 6 0x489439d8603019e1f540b988470452230449a83312392160428a845902ea231a198c221043a24d446788d30b4e16642d1859f09ce236a0bac0b702ea10e216ac0c706aa23da0bac8df0805031e19888d729ea0cc406385a302ea00841ff943b09821b2446388c911a231643d9417591ae13042be80c706621b241b48221043a155439c874f2506159c0ba88e11146032410288e50136239c464860308c24a44944877102621ebc3e182f11116449416a88c091cf235ca7a833091cb0cc406388d70e7e29dc01085a311ca44e420148e58662031c2aa843891c30cc446b873f018e29dc2aa80210b4653d405b84030871237e8d48b0291af23b447384c10afa1b24110821d117608a4475457d8afa031c46b88c7016e15f4063833111ae238446348d7818e0cc446f921311a6119422c88d729ea232246fc57d018e0cc446f80b711c31554992807b2479237e4638221043e0cc48e388c30afa0394010821d11be0c4c78083b71c6a43ec8228dd891bf231c2cc821f002e237c717842721823d7246fc21f043a3be401090fb1ba6091c45d48bf880a071c0e2908d128a482c37840d781ae432243ac4671aa11ce6198873f018e29dc468457d8d9215f439c47b3a426234a3a7c0c72532234a2bec8bb0982141c47386c90452169c1108599043a0a8c165865d1e0913061988221043e471c461431597ca2122063c331255a031a10bc2bb1cf9065e0a58ca28313052c6624173a44a453c13c40c7818e088410f8331238e1d3a063c8d311560804110821f0662471c46188e50d92008410e88fb117e3bfc18a88750526085c46b860111be3c840b987b304f2031c0cb818911a24cec2d38023043a232c24c8f1d08ee205446741978662166410e80170a9252a446390c11c4e109c78c41738f9a1e3442387370402088410f8331238e230c0b6821d02e63c840cb857d118e152446588d10946130243ac8ab0d92087446292250faa1f3c3e687af23d6232406b88ed13aa0f5478d887511a228aca5488c70842389a43ac51d10e922fe36488bf0442087449a88cf11de238447648ef8526231445d8245049223bc46c84e7275123ee47d86c911fe22fe45f88c091ff1b2413a88e1052923ee110821f0662471c46186c904ea087477f82950546239a472c8bb0442087c19891c70e9e23923e3c33b05ea1f1a47cc14b19f5236e44188da91ef1b2439cc27505290cc619887390d9209d446288dd1176230c19f8295043a01eca5948f382820bc2478c6670f2d23be364821d0452220c46048ed8d9209d414b433191ba088410f832f02f60cc445548e380664d22198c73906620d2c46243318d92238c19888bf845222ea198c21d04423bfc10f832f02f60cc43598d770e72231445d88d111560bec29382bf1b051ce6110821f11761ce41988709117d1ce636488e7117608a4110821d11861ce4475c2a31dfd238e47188c091cf238446048e5843a087c77b82491eb5238e110821d043e0cc4197871328450e4e0b6839291c3088410e8c18917f1b242d382210b32087446e82130a0e0e1c46c86590612192c46082291e0a0aec79248b784ea439a459c213235522a6a6c94da8e9f230c1a088aa8e7323741a188c28d9322ec3a788d311521ce410e821f117e1b24305828b018e0814459873b116e226c2bf8dc7108a01a490d48df8a5a232a45bc60b29e6237429588ca916722fc364828f118922bea608e28915322fc45486c88e7322fc364873911530a444514739917e1d3c764873911a521e68d083568e73118446446c98e721b243a788bf1d9221e447688eb08be23ba43cc74f117e3b2443c88f708b2240a43cc74f117e3b24a6246c9917e168c76480210e720ffc2cc821d002e21e495080ff0d92231a43cc87911520874a6b821d299d22a610e825329ad21e643c88d6914b032ca80487991660a7a39cc739114a235c43c88a9115e22ce110821d2542056418688b30b9222d67cf82bd1dc522ce2d385990b46167c46d48af8b4e08842cc85a3043a167c28391db29ae236c17f88c091531ce446b8879114a0df445748798e9e22fc76488b310f222a2459c74f117e3b24235846311e522be3a788bf1d92169c2cc80210b4608742cf8017296201a445188c911a6032c39b820501ea313c3b8877511b61fec422924322560f5428a84390d5a463405d881f0cbd229639c829e90f3117c45247398e7222bc46b88bf051a22cc3a78ec910f2232446288ab11ba234c22f8533243d21e645f80d50c5a1c841b8887891670ce47b6854b29a121e605b820b0a9621e2457c7390a9222fc06a862d1aee1c54390870d051a0dc43778357016e082c43cc17d1822040a39cc8bf051a1d3c10e8ecb013603fc05b87391b9621e447f88fb117121e643c88b70a2e22d243cc51d0a5a23e239cc8bf1eda145445788d70e9e22fc764873911be489490f87d508be1e34459887911e1237e47f8f89117122be3a788bf1d92237c47388af11c62394470845f02de1cdc8e74ecb917e035488e88bf051a4fc247dc52311f51d3e45f8ecb0e9d3e260b792949edb0ce47b688c511560cf44614da18406529a3a7d17d117e1d3c6d04f6d8442087c197833103d61c543164da19b420a7a794d161053d3bb62a184029b43087410f860b0516078c2c54c3998723682766c33f06f13b2e06a862d0e1a))) (q (q (ReplayFast.packedGroup 6 0x101402292611a59318e15b82c719a5315e2b8857305e61c740fa8c6305de47e41618c5705b201bc9fd85710dce340c6798cff0996285a631c2f303ea079c3c3c78702c1315e387871d0d5e196a624c2c5058e31d2619c03d025d2b96097803d02c91e1e17982d900de424c4be878695af0b1c6c84acda3f60902535ca6b189a0b0c6284a6b858a0b2466a4a5b899625849b4933c8e431c8468682bb19a527f660b82bf17e9261664d8c5692c3132c88f4721857e0b2c65c44a58ade15c462493f51b0a318a16cc2d9159a0984241c24905810b6624182d90ada15bc252451d9ade2e2a27bc56d0ae2296452f44a59332297428e8a5a89072b342528483093a12a416c93fb12c215b42b782c1014641ec61b842d1ace13dc30f89fd17c515766618cc7088232fa252c483094a12746904483959a4fec2ae84830e1e318c6bc87210ada1c742b98d6314d601ec0ac82c129e61abc4c28ce294d72b349fd8d791ac615dc2b68c0915ae311c83d82c10c3e093c5354ad7875a0f42241cacd27f6120a566c55d0a2a1c5c38786e88abb0b64566855d24052b362b6856f17ce2b3428b852114092b362b7856d17ce27fc29589fa8abb0b642b6856f0aba4fb44f6455d8ada15bc2ae4ac188c22cb239dc07700490dde081829e85b30ddc16c8ac10a421cec28a87170e1e15b45758d4b0dd24fec63184b51af10dde39d8377024606dc9fb8d4b014630ca560cd530e770b641bb856f0a56145c560873b15ca0d545514ac18ae215bc56b473b85b2138c39d851706ee0ce42b78ac115c619341818d22958315bc2b98ac10e422b34937845f174a2b82566c56f0602286216cc56f159a38bc16c8ad488f3139c5e642d986ee0ce41aa8a9f0ae22b2c2b68acf0e760d4c54786bd040e0b6454081f50e3a11e417682a11a8911e62b88acb0e761af410382d915020bcc41887d30f9e22243e1912506162b4c15f84789c5f15b428d8ace9c4b33242658cbe8f03310c15f8c2086ef15bc1bb87811b8e379e56a851b1599371e295851715c91e063c08d4b8ada15c42b78ad915be11dc56747818f0214540f381ef03864fdc6b1478186ee14540f78961264a15b43c08d531a962b3a6a9c56d0ade2b7a6a5c56d0a422baa3c0c5730f02145c28d8b9108c225da3c0c56f0ae6352c23087809a9725bc295898686ef145438b870f0ddd0b6633782f505460b641bb49618ada352c6e38ab489ef354c27b8d7892b3258428d89589b8f15bc6a58aaf0a2e2aca592cb250a362caa6c2c2cf1b0931265f88c75057e31225f8c2cf17e1352e6e3841d0822352a6e3c56f0ae6454c9918423085230a26dec4e920911bb624c86330d7e1bb2178c2b305e13656297889a9b27193c29c86dc9aef19bca184d738126056ca5e4d6f88c2118c5e14d69836243526b2d2f31106424a1f1c40d07c635d2642cc85028e136a6b0c42f2621061e0c386cd27d60ccc3c1912116bd354672682bf1c613526361933697fb2ff464046218e6e1882011c023117534ce2d4815e99d301946744d17813e44ea68ac1870d9a4c8424b833299f730640e04cdf81be0092662c2051cc90e4e35d8392995b08240f481bf195702b405985a8994711ac102919e991b118c9e34c8589b234d433c82b098bb10b489f859520f9205e40b886a98b31b0c37546a98e361c343544c4f82563652617c0af02052d4e2dc94e687230e445a94b7587222dd22fac3910be916961c885a48d8f0e44363418587220612309c3910c2530661c8928c980b0e44a124be587225432581c39129d127561c8952093a70e44a5749358722379a481c39125ad23fe1c88c8c91f70e4498f48f78722494246cc391232523461c892ba91970e448ee48c5872245a20e4c3910391230e1c8914291830e4484d45a9872242622d3c391213900961c880248b330e442d443f987f245f21b9c6d70bed008e46080c706721b2413a82f70b320a5c14a88c500460d5c4558d7703fe23441b988cb0fa9166646082f711b2031c2d382210b3208741be8efd05460afc4618f1706a2197a477cb93174923b6327852b0db9236636482291183088410e88c123b6031c19c86c904ea0bcc1be830b052e0a5446288d900461cd41ab88ab06ea35dc3ea88d111971e340ba88ca91d73bec6de417382e610da473ce250492392a472c1ed19551cbe3978ecc91c30d2c65647ad881e1eb22a8c2070aa1237e0bf8d9291bb00e411248db8d86513243fc30910fd01d609f807482e302340b8460d8ce253c21fbc60d07ed0f6608983d891af052c62e48d38296345a467c14b180923260a58d6e918f052c6b448a3829632123d9c14b19bd1d3e0a58c2e8e73052c6a44603829635822d1c14b1ae515f60a58d328aa7052c6b244c1872209d436491f6866308048f340ef840a03ba18ac52728890b6e2f090f285ab0cec4e9417583fe51aa0b9c43d0a96100a011c0230722031c2d385990b46167c00b88d32532499c68a88c7037a430418a4023818e0ce40118175244a05ca0bac6c90442087449a88c104521f3c3d791eb257e2322011c023018e0ce436488cf118208a409c866f02e6489417d82db0fa5008e011817385262312011c5750046031c19c92250faa211c198820711ba50a44654023818e0ce436485a70442008c01085a3043a0d5416a855329ea231446988c9040e) (ReplayFast.packedGroup 6 0x38a67fccff1a2240bc34890289a231a3c34a902a9a1b08240df4d039dd2409c25f8ebe98b7316c42d4cff9f6e3ed43468fb099fb022c6c5826a99e7022405d4c3d8b7e30f2661ccc31ca933c60f581e3038533b60d981a703f533a6248855a99c710fc8664cdd8c324e2241ac83508e1336e104881499b33edc1678ea298c7318c80f4cd597ca15c2669c5a914bd332e0ad815312f133260ad815303f5331e16e936499871a3c72b4cbf92f202fa65ecc1903f5227e08980248203040407c81fa899f138c44f92a7099d2f862d58be0997305ec0e04cb591861ba2659c5a921ed329e15482690049328e0c2850e84e7166c1394c9da36a438a60acc1509d5326e38f87110d5531fe2ec855e98ef0254048889098eb0afc7cd4c67a6ea072c3b44c63859e3aea62bc2cf2055315631c82b098a3178c20145098a122392626c32d04e531262ec838d0c4e440487e4bdf97be0b3c15e8fa2988f1ac41b04c4398860b1415b8e9a98873aac15e8f7282ff060c0bf80248ce31aac33882b0986f1d542e84c098082053c0aa8979181202f40cf870e9853455c3b14c278c9e13a42959074984b23ec081420b8416057c65681bd226130861b7814103f5306e185867717b1305e10880d503f530468de8436981f0c748964c09804625e402088f70179301e260828a97ff09ec3c14bf980c6017c0fd4bf5888211b2168c45b05a12fc64628bef833e07ea5f6c4df29de48aa5cbc2f510612de6070915896cf024c0fd4b53841a05ec1a781be87fb0ffc1fe85e30a1d2d1e33a86ae96871a040a693bd1752009447d818303f501be0378ce8961301bc5a94b0380de35ca572c06f2a312b5e0378b4294cf01bc608447f80de11fa52fc06f184d0e4603783908ea701bc3a9466b80de19aa0fbc06f03ed27f60378d2a863301bc18c49c580de52aa4c2c06f194d25f60378b0292f301bc6ad463780de18da317c06f0c5d2346037951e918b01bc69d489180de43823c3c06f19651c960378cda8d6301bc358463980de18e2390c06f2605046603781188e3b01bc468470f80de4592144c06f0511194603790f48b9f01bc44845c780de46ca2b9c06f215915c603788c48adf01bc868410f80de043a2b6c06f0e4907ee03781fa8abb299c52f44f78e5251420bac1ff068e543c0ba44ef8412341c0b044a5860e13a42ab44838b1a0f82177c61f21f10b660de9106858300c49a242618196328a0fac79b0eaa4e220f7c16f181d079e18389c48147167432e406f8e420b6403781f503ce0bbc0af81bb0246120c25282610ada15bc2ad85590d9e101427784f703de044c9a0855d014612dc16040a38146310a160c2c10c4e30244bc8c468abb028c61442c19aea1f8442786510d1a0b020f7c48305de129413081ef19a633244fe8cbd18aa12844bc44f78e420b6403781bb024607bc0228c1b025e044c0518c2089df1c8416c806f03ea079c177815f0376120c252826103de15c42b983ad16ce504c022812f0226334c6648e250aba12845c3448383de0b640378ccb09de319c0899341014630da177c2ef02b2171c27782610e1e1c74353848309ed13be13082cf1b21120e38782610e3a1a9c5f8872105de120c63f84ee84c3098439082d900de25f460344f9884e4982130c2610582092456b93fb0f0e173c6148d1d1a4226142c984f91a22438c5bc8960930b1e1c0f785cf197a18d439082d900de1b9c32f45cf8e420b6403782c104c209245ff86e712fa4fec0f791810b560f1c342865f0b9e18d442b8cc9199626143f389608f0f098416082490f0e4fec5728d79095a2daa572c39904c20b041248787172e2daa56bc2d900de15bc39086e70ada06f42ad47878e420b64037897d0b8d1c8617787870e420b2463b47218e42098416082490f0e12942b6857119fe2b5c681803509462b9467891f50fba1d5452c8d8695cb0b640379355078e3094679916719f91e1e0f782d900de1e1c5fc8bf505922fbc089934101462fb23c3c78703de0b640378ae50146171c6659467186d2b961648d028f0f0b043908261049e2ffc3c385cf2a4a21823c3c24f0ada15c452c47218e421e1c6864a6b893e2daa3c3c2c903de334c63a811305b201bc051934118851c86165872080e300ac025824700e11c860f78cb9059e314408982d900de028c9a08c24894b11d49fd93f709490bbe3c382ef19da1c841658cd48f03011409747218f0e0b6403782ef19da0b3c62681bb03de32d40898ae48e2f044c58442ef8f0e07bc65a82d900de07d438e856f0ae618d41608261044e0bbc84982b1003e29ac373824912ae16542d5840319b23374206926083df0aec15e82a10e42171c16c806f12fa1e1c0f782bf19d907be05182d900de25f4150878105b201bc02081bb0e2e07bc1be8357066e327404580ff018610c41e947218e422b5e3c38cd518a2340c16c806f27ee33fc2b6856f014609846129355037233c42ac849f080a05644bc8bf889ef15b42b884f714b2299e5338a6c8f0f2b5c17981f503ce1c745a3822705de1e1a5a3c26115af315c182830105e61c3c38e8c4918c6044c60b803d15ae1aac16c806f0e1e15b42b881e7025e06ec1c38b3f168e138c5a74c1798ae0b1c1288c1698af315c6248c6302260b1c1618c9b1a192b960fa81e715c9326e16c806f037615b42b78559025e)) (q (ReplayFast.packedGroup 6 0x1b6470540d3950a08a453c40638526018c0698a0f030e082c1b78339004603ec0bd9468830f034c0c3932b1435061e06980630526283c0c3820b868e26420c3c0d300c60a4c50783491442282c1488a09067253d4509833b05ea283411b919d030e1f5450888011431034e99580d281f708440a08c210e4a040407d90e081a7034c148807b05b5034e149820b154a034c55484e9153d034e105829300c6008c06989a9069a3624555420b84161c8c03183390602034c5658c4685b70f443b182388417082c069821100460a4c148807b07a60f443b18dbf061e05040af8045025e24d400d82da8e47018c05b80d3852201ec1e880d30ec636fa105c20b00463622105c06306720a4403d83d128a61d8c6df82392542034c3c089c70aee061c8738dca81a701ec108802304160544627812d01a61c8c5f881029ac71b1481c4d278d8615b2565cacb0aad341e329865518d3232c3114acb8a2a1cfc5654c47868e26d2565d4e50ddd1e06a208aea85570cfc54942399b92095463440b786920d1c4dd406380c60aac11c88ef00c70aac1798293141e1e0450f8acb0f9e1ebc05b807b00c603949958a1b188e287c5cbc4e914291e0618582ab2656286c1498a0f14162e5c3e787af016e084403d80630046039486883d1188e341c50b89d126520f0c08a8c4f0f01341e1558c9389c62852623cdf3208a3c7a5a1cb4304a609446fb4b439f6a09546ef4add9e0e094c1228f2295b3130c257900095971cd41ba4935926a2b2c57484e515b12b2e82184e315b924d65698acb159d0b6e1b78b42855701ec031829107a21d8ca59406385b6018c8848239943e08e41498a0f06061cd41ba87cf0f5e02dc1558a0b211a42c2155c293141e0c0c39a83750fa62224693864d142908e6108932b1436139c50b807b228902de1488c931411018e16d802305260a44108807b267636fc11c8063126a050462394f30e3652d405b921d17f20d5c15593f8988f0d841ac8c4f01a6297a11ccdbf2676084401182930522341c85d814102ba164c2cd859d0c0e19fc11c8c4f1ac6311c657406385260a4411d85bb00c653cc1b0835902f61c9243cc87906c13a7672384211fc102de10880b7037604ac74e510985b623ba87ad4b50c45324e113876323d6324c50950cd9fe609546f14d738b264302683cdbf267608ec73e80111ae50d7660c835c90e739342148ff88b8f4cec2e342db9a0e21cc01182931b120c3c16d90cca08713a4565c4e715950b6e0a0802305260d5c36282110e7e0a44311913905b6237c821815f21ea420474ec1031d3a10f287ac549210204bc009804528bd4336149802310e6341c6c4830f06ae0db439f82910c4644e430390cca08703ec83c9042a19b0504108807b07a60f440af90cd217601145a194829b1318349ef86551b11341e011807b041606dc0d08c4f02a245343924bf38cee2fcc30686e10caa232c712420b8422057c1058cab1a0d41ee311913919ed21ce03d8023052621cc1b080b7229a02dc91e913121e921ce108802305261c8c1e890cd10e641ec898406587a201940af50f78a422b7a87ac72510e5086610c81029e0f3c1c1248fb4a1e70f041e18d5aa1cf491c2ad50e1989e48a286dc89d08e124d649a913123c137966f282551fed21ce10891a302be313c43950d180f60f4a867d0cf132e14a44cc50cf8a5a51ca51eca3d14da28d44cf8735295943360088d7300dd42ee8a0801117f235ce98d923c8cfb19f46b950b79e1209247e250ad84a609147a150aba9963f8c20d8e48a13b182c83c509b86da07ea6e6c73f0c461c546e65099836e0d82391c7110e46188a4ffc51713fd019603281430789423638593dc9ccf1024733508b807216d41249222816b102405a507b99560d8274ec04511f5389e74e8e2686bb05fc1ae50758b2648127c4c4030a0a10f25b8c095030a100a238cf8913a502d6220847116e24daa057c0b5015d20d61d78441106902be05785a88bbb17740428441270e0eba838c5a9004a043c0b04ef78bca15b2538c36d064e3bda520ca49294a28ea516ca2d14820bf4538505582861a0a821d45b272140e639f86eaa06f0b141638ee49ac7358c17650359ac648727f3c1f103c605827dfc31d055e168460144d789ae15b27dbc5e90b313e8e04982709f1301040b14935816a02bc49a4f6d8c5e1972790d0bb17ce2eea78ec08d0bd1030e44e80c29a47348c3a94efb97ca1a9a192c5e506493bde0fd811718a93b3671888d09cef1d245a34e7592f2030a192c32504d90fae1f590c88d1f39d43478e769d97007c0714a598c5e19742c986828abb29642ae4e7d97f208ea1fec3fd1289124ea1084929ccb358c2b64e318e260c841764e2f80be0902059c2750d9206940598d209c4b1cf44684d918b8e09026c5c20103fa249a642d121190919b6336867d0b3136163348d7985f24e9a6b9c3c10b8533161028cc50df634c2354cb750d5135be10988c486e30dc458491569a77166c69d497192c6117c4b84d679c8e1a3472541bd837a43525eac56117aa10da6b1c67f0cf61662191c2750d920dc413183230b5207ea6adc6c71aa706142884d4b92aa352a2f1c5e30ad9352e23389689a8b429c3564d3b8b421a0a696c6a30d4a15b2533c20914cd34ae31c86609a470c8c0fd4d2186e216a460b4d1d811e) (q (ReplayFast.packedGroup 6 0x7948c18cdb0aba424411e8a55052a289413a8de31fe63c4401591798b6a012c0994a55851e2e7c3a68d39064a09b4a388a54a2b7456c8bc87232306464c8cec0631afa1cfc1b0519380c6286c48c8a131322118403194e51afa0cd439f8a0d0f1628828bcd15b22d7018c6be873f052a09ec84690b10e46058c1e9916b1436287c50789911416285c51082fd242945ae02290a1231545a62d59352a2b7084c0b2813f22b52f4e3048063113a4b3243ac1631b7e018c32881e510ea1ab45c9918d17a606dc5d18b9f225d2f4e3a2918d17260104031937f1e3e0a2c6b7829490eb058c03180230e462f4c8488209036e11c45cf80b1144a284450d8919141e21d450a5165828634d4a8d824097a7018c0b1937f1b7e19448ad82950c160a2c0b18dbf00c619440f283d10b822f4c51f515ba28e1d3480083d0995706dc0638caa9927292452384e3148907ce50d8c93142d07960f281f302c9454e2ed855e8ca3087c020808b267e16a4328514f943e0be45054e0f87020c942b64dbf83c646ea613ca21184e28524fcc9f912552e8e8c19091041205943c38ba3277d313e627829e8e47453c3918dbf11de0a7ca2992b08e4736fc99d91831c1e1c8c2e083d09c1f36fc8a7829504f60a7c8a990911c1e460c6be94e50e7e0d845a1833505b70b6c8e284e9296d2f4e848814102c6194404680c107a60f4484694e517a60e9490e863f1001454e9588dbea29f383c1098165027e4cec8a787491726463478f8dbe84cf099c145514fa28e24d28a6c30505ee2a2288acae9222a24ea8a1d21f153544fe97d81daa27706dc06050cd8c2a44ea707d0cd04a6383a89dc0e1051544de045828aa25f0a2c14a423d84f608f2341c56d16121a0a892c295053e0354145511fa5f60a6288bcbd307a10ad658c82b49b97372c8fc511588c22b1a885c28f0ec5359e6b38e4c9bc33f9412a8de0a2130b2c7d64e0f84a2383a873c08b21c309fca3b50d191b20a62855c1a117f13fd63a48745053d2e7e3a68b9e9eff3ec41658ff49dd32c64159441f883e42ac7de4d5791fe113a5f3cba5053d27fe5f3852b13fd32466ab8c90852f4bec14e4295852e0a52687c2bd1efd34267748d0f096a3422681cd03200532368cb86f282e705cc6464f819f020af475d4e5f8596527244bc8970832397a85dc469293d397e20e84211cbd2cee311913928f50cfe19f8a309583252c5608b3aa13741a41248f32a0b73cdc124906ca0a72a7c44d8acea08f3a141248ee2a00327d43114d7d852a492c14f429780c60a5a595c4b7094240024e4cd7d16560d344e44d7d868e35f2822c28b20871854a415037a79a1bca7dbd4df2905350e0b784fa9a4f0ef41f48598836b118454e41b1836a06a40fd41a5836206940fd4bd397a61d8a562c45915892c6608b8b188cfb19f446147118e3e1c443574cf78cee1a9a5d1c5930b3a2e8a628ceb1057a3dea46ad275044914266a185a111a90466284811896fb2c5c31a8b5b8236045c84d82ae937f094c93046178e86349a2f1c6170c5d177e2ef85e2925324a45be495d892226fa4aacc5119ee2342494c95512ba11845ad48099012119c23289289f134f246c3428983ee26241444f398dc2351a78fc8d11b213bbe32a85709ccb17942f08d2c86df0dbc7324d939ce606347774c118b3616542d08c108cff19fc92640a78db6064c05344c3a08e3bc4261907696fb256c5ac846316f9351e38987090d4d318655b8c61156934ee76f8e6b031a4062646cbd50879295669d856c93c7351c21e491393c6244c2308a0083b74f2c52a93cb191a076a525c8ff08a92486525892108d629226b5cd6b05920aec74f4d6b9f0e0af47614abd959e24cc2308abc994f087c65343938a72512a178c14105e10d0e1a183929a7f0d346c948ed8e5a23b2656c1e31ad52b2e0ff8d3e93fb021c4fe4613818e184a4bec20912f902ce2988aca815b02b40594c298b8230a2617c0c7195903460688c2e841718f41054dbd8e6636f244cc03923e9126623188988803140421585950802007c2cb8498999b07f46664d3f8ace34fa12bc2572a4d15e61a185789e0f0d149734eed841253aa6e5c6f30ec537264918a488bbb3dac8298f3920c6177482d4da78a6a28124f6c47f159627b260bc2c905963aca5d3c419174d2c5658a8c169a8f3bb421b480180462002581c08f1605335681b932e99373e2421b48c185da475c4604b2996520c0c1808a4c965328ec1828b28962b107458a4c9196820d344e64c598c7e50148964b159f7a108c7f1441fa1562c5420f8e3c988f33545ba8c9a982f3f0c20c8fe29633046c0fd4b139f823f347238fe119223f5a052c0a524fe43f251ccee1098641aa47dc4e716c91d7e06388fa8307007c0c1875e86930d245274a3794722c4a511ca2f14460bf451b4b15a1563f0a4e0c9c1068e0d0458a49c1939e0cec4e04a399a8e0d2c19e8a38962726845898994959714dc29d8bc6946b28a45378a6d00aa28d2542cce51d7e0af47c14a798de231642ac42d585aa2c624edc5a709b920064658fb68f03109c2068da688ff15d498287808233046423f478185ae14ac29689da8e4b19d45ec466d8cda15b205bc0b728ae2aaa391c96504222fe460b914085b71e0455242938c1616ea148c30506022aa2105c321055d061e5fc914081f7) (ReplayFast.packedGroup 6 0x3d0a4b4c2cb129309541248dce8ffb09246d642d58ffa271c16a445f88be11ac4a4496788c62cc2490d0bb12ce116c4b4480990122482588c0db19bd19ae58c866a96173424681490d88be2432479c8f3061d19be5858b110cde2f72527ca4f2965397e72f94869eaf06bc0d181fa9bff0b241658ed08a07370c1248dfe89af45c428184d71341169e4a589770696243a04cc0990b4d04ce2da81329e0f18f4980432b83f60cac774463b8d8618ea33ec7150cf9293e15d82cb1bba09547d349a18c6e46ba4cbc9970a7214dc5274997934214d44cb4caf841232ba77bc9d121ba0c3a4f6c70b1ded1486502852113f50b5e4f682d69def1c4c38d866c9d2f1984158813d02bd3a1e7439492995f071c8cc8cae9d0f4fac8964dc99b923a5a72fc2cb2911372616582bb1f49318e489891108c627825adcb5b05612c6e97d8a3f2199115e8668a3f08ad1e563ca8bc688f32ee423c8bc6960f397c6314795960e2ecc58d87951775317e51f83c885230a4462f4c13982617ca6bcc5930b36167465790349a4306848e045138d8e144a68fc4c1052934463a682949a0f10642048ffc928b012c2da8944923724ac17c891a947728ec5248a4f132e29141a591f099b724dc04f89b498471a4434a8e7a970311fc6118b809927176c2ec8f5698bf283c1818a1e989f01bc0fd808f0049311e87785f683cf079c4e54b67811e2d9a055c0150155309e8a6914e97b702e405885a8974f25e49664ba38226261251ac4bd0dae28d220bca0b1442283450a8a19082e285a5ccc74514cb018c6be4a598e8a008c68343a194360e845074a55936a241c23089ac94873ffc2069012946b317c1ce49e593ca286a518d33f1dee300a1a4c34914750cfe51d8a4f26020cfa4e5c461139527962308a12931703ac48c497f956a2ab4230892e92f70e7c53292228e831d046e44915922a11844f24945a34e1732491cb232a151f1e84b87c712f613944c544aba056400c255902090eb1f1c3c3c4610f0e13a42718b988f8f13a4271897e8f0f4bfc23084e7170d1d064918a43124d1c8e2148e428ca34d3c11244d3974e3eec7de4471a4c23ea21d1cfdb0d1a3f7210cca1d144217b450841e5882a3f5203ac07503ca36fc8b0924704320a7a1bbc5c7030d07960f2807522c2058c8be87412131079603a82151b7e45ec0f28377248e01d20f2c0c700ea45ec8c181e5042a36fc0fd813f0746194426984708b1706e406044d3842a162c8be870d113a134a316c29508771d2c92542a1808a23120b2ca2905f229b203ac87505420a7c0f2872310ea01d48488dbf2306336c0b182a102ca10ec8c686ad17462e4c0968209052a449431683231a42099c3c3835888771574512843a82cb0a8403a820902ca04fc0b18875018e313a3c3cbd90caa19cc62346d3941e282c3e38a0c88773fcc50d8a1d141e187c1d042a180ea08240b281631b7e0a846558102854301d43a881631b7e07948c18cdb212221d439182a1036e06ec1a786d30d5a2e4c8c68749174618bc14c828b0cbe465c2d58945087628c46498a49149e291449085788da7196c51a8c27143d0a8603a87511b7e07948c18cdb0e46141c32d855d01a32f6c7bf407580ea058c8d1813d042236fc840810280eb01d48c68b930d5a21d40f28dbf0e46058c0919183053e0a641099127228e141c3a4878725160ce4357862f051619cc50d8a1d1322246439b846b03de286428991bd0b560f4a03ac075067221d439182a1053e0a5410882750d92286c50e8991141e3a1c0688a108a630c8c1ab42a180ea0ce443a872302c6048c1099127228e008c50d8a1f143a26445058a170e660a8448c80d11422119429885ed066228840b68351141903460b180d114aa0f4a150c4e729f211ac42187bd054228841a88a0d05f251d2150c669040235e2098ca590ad901d643a8dbf026201d4150829f29be468c8928141147e1152150c1312306084c1c38709066a1c348d58075018e21d439181630246436c8af8919143628744c88a21141a081423585331a3e452c6c04075826221d4150829f00ea468c0a184d387a247e47db9124854321d439181630246460c1099127070e46ac3938709066a286c50f8a1d142626445058a21141a15942ff82010cd214cca218d1e8263031c43a8dbf0ca21b4c1098165026246ac8a391270542031c328825910ea1c8c0b1812322be0a6450d8a1f143a26445058a1714422464102846b0cd2139c2998f0709a628341d68263079e295602289d28543031c32888751b7e0a84369d11d053d0a8612c88750e46058c09191830426449c8a3838723561c9c3848a1b143e2874509819d1322282c50b8a210aca17fc10083670cd214cc7838d8128222834421883f06661ef43cb82a121261b4c68892d48ca336fc0b18651011608442384875a2b62fec0b1916b0412018c011812d13a6460c848915b10ea1c8c52a92371436287c48c8a0b14222854334846705f24f9a8b5d15b17f645aa8cfc74d22714676109874d070d45ae8b5915b0c1236fc39181632306456489c908d29ca1d3439f8295051628fc8ce921d066a287ca0b8a3719fd464e1ab836104ca2dd28b5d15b22721d343a2916aa2b723bc03181e51b7e1c8c8c1915b2122336c50d8a1f1232284c50a8a0b142e081423082f90c9a4b1252ac7231b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c4db874d060a26ec4c7838705e60c244d2939d135d1c0e2f689bb060b0c1429489ae860b264418285e10e0622cc18489a50cd24f9c4d74703860a1ccc2f0807b120e08142bf8b61136e1724381864d135d2d8639985e1040a15fc422877506fa2d5614789a3019203d4545c06900e9263e3998339120e08142f0852f0afe210442891950df626441828d31135d17862328467065b26dc031890681271d4c19680930bc2478a205c033081649b2472c2951bf61d423c0d033082240ea23dc42308f51d7e84a8fc31fd6127c7f8469da13e03c233fc6490d3a50a2320c56d05c22b922f2c05701c5178e5fc8c3c8b7309543c043a98e161902174c5e504dd0b7e16f8e1d1b250b7e75f8e51031e409a146cee3059e41b2108c98f20c506764da94a51351059e16f8f9d03f5057e4db853715a1040ea2c8aa681f30bac545407ba67601ea056c8f702c101ee03d80ac815f2d8414a40ad815e084407c80af0422058c0af8c2f226202b46fd40f9825a04ac0818cab01f1040e1088023184903e656f87a50ebd02be99d807b015d0356174867f243902be03a83d301aa010c108810306120a340b380c701f223140af9189027a02bc5aa8ac5218216ac446416786fa040e06a8103018e0f4c6af804307a2084414a80f90de6231499480651a66372c2dc913682070f4c06a804304220a5407c88c502be46240a083a881ab0f4c108806301aa059c081923d06120c34146837d070a39f447285e322c2397c527819c961b2e1458687528a631ab45ec865e875309d4364830f06ae0d842988f390c1a1cf41d48e9711b2379469682651df514c61b085311667183474b48e5a49e3a5c08985a1170a2b123c0c7811665024e04988e50bca313258dcc8d16353e16815852d0a5626ea5aacb5519fa16845ad42b99f663e1415c902ca0572bac29c89b49fab3f544c84de590f20cba631cc631bc90c0618082f714f9028e2c980a2a0431b0ca104f9d81260c9c9f18ee89e7f18d47d245e38bc64a12790c327128d39d621193309cc309147954a8b95160d044d44e139c2639842118e789c2710a4213904a9c2307b40f58b19162d355e6ab94c88a630a5429888789bf70df414a4cefa67639d206ac10301aa0a52562ccef1d2d0b46a6182d1158a2b9a6d2c7190dd5355e1228f3e92e34c3c4b848538282057a381c843108a222442987030d3132fe5108533143532167fe8990864709f419140d381a6286a62ac72d0b012d2e50c8a1b0a3628825a4d15705292cce6fd84151b491916575864512792c9669a8c84836703040d98cbe92cf0eec6ab445f88be2ccc23589668a332c942978518965f0b3c70d4b278046009459780ba929f253c62a49e791960a6248bc9e7140a118448b405595022b4c56a8055151d06d60da8aa4931b021c0714987941a28845058055143d13fe5088a09141a284c27f8a18930749346bc933492b701dc69941f796ea2f940fb41218242077c0b040ef819603ba292cb490a4a2c9a28ccb250a322d2a076c203263a03b24acc959130626344ad4959930e25624c6c5251319261e2978519130d37866d982551d8535be7ce82bb2035148629085771e4112be8159021095e3afa0b4cabf083605a2641cb1f08ce0cf2637cde104a2094c7044c6384a2094c7084bfd971e25d42318bc8848744a490e8242965f306409046918d22525a4a6d36312990bbe21082ee81bf037c9594617869e49da133c36b0c2d036606c826692bb0d445974147828e2572143c5e1050d227e110889e849f093c5fe431b8e5a0c6a5f8c72929210ff620283fc95bf01045f849ff86d635ba290cc8313fe14824b8caeb15be149c4da451d98de14744b84bb58c2a0fac1dfc3bf1c25244e2998ace921b2ed40ebd42d03ae24da04cc1e903e202620c9c91318c611ac48641919c76064c0c88e16921b244c4868c628a3b11ac28e50919b5240de12a8e6e9ffb0d345104fd5868228327ddcc19038938ee7518fb3031e38ea783c1130cc23c1c1564551935226d44db8551120d24ce04f89329f6f027c5084cd9a06e4332630cc6119b2119c23289389f4b0ac4157811b23350a1e1438b849f030a1414d4cd9926e11a4573467b8b3a19ec0a44c1798ae305c66c4ec580f21cea0b4c03302d1307e76282c7183d3dfea4c869129353b168848c1e8d231a4434a906c98fb0814a274c57858a0b0c1638ec487470e8c7eb4941860e0bfc4a0494796320ab23e2cc7d18ad0cf6a5087c5128e0cf448b4b5d88c62d72308cec1059e40b21dec3bd0c22113a5b7c4e909ca2dba68bcd170fa9315e62b8ebe9757406480e868d203d263e835868d20d124a63798763125125ae47f90c888b7116c234845d1755116e4c7845b12d53d0e25184bb20493b2e01a80311c353a6e33c918a823b04740124e13962211526e7ceb5059e40224a7c36d0559144e0c2851287d7009458883ea88bf117c4a74dad863206fa4a6c0232726169222fc45f129933be156863d066919f67c082c905763a6a336c67d0cd91a6e399869a96c308d41874b2b965633ba31bd129118a3b2c09744d78c6e135a47dcb6911f62d826a5c2dd26ed340e12a926086770cec4c9492988a2113c06f94b4924324a46a5892099bf07ac0f181be97bb08ec99d90ab22512cc616f82e1065623940fd496992d20b2c4e3ce13048e) (ReplayFast.packedGroup 6 0x6ec28389a30ce226944d381b9037604b4095817b06da082401184c104c636b44e949a780f60a6a4d2c17b1e0e0cba4d1c12d025605ec1b6820900f6008c4418c2117f213045888d1d231a4c02338c745231a0ccc84986709323113c1438450931f2df419b493384a642da483c1e903da348a31cc37d00e90cb631c832c91eb00c49ba48ad8492459a455c5db220243e21b3c36706c629f244ac03104923e22438c063143921be2ed875883cb44f40f2480d82fe466a0f2c1e51c850ad6120859d05691ef62cc88d901b1011e004804704ba09d48a04735a33a0a620e6c735060e07323b5d18d17263c7a3b4c74524951d1e23393e689b327b426c46e9803e004c1318c06868b0a7c14c9161227d01c67d08fa7068a3c1412485b50dd23774038876710c24e2a374c6e91f4e3e840188e39006a3a8401c8f8f00f63344604842d1f2e42d41e38f928dd30d147828fa70b6a09247d0861f279217321a2cfa7068a377412a86e904f63d1c13a8c810f3242fc2ed825d00124d9a1a2c6e904f63d1c140827519a21d1c08e83451c71047602d821d007603fc0ac815302b6332c593811d03f51d1e374827b1e8e09d47be8747068a38e47be86e90502334484382c51d4203fc9a388908e8f00f41628ea0868b353c85f8863068907d612a81f519011cce12a8703809a4d9a374c21d052a1ba46ee924d266a164c2cd830920691ba67d387631f263204406879b01ca1d547d382550ec63e4c66e82988dbb01ec09580aa8d7f01ec14c46b38eda219a353c41918250d161778fa0815302043d4876b21da46440548345062d1a66385874d11e51a5e955865d039218cc4ed46478de23d5c8448da48bf7113c86483c7249d17b66ff8dce8bc31b14a0145838b3616549558cb48aa3236414d4529a67245c435f86e889c300c49ae90e2894b4ba4143856c83334d2493f831681cf07540738198893324cc5574447807a058221ad4c904a6355a1bcc14f12f90cb65988b5a860b165c2c98ca485bf071c16f80c485ef448499092e485d728fc66c42a38c960c0c30f869884cf05bc907419da676087477740c5935e03144da819d248e26da0cec19d0c3208a603d829e833b26bc0629161136904d6a7680d78dce1ab2062c07b120e15d406280d708d626da062c07b120e08142ba813509d2138c4dc89b10cea13840a18395075a26b406580c513763e1439694070afe1bf42ff8841136e21445bd93e50c860c3405b86dc818b274433a80c511561cf460288d10ada44844d2836b06da26a44d382eb06ae0a8c65b413580f6241c1028135136e099c4dd8c55107e1ebc0ce82f700f6241c4d189a5132208a4a8889ad254a08ec79842f7826a26dc17b828f13510bde0ce89a500f6241c10282671376315442587d710de26420cec2670aea0bdc05b819c85ef01ec483820504ce26ec62a88450eea04d44db830916a9099e09a89b70e7e0314311413584ce1b3c09a89b900f6241c102940910961f5c45689910e8e17244d488710d2e0c142fd85fd0c8e43fa133c9bb026a26e403d89071322172434b8649135d04d603d8907040a502442587d7107e20b430c8575026a269413389a9269a1542133c07b120e0814a04883f0f8620b442587d7026a269442187bd018a141c19c832d06a2269c96f89b304ce19d44d8947505ee2642196c07b120e0814a04883f105a212c3eb8135134a21044288843104226ec21a8675136235dc23a832d00f617b44d5850706721fec48383790d7226cc5af83d507ce12644d644359376141c19c874906d601ec48382052812210442880c50ada1acc1bcc8ed135d0cb61af8506826b1cdc0628141061604d419685070e922344718835e865b01ec48389a9016e0de209ad1f3018a389436286c3135e269c4d994930a2e22544e889b081af018c4da80c5115617843818a5513560e9c06b92a507d602ac21a40c58e1a1c6c455807b088e03144db86050c0e491c4da8a55026a26e49f28d4d135e0bcc1868b75094a226c4d44135888e01ec06289b7248e29544da89ad026a241a062c70d018a45f44da40c58c32031422389ad00f6241c231813581960814196813501e5129628a85831f0903164db89b90e2a1c3438d88ab00f6241c35786a705e60c344d489af29c626d42a8846b1136138c28a85171f0a26c437789b30c1a195496c91ef06ae23640629230888f182430a910f11e904d64c78205065a44cc06587330bf2260488d883f0ff6111c1d6804d1302210c4108083004e1c6c45692d9136226bc33384a5015204d43b444a58a520c144d484a51321263e27489ae865b032c2fc871b0ee21dd43fd8845088e26041d684e725b226c206bc9b501ae0cb438189b708d623d603d8906865b17844d583e713660fa41ea842b085a17844d7807b120e081423589b7174a26e427494d31ce620fc196882d08aa494c8ef8f6b006223d2196c3c71c1a41cc075861f0659035e4da80d70de6113c48383ad040a11ac4db83bb0e0626c41e389af29e6138c4dd8d3d1086208492a89a5224e0a52381c9b500c629542f089ab0e064a9430483c9077626444c78ba51371263e4d88063120e081427394d310961f5c3a389a90e9a4002381c60900c610d444e92eb07a510d628a860911561c0c1f38435259e0ef41d286c68e0726cc28b89ae860b01ec1098907040a)) (q (ReplayFast.packedGroup 6 0x19ee2ed8c1285270874465860b0cf60a4a4c9c993133a266c889899e9667139ca694b31882a43f256cd46f29e5219e56c91cc8ecf332c87d406d81d6009c3b3876f00da00244334b27a79a158c8cb4adf80f64352529d0a904b916e62dc81ec935f19a4543436ba8e20daa483c60104f100062d993b711aa215c00093149187230c37747bd88624c42284c4590842413c22c8421080a14249058ee3214e00fc704940b058a0af479a8fe522aa0eda284c459084210a483682cf1dc6011483482cb203a06ec3fb82bf076d100620090c100260054284445988b2387c20287bd1cf6429c00a803f1b560b14725940b1c5a0af464b8e368f7b11641678e1e88b339bc20e8e79080a482c73d80450f791046168806308b10ffe0488b1107fd07b620881ec8f7b0afc1658e370e2e3952208c7bd081a1044204903c88231ef4204841126aa101493d828c88231ef4204841120d11ef682b840503da107482e927b0f7a3b6a406c07b01811ef60f6840914a6107482e9355059e417a0f6c1ed0842399a0f6c9af1cdd04660f681188e3f4cec56f43d987b234aa38cc0c71019008601087bc8bc707ac48342678a46099a23dc41908f50efe38f85e2803b00741df432b8e320caa053c429014d295699d8c0893fb4cec4fe47c180be1f023bfc3510efd28d60ef8e108c1f01ec94040d98c1e03624f6c0410176278e0d5933b17dd274e103807b18f90c6e2b2831a82e7278c0b949b9843e313a3c3c0e50f0d18f62d58f6c86d70dac707411983be04621dfc011077d0cae31e832a936b4cec5d3459f8b3e35e24c5c4231469244e03d89188efb07543be426f96ce09ba437c0c704123eea430c045214120160628fb7123106468b08228831b064471d8e49031a3aba3c2c0c51f0a244c56a4779841233ea310c0f50ef218823abc02b006a36da2a3c745200104a65c082d6801b00bc1cf87e50f0a102c0068128890710b42a39297218108c630f844108124dc41d88864841f083c1188dba849709348d2824a841f083c77a861f1dc9083e77a820f04aa2872107cee5046236ec1078ed1005a45bc3f287a309060892107c483046236ec031820f1c42262c772420f80c6083c74a804325021014241842d1dba17641188dbb0c3231b2107cee50906176c1188dbb00c618646368919081210842338edd1c42286c107817089073bd411882551b750ec62d987e90eaa20141d885cb09ce11b222ec07b091510fe0428482875f187c2108345a196157a118c86f1da20f1c76b8ef31dca01ec77a82311d661ab41298695068a24ac1d7829525f6295c220845d08c23b745268a6d08564ad21d7cee50e9a458453684612272295a118c86f1da23b941e3807b1dea31c41188345053e09241c189b91d1508c611883af136e3a2a1d7c9b510c21e8c42b87e710de3b441e38ed71dca3bd412483af0eae3b7421f8c5d21c63882118c9b510ae428c4378ed1078e3b5c77a829504ea274c1188e8a93a701dc4378ed11de630f44e949b59dea21bc7688ef300f631c44da825304923acc745805b187a056c4dc89d39a9a016c1e38c3d25b226ee9238934936f0a3c1849334936b3bd44378ed1078e3b5c772807b271218641a2486f80723bd44da825304923acc74589bb08e626dc772886f1d2926d603d926109f2101420689b4937701ec77a8c7100ee056c4db8ef324c209247459165187a26e49238d4d126926e614c829f05020a0c1be8385065a22324dbc4191dc926d67108edd136700ec1ef49b1856e01c24d7c41520ad26b69e18d9e838307ac0f181c08907430c3f3804d0882120c1da49ab83e20bb471749a98c5622aa4c7c1b90de115c694191b90ae125fe08a93408a5f14ac297933092630a7c14a860b05151cee6e390f715d5125e592849686db08240b0816306da34120d8c209004601e403b8153036233ea388c209004634349848ec52311129638e8182837f082401181c3038e4624044817700761cea0c1c07b004608240b0816300f216a40a18711231a1ab45c98c2b027e0a7c14c874916361abc31785730ce64eac2d587bc827f04fc5c98ba50412060c615813f0d5a46340b081f1037e058c1b68b5304510db603d802300762f6c94041bf82f6263a09fc17b027e054c52f81bf06da351c19b833304fa37ea1b6c1bf030604fc0a98a5f02f60db435186a512623434252833729ca1c72252c08f094924c635286a3027e06fc03d815314be05ec1b6830d010e24c425283370e2a2f9a498c17b13520cba0dfc1bf027e0c340a98a5f1bf60a145d293f088b325fc4d5893708b224c24d5c45d08ce2b0a2fdc42b0bf506fe09f815314be0c340df8d47260226a613e8294837f08240c1817b027e01ec615830d22423bdc0a98a5f037e200c3bd8b49079106fe0bd835325ee18340e181bf0562268e2aa9394827f08240c18c2b027e2ccc97b413f8306114c09e813f249e0c341048c2b02f6268c58b89a9066e1c543bd8241225d26a638e89a30d4a0c3414a827f0c45268e186807b27be0a7a38ec30d0451060e095812d03060c340a88d1f14bd060e096812b02f60db4104807b004619c400c807506f2060c33b82639a821aba0c1c36d02f60824095812d0ce2098c356918d230e060a131c20906da05ec095812d0ce2098c045808f14ce01d2338c0230e3a274a131c12b02f6) (ReplayFast.packedGroup 6 0x332a4c2d33b18ed024e99d809292f34cec5b344d9a67613623b5d33b0ed5047699d811c8c834cec3204167a676059a196d33b065925de99d8b0c82634cec0984975a6763c824b9d33b1f390a8699d82a0928f4cec4a341b3a67606ca0c3d33b030d25be99d89a089af4cec26b496da6763d5a31bd33b0c6d19ae99d866a8cdb4cec336496ba67633b24b1d33b137118f699d863c86ef4cec1bb4683a6761a0a4a5d33b1dd124fe99d8b18921f4cec73241a5a67606922efd33b0bbd23c699d907091c34cec6c848c5a67634b2453d33b1cf9224e99d8bf882034cec080406fa67601ba448d33b1611220e99d8b0290ef4cec572485fa676299a3a9d33b0ea50c6699d8318904f4cec4e24815a6762612405d33b12f118be99d862e8fa74cec46247b9a67620523c6d33b11211c3e99d870e8b9f4cec2e7456fa67615ba087d33b021d15b699d856c83f74cec0fd476784fa51e23aec28320f11b2ea71855a8a6714cc1008d812296209a0e6c4bf03991b0e163820e8d630d0409b466580f635545ec46599f4a471a009c0132179187665386ca8c0300f43fb45e38c02141c2f14601910618743a4860111a2171c32c8283249a21fc89494b48c03084c3a4814123e60c2c38a86011855196699d82130e92220c18588d10b8e0a0c9268d2106ed187630e813f18360d8230ecc1b06b1180699d8ecd1745178e33b830b27ca08a22d3d33b041225e41ef4589a6762d9c8384527a676082465e452382820e42290c44b0a3913f64ba8bc908d62f1225ecd2712d5110e25b84b9041d0f7e1048612801b10940c7800c875f32bc3fb4185a5f61e0c4c84137826e3b0a09dc42d07bd04de75d813b1b66320409d8de1030a3b0420e861f0f3a1e6c876875521f24e342038136830b04ec6f08ebb030a3864151c3af24e6438a0c2cebb0276378430f818505463ae40a58eb500f6010c1ef42a38c3e04ec6f08db30bb21024636418582963ad4202842b08623ae463f8e188277052c75a82a31d76061421584311d7238649b8886321860f1c09d93b4830b061475d8ec102963ad475f8577078e3adc30f82a3080a459c9c68e1910be10b44058bf51d71061699d8ebb1d82052c75a8ebf0aee0f1c30f803f00f6031c12982491d463a0402d91652a3a06fc221820f097a366c290818519920a043e09079053a13365d29074897b4cec8dc94f314022f0c5eb852309ca2f8c5f486c31a59110e32186d709661bc45e342a382963ad41e38ebb1d7e187c0a58eb5007e3adc2d982a30b96100634690a7041d0a8e2d9838b0c3e052c75a885710b643b41518e8f21f20bbc9b68231083a386475c8ec126aa100475e820e8547052c75a803f05460924740827b071b35cc92642a380f6459c9408e1882973aec761838d1c322afc3ef90ed05de3a3c3ee87550c3e10640a58db30546016c27c85f30bee094c13d858d0d9e3a8c8a093350b96164c2ce82dd0d0a1964446438d9d863aec30f8419029636cc151805b1aea1f7c87690f901ee3a3a192c40d26f621da151ce811d863aec137c4190c3e422a0a5c0691bc2052a0eec6b11461073625e820e8297498420c8eba8277110475b41379d023adc2398e8e820f4cec3b340e780f6431a067d33b04f60c9414a837f0702178c1bb4051a67609ba017d24722c2033c02894e3253a490401789f113de27344f9872908c6080c4ee94fb0b1227a44f5866701ce0dec183899881cf27cc35c89cd06c6052c3e7861d0f2d00be94e8ad5005e363454f402f819e0144a7184050fa6222401780e70e56118c083858916722efca7d82a2820f042c5c440e782162ef2017c7d110a21f543e6878d0f9e538c03d814b02de1ae4293923b16420f543798bfd0e5200bc59e8b8d06c6238422187970cca3122017c4750a4e07f42318b2d22fa0d2c660870b0f72039c017810923162b2c1c68137170d033ea71929d248201ec487897512ee042c4b791610b4e033c03d8977020e243a085c5432a39041e03d8b48819f149c35c84fc80a34a74920807b080a042c487897712e6229c49f89630c02033c8b0951d1296169c28a85431b1a25bc3ea87cf15961ee43c687af198209dc13c802f020e0144633410ba9c64a74920814b080a4584a8e917d0a2a150c393813b021627c44f789cd137a27cc4f584630406180435c89dd07f227a433389990f2e0c1c673410b827645f439394e30296042c5a08bcb15f62f345e08463039a324491641cd97220fe45dc866702de180406481fd0faa1f3c3e681dd0f5e1e5c8ba86bd111e350c53084cd0b920732085d17d0e4e538c0858bbd16722efc2318d8d17121f4c1fc888905472ec433382a2821704eca7186b902162f2459e834b1b1a13f63e88851232904ee1b1836915e5042e23186b922fa1c9ca71814b02162be457a8af307f2363457b87cf0c3a23c2085cc91019205bc0858b8f167e0fe491687b9199a2b2c5db87d5013a041c09b87cd071a48ea085c6b902de07f408588932329042e30080c90d721ebc416875d0f2e45d4445923b09fa199c334936b00a2042c3fa813a92c74a7403d896312ee16244b786b916aa0fe44b64b5580f625cc49f860106d24a744bb94e312ea1ca4920890f0296199c3cb87cf22c22d266c6894a833300c40cc499d8056091c7c443dba51e101a1c6c38d01060f6a4cdc42b0801))) (q (q (ReplayFast.packedGroup 6 0x22461087b921264a2c014935507ca346c0c78cba8053159c2b485650a1a16145e74003800615f2002c00511ae0184014810d82aa055c03a4061802e008c08a80410006021c01280610af900a600b807b005207a404489ec80530e6c31987b9235d001601c80050c05002e2b48565281e2262002c5690aca127c27688290fc247d2001c0050016005c469855300061ce421788c709621402002c0050016234c0018739106e005a002c00b000a0e6c46985530c06233c00186330b361ce43f387db10fa00a421188d72746231a05ec02b048e0892001c56b0ad210341b5800321860ecc3ed93da8017005c021839b0b5623249ad90a720fa1fac20280bd0e7100162a98005093a128c46b8389021a0622002c00511a6002c40987f50736005c9aa88c70b5615ac0e8438990261fd40028017073615ac46993550b56231c0e8d07d283e1ce2005c56b0ace15a424384850016163c1dc87ed10522cb2002c56b0ace15a42a9849f0712121c00281d0871315ac2b488110eb61fa41ce4189802e0624a3388c683a3002c63283b2832f336c55a418fa15e043206fd4170c6a1fdc1d78353027e196a00bc01703a2037c46b874f00660e6c9d787ad0fb61ce4407818f031204341c4418f9192063c2be874f002e00cc9d787dd0eaa1f6c85f83bd0d0a109c06f88d70736505c18892611b0e464412988a3032e1ecc13d8cc6877b1d3c00b8427073600cc32d86cf1192063c2be926121e209242ed88a308e6065a1c4d3a50c050746463801703a212c42a941d1802e0e6421e88c7084a1d3c1cd85670aca0e243f088390a7a1b3c5b294ed0cb5037e3a780170066159c2b2842701be231c25f87f12731037e00b839b01be180c319874f0ad6159c464818f0afa154c25c840f0e7223a49bc83bb22a1063e3a7801700662bea06fc74f002e12b464a875b0fc20e2200bc53f0e9e234c46b85a3002e1d3c463818f01be0e6c2b58567077a0fe40e889de87f31d3c463818f0ad20fe421489d6877b063c2b2842913b1037e1cd85ab0ad6159c2b48565074e037c4f088b913f627dc1f390f3175d037e463839b0b5615ac2b494ed253a4d4c30184a913ba0fe44f44017802e235c2b58565082a037c4f081271715037e215839b0b56037c1dd844f1802008c31988fe81bf10ac06f83bd074e0e6c2d585670ad215945e788fd0a2618cc47f85fa882b0e6c2b385690a8610541fc8bb10d3e180c2518552882b15ac2b389df024e2e2200bc39b0b56235c8538015002e154c6ae86030c66266c5ce93830e72259c20a854517c110562b58565082a2d622d1c55311ae1d3c1cd85670aca168c4638d5d0c06266c5f0873928761554909841516ed168e46b84b50b46233c46485690aca1f6441184ec8fb31f9c9ad83c70af9168e28a80691dd914fe3a7839b0b46234c90583c7080a233c46485530fb2231c2a0818b0a7e549441d45418ad2159443085410c06204424e92da8fb30e6c9058405008a16ac1d58739278a54943fc45a38afa0e6c469920b080a23249ad87ed0fd61d6c41c87f519621ce421588c70a82062c29f85528a8301142b3856910c21fdc097860303120414a95453f8736159c2b2853f0a8212743678be10c050436315810d191502f63fa93c480b302f40a881571015015e02c805713c50f96046808b07c914062b585690aca13b441188290fce0e763f08b028737168c1ce85010736235a280c4bb0aa50e6e434874f073a0e6c2d1850112fe180a280c4a10aa50e761cd88690e9e168c1ce88d300860b3c46b81b90fee2cfa1cec39b0b4621a43a7856700721f643018501073a1f6c861836b0e7210bc59045018fb2180c20687390a024d642d09171059e235a3ecc0390ace365c3ec8a83080a0b3c39c936111ad13ae07f894c8737168c46388f909d6234c2118c4110721f841cd44eb918e23e42d185530dae2324586857d09d60f1c46744eb8d1a15a42b2825509d620a4412885d110242ca47cc5a30966154a434c5a31202231c2a98b390c0612cc584883910d20b2c9c782bf11f2065c60781889203168c59c86031632234c59e873912022cfe15f8188967b15aca94840e96332ce4301899b0e7215ac9da87f90ede105459c860300620b3c9ab8b1911ad2ce62a984a11b2e20444128b2d8ad215942764b218a022d8a58cc18b10c12c362b485650d1a30549ad4b098852310257dcafb275d0f9664f83e51a252c0e60e83b28fe31f840c78c4a881f103c65887f1187d10963a788c7084a234a57dd10326b52be601993ae8b3715ac2b4939686d710349e2432b8e260cac176426d84da0dac3a9859b0b42050482a4af780f201dc47b8cb2895f04dc7a184ae95eb248460f4af394ca08a2572d4e522192b2e0bd834f0385299e66c86be88a74884229495b802200644ad47bb84061eea388cd0d02f21c424f9d247045127c625c849f1dd527be03d92471e512616011812d029e149a056c209004607c402b80db0159111e0a182090a4e111c8a245f5930a17d2470c89311c127ae97f8bc4939b2af482941b5836a24b2461d2d91269170e94185c3118507fe06281ff03fa24b24dec9c529ad239e4de88e6926742dc4998e60938b09141298f34937b09141298e2c937338541248e1e93434cec66442b5a6760ad2338d33b0ce106c699d81b08ae34cec2b84991a676) (ReplayFast.packedGroup 6 0x1460b453597d629bc29a8a5c8aa70b24165820e8aa30b1c4d84545a8c224b228dc73b1bce2b3a1f0c9f912820f8209dc043027511b636b901a8803081431043e19256254417d8942876326141ef41f983f243e21d7c7b5075d063687c88b71a9d01ce7558eb1151636c40398ea5078e3a9c0c684011d5a10ac2a8407380e6187c758407387c23a340398e17083200e41d88db10d4e49842e98247107a39fa1d8c0731c2e0f8474680390832022c10f803b01fe4bac60985d307610f8601c8097883219ea039ceb107322afc3ef90ed00e60bbc1f08e8d00b64dc4754809727a101ce6d8825501d6106c03943e19d4a09bc73f43b1a3be334c601418d8aa606346d885651c2e10b41d8418d9d5e187c20083c707620e947568ea7085a15dc2d983e11c2e1d74a8e84ef031a11b4177854488db21943aa85cb0d0a1a34107865d0cb61b94317418d9d5e3a8c0c686db140253cc50243e19c2e22b473f43b19d5e1014754843307623a9c1eec3c700e90ec630f85d908820f743f5885900120f8475683b10fe50f762ec88070fea43b423683dd0a3617ba2b2c2550545154e03a84019d563ac401f83c700f63a9c75685531c2e10842004553936615461188ea888033ab47588eab0c3e2adc84693e508022ae22a2c0cf1d19150e1068aca828b0c74601808b1f7e168413582b327f2252c00a8145020235a22a0c4e90cfd0cee19d85608a7f03ac87191190f420024359453d8db241aa292c6df0dc615b228cc6fd04ed144e1868e768a1b077c680450191f62dbc5b984e316fd121e85694cd1ff511ee01e80ff18f24d1c043878c87233bf41248f7a8523084c148816103e20ff489191b70b3a16fc2c98b5b0a6224d42c9859d0a62028c5ef42918522121c02d8159029e01ec011839108f50a4602d803d02b2053c1098023090e0a441c88af71832260c043834f0389121e0ac814f00b6180424380d50475121e02d803d02b2084c0118487050223c2243c03d2179121630b859e88f706ec39a43fd8426050464c43eba416011431a87f70aaa242a1f4cae7294a2a9a1bcc69d13010d261a48a4086df008c1f54059808201620e6c1cd1ce90d5e0158db4867728ac2ad42f79c9203ac7f142eb902e17ca170c6d71c150ac616286c2855311ec3c0429b86f2205400f826b127d088604592ea83a3008414a41af835e26541a08a2e835f0d1c19d417582ce2df2098c63500f606940ba8601035e04c4a15837f022e0582098c07b053e0a54098807b034a0d5c1548b6d02ea182c1cd82e700f2301a0d7c13106fa0b8414a82290c160e6a0bac36f07a504c611086e70dca06bc2c1836f0c6a4fe4370925f26960d4c1a881d10c6a4d2c18e93f90c6a0ac400d801f05ee448492f829b0262136c1dd920d07fa10cc0ba429b80f6121c6ea8930835f195431a822100f60fa49a58351035e18d4372836f00f60fa4158934b00360d4437382f709da0e6c1e485bd227210f4175829a87d3195437286e10c6a08844688bf321a10dbe03d836e83a304042764175818a2a6c5598aaf03a205d21b7c4ed0dce18d411085ab06de0acc1578c2d002a007c32e90a7090a10e21b7c5ab0c6a08841b788cb0b562e9432e436f8c6a4fe4373836f023e435c00d801f002a0d4418e85ab0dc20884280839b0cba429c0e486750bd20fa453193f107a1140631a83510b5608842a8436f8c6a16ac372822118d218d41a885ab044215443738635056216ac37286e1044223442c1836e87e30fc421c44ed89da0d443728d7c89db18d40d280ab056512fe2e39140890b1b9437088d113aa25520d2c635090a0d5437086e506a6505c15982af003e006c0a284bf034a121c3208fe6890f0a142438f8084d709f413544bf890a0d4ca0b86350dce0acc00a801b04421de2242c635090a0acc0bb9417041234344d181c2890f1824071448582f64a1c24285950412477c6108b7c890b4bcc06ec6530caa037424284868953008c465448781ba0d54243839a893701bc2de4487a11a08a2242c8e5084b09d436488d886f309fca3840dd827e03720d7c8d911960a6a06ec42506f234141bc8425018e194c32a873d035e01ec09680dd0dbe15b446c89e681bb08243a880c70e7a1bbc2b8886f038a1b047d180dd052906be21280c70caa1c4c38d8be5250606bc0d1812b025a19c45cd841512d90de621280c7090a06ac0cf875100ea1c3c1bc8294890b296425244258d462964332441582a2053c03a440f82a225f21fcc5e11461000e0018bf087cb000c86243bd800621321dcc0030f250ece0018760875f000c383439d80061e5a1cdc6e50dc215b21c4c03f214d0c0644f88c0852304b429341b38522178c1808a0f05ea282a0aec15d028200ec0d9436b8282149a0f0c1b7131d074654d82f514fd063e7f1861f1fed062628c852480c31c2439f8d70805301ec49b400b82a2055c38f4005865a2232001c5530006001425c800a800b0014469401784264ca2002c003002e0e6c2b4856526aa16ac02188c7096a13b441190c120fa430c20293c50e71000e46b8005002e000c01481df0356018410a88d3002e02341cd93552416231c24d88db0f09018600b81e303c201ec4f64029800a000c00b8023005201840cf806f11ed0186002806111a615044634061802e0e6c9aa88d28053005c1cd8087011a)) (q (ReplayFast.packedGroup 6 0x1afc0e281b903c226348dc806f0c7a0f3a0e2c619011e2c4426081eb0316071428a8555082213fc52792ab24160ffc6ce8c3911d616e40fc4287815e0e14184830d06fa056420a812b025a048c104865b081e07ac26088a7050e269422a89870bd20aec72e428783d60a1c4a78376881f02bc186865b06120df420a89ef041215bc390896d02fa4b7428d8dc8815f04ac096807b00460a5414f84c1081e15bc24280af1262188434c924a890b0a5403d829f1fea492a0c3c1a1036e06ec1048bdd090a061a33fc479052919ee109857d8f724eaa0eec73f03b90efe1a380c483ef1cf40fb4289877e0a221e5c49f0af90dbe304836e86a719cc357411983d60462135c3530795023e047826a86af00e41ab46718b561a82320c1eb0c8118860f58620803b006c00e40fd80c603f2127c04b049d090e38d82428cd705644c144838086120a1bbc97703f50a261448376828329c43354133849204ca06ac14101a919060ef89748c43077c4b945679d922ed2173c94f05ce159a2d0c5e503f5142e2858970848308742ce82410b4218d481a461786fa39222fdc37d0aa315446a843238046061403c8323066d17be04f893a8bd301c496e820e88b31164709427184fe09c4360856c8a03018c4958a6d08c2295c6ac855c87974bdc03181a51ac50d2692383490bde0f742f4908d25b21404832825301490d261e585ef0bd229345248a4509d2188c3a6873f06910f2e2f783dd0bd20f2c2d58f7f149a26f484e8c6e8bdf491c1ee806301b70f441e380230bd217bc526880914921d046ac915922724a9452381e303e2036c3a6873f09ce058447b8a3a8bdf0f1c2f485ef211a4b6428085fa8c073f443468fd28bf717a405288a90eba188c3a68b288bdf24841e3911e8bd317a401f8d448bd31ab49058162842b0c3c10a88528473284455c8ab51562139c11c43f9853e1d0c1aa92832372071c67883f9051517860cf8b6a85af1b6c06841ab81fe03020cfc0a5097201ca0a5c2c50586052a058c0b1196608240cf86dd0ce1015e01d8221190e015c0d540b38166369c16b45c78e7a1b840fbc65503ed16fe4ae9093094d16f61d283c88b7700e40188e5a8b47189c25084cb091102565888025012a43222cfc5930b3a19cc298439780f610941cb459b8b5618d4254458fa64e025604a81fa81fb182c30494368023006400880fd01fe4d1c38744fd954e018c496449d956e018c4974455a4d64c32172c7630b761152171d4e522ed024e11e827b052a12745a182e305ca0b741c2838312f2024c58e449d852a056423cc07b0e69076e16e81da871b01ec14c8295070a44e2176cc3710c906ae06391c30116067c0d5889f004a33f413e810e81bf0fac06f42b5893a296a068c0d10392141c114850717310a4e2318bd683b701dc0ad823b050226840c282b4839327bc0ac8153078e07242d58bed25e624d454241c980ee05641e3807b03b607240ed8bab15b2223424b84af223e14720edc88d0f8a2c1c59284970f8e12bc5e284fd13d6119c2bb8c3516d210ac30841c9839222345d58497095e2af489c8b79070a0a520e4cbab111a1f1459284970aba12bc28e847925f6192c14e904d061208ea068c9ef078e072484693e525b203442d5865d0cb618d4a7982930b35034649a80d0839301dc1e3807b007e031c2cf81db071a163c1d285a32556028c32e81c9236e259431a82ec8b4733fc97e8c1e8b1f429c57a438d80ee0f1c03d803f25f6163c1c641db95ba076c2c790a71012307a2c7c0c71a6e4bec01285a9053a22cc109865b0b1e05820edcadd03b640648428b250ab9167e28393f08b372b742d5908d25b215742cd900d1b9a32222cdc0a5056e3e0a2c7c113210d161631a81310cbd0f9603d8a5486e70dcc343868b0bae17541f243b387661ec413b458385e601d22becca123b222622a2c21307fa3f9c5be418580ee01e40bf40b5870a0a7a04fc09f018902b64e98d7b139d02967f08ff3014a160c7e040a5814a2a2c6f1807b004602b457b92ea815b029405a8a8b1bc6008c7f98fe11c8e0f1c7e6916729b61d74a799247030a2bdc2be87851fe1029605680b5014a3fcc7f08a8b1bc6491c2a286070c164934788824913c915162c28fcd016a491c056807b1fc20614a798abd0a8a3f5c2208ac9158614ac7f884310afa391a2a2c3ef0856146c7f84185816a491c7f08411015b2a2c6f180b50a8a391c7f986090c3200fc05280230b0a3f340c28455071616cc7a780ad1fce32b406287f71fd2027c4d48f768b0b2a2c1e38de28a8b02d4304807b1516378c2b8889d106602b497540b580f63f844f7890d1516378c053c3c725f61afa052c0a500f63f845458de3080a102474e89b31fad02967f08ff30c3e16147e08a8b1bc602942b88fd7014e016c07b83c71e9e02d47e640a78b0a3f0405285711fae3f847f9861f1516378c78883c7106a3f32052c07b014a536c48c40a59c8e3f847f9861f00f624bc2c28fc1006202947eb842b1fe2029c7d88939256a24dc5458de30eba033c31194f31e9e1d342a281f88b0b3fcc7f085839516378c1cc90eb0c3e35d413787df1e2243b402d90f91e9e11cc5ff80f7162515f67f98fe1085631147eb457180f604ea0d6c1a1035a07ea160c2c121c515ae21084588ad3142c68581708acf15b41908814800b) (q (ReplayFast.packedGroup 6 0x20b404f8ab70206152c570810b0aaa2bba085c47709c614ac0e941038a0e2bb44f78ae700322b440018adb0a8606dc54a817d22262b8204fc00315b6141c576866700f624e44f78ae7040a00645688405032a2bbc0ae8d31237e06dc0e382f3236205e4924409d95a201ec49c800315b6062c04e8ab7013e040c573810b024a2bbc0ae88b1037e14cc57083391a2a2a52081c07b1272027455b818b02be4ab48b08aef03162a9c0818d171b19027604e8aef253a049603d893903fa2b440018adb15ce14b4271857b1086210444491490216084ca2e8a951a5e0d448d5878f0cde0bcc0928aec8217000c56d8ae709c6062c10783e8813b10140858ae71b022104428884310361cb40018adb15a2138c29c807b1272049c3278d3f27d2131c35b809d1825042e568800315b645845538d8d0faa1f34841810b15c1066e25e8a4a8007000c0ccc9ef15cd000e5688003018a14b40cc8aa7046a066c1818aec8337178c17a8a86833306642898aec8333049c0cc852d1b7a13a432688431036131423a918a8333198c3408675150e2bb46de84e91086222417c81258c9a1a6a001cad1000604942aa8ab70452065603d893918761d4457682f3061226bc3a3412580061afc00c807b04521d441aa8743061206540db83f902ee28fc37693b080072bbc001852b15a1000e5688aef03320314396807b1272081426481ef15da36f42748649108620fc4208889229221441a68d3f03f6049c092819b0df61bf438086b70f7e000c04e875883df2bbc0cc8575028601ec2898395154e040c486921e824b1cb41028581108221448a4884310360d3469f81fb024e0e4c09281ef0d6a1adc175848c833301ec49c820503320bcc11a8aa7061a0c245768a87273a2b4211cc52b0a2e2bbc91c8ae0846b155c11a8adb09c62b4211ac557046a2bb42748ad0846b15d433a807b2596243444d420f877e2a9a0aecaef0aea158410285150e5a03942ba8c610afe2104428815d15da141c09f8339152a1aec476415d840a03942748019041a15d46308d850af22a1c54a830902ba2d4a0fdc34d037d027e04f8ab682531bcc35f40b388fe02cc09441f38dee2ae20f0cbe50d5d07566838a42836f006495440f3836e03cc29a807b0a2a499c14f41b78f2214d20cac20d02fa00640e140f3880a03cc4cb89990a762982079c0f3032a14dc2c38a5c832b03cc2c3899e81e71014867400f8a2a286c0db800f01e628442a489131442285450d80f314220314100846b13ca28741f38c350776285c2718d3d10961f5c6c6919f141d05ae23a839281e7119c23288711231003e50d8515001e283c0d9889a801f06dc0628a1b0402145403d8919001e15245088805142a049c0b580f303aa03240ca8a090e6e0a3c50e416b8ee61dd48a48845033636f419c8507143d003e03d8919036e13d40628a1b040222f428a8a210e5a360441f8841108a1ebc3fd914910a21dd41a6878b024a06fc5088a151a7e049c8bf86fd0d6e4fa40ea816b013a03d40078a0903c248d450941e1888a1ffc209804d2585003e445800f04ed06fe396877d25d906de4898a1b0a2a06dc50e912b10961f5c0df8a0f036636820e2c6f3142506fe28a8a1b018a28640b7855b142a06dc50e846b225606fc19c88431112141c50f84e911660bcc184864d141619a485241bf8e6e049c19841b7942a156c50d88bb0a2a06dc50781bf243e47242748d890a0106fe1df8a0e836f156c39f81b7227227920dbc0c50ab6285450c8a1b0a2a06dc0628a15024e05bc100828f037e4bc48f48789143e20b42898267142d06fe10983391faa141c362895d1a5e4aac9778b7d28c506de093816f04021bd437d86bd0afe0cc450688430672257444486431a5e141c6138a1f09d21a6a0d1d449041e0b2481641a1a11a462a0a8c07b02ae05444da4199803208240a18160830f388c1248e36825b00640df412b93de2a92069c02312b502be74182c91e8101567bf8a1e80a728940524019825604b420a80af0032297c2608295069e11e200cc12b082a02bc0d1812d041206840fd84c100320d640c381c525ba06dc0dd875300462c444f7818b03c201543a481f30e261c6c33a849b12de342c28d86171ea23f3c7898feb1ef2176c04080310c56014a02ac65b08aa01547aa8f171ff2393443980d30a5606620f9c12b082a02bc0968209034207ec260807b04c507860958415015e068c0968209034207ec260801906b2061c0e2807b0532309c9f2812b025a105410481a103f6130400c81a306b202bc0c381c5184e144c1c081bb13de1c4c38d896f1a16146c21a81f3082d071697090b083471054104812b025a06840fd84c1015e19fa0d0c0af025a082401181a11832068c23c83870e16071411a90b0838b00640d081a30a0e196c05792dd210d068e0be81a10346006405789ef153206cc28d8fb2803302bc20a812b025a27bc104807b00461d4414a829f098225f4305826b0e7e07ec4b68019195206840be92a325060cac138893100b61b4c5a18a9118c502be0578309050e07140bd85be838b02bc1be838504120a1c53b8309061a056420a89ef038a15bc005896d0c8e05e48dc852925065214051863d231622fc566927104710716057830925ba01ec1be838504120a1c53b830d02b204ac09689ef004607ac2608b11114e) (ReplayFast.packedGroup 6 0x96c13a8dfb022d028676382e30142045e1648ffe814300d405e837d02b6045c72d9191217e1e641678225207e028415e8f8b1cb20c8418f8c7b0d4a0a2208bc07b0bb600ec4c8848b1bf602fc30c8275080a096c85490f882030b147de40e584a640f205ec0e5017a396c080804101390406080903f059e3b1a080c0e5017a396c18894170c6a40f4763803503523ef431482b3055e3c9c72c811702360b4c2da822502021e643cd90a30eaa08bc13a830907b506a60728311282e06a2072cf8b01ca0af476340e5817a396c1898fff08f60f4a05ec311017a40fc0728fbd05ca505c15b8f8a85cb0394171cfbd03530b1476340e5817a40fc18880a11ffe0c4c7c5941705923b1a050d03f207a0204018837d014209d46a787ab217e1db43cc8c81044a37f472c81590eba016c1408ec7187a268417281a904cd028681f82e31d8e02846a582bd1f1502861be903d010200c47938e5921c61e843cd876d0eaa0b94373835b0316028407282990c32101a172c031013640ec44b90e485c740f40ac8dfd05c6093c79342e3a07a1d8c3999030817b0c441678ec7057e3e2c17192dd05a60b7479381591bfa02f43cc90a3046640f2171c2c71f790b86a0b8f8a846b0d6c11a42ad814a01cc25184bb1fdd0a9e01180e10b124332047c65b0032055401e87d30a0e01ec0ac808f10320a548ef8134811f01ec00c815902aa178c849803d0fa604bc088808f0a0e04d414a408fa35a023a149c65d255618cc26c428789a60234a6a4277808602fa138cb0505f62cd2135c1350d7d081e6418a8c82db080c103893682bb00c464e40d7853e00861868183018a0a640b68ad529c6062c283830d0e9201d414880210a0e0c3406b402180424754355402180ea194c32a8353004205720b6d4e30bc6141c19c8ad1053209d4135831104e22b3c0b68d810a66281c41f8841119a2a042f58d4f0f86452418d87a9110a17f4153859084e32c6c28e426b8532141c1868213151e04d403a918d063a0c8a0e1c0190e2105de05c80e10c2a159c8648177085e070a133c39b06b5098e00c83de809737bc78d901d0056012c099423b82ae0a820b5c4e502d508e600c8860846b0b54068415180320542107c17f066907ee028829483ef538c28e41e3a9f60a520e4c0191dd9068e03b8079076103f61708e0680bf08ec02f82e480cb4384311405180ca0064147821300f60144022919f0c6d014602883d280cb01441e880510e9a084c8cf94e511220192028c28f06fa01ec011815902a601dc03c80510a4e169c1c685e480a301ec109830d06fa0a3c923815902a626dc0bc805101fa196c0d181c9078e4234642845511863cf41249076834710f421b917318e614141f785a081fb196c2b080b30346196c22a8b0e80a3054c0ac837d06120c340f1807b04261d34147924700ee01e4a7291390dd64aac0288719018a03f433e8a85157a13a409386b11525078e03d807900ee054c923828f06fa1d34184830d0426078c171854929ca1bac95580510e322a2457480c515a624ec5718a97040a1f220f1c30d143e26dc03c807702a6491c147837d0e9a084c53c92ab00a2078c38c8a9703df0d0406241e3a96603440838f411c4e109c55c41e18e9207820ecc0ff044101be037844d0789075e06585ff0801074e00c8c32838f10b422741bf8bf6423a0dbc0190a8503f607e8876833300648e14195803213ba0c1c019030505f617e822e81fb0ab407e894682f32644975416b80f61f1c3c382931729057e59584aa826b01d403c80750bc63fd403b876b004646345c986ad0c5e301c145801f03d63f9c57b8661066e05ac40c817902be04d40ae4179a31a01d428393f101f2491c9518add001d05ae2f181f706be141c36980f915b9057e03b80790bc64f94147860b0ed619cc0af816b03c6464c145416b8b5223c40b081eb04fa424c43c415d80f2008c2d48b931fea46345a380770bc60a7c10988f102c225bc3fb81eb01c20c8c1af86e721ae000c06281d7137a05720afc0d90dd2171c1af415d9416283450c8a151b161f2209fc0190949049613a86c90b120a2a085c0d52669040e00c8155029e00f403d880b0175027e3568a1e813b044c00c812e8007066404e8ad100f624e40018adb0aea08142718c61013e2bbca14883f1082212c41688510fae0494062810b152a153c35d872f15c22a9c2a58103067223b2085c125018a2b4403d8939040a000c56d84e3013e2bbca14883f105a210c410809d0aea2434630813f15da199c0858ae10a9648ca092cad100f624e4102800315b6138c04f8aef2852210c40d809d0aea2434630812515c20f9c0ae8a9502d62d7a0aec72d040a0d0a04fc07b013a15d44868c610006027c062812515c215241f392d120424f543198d48824b2b44296807b013a15d4486893908c2119c0018adb09c608140b7812515da178c54381391a4a11bc40e883f209104960b7800315b611dc29684e31b7a199c88984cf108620fc1d688210f5e20b497d84d109f6099c53d81d9111e146204fc07b013a15d44868c6100062b6c56884e3041208e491c86bf0aaa2b840708477104e41ba04ec07b053e000c56d8ad1013a03144f78ae709c6027c1a78355152a15e4577409f80062b6c568809d018a27bc57384e300f624e42838aed0cce2604421883f1042))))) (q (q (q (ReplayFast.packedGroup 6 0x1142d583ab2416101404183eb01d20aec7ca40e980d6048c09780490c8601142d583ab241610140418405069a1382041ce4f2026438c27085d901061e642af82c121861cac07483150825012607f811700d604bc3818515008a00640ee8cf91756393c80f802721c64d9c9ff86d10daa23543d0879b009203a42d785b110561d541ce83bd0ba220fc410952309e6135427841dd8db21fdc0abc2bb00e104be218927a80d7045c097806b01a20f1c03d86d920a216cc0ab843114a9055e738803102ae2352097c3eb025e0f440ac9084825f0fac1e38def0576376208bc117203a1b64836411787d6407415d8f9e81ff406436c9066813f176c7af405781fe015a037c6db0a790156004806f00aa05641e885c10f82262408b40558012043c037809f00aa16ac2c28f9b013e0adc0524055821e0152033c05b00ce0f4204fc09f0d0a0774097928504723a6a097d1ef008a006409781111efe1f042b741dd808a00643fb809f0d0a04bc08881dd23f208741218f7f0ade112c49442438cb61b9431e421da3f200648949043089a15bc12141dd813e1a140ee91812a3a15720eec3d102af05647bf409f808a027c0ee82390032055c09791290542287c1e885c11742455c8a041dd813e287c02286ad0b56482c11c83d1043a00646df89d113fe47e40cd860d06c106b63638ca2813f016c0ac8a1f0d5a1dac00c81550b56161438582a10b3e26aa037c10f0012077403781ad1e6a3cdc346809f035a3cd40378f370d1a08e479784a10c4e054471490e30f3e0afc4278f01090208cc79941ad835a0934346899d047201bc04f815102b236a470190e30942189c15f879f1bb2213c11984811c0d09360d6806f049e3dfc126424f849e0564705424d80de06b4126899d1c15093603781ad08f6225473840558d5a01520d6c06f1ada41b415f8f9f047206b483081510942189c73790e30f321e7c3ce87e7109e43b44b08509046641a42408373220908ce0228716843f01ec3de41ada0da0b1c7f2406f847216ac6b2821f00de160c1e38233049a215c3f382b71f3225847c8406f847216ac022807b0032008c0979129003e04440d6815902ae15bc03783d0835b0f747f282391fbe16ac6b281ad1f96460426586850001087e10f8f0d047216ac022807b02b200640ab802307a204bc89482a1003e0444037c06f061a27442a3829e80df196c051865d0d2e1b94037862e843f16ac6b282b71e01077600481dd043d08ee36e87a484670adc7cf421f843e029483385ab1aca0adc7cd421fa0ca3cc40ac824f1c0907760048c7503b7011404e41ad9e1a02947ef8fe31ee60ad47e5410f8012013c05ec10f02b202f2087d2a1021e1d8c1e84117835a08ea087c0bd25420a0400c823a81f7022c08b40e5a0da095470540bd98de26f400c80bd0502180407240bd98de00640aa810f186501ae07d8dee809f013c00480bd04ea1b240ee806b03b6333c10f867c80d7411c16482cf057a034482d822100d508be4c89106844316ac2c2421f82a60df401f82750d921d74140805b134230f4293818504cd07764de8cd50eba09ec0ee420ba0d2094c7f141dd8a1a01ec09a865b29e60a7c10983fd11661d0c37088e0817b058c027800900f60404950828303ba0b3c70585ab0179077608092a104aa0b2415e901d1f3e0df414f8769051a0c140988c88820336dc12a8ee2817b0b2415e8def1bb20b74979820b1189013e02780bd020106f606781bc817b02f40decdfb137906a67b382491df102f605e933482fb3d9c7b4868d1ec50406080804e82673d9c12a8dd2820337ec0b1404f809e040403a4117a1ce0a5417483850ad9013e004804f01ca04060fd86be81cb042c4de404f809e039482382c901a1013e4de804f233a0a52072c2dd266902f61fe829480cb019414a406b9f3e092478040658e9a0192027d33500f60ff414e400980123d740278e5908e60f22027c0bd1cb6438c3cc90a3207a013c7ff82c305920b2c15d8fbd1d8e40fc7c586350cc221ec1698f27046605646fe404f80123d740278ec7058a0af41678fbd1f1640fc1be813124f1013e0278fbd058e0adc03582e1207d013e027845c817b00247ae80e51ffe05147c582bd056e02f2072c2c3059202f67de81511d8d02860a88074809f02f481e804f1bfa095430c80091eba0a543c1874d0142439c31140bda07a013c6fe8255005600247ae827504f645e4793404fa11a018c30c80091eba013c8cb80bd0142439c0458a31007649240ee874d08664b040de8ffe817b40f40048f5d04a639647de827b249a220c139404f80d2018c0048f5d043e02f413a876904f609fc13e86e9051e3c9c72c8a1f009e00ec6698220809f40f42da8e5b0b76438c507891902661e6402790a302fa366205ec61900123d743c182950e9a188c873909d1cb2028681985d91cb621242af406b80123d7416182b71ffe0c747c5400980d63ffc0d480091bfa0564050406b801237f405080bd00d6396c2dd9191217e1e64112815901ca3ef2035c0091bfa11ec0504009814202f42ed802b0202396c08b8fbd04a208943cc87a1217e1d9412f800900fa08bc7ff806b18f108be08b81a985863ef208dc3af04f1045e050810102a2396a080c0bd232242fc3cc8c812079028676381011d8e40f40508dfd190202f42ed8799217e) (ReplayFast.packedGroup 6 0x8c6a9924526fd01be87e90f91ebd01ae1cc810f00ce16ac9aa80630276026ca728295117a2464504874d043603243119139143617e42548a13040a314c31286330a3e1dc43ba85690bb61ebc4228a1911164c641eb83fa80cf019c035806f08f6092a037c0d10aa6054460f406b80ce0024035800900c64984202840d1366030415481b9049901ae01c806700ca186414a874d0c461d740d489bd0bb6041c2028c1280cf01940be806700d6002403780e5059e0402037c1cd14722daa035c0670eae2b94a7280630c320e64021813b021e027c2ed82250ca21e643cd806f00d603f485f8755268e31b420385cd0ba2144420285af04ee01f410892b50c721a4412e818919c2256204fce91059e3da2033c0630c3204cc004810f0092015409d806704a2176404f42518ca200ac1658e0a8267186401c825104aa04cc0728e070bb6262a128c03900c6186412885db24c21944202913b00d509467b48f6508461b5c4bd417d80ca018c30c82510b16101421880091aea1f743ef875521da43e4099817d0ba109463ab806500c6186458387bd262200242028c1324c2176c099424f811a344459d424da8fe0b3c82c424b99aa37ec5834083803227f497540658106022c03240838c32037c03f819d0012043c871879d0f3643b43aa8b3101061734024858d0be61e0c76c8e01004f06f4013424385e61a549f28a1e83eb0e6403f861900e6048e0248082804f037c01393c90c321744342812327fe0b1466a82c90e460bdc8c08fac837b18640ce807f0012020c02481bd03e9020e06f90e30f361d543ce90ed0f321f9c01880830bee17c470484050a1207b42c685db009a0ed46718f6683eb037c871879b0eaa01fc00686191b6e3b8c0fa84071da61d8c74241bd859e0b2415e819d021e037c871879b0eaa00240068619037a1d8c12184070ba23cdc78086850b564bca121c8b5049641b20dec07f0c3206f4121424b8b3616ac5d292f28487402c80e81f51bdd06f60068dfa833b0e641e9807f80fe00340fd412f8bb2176c097905680ff037c03f842700fe043c0048405211a4f9450f83891efd01fe00680df00fe067493081bd137a307c3ae924d29e613320cec619021e06742af85d90f06415a0cec031044a02de3ce879b21da1d542e6858d0be501fe30c80df006201fc08791531ece08945ab855e80ff0e7c3ef90ed21f23d9c4df8f4c801b1da4305828f00c6037c21d94f3049601a40ce82f3048600240068919141e288450d8cf51b2a16dc03f840a801b0a3c3b4843b033a0bcc06f82430012109c14787690876182ca79819d05e6037c125824300120564765839f0fb642fc05b9047297e12e40069052816f0a3c03c807701be054c13a8023050209ec2938361016e353c7ac419d88761da4147861901be0934018824300120674a6a8c13137a176c13d8f4c849b0a3c0d9424b80ea0bcc21d8769051e0f4c121c399021e287c50d8b970741037e06f8e71048609346d4824b1cde539445782530eba390c46294f30cb5093681b824b849639aa06fc0df073216ec126824f0fca1e8c8488224849f09346d480df222239aa126c2c71c86056459742438d7e090c06f83990791090e12180750486390c735805d1cde094c16286951c36049601e8a1f00f62e4c7fa876b02aa053c09a827d0249090e735824d02b2386c06f84b916d60af41218e34849b39ac848824b81be0e645b5926114d612dc25c8e63112e39a473893a51c3503fe21e8aae81bf037c70d80ff059e39c207fc0ff1cb616ac06f8e1b0b0a0af471a40ff81be386c1648e4e81bf396c02a8e4f0496037c07f424b9ce201541658e4e848739bc457825322aa390a11fc3690765089e08982e683e3227492441e19fce111a0d7ca5d14a211844924163922a280a086c2c900e5036608680d2809f270c4e081af009e117c235890881a71c7403d802303e2034c0b18fe7007e23c435685ab00460a7c3a481e105321dac06c41f183ba01ec011804503e21ab48c685ab00ea01dc1e385f5194609ac01185e72836078414b41f183e201140c187d283e307c40c1807b136a1ab490581dd0871035e03d80d6843b0c345cc41dd843a2e940ee405fa5f6017a0eec71d03b9087638681dd00f60c346be41dd8d5a16ac0ee8b93174a08a20eec6ad0046141c0f086e7103104be3c18f668233219c09b40b5870608a2030c1dd1142481c3ae805b187a0f242e087c100c202d408c89a0816b01ec05a40618b821f048aa847300b630f43ae88a12216268408c873f00c204bc5a241dd844e077479682491d9e12ec26141dd88860924261419d80125354930412f816e05ec54c402d805a47d208bc2ab15d503a68a18ab481bf011406f406781a237bc033901d00560f44640879d0f3643b43aa808301d223545d5920b080a0c5c7ac847328163c6a074c5c5143d020e865865080cf288480e873d0d0a03446f7802b07a2020c7c48f1b047e1cf42e08067147e30f40ce8cf68107406480e8fad231a2e4c12588d1147e3c6a024c0490012015404186db00d616ac367865f0c6a35ba041c08329da406c03585ab0d9e08e432f86310a36342c3c2408380d61b3c32d406b80de11b480f40498012043c02a8045024601ac09780490c8616ac90583eb0756101404180e901ff0aec71a40e9824601ac09780490c86)) (q (ReplayFast.packedGroup 6 0x4ec0f640f181360392077c2cf026d03a67da82c7036640bc459808e81cb395480e80e501a214fc6fb40e59caa13e480340cd85ba08f205fc63523be1654487865c817b224c07b400b9bee52cc5a1901d001602f405f876308e640bc13a8f5b2416463c11c9117085a3952005cdf7203a401c005900f003200ac8b787e5019a01b60368e54819b010484087f7205204547c383cb2045002e3b1847304ea0a047ad918f0016395205fd4b3168602f48aa82bf1f0d02f606883d08177008c01d90d5041d01be05d8083080a01bc0068083080a006492383c71fce456420840bb91de082400c92af184d020e04180bb11de309a05dc07900ee00640118fe706d5020e05d82090032491c031802300ee01e40418c19001a3f9c57b80a5016223bc61081a310be007c19c91810a2a15542a5836f0f8e12543c382ad178e2eec5e287950d72192c1a78d83025502ee9238063017600ec05f89b3010e20cc208800c8177082400c924701760a3c55a8a9b046e1f54423807700f202f419c8612817b491c55a8063125e08141048019004601dc03c808319f62ac428a8b3301d22ae45fd84108177082400c924700c6008c0348a75156a24bc0648205017610449528bfb00f2020c67d861315722ac428a833911ca139ca238aba8177018c497820501ea35fc3ba8a9b108a46741aa8abb24d214540ca409f966e254c2308b508107006403b81e080ff09c417f830715fd01be031828724925352035c40500c618240f89159078e1be2032c28f042609b2025c31d053501261c28309129d00b606781450d31009e01d808b004609f44d08cd3034e4a7a006c02700c6012c006806b20d200b4202858b26223b8c164901c805b01ac016802720d2012c006809b0c1653cc3b4828f0c320194179889b09fa283c5558aa915360124102810f085e00ac2a0915d20ad01ae025860b29e610ec3b4800d04ea009ca72851500d601940378f6704f609f403f8a1b144232fc5a58a110a5e0314a1e842d001101fe04580630046043c95083990076041c0bc843319a6465a037c0270c3243e4431886b27fa42fc3f1810f217252e432d906c80cb012c147802703663f92025c02703f63f94032804b00d604bc013861918da157c16182c51c12037c80e847b1dc501ae01381ed004e018c28a84290846116409d80088097009c834802d0aea3f94032800f052a2e7c0dd82c51dc500b6025802d00cf1cfc532406581ca31ba016c02d00971d34013862300a23f948b08a1b138a1d74637402d852a003404d802700c653948348769249610ec3938ae9154a286c49b816d060e1eec1bd80cb0faa2b0c3bb86f301e235842178449203a030413d9301022d009e0318619004e0a3c305800d249610eca79809b0e4e00b40d9804b154a286c49b816d06f6095442a404b913601ba024c4fd00d62aaa016c02d004e003404d860b29e610ec3b480630c321b6c5788a2115d624f4087825506f200e421184b1188d00b6024802724961c9c006809b0c1653cc21d8769051e09d403186190106027c016806904aa3204025806501e61e7413d800921da019a016c619004e0a3c30594f3001a026c03187690876492c3938083013e00b40248137006a37bc068800900ca094c03f408395d22a9450d830704aa020a04fd21f00df283c27e8aab04aa01ae0788205213e49a2024c02724961c9c006809b0c1653cc21d8769051e5394031861906720124004803900ca0954129806f1ac2020c03f806b2136082c70392fb01c2455408e4083954a24dc42a837480ff108c30c807f155213f45558cc5153d01fe031861906c620c4a5287d50f9e1ddc60980f10bae175449d8689073901be013828f0876182ca79833900c65394006804900120194129825524961c9c04d86190de601bc0358515084610cc54d849d114a2ab2037caa5126e2294561406ba43e13f40778a9c80cb283c50d8a210a5e487a024c3390732010c09d87bd021e027c5078a1b1696487a016c0270c1653cc006828f29ca00b400480390032010403186192386030405d8cf3080a023484c833518260b54649402d873202f40248a20804f1864016807f033a00240878123005a037c0ce810f21c61e6c3aa800900fe18640358027135a3b7c12b81bd03e9009e01680df00d610a430c819d021e438c3ce90ed16621e6c3aa8799217e0024018807f00de194403291911a9e0d9435d80271c02381c4cd8e03071e04240e580cd080e17342e885af0b621ca408d402780d600b40ce810f004d0196016819d021e019403f80271ba501be01680df033a043c871879b0eaa1864865406b805a037c0ce810f21c61e6c3aa86190689019e6e694e500c6186403790f902e210b419f8f58805b03f401681fb18dd00b6033806b001223743d087e300c6020c07e86190f3a43b4635806524c2108c01c8405272a00b42ed86510d9e1e6c3aa85d10d0a196a016c0091ebe3d946e988e9005a12b47b040fd813601a403580e50012186446e879b0eaa4e240318295123228243a680f122721dc45d68a1281cb0a543a686230eba01444de408381ca0a543a68623010604043ae90468107020c0a88c6e8107018c04140e580d6002407292610012018c2028423055233ac77040e580d6002430c88dd0f3a43b4635806301ca10142c5824f1db103969308008813f) (ReplayFast.packedGroup 6 0x6be03d81ae82db01ec0b641ad804606b210dc0230525084603d93b2840f01ec10341f780f607da010c07b0041083e03d89cc826b01ec09a40b1804602c2105c07b0bdd036e03d80da812b008c04a40ad80f602b20dac07b036906160118184840b01ec2b4418d80f606320ffc0230be9016603d805883f701ec4c641f58046334a0d2c07b034907c603d81fe83c3008c2e1419780f6065a0e6c07b13d5072e0118af6838b01ec3b341bd80f620120ddc0230a4d06e601185228337008c0cd417f804605fa0d9c07b093106a603d85e4834f01ec48b419d80f62af204cc0230131066603d8c608327008c335418b80f6116a0c4c0230cd902ae03d80aa82fb01ec48d417980f626d20bac07b07c105c60118bda82d301ec43a416580462dc20a5c07b0e81052603d833c828b01ec560413b80f6064a099c02313b504be03d88088257008c1ae41238046356a08ec0231965046e03d8cf2822f01ec6bd410980f62432080c02316e903f601191d281f701ec9ca40f78046301207ac02317c903ce03d934681e301ec97e40e380f6038a012c023004903be03d890481d301ec48f40e780f624b2072c07b1275035603d891c819b008c2cc40c780f61f1a060c07b12bd025e03d8926812701ec4884085803609540054081859e3f1a036c61f1fb5018e08a81d2803737bc00d800b00c602d46d1406380da006c040806321ce01340cc8ba5026e0b3c6fc85ab057a32246eb406380c602060058def0073187c001401b9bde37a401c800b04de370420c861f003501b60058def1ba201b46f480390c3e025a036cdd1001637bc30f85db0102024c0368b431bde0f440059155010a375c6d180a1017f0af409b406d8016187c2f9886d0f4601b49f980a1026d024e00585db0be621943aa94b3080e3702040cdd10bb6002c6f7841d084210246fa8da31bda266c9aa8df11bf237cc1c786270d1a0b1c6ef808129661fbc6e040819bf2020416e82bf1bad02066f7800b1ba2176c04980811bd1024e01c84190eb102062c18ddf047a020405f8da28103160c6ef823d1ba237bc51f8deb1bee02041c585b3012502fe6fc82bf059e375c09b82dd060a006496e87cb27d637d4a8e86f112e102d606882a30aca52cc04283d08127108430f85650bb60bbc4558863217e09748c8827506220a946a58dd6810b1d8c23982751ba202042ed8a5305dd01b664090e31b45019e129822480cb0144459828f00ca0144098806701aa014403a4067a11a014439f80650dc21b9c8b0804d0046173c2b686090c0e1aa40068c27082210f4338918b126a0292032c0510ea2084c147806500ea00f4031873f227218da032c051233a1ab44ae807500ca45841098fe702c214343dc8079009a1cfc0118903227253cc3038bf7001a4eac2158410809b019c031804d018210c49bf873f2272492ca7983d3131a181c01d8cf30cf62992033c04d0aaa019c083806e80cf01d4028806680bb0144187404d8e7e492c39f80630046539437788e5221a01742768339001a44e4026908d29e60a54303823b26fe02ac10d877f06fe05244c684bf00ea00ec2d2850d0f72354c88a806d126a22a2036c1af1326287c0938a3300e647a40b2405d8e7e492c6fd404d94b25394a7e40478c3e316c2e8402b80f64bd200dc3991826176c6e884730799002e00580d1200e009c00d8fb50032052a00dc0270032006c72a901d004e062c00580d1200e05a40408f5b01de337c6b5902f0c6a00ba013d01d00160344803801b1caa106c013802b018a04dc0938aae805f056c4d08327129500ae00d901d001603448038e550836009c01c807b073e1f6c3ef814b1ad642fc8768fb5031a3d6c608862123be2682013c00b02b203a200dc00b007603448038039203a01ec015801b0c32423420c8c130bb6052c7ad8fb52502435401380fa8057040c005401b826e0b3c817802b1f6a35ac00d80bf016a05d200dc00b01a23d6c1e4802b1f6a176c00d800b01a2401c09b9029097201ec6b58047203a00e48b787db132200ec063805d22aa0094791815b005e047c49f90230a42405419283e3010a08ac116847c808f407400580d1200e1064557402b801603440a590068037002c068900711ba1e843f1803922de4072005c01b001652cc03680e5203a01ec049800b296601b4001901d00f6244c23181c50531002e00d806d1bee00ac80e807b0016000c02690c71eb6176c1128799217e430c023911908d2118c9b59015012710b40b884831011013680e853f1ca9002e0058b4300da01ec86381371ad60b3c16e8305205e3cfc4ab401b9bee4074803841910fa49843ed87df296642fc3f390ed01263d6c2ed90f9008e006c231907e803752cc5a1804d201e0ed42d6800b1ad603bc16e93bb205e006c58b404da9662d0c8aa80f4808f013402385c1201d024e803901d08324984a5980e700db37dc015901d0c32024c803841910fa49843f287df296643b460990f90ba63d6c41e806c8127407403d80f301ee024c2ec901502762ffc72a94b301e1024e03d901d01e603dc06686191bee31b4a5980931ad503de06686191bee3d6c2ed8c6d01eb002c6b540cd80f6407407986191bee033480a813b1caa03c4a598bff1eb645b493f90f8819b18646fb901d0bb243f46368863168652cc06691551eb610fc80740f38ad6))) (q (q (ReplayFast.packedGroup 6 0x15601f805480570f1c342802b211a4b644dd80a4805700ac1e380a513de029c0a18d351cda02cc0a183c709b6137c33c871b1a6a39b403b80fd03fe179c7f380ac814f1a14053806c816704bc06d842111cd00ae05283c7005602cc0c880b30b560f1c342821b01831a14094806c81670f1c3429247211a230a036c16b1e2900ae052860301660e8c220935f01e9001e03a8007078e00ac060806d1fb63f240f28e41054616cc06e85cb10b643b487c85f71e961b3c067827b01a24934165859d12163f72060c0c1003a42349f292470459030601580a701b210ac0ee818b018103660ca951d01e204ec06c81f7024e01ca015c03f005610b402ac4eb011a0472003c0a5078e01540038e4b046238fa003c05501ee0f1c1ea800700b624a40808073059e03d42d5814d250a005432f410188120f5405281210d5a03d415f80c1087208cc7b882311ef503061a48b8316ba0302003c00700aa03dc1ea803f0202048424382bf013a0e42090d20b087204360ee9180820301cc16782bd01ea08841c840f780aa03441e383d5014a066c07b9247211a30d40b993e525b2058c0e68169068e2d3a07bc3d50452141c1099161070e2bf4078405587aa00ae01580d102060432015c3c7043e040c7f3951d08a20424477822c800f1024052805502ba392c0038ffb0d5a03dc1a48aaf035600ac25d8bd100e503de2188ff70aee1b5c2598bc5253a2f32003c0a500aa05747258007039e4d547fb857701ee01cc25a8ad329da2b3a07bc5ab0f9611ec16b8ff6800f218c43690c30f46089400383c708823f4202ac61f05da4dc2000c0a5021e3f9407b8055078e3f2c08080010992132c60f928b1fbd04063428f7f0b564bcc84240f781ee01cc08093f281ef1a147bf85ab01ed04063cd87551fca4edc1e38fca81ef4bcc62140f59ff631141e38fd281bb3c2c1248fda8193353c47a88e30192241c0fe870481a70954795405f802a1ab2027c0911341011e00c8195038202e40e4401594b203d403a801517260054329865509520e5a010c15b01a50056023865501ba1cf400a88c502b20c2c37086c500420e6406883c7007e429c94e81e129ca017c283804e80431cf400a830b118a1b1443b81590dc2011c01080f70c762c2c6848ce481eb1a8c3324015a9e6195432980470a624634392859f002a0404941813101ea04e401f90a701b20fc409080228273011c32986550a624634080843d0b3e1c949d586550ca6011c298918d0e4a167c00a80f50cee46dc941813107ee008c03b8121035a299a090c13d0241005607a849327061a7c00a81a307e6429c9d541018caa03d406e80e78076441c56f8f1c808f194c32a81710dbe1b9c39e816101ce1b9c09b873d0caa194c01081391836077436f86850d9e0f244488a3f0202174c0b79121008e12e46874047808e002a0b7c00b026e335c023d00329761064023416183ba141c1e483d323fe05545a3831906e2269a09cc1dd0a0e060c0049019084a127c25c83c9202e135c09b40e781ce194c32a842509521afa073c6e70a0e03741df80e681f3077c0f481eb02c20c648c140e78caa1b7c39e856d01ea19d446886e70042194c06e80f90cb209642f382650a9a0314539836701ce07c453e8aa11546032409c816f077208fc4178886835b143c0d6803d23050086010873d15e5068e33a87b701e905c625494f28043019401040b982e2068a058c0b9016106c600c836c83370064682411d803204720c1c00d134d016600c805882ff0064686417380a246720b8c159036105362cb824082972794489413382fe1872095c1c90032114c0ee83d2822f0064229411582e225aa016c30f29ca299414a802d11be1302014c20103fa00a2056c28b0d7d024e08b89d3012602b2061c3bb0d0502ce6b38c230d1d02661058ab880bf28fc02f409591de060a012c3c3026633a4012406b960e003422e406781320b344004045803a00340a581732315010684692d9006642348858a3f21d2053426e847306c23a1a019c06f00e9007601994f5003a050c0f1922f00a23f9a00ed19f008a0074923803317f60f4c92788330ae2114c1b08066803b00748cf829516f20294070806b078e18240378041248e2fec8b98b2880cf0cec16f401d80f200cc304801d00a2056c0a98095052a03844d0893f02562a12022cbfb1375010644e9106806708dc89c874d0e7e1d2c5fd86090032010403380c30c12007489c874b0e7e019c022803317f61d3411b804100321c2400680b30226081c0bf809d0665044e72980b50015019e0198bfb22721d2c39f874d046e010400c87090e16182400e800d06de0e9408881150226196c1d48333033608d416a80e10036019c00580b504aa512472b40678cb6182486f81c7040a1d8c4b888f3057100ce89c874b0e7e00640198bd322e500ce5fd91390e961cfc3a68237008200643048045018600ca022c0190ac100ce89c874b0e7e1d3411b8019112e01144e48e53200a00cc57c91ff00161f947d987a300cd011600c80b280830064020804522e602cc2b0865b112e1bfc4e4902c846f44e43a6873f00320d82101c4370b1e326a0f3cb1f0292079c51b40938406024a0f0d1b903c102ee15d8e988047008c762407b80f602ea04fc07b013d013e03d804e845b01ec88a416380f6058a115c07b0c89) (ReplayFast.packedGroup 6 0x3a023cd8f0039004e00f83f5275a004ca0a84110cf900ae00a92ab0dce30c489a89ef02fe1562003c007005500860038020808b001c5684043800e035a020c00703e5000e00380028073001c09f4033800e0862018c007033100be0038108805b001c5a64027800e1172012c00727e1008e0039162803b001c35f400d8452001e003873f00ca2992003c02300a201d401191610e9a188c846909d000e4f941e3908d001a00740a588c31151001e01680230e9a188c302801d000e00940ef81e904050096011802d000e10dc3a686230c0e0a3c00e821300ee00bc2be40238c5a008c0168007004a10f45ea908d2316009c28a801d07a60f249d580770c36164c2ce85470cae00c401991ff00c2083a019c00d003a248c05280c70f0e2b3a018d08d05e642c40194027804e4f7c0168007004a10f421b908d0046003400e8bd50ab606bc01883ef07a6228403c807723fe0c040294031805a001c21b8023087a156c1f783ed211a01142ae4027805a001c012843d086e008c00e855b0a0a009c5d2860711de0f4c9d581470061009e00e802d0046001c012843d17aa423483a918b275500965cc865b1732008c020855b008e00949f58027009e0b6c02a4027805a0e9c1d280410856008c2ad80250086011c9f58b99001a00740d78a370aba00e4068801b01d603bc04b80d51dce03a2012c047004a008c01680410ab6158c2158b5f0a9a0e941d3908d23de4b64a2a83c302660132012c047004a008c0068055004e02d4027803980aa001c0238e571732010428a8023001a00740d78a1f198600e451e40559732010428a8023001a00740f38b1f0292155c4e54025805a2e6401180410ab610ac012855d0a9a0b6c027c0d101090096011802d0082156c1d283a7211a013486e8d35091e124401284730782033413482f0809b008c01680410ab60e941d3908d23de068496c848f004a28fc0e8404780460d82021d4e5211a001c8f780668073192401c404180460d84011800d003a001c3c2822b018a06d41a581128067003400e8b0102ea118403f4023805a0104028802d211a008c94c80070066011c0ee812b078e230a019c023000e00cc021810d008d010e00381c28067001c0e1908d1a9a0a5419c8209003200b41799299000e003400e860b249653cc0da819d045608b4393816d06f619243e893a106b2214437d8cb90a2a13da011c033005a001c21e854b086e007484680230e8a177c83d8c0b003e00c41e9402387a600b4003843d008600cc21b801d0a96082403b81530b1e0f240118a6317520172021c02d0066001c21b801d07a6016c10480b902a6163c14080e2808310140418074807f06a44d040379292271a016c01d005900c60278022805b003492384108013067c0004007806200ec026801d000e1d143b48623211a181403b8d4d27ca07ec4c88d9b1342056c0a981bb004606140c0816519de08d43658432800f00c4004806f000e01dc923801d007601348838adf101a0224043808d080a0d84147874d0426188c87a87b90c0e27d49d585bd043e048c4b885dd086a1572003c009000e05cc018807700de0134a72807b0356441c16a808d01a210ca003c031020601340188009248e539403780370792531c03b807b02e6423428a8007216201046e5400798be0034018800900de491c00e804d0c3200b40f38a37000e01cc06e819f29b900b6846803100de491c049804d0136002c0ea8c1715ba190c2388a3d145a288c12194348013013432d802d006205640288008805b00c44c8803b009a0df41b093d9005a07d201cc09f2082069a01ac1ed04aa09246e2840d1b8500c601893df006900de2188560806b01d40288117101a028403a8051042a045c8c48031009a53941e983a5008641f486f8adf0a2225c41b0833505aa1842018c04d0cb6087403a402f8122038a015c0b105a100264468c1702a6056c00484970c7e44b4a49811f1d0e31641e386cd045229a40178963207248040e2844b248e45cc92b4009911a00ac86e855313e60022015cc170f8a44841878ef70d0a154c09b80d1095e00246e78575006e47d4a0684f28013002425780d727be002625780090f8a031c583878708d6007456840098f8a12bc5838bb3026e315c16790250996404401a8bc5018e002c30f869315a200740b98b8b23f20514065904d1e4a0a8c4a280ec8003000403a80078012001c0159247003a1042015c00900723f12003c405000e24cc0158e3d087a10dc0188bff1e9100c601880091f8a187c87c81f910c6219485f87552322353c188834104ea3ea492681930b5a01cc2e58c0d010100ae0048fc50c3e040c03982cf1f8e0b2415e8fa91ede04c4001806f0a8a0d82003cfc5080a002430f800700e602dc9f9400780120a8c71e861f00ae3d2487c85db27fa219493182750eaa3ee420387631e11000603a8001000e029401580550862029c0568191086210b41e3803f018202c403640ad831e000a036c3c71a6a4b6438587130e3615cc4b883a501ce062201fc685007e2ebc1d2806d0286546c03b8122814f00ac02a8431085a0f1c052924729ca01bc02680a7015a25c49699106815b3fdc1188fce814f1a141d18fd922d2142a02ac02b00aa02b41a4802b00aa0f1c0c880a6815b10742048fd926aa0e8a053c12f05a2036c494840901b9)) (q (ReplayFast.packedGroup 6 0x35ac6818010802b0aec05f40078012001c1648216800f002400340118012000400d82c9057636ba005c0090596055a004c0090c6a0052004c0110012007c00881db001200042a9801b001604dc167940b0e663c948aa9010803f076c60b4013804a0b2400940158022242c00a9284802300740048001000a00341c183850022009400f802121260f64141896880430b242a980350025007e0048011004a0b241658005001a0e0c00e827500020b74010801f002600dc4758151282e176c61c8311008e096a008c005001a0e1400e800900020c248908029004e006496e83d9018a25741418ffd02be0042014c00d06120e0c31a8e96804f00a45b585ec804b000404240138002004a010c27d02cd007e00f824701a5007e00085028027012412a87fc8023000400d94b316d6502c78c4009804e001603a80018002000c0ac8011000a03442a980091ad6187c33e40098b56008497940058022000400f800d000a041c117812d0aaa366a002c00500020034008801f001201dc03c826300263f546428185094d004e000800502b2004400f8009004604dc15e802a8013056431a8013003a00341fe80092696196432d401f8022000400281590aa617b45a28b6a8023009c000c00105860b1c00f801102aa009408191ab011e03440028e5709f24022015c4f91c65007e0348001000a007c015803d00ee053c0aa801d004a00c48b08291143e0be400182a723b6289c0be8051145100c601e809c8057007c000802507fa309a00fc0050d0a007c03b81250039007e356805f231a00e4006801d06be084c2a2832280230b0c0204005800a0032004c27d0c822682003c009026d0016002800104a60adc16280070562151474f4007800e00ac002800104a60914161800b056e01e4008809d056e3c0a008c3810eba033c113810b1e8a3e3471b8275009900161be8031001600ac109830906fa0c341c28005006200440ac8223000e0b242a98d6b015e3a244dc8ef1162e28d4890863526962df48fa801f1dd60c443ed91850fce3a4c4b0827d06523b5401f844d018500461be830902b200ac6b5800b015e4484164801080630074186837d02b200ac00185c90062154c5a28ad280630c3418480030b9200ac109837d070a0014003824902b2070c0628e2b015e366c072800300d24ab4574893515a653ec2588030800b05643ae9335236e0a040518004805700341e3839922c2010c087402380460b246874023817604da004c2bd1dfd001e0038001020608bc083800d0706009c00e817722c204b42aa8d9b0055001e00682f3007601140d583e50c1e27bc011800907fa007407d8837282a115c0038c42808b00ec17980b122c2084c022824504a6040c08d8fe70f720a4449a8f3a808b0bcc01d809515be0112007d2ad001e1dfc50640238032008a024ce89048e36e2014c88d224200a2021c01d25f600ba011c02316a501061628136806b0a045be403380821724019402d82a2040c03a40298aa60462011c02302f6077c0f481790112441c8c44023804600a40168d390e1206c419a402d8052008c03a81d90426346419a4029804601d402580290422021c3c6865b0011008e011822f0156084c1848151005a009c4468ac521ce0122016c04b0085008e0258029041a0d3c0db8019009e27bc1848385017a439c0298005028204543dc89a110062a145938d6b0066008c02080350b9200b2029c27d0039013e025834f26021c241068715191e0cb401490d3003a038400c865b005700bc015404b861a1d2469c807503b2011609a801c8087196c014c3510d8a1d0c3758043005222ca021c1a525ed00a61a886c522ee1d0c3759355045e0f4a009c30d001900060008074802327c477840098562000601480110002002444c801300e60b243ef90ed0fb642fc1cc800d1c96523c005818d07020dfc628804b1ea5004601d80110116072c56f4011807600a4000801300e60b241cc800b01e600447f3800d003a084c1fe87b9009d00a600480450002004c03982c90732187c0148fad050e2c5416c94d48053187c014824900d2000400488990fca1dbc3ed90bf073226f41e4805b08e6317c3b18f4d04ea176c12e80c900fa037c0dc9106805300042f08013800200240aa8019007a02740e987d30222014c0148055008622643ef90ed0cb646043678013235a46ac9cd94b71f55010e004804280ab00240008399083e03fa014c03d0052074a029c1d3020a00f404e80630052002400088990fb6203c052855109f2014c7f7807107964cf47e984c91852121a029c009000222643ed880f014a0afc7ba86270b4612247b884c918520e42004c00107320294004805300c62c8a029c009007a0004052849f07320274031875f03a603e43c6805300523912029cf7509f20aec7d791810dce47cc3bd8e2f1e1e09247f6405188d61cc40eb86951a51013e1e48c5f208901366a780478f4e2be2018c261158d00ae0358cd48053007c08e80aa8027004c21583d30052004c2aa842f085615244f786e30dce005400e802b15e6031445991ff070634ec017861508960cb4542402ba55624d4a7d8143004a100c1098ad68053004c21583c880271b8c373802b14ee203401580150dc61b9c53b89ef0dbe190c00980470a4a00c433185150006031406f81b3005202640cb90d90b92) (q (ReplayFast.packedGroup 3 0x4824003400f800246240018013001200341be83830a0e00546b5888d100600cc40681bd001e07bc7194013800201d4006801d080a0df4009802d0036007c010c009002209546b5401f86fa00249308022803700b41cc842d22c21bcc00d802f021d006e004814b0cf9004e009800107a5005e0008d9d00123e346ed8e37073e091c3ef8f03015209ec7a24013802e003400e830d06fa0e9c012800b070a4a1432d86310c5e207c142828313fe004a00bc00d06fa0c3400b840523fe006a00bc00d22c2287c0048001074e070c00f89ff150a005c49a401f801207ac029832f141a3f5450d8a1527de031200dc0090046) (ReplayFast.packedGroup 2 0x14003800d061a0004006837d003a004c00480250006008400582bb02a2482c0c383b70021000600e8283001a0e141be8001004a002c31e800e80232ae42e48016801f0c249044007800e47fc00980072416016400c8009001600340de81be800f003c000835700120074006827506fa21fc0088d6b22f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31641 : (runProg 6 (evenMask 217) (s31641,get4 s31641 0) p31641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h54 h76 h82 h84 h86 h88 h100 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,Z7691,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z5187,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,Z5999,Z1922,Z1922⟩,⟨(R u63 Z2815 63),(R Z6856 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2096,Z6260,Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z7057,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4696,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1405 26),Z5604,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2326,(R Z6515 u108 108),Z2326,Z2326⟩,⟨(R u63 Z3240 63),(R Z7325 u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4893,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1647 88),Z5813,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2479,(R Z6664 u116 116),Z2479,Z2479⟩,⟨Z3417,(R Z7581 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7718 u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u54 Z1940 54),Z6052,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2884 u24 24),Z6900,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,(R (R Z5367 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2139,Z6312,Z2139,Z2139⟩,⟨Z3097,Z7106,Z3097,Z3097⟩⟩,⟨⟨Z455,(R Z4775 u84 84),Z455,Z455⟩,⟨Z1480,Z5707,Z1480,Z1480⟩,⟨Z2354,(R Z6552 u108 108),Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7349,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R Z5072 u84 84),Z703,Z703⟩,⟨(R (R Z1736 u36 36) u50 50),Z5830,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u113 Z2534 113),Z6715,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7617 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R Z7754 u108 108),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5267 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,Z6099,Z1978,Z1978⟩,⟨Z2961,Z6974,Z2961,Z2961⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4262 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u26 Z1298 26),(R (R Z5392 u22 22) u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2155,Z6419,Z2155,Z2155⟩,⟨(R u127 Z3152 127),Z7124,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4827,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1506 26),(R Z5737 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2372,(R Z6591 u116 116),Z2372,Z2372⟩,⟨(R u127 Z3293 127),Z7394,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z719,Z5134,Z719,Z719⟩,⟨(R u100 Z1799 100),(R Z5846 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),Z6768,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7647 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R (R Z7820 u104 104) u116 116),(R u65 Z127 65)⟩,⟨(R Z1049 u17 17),(R (R Z5297 u84 84) u106 106),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2039,Z6147,Z2039,Z2039⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6998 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4526 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R (R Z5409 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2241,(R Z6468 u104 104),Z2241,Z2241⟩,⟨Z3210,(R Z7154 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4875,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5796 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2400 u106 106),(R Z6631 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3345,(R Z7468 u104 104),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z743 79),Z5168,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,Z5862,Z1894,Z1894⟩,⟨(R u113 Z2739 113),(R Z6822 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R (R Z7668 u104 104) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3692,Z7696,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u54 Z1927 54),Z6008,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 Z2840 127),(R (R Z6866 u104 104) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,(R (R Z5350 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2107,Z6272,Z2107,Z2107⟩,⟨Z3079,(R Z7065 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z415 1),Z4756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),Z5638,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2340,(R Z6523 u116 116),Z2340,Z2340⟩,⟨(R u127 Z3248 127),Z7333,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z4898,Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u104 104),(R Z6676 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3451,Z7587,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R (R Z7724 u108 108) u116 116),(R u1 Z37 1)⟩,⟨Z922,(R Z5243 u84 84),Z922,Z922⟩,⟨(R u54 Z1944 54),Z6064,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u49 Z2921 49),(R Z6925 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4034,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1273,(R (R Z5371 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2143,(R Z6332 u108 108),Z2143,Z2143⟩,⟨(R Z3119 u116 116),Z7110,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4781 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1491,Z5723,Z1491,Z1491⟩,⟨Z2359,(R Z6560 u116 116),Z2359,Z2359⟩,⟨(R u63 Z3265 63),(R Z7357 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,(R (R Z5077 u22 22) u86 86),Z707,Z707⟩,⟨(R u100 Z1754 100),Z5834,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2540 113),(R Z6724 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,Z7633,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R Z7762 u108 108),(R u1 Z90 1)⟩,⟨(R u18 Z974 18),(R Z5281 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2015,Z6120,Z2015,Z2015⟩,⟨Z2977,Z6978,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4282 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5396 u22 22) u86 86),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4851,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1513 26),Z5743,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2382,(R Z6603 u104 104),Z2382,Z2382⟩,⟨(R u127 Z3297 127),Z7424,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z723,Z5139,Z723,Z723⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5850 u106 106),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2665,(R Z6774 u108 108),Z2665,Z2665⟩,⟨Z3595,Z7652,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R (R Z7827 u104 104) u116 116),Z141⟩,⟨Z1069,(R Z5303 u84 84),Z1069,Z1069⟩,⟨Z2046,Z6155,Z2046,Z2046⟩,⟨(R u63 Z3025 63),(R Z7016 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z4543,Z364,Z364⟩,⟨Z1388,(R (R Z5413 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2254,(R Z6484 u116 116),Z2254,Z2254⟩,⟨(R Z3224 u118 118),Z7159,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),Z4880,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5800 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3372,(R Z7473 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z5172 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1900,Z5869,Z1900,Z1900⟩,⟨(R Z2750 u118 118),Z6829,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,(R Z7673 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,Z7704,(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u54 Z1932 54),(R Z6019 u116 116),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u127 Z2849 127),(R Z6878 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R (R Z5358 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2122,(R Z6283 u116 116),Z2122,Z2122⟩,⟨Z3087,(R Z7075 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),Z4764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨Z2345,Z6536,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7338 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z690,(R (R (R Z5057 u22 22) u84 84) u86 86),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),(R Z6688 u108 108),(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,⟨Z3460,(R Z7598 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3739,(R Z7734 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z940 u17 17),(R Z5249 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1968,(R Z6076 u104 104),Z1968,Z1968⟩,⟨(R u113 Z2943 113),Z6959,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z282,Z4147,Z282,Z282⟩,⟨(R Z1285 u90 90),(R (R Z5384 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2147,Z6347,Z2147,Z2147⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7115 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z512,(R (R Z4791 u22 22) u86 86),Z512,Z512⟩,⟨Z1495,Z5728,Z1495,Z1495⟩,⟨Z2363,Z6572,Z2363,Z2363⟩,⟨(R u63 Z3269 63),(R (R Z7378 u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z711,(R (R Z5082 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1786 u36 36),(R Z5838 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),Z6736,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R Z7638 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R Z7781 u104 104),(R u1 Z102 1)⟩,⟨(R u18 Z984 18),(R (R Z5285 u84 84) u106 106),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2025 u104 104),Z6128,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u50 50),(R Z6987 u108 108),(R Z2986 u50 50),(R Z2986 u50 50)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4294 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1311 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2212,Z6446,Z2212,Z2212⟩,⟨(R u54 Z3182 54),Z7136,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u76 Z594 76),Z4857,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1530,Z5749,Z1530,Z1530⟩,⟨Z2389,(R Z6611 u108 108),Z2389,Z2389⟩,⟨Z3317,Z7430,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z5145,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5854,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2673 u36 36) u50 50),Z6782,(R (R Z2673 u36 36) u50 50),(R (R Z2673 u36 36) u50 50)⟩,⟨Z3615,(R Z7657 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3826,(R Z7836 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1074 u86 86),(R Z5312 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2053 u36 36),Z6166,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3045 127),(R Z7021 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4630,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R (R Z5417 u22 22) u86 86),Z1393,Z1393⟩,⟨(R (R Z2267 u12 12) u36 36),Z6496,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R Z3228 u118 118),(R (R Z7164 u108 108) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4885 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5804,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6644 u104 104) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,Z7569,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),(R Z5176 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,Z5968,Z1907,Z1907⟩,⟨(R u54 (R (R Z2775 u22 22) u50 50) 54),Z6833,(R u54 (R (R Z2775 u22 22) u50 50) 54),(R u54 (R (R Z2775 u22 22) u50 50) 54)⟩,⟨Z3661,(R Z7678 u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7713 u104 104) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u54 Z1936 54),Z6031,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5362 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6300,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3093,Z7097,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨Z2350,(R Z6544 u104 104),Z2350,Z2350⟩,⟨(R u127 Z3256 127),Z7343,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R (R Z5066 u84 84) u106 106),Z695,Z695⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7612 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3746,(R (R Z7749 u104 104) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z963,(R Z5257 u84 84),Z963,Z963⟩,⟨(R (R Z1974 u104 104) u118 118),Z6087,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),Z6970,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z291,Z4174,Z291,Z291⟩,⟨(R u26 Z1292 26),(R (R Z5388 u22 22) u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2151,Z6408,Z2151,Z2151⟩,⟨(R u63 Z3127 63),Z7120,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4796 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5733 u106 106),Z1500,Z1500⟩,⟨Z2367,(R Z6583 u108 108),Z2367,Z2367⟩,⟨(R u63 Z3273 63),(R Z7388 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,(R (R Z5086 u22 22) u86 86),Z715,Z715⟩,⟨Z1791,(R Z5842 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z6745 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,Z7643,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z7802 u104 104),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z5292 u84 84) u106 106),Z1023,Z1023⟩,⟨Z2032,Z6139,Z2032,Z2032⟩,⟨(R Z3013 u90 90),Z6993,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4306 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R (R Z5404 u22 22) u86 86),Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z6456,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u54 Z3195 54),(R Z7145 u104 104),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u76 Z605 76),Z4871,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5792,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2396 u106 106),(R Z6619 u116 116),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3322,(R Z7437 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),Z5161,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5858,Z1885,Z1885⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6811 u104 104),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3620,Z7663,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3831,(R Z7850 u116 116),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1154 u24 24),(R (R Z5323 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,Z6248,Z2086,Z2086⟩,⟨(R u127 Z3056 127),(R Z7031 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4654 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1398 26),(R Z5492 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,(R Z6505 u104 104),Z2303,Z2303⟩,⟨(R u63 Z3235 63),(R Z7300 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4889,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5808,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2475,(R Z6656 u108 108),Z2475,Z2475⟩,⟨Z3399,Z7574,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z755 79),Z5180,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,Z5988,Z1917,Z1917⟩,⟨Z2806,Z6838,Z2806,Z2806⟩,⟨Z3670,Z7684,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R Z7692 u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z5188,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z6000,Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6863 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),(R (R Z5346 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,Z6264,Z2102,Z2102⟩,⟨Z3068,Z7058,Z3068,Z3068⟩⟩,⟨⟨(R Z401 u104 104),Z4710,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1407 26),Z5606,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2327,(R Z6516 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z7329 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4894,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),Z5814,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6671,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3418,(R Z7583 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7720 u116 116),(R u65 Z31 65)⟩,⟨(R u26 (R u18 Z878 18) 26),(R Z5235 u84 84),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨(R u54 Z1941 54),Z6059,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6919,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z269,(R (R Z3986 u22 22) u86 86),Z269,Z269⟩,⟨(R u26 Z1236 26),(R (R Z5368 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2140,(R Z6323 u104 104),Z2140,Z2140⟩,⟨Z3101,Z7107,Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4776 u84 84),Z459,Z459⟩,⟨Z1481,Z5719,Z1481,Z1481⟩,⟨Z2355,Z6555,Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z7350 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R (R Z5073 u22 22) u86 86),Z704,Z704⟩,⟨(R Z1737 u50 50),Z5831,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2536 113),Z6720,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R Z7626 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7755,(R u65 Z68 65)⟩,⟨Z969,(R Z5277 u84 84),Z969,Z969⟩,⟨Z1980,Z6100,Z1980,Z1980⟩,⟨Z2965,(R Z6975 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4266 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5393 u22 22) u86 86),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2156,Z6420,Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R Z7125 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4836,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1507 26),Z5738,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2376,(R Z6592 u116 116),Z2376,Z2376⟩,⟨(R u127 Z3294 127),(R Z7396 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z720,Z5135,Z720,Z720⟩,⟨(R u100 Z1800 100),(R Z5847 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2645 u116 116),Z6769,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3589,Z7648,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7823 u104 104) u108 108),(R u65 Z128 65)⟩,⟨Z1063,(R Z5298 u84 84),Z1063,Z1063⟩,⟨Z2040,Z6148,Z2040,Z2040⟩,⟨Z3018,(R Z7009 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z349,Z4534,Z349,Z349⟩,⟨Z1375,(R (R Z5410 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2243,Z6472,Z2243,Z2243⟩,⟨Z3215,(R (R Z7155 u104 104) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4876 u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5797 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,(R Z6632 u104 104),Z2401,Z2401⟩,⟨Z3352,(R (R Z7469 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),Z5169,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,Z5863,Z1896,Z1896⟩,⟨(R u113 Z2743 113),(R Z6824 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7669 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R Z7698 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1928,(R Z6011 u108 108),Z1928,Z1928⟩,⟨(R u127 Z2841 127),(R Z6868 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5352 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2108,(R Z6275 u108 108),Z2108,Z2108⟩,⟨Z3083,Z7067,Z3083,Z3083⟩⟩,⟨⟨(R u1 Z421 1),Z4757,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1430 76),Z5640,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2342,(R Z6524 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z7335,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z4899,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5819 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6679 u108 108) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3452,(R Z7590 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3730,(R Z7726 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨Z923,(R Z5245 u84 84),Z923,Z923⟩,⟨Z1955,Z6068,Z1955,Z1955⟩,⟨(R u49 Z2932 49),(R Z6927 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4126 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1274,(R (R Z5372 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2144,Z6336,Z2144,Z2144⟩,⟨(R Z3120 u108 108),(R Z7111 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4782 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1492,Z5724,Z1492,Z1492⟩,⟨Z2360,Z6567,Z2360,Z2360⟩,⟨(R u63 Z3266 63),(R Z7359 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R (R Z5079 u22 22) u86 86),Z708,Z708⟩,⟨(R Z1763 u106 106),Z5835,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2575 113),(R Z6728 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,Z7635,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7763 u116 116),(R u1 Z91 1)⟩,⟨Z978,(R Z5282 u84 84),Z978,Z978⟩,⟨Z2016,Z6123,Z2016,Z2016⟩,⟨(R u26 Z2978 26),(R Z6979 u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2191,(R Z6432 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3165 127),(R Z7132 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4852 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5746,Z1516,Z1516⟩,⟨Z2383,(R Z6604 u104 104),Z2383,Z2383⟩,⟨(R u127 Z3298 127),Z7426,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5140,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5851 u106 106),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z2668 u36 36) u50 50),Z6775,(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,⟨Z3596,(R Z7653 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3816,(R Z7829 u104 104),(R Z162 u12 12)⟩,⟨(R Z1070 u86 86),(R Z5307 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,Z6156,Z2050,Z2050⟩,⟨(R u63 Z3031 63),(R (R Z7017 u104 104) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z366,Z4590,Z366,Z366⟩,⟨Z1389,(R (R Z5414 u22 22) u86 86),Z1389,Z1389⟩,⟨(R Z2263 u36 36),Z6491,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3225 u118 118),(R Z7160 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4881,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5801 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R Z7479 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z5173 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,(R Z5942 u116 116),Z1901,Z1901⟩,⟨(R u54 Z2755 54),Z6830,(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3645,Z7674,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R Z7705 u104 104),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1933,(R Z6020 u116 116),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6882 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2130 u106 106),(R Z6284 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3088,(R Z7079 u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z440 65),Z4765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z5655,Z1452,Z1452⟩,⟨Z2347,Z6539,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7339,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z691,(R Z5061 u84 84),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6691 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,Z7604,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R Z7741 u104 104),(R u1 Z42 1)⟩,⟨(R Z941 u17 17),(R Z5253 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6080,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),Z6960,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,Z4158,Z284,Z284⟩,⟨(R Z1286 u90 90),(R (R Z5385 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2148,Z6348,Z2148,Z2148⟩,⟨Z3124,Z7117,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1496,Z5729,Z1496,Z1496⟩,⟨Z2364,(R Z6575 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z7379 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z712,(R (R Z5083 u22 22) u86 86),Z712,Z712⟩,⟨(R Z1787 u36 36),(R Z5839 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),Z6737,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,Z7639,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7787 u108 108),(R u1 Z104 1)⟩,⟨(R u18 Z985 18),(R Z5288 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2027 u104 104),Z6131,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,Z6988,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4298 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1341,Z1341⟩,⟨Z2214,Z6448,Z2214,Z2214⟩,⟨(R u54 Z3186 54),(R Z7138 u104 104),(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u76 Z599 76),Z4858,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1536,(R Z5789 u106 106),Z1536,Z1536⟩,⟨Z2390,(R Z6612 u108 108),Z2390,Z2390⟩,⟨Z3318,(R Z7431 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z5147,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5855,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2700,(R Z6786 u104 104),Z2700,Z2700⟩,⟨Z3616,Z7659,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3828,(R (R Z7843 u108 108) u116 116),(R (R Z167 u12 12) u36 36)⟩,⟨Z1075,(R (R Z5316 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2055 u36 36),Z6167,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3049 127),(R Z7027 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4634,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R Z5457 u106 106),Z1394,Z1394⟩,⟨(R (R Z2268 u12 12) u36 36),Z6500,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3229 u118 118),(R Z7166 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4886 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1627 u24 24),Z5805,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6651 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3393,(R Z7571 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),(R Z5177 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5972,Z1911,Z1911⟩,⟨(R u54 (R (R Z2776 u22 22) u50 50) 54),(R Z6834 u108 108),(R u54 (R (R Z2776 u22 22) u50 50) 54),(R u54 (R (R Z2776 u22 22) u50 50) 54)⟩,⟨Z3663,(R (R Z7679 u108 108) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7714 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1937,Z6032,Z1937,Z1937⟩,⟨(R u54 Z2860 54),(R Z6894 u104 104),(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5364 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2135,Z6304,Z2135,Z2135⟩,⟨Z3094,(R Z7100 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R Z4771 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z5689 u106 106),Z1471,Z1471⟩,⟨Z2351,Z6547,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7346 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R Z5067 u84 84),Z696,Z696⟩,⟨(R (R Z1733 u36 36) u50 50),Z5827,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨(R u113 Z2530 113),(R Z6707 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R (R Z7613 u104 104) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R Z7750 u104 104),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5259 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1975 u118 118),Z6088,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2955 113),Z6971,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5389 u22 22) u86 86),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2152,Z6411,Z2152,Z2152⟩,⟨(R u63 Z3128 63),(R Z7121 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4797 u22 22) u86 86),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u26 Z1501 26),(R Z5734 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2368,(R Z6584 u108 108),Z2368,Z2368⟩,⟨(R u63 Z3274 63),(R (R Z7389 u108 108) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z716,(R (R Z5087 u22 22) u86 86),Z716,Z716⟩,⟨(R u100 Z1796 100),(R Z5843 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,Z7644,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R Z7808 u108 108),(R u65 Z117 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5293 u84 84) u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2033,Z6140,Z2033,Z2033⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6994 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4308 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R (R Z5405 u22 22) u86 86),Z1366,Z1366⟩,⟨(R Z2237 u108 108),Z6460,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u54 Z3197 54),(R Z7149 u116 116),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u76 Z608 76),Z4872,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1549 u90 90),Z5793,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2397 u106 106),(R Z6620 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3324,(R Z7441 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),Z5164,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,Z5859,Z1886,Z1886⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6815 u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3632,(R Z7664 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3832,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1156 88),(R (R Z5324 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2087,Z6252,Z2087,Z2087⟩,⟨(R u127 Z3057 127),(R Z7035 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4658 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1399,(R Z5493 u106 106),Z1399,Z1399⟩,⟨Z2317,(R Z6507 u104 104),Z2317,Z2317⟩,⟨(R u63 Z3237 63),(R Z7304 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4890,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5810,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2476,Z6659,Z2476,Z2476⟩,⟨Z3412,(R Z7575 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),Z5183,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,Z5991,Z1918,Z1918⟩,⟨(R u63 Z2808 63),Z6840,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3680,(R Z7686 u116 116),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7693,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z5189,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1924,(R Z6003 u104 104),Z1924,Z1924⟩,⟨(R u127 Z2834 127),(R (R Z6864 u104 104) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),(R (R Z5348 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2104,(R Z6267 u104 104),Z2104,Z2104⟩,⟨Z3071,(R Z7061 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4751 u84 84),Z406,Z406⟩,⟨(R u26 Z1409 26),Z5630,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2330,Z6519,Z2330,Z2330⟩,⟨(R u63 Z3242 63),Z7331,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4895,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),Z5816,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6672,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3420,Z7584,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7722,(R u65 Z34 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),(R Z5236 u84 84),(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50),(R (R (R u18 (R Z887 u17 17) 18) u22 22) u50 50)⟩,⟨Z1942,Z6060,Z1942,Z1942⟩,⟨Z2912,Z6920,Z2912,Z2912⟩⟩,⟨⟨(R Z270 u22 22),Z4018,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1242 26),(R (R Z5369 u22 22) u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2141,(R Z6324 u104 104),Z2141,Z2141⟩,⟨Z3110,Z7108,Z3110,Z3110⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4777 u84 84) u106 106),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1482,Z5720,Z1482,Z1482⟩,⟨Z2356,Z6556,Z2356,Z2356⟩,⟨(R u127 Z3263 127),Z7352,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z705,(R (R Z5075 u22 22) u86 86),Z705,Z705⟩,⟨(R u100 Z1750 100),Z5832,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2537 113),Z6721,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,Z7629,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7758,(R u65 Z70 65)⟩,⟨(R u18 Z972 18),(R (R Z5278 u84 84) u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2001,Z6108,Z2001,Z2001⟩,⟨Z2968,Z6976,Z2968,Z2968⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4270 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z5394 u22 22) u86 86),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2159,(R Z6423 u104 104),Z2159,Z2159⟩,⟨(R u127 Z3154 127),Z7127,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4838,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5740,Z1510,Z1510⟩,⟨Z2377,Z6599,Z2377,Z2377⟩,⟨(R u127 Z3295 127),(R Z7420 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z721,Z5136,Z721,Z721⟩,⟨Z1817,(R Z5848 u106 106),Z1817,Z1817⟩,⟨Z2652,Z6771,Z2652,Z2652⟩,⟨Z3591,(R Z7649 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u65 Z129 65)⟩,⟨Z1064,(R Z5299 u84 84),Z1064,Z1064⟩,⟨Z2044,(R Z6151 u108 108),Z2044,Z2044⟩,⟨(R u63 Z3023 63),Z7012,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4538,Z353,Z353⟩,⟨Z1376,(R (R Z5411 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2245,(R Z6476 u108 108),Z2245,Z2245⟩,⟨Z3216,(R Z7157 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4877,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5798 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6635 u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3357,(R Z7470 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z5170,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,Z5864,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6825,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R (R Z7670 u104 104) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z7700 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u54 Z1930 54),(R Z6012 u108 108),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2846 127),(R Z6874 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1216 88),(R (R Z5354 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2109,(R Z6276 u108 108),Z2109,Z2109⟩,⟨Z3085,Z7070,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4760,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1439 76),Z5643,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2343,Z6532,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7336 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,Z4900,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6680 u108 108) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R Z7594 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,Z7729,(R u1 Z39 1)⟩,⟨Z924,(R Z5246 u84 84),Z924,Z924⟩,⟨Z1957,Z6071,Z1957,Z1957⟩,⟨Z2935,(R Z6929 u116 116),Z2935,Z2935⟩⟩,⟨⟨Z275,(R (R Z4127 u22 22) u86 86),Z275,Z275⟩,⟨(R Z1282 u90 90),(R (R Z5382 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2145,(R Z6339 u116 116),Z2145,Z2145⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7113 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4788 u22 22) u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1493,(R Z5725 u106 106),Z1493,Z1493⟩,⟨Z2361,Z6568,Z2361,Z2361⟩,⟨(R u63 Z3267 63),Z7361,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z709,(R (R Z5080 u22 22) u86 86),Z709,Z709⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨Z2594,Z6732,Z2594,Z2594⟩,⟨Z3525,(R Z7636 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R Z7767 u116 116),(R u1 Z92 1)⟩,⟨Z979,(R Z5283 u84 84),Z979,Z979⟩,⟨Z2022,Z6124,Z2022,Z2022⟩,⟨(R u26 Z2981 26),Z6981,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1307 26),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2193,(R Z6439 u116 116),Z2193,Z2193⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4855,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1519 26),Z5747,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2384,Z6607,Z2384,Z2384⟩,⟨(R u127 Z3299 127),(R Z7427 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5141 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5852 u106 106),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2670 u36 36) u50 50),(R Z6776 u116 116),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,⟨Z3613,(R Z7655 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3817,(R (R Z7831 u104 104) u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1071 u86 86),(R Z5308 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2051 u36 36),(R Z6159 u116 116),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3036 63),(R Z7018 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4606,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1390,(R (R Z5415 u22 22) u86 86),Z1390,Z1390⟩,⟨(R (R Z2264 u12 12) u36 36),Z6492,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3226,Z7162,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),(R Z4883 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5802,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6641 u104 104) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R Z5174 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1905,Z5956,Z1905,Z1905⟩,⟨(R u54 Z2767 54),Z6831,(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3647,(R Z7675 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R Z7709 u116 116),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u54 Z1934 54),Z6027,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2852 127),Z6885,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5360 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z6291,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,Z7081,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4766,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z5659,Z1465,Z1465⟩,⟨Z2348,Z6540,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7340 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z5062 u84 84),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6692 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R Z7605 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3743,Z7744,(R u18 (R u1 Z43 1) 18)⟩,⟨Z960,(R Z5254 u84 84),Z960,Z960⟩,⟨(R Z1972 u104 104),(R Z6083 u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6964 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z286,(R Z4162 u106 106),Z286,Z286⟩,⟨Z1287,(R (R Z5386 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2149,Z6404,Z2149,Z2149⟩,⟨(R u63 Z3125 63),Z7118,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4793 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1497,Z5730,Z1497,Z1497⟩,⟨Z2365,(R Z6576 u104 104),Z2365,Z2365⟩,⟨(R u63 Z3271 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z713,(R (R Z5084 u22 22) u86 86),Z713,Z713⟩,⟨(R Z1788 u36 36),(R Z5840 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),Z6738,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3543,(R Z7640 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z113,Z3774,(R Z7799 u104 104),Z113⟩,⟨(R u18 Z986 18),(R Z5289 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2028 u104 104),Z6132,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,(R Z6989 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4299 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1355,Z1355⟩,⟨Z2215,Z6452,Z2215,Z2215⟩,⟨(R u54 Z3188 54),(R Z7142 u116 116),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u76 Z602 76),Z4868,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1542,Z5790,Z1542,Z1542⟩,⟨Z2394,Z6615,Z2394,Z2394⟩,⟨Z3320,Z7433,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R Z5158 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z6790 u116 116),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,⟨Z3618,(R Z7660 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3829,(R Z7845 u108 108),(R u76 Z172 76)⟩,⟨Z1129,(R (R Z5318 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4636,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1395 26),(R Z5481 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2295,Z6503,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z7171 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4887 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),Z5806,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2454,(R Z6652 u104 104),Z2454,Z2454⟩,⟨Z3395,Z7572,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),Z5178,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5980,Z1912,Z1912⟩,⟨(R u54 (R (R Z2778 u22 22) u50 50) 54),Z6835,(R u54 (R (R Z2778 u22 22) u50 50) 54),(R u54 (R (R Z2778 u22 22) u50 50) 54)⟩,⟨Z3665,(R Z7681 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R (R Z7715 u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u54 Z1938 54),Z6040,(R u54 Z1938 54),(R u54 Z1938 54)⟩,⟨(R u54 Z2862 54),(R Z6896 u108 108),(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5365 u22 22) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2137,Z6308,Z2137,Z2137⟩,⟨Z3095,(R Z7102 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z450 65),(R Z4772 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z5693,Z1478,Z1478⟩,⟨Z2352,Z6548,Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z7347,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,(R Z5068 u84 84),Z697,Z697⟩,⟨(R Z1734 u36 36),Z5828,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2531 113),(R Z6708 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z7614 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R Z7751 u104 104) u116 116),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R Z5264 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6091 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z6972,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z295,(R (R (R Z4191 u22 22) u84 84) u86 86),Z295,Z295⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2153,Z6412,Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z7122,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4798 u22 22) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1503,(R Z5735 u106 106),Z1503,Z1503⟩,⟨Z2369,Z6587,Z2369,Z2369⟩,⟨(R u127 Z3291 127),(R Z7391 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,(R Z5095 u106 106),Z717,Z717⟩,⟨(R u100 Z1797 100),(R Z5844 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),Z6764,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7645 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R Z7812 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5294 u84 84) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2034,(R Z6143 u104 104),Z2034,Z2034⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6996 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4310 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5406 u22 22) u86 86),Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z6464,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,Z7151,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z612 76),Z4873,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1550 u86 86),Z5794,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2398,Z6627,Z2398,Z2398⟩,⟨Z3325,(R Z7446 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z5165 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,Z5860,Z1892,Z1892⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,Z7666,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3841,Z194,Z194⟩,⟨(R u88 Z1158 88),(R (R Z5341 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2089,Z6255,Z2089,Z2089⟩,⟨(R u127 Z3061 127),Z7055,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,Z4678,Z390,Z390⟩,⟨Z1401,Z5499,Z1401,Z1401⟩,⟨Z2318,(R Z6508 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3238 63),Z7320,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4891,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1643 88),Z5811,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2477,Z6660,Z2477,Z2477⟩,⟨Z3413,Z7577,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),Z5184,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,Z5992,Z1919,Z1919⟩,⟨(R u63 Z2811 63),(R Z6841 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3682,Z7689,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R Z7694 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z5192,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1925,(R Z6004 u104 104),Z1925,Z1925⟩,⟨(R u127 Z2837 127),(R Z6865 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,(R (R Z5349 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2105,(R Z6268 u104 104),Z2105,Z2105⟩,⟨Z3074,(R Z7063 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4752 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R Z5634 u106 106),Z1412,Z1412⟩,⟨Z2338,Z6520,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7332,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4897,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R Z5817 u106 106),Z1655,Z1655⟩,⟨(R Z2503 u108 108),(R Z6675 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3425,(R Z7585 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,(R Z7723 u108 108),(R u1 Z36 1)⟩,⟨Z917,(R Z5239 u84 84),Z917,Z917⟩,⟨(R u54 Z1943 54),Z6063,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u49 Z2920 49),Z6921,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4023 u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1248,(R (R Z5370 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2142,Z6328,Z2142,Z2142⟩,⟨(R (R Z3118 u108 108) u116 116),Z7109,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4780 u84 84),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1490,Z5721,Z1490,Z1490⟩,⟨Z2358,(R Z6559 u116 116),Z2358,Z2358⟩,⟨Z3264,(R Z7355 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z706,(R (R Z5076 u22 22) u86 86),Z706,Z706⟩,⟨(R u100 Z1751 100),Z5833,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2538 113),Z6723,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7631 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7760 u108 108) u116 116),Z88⟩,⟨(R u18 Z973 18),(R Z5279 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2002,Z6112,Z2002,Z2002⟩,⟨(R u26 Z2969 26),(R Z6977 u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z300,(R (R Z4278 u22 22) u86 86),Z300,Z300⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z5395 u22 22) u86 86),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2162,(R Z6424 u104 104),Z2162,Z2162⟩,⟨(R u127 Z3162 127),(R Z7130 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4848,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1512 26),Z5741,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2378,Z6600,Z2378,Z2378⟩,⟨(R u127 Z3296 127),Z7422,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z722,Z5137,Z722,Z722⟩,⟨(R u100 Z1848 100),(R Z5849 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2654,(R Z6772 u104 104),Z2654,Z2654⟩,⟨Z3593,Z7651,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R (R Z7826 u104 104) u108 108),(R u65 Z130 65)⟩,⟨Z1065,(R Z5301 u84 84),Z1065,Z1065⟩,⟨Z2045,(R Z6152 u108 108),Z2045,Z2045⟩,⟨(R u63 Z3024 63),(R Z7013 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z357,Z4542,Z357,Z357⟩,⟨Z1382,(R (R Z5412 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2248,Z6480,Z2248,Z2248⟩,⟨Z3222,(R Z7158 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4879,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5799 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6636 u104 104) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R (R Z7471 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z5171,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1899,Z5865,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R Z6826 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,(R Z7672 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3697,(R Z7702 u116 116),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z788 79),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,Z6016,Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R (R Z6875 u108 108) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2121,Z6280,Z2121,Z2121⟩,⟨Z3086,Z7071,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4761 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5648,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2344,Z6535,Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7337,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5821 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6687 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,Z7596,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7731 u116 116),(R u1 Z40 1)⟩,⟨(R Z939 u17 17),(R Z5247 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1959,(R Z6075 u104 104),Z1959,Z1959⟩,⟨(R u113 Z2940 113),(R Z6939 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z277,Z4146,Z277,Z277⟩,⟨(R Z1283 u90 90),(R (R (R Z5383 u22 22) u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2146,(R Z6340 u116 116),Z2146,Z2146⟩,⟨(R (R Z3122 u108 108) u116 116),Z7114,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4790 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1494,Z5727,Z1494,Z1494⟩,⟨Z2362,Z6571,Z2362,Z2362⟩,⟨(R u63 Z3268 63),(R Z7377 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z710,(R (R (R Z5081 u22 22) u86 86) u106 106),Z710,Z710⟩,⟨Z1783,Z5837,Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6735,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,Z7637,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R (R Z7779 u104 104) u116 116),(R u1 Z100 1)⟩,⟨Z980,(R Z5284 u84 84),Z980,Z980⟩,⟨(R Z2024 u104 104),Z6127,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u26 Z2984 26),(R Z6985 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4290 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2210,(R Z6440 u116 116),Z2210,Z2210⟩,⟨Z3177,(R Z7134 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z593 76),Z4856,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1529,Z5748,Z1529,Z1529⟩,⟨Z2388,Z6608,Z2388,Z2388⟩,⟨(R u127 Z3300 127),(R Z7429 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5144,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5853,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2671 u36 36) u50 50),Z6778,(R (R Z2671 u36 36) u50 50),(R (R Z2671 u36 36) u50 50)⟩,⟨Z3614,Z7656,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3823,(R Z7833 u108 108),(R Z164 u36 36)⟩,⟨(R Z1072 u86 86),(R Z5309 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2052 u36 36),(R Z6160 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3037 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,Z4610,Z375,Z375⟩,⟨Z1392,(R (R Z5416 u22 22) u86 86),Z1392,Z1392⟩,⟨(R (R Z2266 u12 12) u36 36),Z6495,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3227 u118 118),(R Z7163 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4884 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5803,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6643 u104 104) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,Z7568,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R Z5175 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1906,Z5960,Z1906,Z1906⟩,⟨(R u54 (R Z2774 u50 50) 54),(R Z6832 u104 104),(R u54 (R Z2774 u50 50) 54),(R u54 (R Z2774 u50 50) 54)⟩,⟨Z3649,Z7677,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R Z7712 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1935,Z6028,Z1935,Z1935⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5361 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z6292,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,Z7096,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),Z4767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,Z5660,Z1469,Z1469⟩,⟨Z2349,(R Z6543 u104 104),Z2349,Z2349⟩,⟨(R u127 Z3255 127),Z7342,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z5064 u84 84),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5825,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z6699,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z7611,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R Z7745 u116 116),(R u1 Z44 1)⟩,⟨Z962,(R Z5256 u84 84),Z962,Z962⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6084 u108 108),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6968 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z288,Z4170,Z288,Z288⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5387 u22 22) u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2150,Z6406,Z2150,Z2150⟩,⟨(R u63 Z3126 63),Z7119,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4795 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1499,Z5731,Z1499,Z1499⟩,⟨Z2366,Z6580,Z2366,Z2366⟩,⟨(R u63 Z3272 63),(R Z7382 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z714,(R (R Z5085 u22 22) u86 86),Z714,Z714⟩,⟨(R Z1789 u36 36),(R Z5841 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6741 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,Z7642,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R (R Z7800 u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z990,(R Z5290 u84 84),Z990,Z990⟩,⟨Z2029,Z6136,Z2029,Z2029⟩,⟨(R Z3012 u106 106),Z6991,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4302 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1363,(R (R Z5403 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2229,Z6455,Z2229,Z2229⟩,⟨(R u54 Z3194 54),Z7144,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u76 Z603 76),Z4870,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5791,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2395 u106 106),Z6616,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3321,Z7436,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),Z5159,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1873,Z5857,Z1873,Z1873⟩,⟨(R u54 (R u49 Z2705 49) 54),Z6807,(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩,⟨Z3619,(R Z7662 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3830,(R (R Z7847 u108 108) u116 116),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1153 u24 24),(R (R Z5321 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z6244,Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R Z7030 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4638,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1396 26),(R Z5488 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2300,Z6504,Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z7296,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4888 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5807,Z1629,Z1629⟩,⟨Z2465,(R Z6655 u108 108),Z2465,Z2465⟩,⟨Z3397,(R Z7573 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),Z5179,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,Z5984,Z1913,Z1913⟩,⟨(R u54 (R (R Z2779 u22 22) u50 50) 54),(R Z6836 u116 116),(R u54 (R (R Z2779 u22 22) u50 50) 54),(R u54 (R (R Z2779 u22 22) u50 50) 54)⟩,⟨Z3668,(R Z7682 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R Z7717 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1939,Z6051,Z1939,Z1939⟩,⟨(R u54 Z2871 54),(R Z6898 u116 116),(R u54 Z2871 54),(R u54 Z2871 54)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2138,Z6311,Z2138,Z2138⟩,⟨Z3096,(R Z7104 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R Z4773 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,Z5704,Z1479,Z1479⟩,⟨Z2353,(R Z6551 u108 108),Z2353,Z2353⟩,⟨(R u127 Z3259 127),(R Z7348 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R Z5069 u84 84),Z702,Z702⟩,⟨(R (R Z1735 u36 36) u50 50),Z5829,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u113 Z2533 113),Z6713,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R (R Z7615 u104 104) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R Z7753 u104 104),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z5266 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6092 u116 116),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6973,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4254 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5391 u22 22) u86 86),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2154,Z6416,Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R Z7123 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4806 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1504,(R Z5736 u106 106),Z1504,Z1504⟩,⟨Z2370,Z6588,Z2370,Z2370⟩,⟨(R u127 Z3292 127),(R Z7392 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z718,Z5127,Z718,Z718⟩,⟨(R u100 Z1798 100),(R Z5845 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z6767,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3577,Z7646,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7816 u116 116),(R u65 Z126 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5296 u84 84) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2038,(R Z6144 u104 104),Z2038,Z2038⟩,⟨(R (R Z3016 u90 90) u106 106),Z6997,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4522,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R (R Z5408 u22 22) u86 86),Z1370,Z1370⟩,⟨(R Z2240 u108 108),(R Z6467 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3209,(R (R Z7153 u104 104) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4874,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5795,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2399 u106 106),Z6628,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3326,(R Z7461 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z5167,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,Z5861,Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z6818,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7667 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1159 88),(R (R Z5343 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2095,Z6256,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z7056,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4694,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1403,Z5600,Z1403,Z1403⟩,⟨Z2319,Z6512,Z2319,Z2319⟩,⟨(R u63 Z3239 63),Z7321,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4892,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1646 88),Z5812,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2478,(R Z6663 u116 116),Z2478,Z2478⟩,⟨Z3415,Z7578,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,Z5996,Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R Z6845 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R Z7690 u104 104),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31641 ok31641)
