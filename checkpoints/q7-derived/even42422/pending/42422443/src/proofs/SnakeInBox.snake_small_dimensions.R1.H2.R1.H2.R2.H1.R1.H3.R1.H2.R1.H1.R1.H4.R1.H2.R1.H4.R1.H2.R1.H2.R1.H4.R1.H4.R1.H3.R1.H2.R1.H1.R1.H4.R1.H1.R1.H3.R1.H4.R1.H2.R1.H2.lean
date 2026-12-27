import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s26171 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10939727918) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 837764095133827116) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728661) (lf 1099008066416705644) (lf 1728661) (lf 1728661)) (node (lf 2023663) (lf 134152767569976) (lf 2023663) (lf 2023663))) (node (node (lf 7453250302387237781643) (lf 702640714760290320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 131949449314400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925351) (lf 120953259130888) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 9003074068540780544074) (lf 3309875) (lf 3309875))) (node (node (lf 10182836931263069331460) (lf 981870486713761816) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322458773) (lf 105013293416468) (lf 134702322458773) (lf 134702322458773)) (node (lf 139104396091565) (lf 738671707447132180) (lf 139104396091565) (lf 139104396091565)) (lf 3309929)) (node (node (lf 990879889489084564) (lf 9298140883638609985564) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 565315) (lf 778310) (lf 565315) (lf 565315)) (node (lf 8121147447) (lf 1098968476817080356) (lf 8121147447) (lf 8121147447)) (lf 107214866432024))) (node (node (node (lf 1597579) (lf 107214598504502) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 98962489376814) (lf 7046766631) (lf 7046766631)) (node (lf 104576584825608357357961242) (lf 1062930883167813640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249042672) (lf 8707854095871248138296) (lf 17249042672) (lf 17249042672))) (node (node (lf 774698310208405636) (lf 6715389541134645952528) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 368657) (lf 1826824) (lf 368657) (lf 368657)) (node (lf 7315693637) (lf 7453223273088327909388) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 12282159251) (lf 94566053412888) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 1004423674189283364) (lf 135802102669479) (lf 135802102669479)) (node (lf 110620845065368920025317422) (lf 8707691946493453205524) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539321)) (node (node (lf 1564827) (lf 92364748472360) (lf 1564827) (lf 1564827)) (node (lf 7181393995) (lf 16375513183) (lf 7181393995) (lf 7181393995)) (node (lf 16980599027) (lf 828753597881057318) (lf 16980599027) (lf 16980599027)) (lf 810737553593761820))) (node (node (node (lf 11074117765) (lf 131954482479190) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513444) (lf 8053850158) (lf 101166412513444) (lf 101166412513444)) (node (lf 53332555816989) (lf 990883183660941320) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178773) (lf 13556842570) (lf 3178773) (lf 3178773))) (node (node (lf 927820697673220230) (lf 1134986279256440848) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213615283) (lf 1004384090159480844) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577781927) (lf 7453313345080875483148) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 3959644179) (lf 119853210615832) (lf 3959644179) (lf 3959644179)) (node (lf 8120639543) (lf 12819251250) (lf 8120639543) (lf 8120639543)) (node (lf 7852679251) (lf 1098959680724336660) (lf 7852679251) (lf 7852679251)) (lf 107214597963811)) (node (node (lf 10805813393) (lf 927833888658145320) (lf 10805813393) (lf 10805813393)) (node (lf 7315628101) (lf 134153237332036) (lf 7315628101) (lf 7315628101)) (node (lf 14020102025499227619420) (lf 828755796904312874) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 981877088682983464))) (node (node (node (lf 9740061028098481635332) (lf 79167924404240) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944578863022218) (lf 102261024538682) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778331) (lf 101162049536008) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 990902974870536260) (lf 3490079) (lf 3490079))) (node (node (lf 10403094675) (lf 927820696129224720) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 122604942589964) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040943787) (lf 76972793823244) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 51129237020685) (lf 6715389547731715719196) (lf 51129237020685) (lf 51129237020685)) (node (lf 32439015923739) (lf 122607895085112) (lf 32439015923739) (lf 32439015923739)) (node (lf 68727597867109) (lf 11006410788) (lf 68727597867109) (lf 68727597867109)) (lf 981891930814890000)) (node (node (lf 99517413531813) (lf 1080958476085477420) (lf 99517413531813) (lf 99517413531813)) (node (lf 1974417) (lf 1004423677276291154) (lf 1974417) (lf 1974417)) (node (lf 1153060609204256988) (lf 11946229810) (lf 1153060609204256988) (lf 1153060609204256988)) (lf 1080958479508570156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768497676632116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 94564443144236) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1810581) (lf 828739301008310280) (lf 1810581) (lf 1810581)) (node (lf 2105473) (lf 101162049634360) (lf 2105473) (lf 2105473))) (node (node (lf 1946296333) (lf 6641584550441164013584) (lf 1946296333) (lf 1946296333)) (node (lf 3154468879) (lf 122604941836296) (lf 3154468879) (lf 3154468879)) (node (lf 1990891) (lf 6051198665889813790732) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 99516339626117) (lf 810740295393411096) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1098983322371915796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080994218402152620) (lf 93468420816916) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3457393)) (node (node (lf 270363) (lf 9298239962830412316700) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 14094426194) (lf 1663171) (lf 1663171)) (node (lf 135805928259766) (lf 990882084955062308) (lf 135805928259766) (lf 135805928259766)) (lf 119859854393368))) (node (node (node (lf 1089541) (lf 107214866743354) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 100062001020974) (lf 3825541157) (lf 3825541157)) (node (lf 121510733373595) (lf 828752495148040200) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 573508) (lf 3219847) (lf 3219847))) (node (node (lf 3154255887) (lf 8043555114444149587984) (lf 3154255887) (lf 3154255887)) (node (lf 925737) (lf 12818366472) (lf 925737) (lf 925737)) (node (lf 6778560549) (lf 9002749775282748817420) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 18143619751945) (lf 131948911902744) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 1099000915631702052) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040943823) (lf 120956211920916) (lf 16040943823) (lf 16040943823)) (lf 3391869)) (node (node (lf 1826959) (lf 1134999473395974184) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 14965850180) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315739) (lf 111061815083046) (lf 16846315739) (lf 16846315739)) (lf 878304192388087836))) (node (node (node (lf 1006706695) (lf 119859854639194) (lf 1006706695) (lf 1006706695)) (node (lf 12349415588) (lf 138546787581998) (lf 12349415588) (lf 12349415588)) (node (lf 8389402717) (lf 990885382684229640) (lf 8389402717) (lf 8389402717)) (node (lf 3326229) (lf 129756465823826) (lf 3326229) (lf 3326229))) (node (node (lf 1140957193) (lf 810727103535677456) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 1004403881369075724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13282160193960349040680) (lf 9002839847275296391180) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227987)) (node (node (lf 6107389979) (lf 138546787385368) (lf 6107389979) (lf 6107389979)) (node (lf 8120639541) (lf 105015306403890) (lf 8120639541) (lf 8120639541)) (node (lf 7718199347) (lf 747687705076613156) (lf 7718199347) (lf 7718199347)) (lf 138551552344099)) (node (node (lf 352291) (lf 1080956277062631464) (lf 352291) (lf 352291)) (node (lf 1495254456089526340) (lf 122610311200838) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 139105067245805) (lf 111062083518506) (lf 139105067245805) (lf 139105067245805)) (lf 1134999476013858856))) (node (node (node (lf 2885804043) (lf 79171279847440) (lf 2885804043) (lf 2885804043)) (node (lf 7315234859) (lf 981897974907617358) (lf 7315234859) (lf 7315234859)) (node (lf 1827023) (lf 13556596744) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 990907372917112900) (lf 3260709) (lf 3260709))) (node (node (lf 14161207443) (lf 981863890047156240) (lf 14161207443) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 860280997248581652) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224444023324234301610) (lf 8117477196528920117260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761)) (node (node (lf 10478164982626875817996) (lf 810733698323693596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138001260109995) (lf 1004418177973239864) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980549875) (lf 11006705700) (lf 16980549875) (lf 16980549875)) (lf 107212048367632)) (node (node (lf 125906229469349) (lf 7600869300864496861228) (lf 125906229469349) (lf 125906229469349)) (node (lf 50033618214931) (lf 1062972121699680338) (lf 50033618214931) (lf 50033618214931)) (node (lf 1007727) (lf 945853783786160178) (lf 1007727) (lf 1007727)) (lf 1135001675037114412)))) (node (node (node (node (lf 1335429) (lf 981891933230809140) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 9298140892434703007788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426781003847) (lf 990868890009567240) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056893) (lf 990893079265853496) (lf 1056893) (lf 1056893))) (node (node (lf 86321394720907) (lf 756683908007133200) (lf 86321394720907) (lf 86321394720907)) (node (lf 385069) (lf 105014366601224) (lf 385069) (lf 385069)) (node (lf 1990819) (lf 666609715228344332) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 810733704834072708) (lf 1080956277062172696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 14966620196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1957999) (lf 801722102230433812) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 10551960966120767406094) (lf 6715389554328785485864) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12027736550504854511682) (lf 14764728412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13872496543863466164280) (lf 9003074047650059616292) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 138549404860440))) (node (node (node (lf 4630585349) (lf 1135014320964337722) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 102261024309294) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029675210) (lf 990882084149297160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 852036) (lf 3326211) (lf 3326211))) (node (node (lf 3154239495) (lf 9297933711458680799248) (lf 3154239495) (lf 3154239495)) (node (lf 32439284441139) (lf 120952655151112) (lf 32439284441139) (lf 32439284441139)) (node (lf 134156258156708) (lf 747674508655378444) (lf 134156258156708) (lf 134156258156708)) (lf 3162439)) (node (node (lf 10330428900450345598996) (lf 98962489376792) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361651826838) (lf 860288695306485802) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129856946281) (lf 909808493555908628) (lf 62129856946281) (lf 62129856946281)) (lf 3359103)) (node (node (lf 270365) (lf 810740298346299432) (lf 270365) (lf 270365)) (node (lf 1053962173196812426) (lf 122609640030276) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846119099) (lf 134151559610406) (lf 16846119099) (lf 16846119099)) (lf 107212853477404))) (node (node (node (lf 4765048839) (lf 13087211616) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 9298140896832749518900) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12839492374438441861148) (lf 990889780730806280) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3375389) (lf 15838576744) (lf 3375389) (lf 3375389))) (node (node (lf 87970662170764) (lf 810727105817378832) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 76972189843468) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315742795) (lf 120955675049996) (lf 7315742795) (lf 7315742795)) (lf 3408215)) (node (node (lf 14698127515) (lf 756690505076899868) (lf 14698127515) (lf 14698127515)) (node (lf 8120639513) (lf 1004423675128807474) (lf 8120639513) (lf 8120639513)) (node (lf 16577880275) (lf 801730898323456036) (lf 16577880275) (lf 16577880275)) (lf 756694357259911184)) (node (node (lf 1400995) (lf 9298239969427482083368) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 134153237332038) (lf 61028197523471) (lf 61028197523471)) (node (lf 141304224719069) (lf 134151828045866) (lf 141304224719069) (lf 141304224719069)) (lf 819749701120606252))) (node (node (node (lf 10403029131) (lf 6198808649475800924176) (lf 10403029131) (lf 10403029131)) (node (lf 7315234829) (lf 119853210615894) (lf 7315234829) (lf 7315234829)) (node (lf 1585337444088922144) (lf 16375513096) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227943) (lf 129749620686916) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 79172891050000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 12819005460) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584194605) (lf 990868890815528972) (lf 7584194605) (lf 7584194605)) (lf 3162467)) (node (node (lf 121506572230805) (lf 1134992876326207516) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078634) (lf 1062954527768805432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139104664461493) (lf 909817289648930852) (lf 139104664461493) (lf 139104664461493)) (lf 107213658325016)) (node (node (lf 8412526040113757855906) (lf 8855247897879028072492) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12470512451469747699730) (lf 122610311299164) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105591) (lf 8707809056576439468082) (lf 2105591) (lf 2105591)) (lf 113260637044782)))) (node (node (node (node (lf 1335431) (lf 837769597188259894) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1080958476622889004) (lf 22542605918217) (lf 22542605918217)) (node (lf 51133398278219) (lf 828743699054886920) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 909828286778523704) (lf 8657969249) (lf 8657969249))) (node (node (lf 95117487743109) (lf 756683910288834576) (lf 95117487743109) (lf 95117487743109)) (node (lf 385041) (lf 105015708942344) (lf 385041) (lf 385041)) (node (lf 7852597349) (lf 6567779557548658819084) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 3691192343) (lf 810742494416699416) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 105014366879780) (lf 101717107957927) (lf 101717107957927)) (node (lf 7584210991) (lf 828743699994705940) (lf 7584210991) (lf 7584210991)) (lf 3408249)) (node (node (lf 1564833) (lf 9297933724652820332584) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 15839256684) (lf 1663051) (lf 1663051)) (node (lf 8389615723) (lf 828753595465138214) (lf 8389615723) (lf 8389615723)) (lf 756690503801831452))) (node (node (node (lf 2483200005) (lf 113262784872526) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 131948912230446) (lf 7046766601) (lf 7046766601)) (node (lf 9224371956382669815962) (lf 828753594659684360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 14764703814) (lf 3293449) (lf 3293449))) (node (node (lf 9731956871) (lf 79170608939024) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 129749620613128) (lf 102816619602099) (lf 102816619602099)) (node (lf 7047274535) (lf 97865930522636) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 1269787) (lf 100063611633688) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 1004423674591936554) (lf 31339772813337) (lf 31339772813337)) (node (lf 16175194349) (lf 1098959680724058132) (lf 16175194349) (lf 16175194349)) (lf 3506559)) (node (node (lf 6509830169) (lf 819747499211669544) (lf 6509830169) (lf 6509830169)) (node (lf 5033730061) (lf 6980100164) (lf 5033730061) (lf 5033730061)) (node (lf 70926889558125) (lf 101166478721066) (lf 70926889558125) (lf 70926889558125)) (lf 1135014318951071772))) (node (node (node (lf 13745036271623) (lf 138551552344184) (lf 13745036271623) (lf 13745036271623)) (node (lf 837764100167843978) (lf 100062001283126) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16980353181) (lf 101159633616904) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 120952453644356) (lf 3522845) (lf 3522845))) (node (node (lf 5570207763) (lf 819734305072136208) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 945832893937762316) (lf 64325255864371) (lf 64325255864371)) (node (lf 16846266603) (lf 76970512121868) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 14698111115) (lf 756690507358601244) (lf 14698111115) (lf 14698111115)) (node (lf 12416630964) (lf 12819300408) (lf 12416630964) (lf 12416630964)) (node (lf 16309182643) (lf 7453313358275015016484) (lf 16309182643) (lf 16309182643)) (lf 810737552788455440)) (node (node (lf 88255274414894044227608610) (lf 837764092583591980) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1071978770998050958) (lf 990902975072010314) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153060609606975724) (lf 11945934898) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 94564442800163))) (node (node (node (lf 13624270987) (lf 6715317483540607893520) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 119854821277786) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925349) (lf 6979878920) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 1062970465587003462) (lf 3359023) (lf 3359023))) (node (node (lf 29139004497941) (lf 1134986279257047056) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 122605479182356) (lf 134702322573477) (lf 134702322573477)) (node (lf 132507057873069) (lf 6272631656766815633428) (lf 132507057873069) (lf 132507057873069)) (lf 3342691)) (node (node (lf 121506840682637) (lf 819740900531290140) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 1564740) (lf 1564859) (lf 1564859)) (node (lf 2023543) (lf 1098968476817063972) (lf 2023543) (lf 2023543)) (lf 13086605336)) (node (node (lf 1368103) (lf 8855256905078282829868) (lf 1368103) (lf 1368103)) (node (lf 16309182611) (lf 129757338239080) (lf 16309182611) (lf 16309182611)) (node (lf 2056439) (lf 111063023042616) (lf 2056439) (lf 2056439)) (lf 10939531310))))) (node (node (node (node (node (lf 286725) (lf 13087211566) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 8855274919476792344620) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443482323) (lf 666609712007053320) (lf 16443482323) (lf 16443482323)) (node (lf 1958111) (lf 101159767932984) (lf 1958111) (lf 1958111))) (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 1135039055815114848) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990887) (lf 1062970465587003400) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 1062970465587101788) (lf 3326259) (lf 3326259))) (node (node (lf 99516339626131) (lf 85768349646872) (lf 99516339626131) (lf 99516339626131)) (node (lf 828761849185206420) (lf 122605479460884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139104127590573) (lf 7453223277486374420500) (lf 139104127590573) (lf 139104127590573)) (lf 3342697)) (node (node (lf 990879889489084556) (lf 1080949679992864796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 581699) (lf 1826886) (lf 581699) (lf 581699)) (node (lf 7986667575) (lf 8117477209723059650596) (lf 7986667575) (lf 7986667575)) (lf 113262784528408))) (node (node (node (lf 1335443) (lf 1135007172595253302) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 1080962874132037678) (lf 31338833174537) (lf 31338833174537)) (node (lf 104576584825608357357895706) (lf 1098959680723648520) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 9003002001051137835064) (lf 3162371) (lf 3162371))) (node (node (lf 774704907479523466) (lf 6862963493724590800912) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 925741) (lf 12818350088) (lf 925741) (lf 925741)) (node (lf 7315693605) (lf 7748371178268217606156) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 12282159239) (lf 1135001672419213336) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669463) (lf 105014367158308) (lf 135802102669463) (lf 135802102669463)) (node (lf 16175194347) (lf 9932668948) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 1826971) (lf 92365419561000) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 16376389748) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980599019) (lf 8707691956389057855526) (lf 16980599019) (lf 16980599019)) (lf 878300893853155356))) (node (node (node (lf 11074183301) (lf 13087211606) (lf 11074183301) (lf 11074183301)) (node (lf 11342758052) (lf 138546787385390) (lf 11342758052) (lf 11342758052)) (node (lf 8389369947) (lf 91266444738568) (lf 8389369947) (lf 8389369947)) (node (lf 3195157) (lf 129755928952906) (lf 3195157) (lf 3195157))) (node (node (lf 1187857) (lf 6715425569931664982032) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 1004392886252634124) (lf 102816619585683) (lf 102816619585683)) (node (lf 135255904018598) (lf 8117396131735627300876) (lf 135255904018598) (lf 135255904018598)) (lf 3490127)) (node (node (lf 6107127827) (lf 1135026961187029016) (lf 6107127827) (lf 6107127827)) (node (lf 66524279136281) (lf 14966734898) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852679219) (lf 6789149506826970382372) (lf 7852679219) (lf 7852679219)) (lf 13086933027)) (node (node (lf 10805805200) (lf 92365419888680) (lf 10805805200) (lf 10805805200)) (node (lf 6241689613) (lf 134155384815684) (lf 6241689613) (lf 6241689613)) (node (lf 14020102025499227553884) (lf 8707691958588081111082) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 92369916264488))) (node (node (node (lf 1138699) (lf 810727101253746704) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 102262635233338) (lf 1417261) (lf 1417261)) (node (lf 778327) (lf 1062950674377408520) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 111057654333508) (lf 3522847) (lf 3522847))) (node (node (lf 12013707411) (lf 79171280355344) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 1062972117002059788) (lf 64325255864357) (lf 64325255864357)) (node (lf 16846250187) (lf 1062926485121695756) (lf 16846250187) (lf 16846250187)) (lf 3375457)) (node (node (lf 10477894764999764770828) (lf 774704904257503260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414197357163462682) (lf 105015709057080) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 68727597867061) (lf 11006427172) (lf 68727597867061) (lf 68727597867061)) (lf 107212048171024)) (node (node (lf 95119098552453) (lf 94566053429292) (lf 95119098552453) (lf 95119098552453)) (node (lf 16107815056) (lf 115455701016658) (lf 16107815056) (lf 16107815056)) (node (lf 1056891) (lf 129754318340146) (lf 1056891) (lf 1056891)) (lf 1080958476085649452)))) (node (node (node (node (lf 1106053) (lf 927848737702264884) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999074) (lf 1080958476085805100) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 2007189) (lf 9395339272) (lf 2007189) (lf 2007189)) (node (lf 8658067577) (lf 1062950674377506872) (lf 8658067577) (lf 8658067577))) (node (node (lf 3020038157) (lf 6715371526736136437776) (lf 3020038157) (lf 3020038157)) (node (lf 3154436111) (lf 105013292728328) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 6124985642184786214924) (lf 1925315) (lf 1925315)) (lf 3473719)) (node (node (lf 10537312389) (lf 819747494782369816) (lf 10537312389) (lf 10537312389)) (node (lf 1098977826827436180) (lf 1004400584444756004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1135039063399415980) (lf 765693305077186580) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3482023)) (node (node (lf 270359) (lf 1134992876326813724) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 14093639762) (lf 1728707) (lf 1728707)) (node (lf 66528440393833) (lf 8707854084876131860516) (lf 66528440393833) (lf 66528440393833)) (lf 13087014936))) (node (node (node (lf 872488965) (lf 1080966176089964602) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 1080963973643681838) (lf 2751766537) (lf 2751766537)) (node (lf 138003542139035) (lf 11006148616) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260675) (lf 13556596804) (lf 3260675) (lf 3260675))) (node (node (lf 5301739535) (lf 774698307187736592) (lf 5301739535) (lf 5301739535)) (node (lf 925713) (lf 122609103093768) (lf 925713) (lf 925713)) (node (lf 16443613413) (lf 6789149493632830849036) (lf 16443613413) (lf 16443613413)) (lf 3260741)) (node (node (lf 31337759285257) (lf 8053440536) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 12819152934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16040911055) (lf 9932963860) (lf 16040911055) (lf 16040911055)) (lf 3416479)) (node (node (lf 8191210140627507527822) (lf 6862999535715749363752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 111057050353732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315707) (lf 120957419880486) (lf 16846315707) (lf 16846315707)) (lf 927848736091652124))) (node (node (node (lf 2617319431) (lf 1135026965952036954) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 819754096281436212) (lf 1400875) (lf 1400875)) (node (lf 6510321693) (lf 11945787400) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 14764802140) (lf 3375385) (lf 3375385))) (node (node (lf 10035172900632860393480) (lf 8043591143241168617488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273753084066) (lf 12818939916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13282196222757368004648) (lf 9395798028) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277139)) (node (node (lf 10537361555) (lf 131949449314328) (lf 10537361555) (lf 10537361555)) (node (lf 66524279119897) (lf 909832140035276850) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577896691) (lf 93469494558756) (lf 16577896691) (lf 16577896691)) (lf 89619861536784)) (node (node (lf 417827) (lf 92367030583336) (lf 417827) (lf 417827)) (node (lf 1495254456089526284) (lf 12818645062) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 139105067245789) (lf 120957688315946) (lf 139105067245789) (lf 139105067245789)) (lf 1135014319756378152))) (node (node (node (lf 2885902347) (lf 1080943082922508304) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 1080977167783559246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1585337444088922204) (lf 14764703752) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3309861) (lf 120953259130948) (lf 3309861) (lf 3309861))) (node (node (lf 12013756563) (lf 981863891657768976) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741530148) (lf 860285395295158292) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1941613) (lf 909804097522712588) (lf 1941613) (lf 1941613)) (lf 3490145)) (node (node (lf 10478164980977407000588) (lf 85768349794332) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001260109979) (lf 990893079467360312) (lf 138001260109979) (lf 138001260109979)) (node (lf 139104664576181) (lf 129753378816036) (lf 139104664576181) (lf 139104664576181)) (lf 1135014318145765392)) (node (node (lf 99517413499013) (lf 810742496698466348) (lf 99517413499013) (lf 99517413499013)) (node (lf 63227757748243) (lf 1098993770618060882) (lf 63227757748243) (lf 63227757748243)) (node (lf 974959) (lf 1098976173398458418) (lf 974959) (lf 974959)) (lf 98966985670702)))) (node (node (node (node (lf 1597573) (lf 107214464090164) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1080958476085887020) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248672278) (lf 1062926485121237000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034801) (lf 101162049650744) (lf 8658034801) (lf 8658034801))) (node (node (lf 95117487743115) (lf 8043537100045640073232) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485265) (lf 122606552645640) (lf 3154485265) (lf 3154485265)) (node (lf 8929278100447367282850) (lf 666609715362562060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 1237015) (lf 92367030124568) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 105014366863396) (lf 30239992635415) (lf 30239992635415)) (node (lf 7584211051) (lf 801722104512135188) (lf 7584211051) (lf 7584211051)) (lf 3309941)) (node (node (lf 1319067) (lf 6862963506918730334248) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 14967079004) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13872528070710259417144) (lf 93469628776486) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 138551552344088))) (node (node (node (lf 1409392645) (lf 113262784593998) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1080966172666970158) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191345281055680184474) (lf 90166933094408) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 15838576708) (lf 3350935) (lf 3350935))) (node (node (lf 5301723143) (lf 810727101253926928) (lf 5301723143) (lf 5301723143)) (node (lf 63225878437907) (lf 122610311200776) (lf 63225878437907) (lf 63225878437907)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 10330428896601853558792) (lf 1080962874132037656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 12819185706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584211049) (lf 990873288056537108) (lf 7584211049) (lf 7584211049)) (lf 3383707)) (node (node (lf 6509830173) (lf 8855247895680004816936) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 120952655151172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298289549712696230074) (lf 909818389160558630) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080953531236483100))) (node (node (node (lf 11208351879) (lf 138551552344160) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 1080962874132398132) (lf 102815948431499) (lf 102815948431499)) (node (lf 16980353243) (lf 1062947375842476040) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 16375513192) (lf 3391773) (lf 3391773))) (node (node (lf 1204243) (lf 9297969740255699828752) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 122604942295052) (lf 1482805) (lf 1482805)) (node (lf 7315742763) (lf 9396092940) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 12550627475) (lf 8043537106642709839900) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 105015306682418) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577880243) (lf 801730900605157412) (lf 16577880243) (lf 16577880243)) (lf 774708755769425936)) (node (node (lf 1466531) (lf 1134999473396580392) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 945866978798223434) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141304224653533) (lf 1098971775351947306) (lf 141304224653533) (lf 141304224653533)) (lf 837764099630121004))) (node (node (node (lf 11476770955) (lf 6346382602065745772560) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 131948912312406) (lf 59926403915789) (lf 59926403915789)) (node (lf 942181) (lf 111055641018376) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 134148204068932) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 1134986279256850448) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 14966489108) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389501029) (lf 8707854071681992327180) (lf 8389501029) (lf 8389501029)) (lf 3195235)) (node (node (lf 121506572230797) (lf 8043591149838238384156) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 1062972119954849848) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980549813) (lf 990882084149559332) (lf 16980549813) (lf 16980549813)) (lf 94568939094040)) (node (node (lf 8412490009117514285188) (lf 9297969755648862617644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12470512453668770955282) (lf 1062970465587028060) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105583) (lf 1098976173398753330) (lf 2105583) (lf 2105583)) (lf 13086933038)))) (node (node (node (node (lf 1597575) (lf 107214598225974) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 9298239971626505338924) (lf 57727112241189) (lf 57727112241189)) (node (lf 67626072694811) (lf 9932275720) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 8707773031077955321912) (lf 1056881) (lf 1056881))) (node (node (lf 95118293082253) (lf 9297915697060171284496) (lf 95118293082253) (lf 95118293082253)) (node (lf 925743) (lf 122607894986760) (lf 925743) (lf 925743)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 5838675991) (lf 819749693805658136) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 1004413778584485924) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449960527) (lf 7453313349478921994260) (lf 7449960527) (lf 7449960527)) (lf 3424633)) (node (node (lf 1826977) (lf 810740295393460264) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 15838576735) (lf 6107553867) (lf 6107553867)) (node (lf 8389615707) (lf 828753595599355942) (lf 8389615707) (lf 8389615707)) (lf 774708756574732316))) (node (node (node (lf 4630683653) (lf 1135020368882270286) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 119853210615854) (lf 57728185999369) (lf 57728185999369)) (node (lf 1810525) (lf 11140382728) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 852038) (lf 3326217) (lf 3326217))) (node (node (lf 13892722831) (lf 79171280027664) (lf 13892722831) (lf 13892722831)) (node (lf 100617462112403) (lf 129757338238984) (lf 100617462112403) (lf 100617462112403)) (node (lf 7449927751) (lf 801717706465624076) (lf 7449927751) (lf 7449927751)) (lf 3539277)) (node (node (lf 1946378259) (lf 102262634922008) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136309) (lf 1062972119015325738) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248952557) (lf 8117477200926966628372) (lf 17248952557) (lf 17248952557)) (lf 107212047671312)) (node (node (lf 270353) (lf 837761896110571560) (lf 270353) (lf 270353)) (node (lf 7315628107) (lf 14966128708) (lf 7315628107) (lf 7315628107)) (node (lf 68727329366109) (lf 828755794488393770) (lf 68727329366109) (lf 68727329366109)) (lf 774711505823563816))) (node (node (node (lf 13745036271621) (lf 702640708586242064) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578930204834) (lf 1080963973644025910) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 138553297944732) (lf 101159767834632) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359007) (lf 6979895364) (lf 3359007) (lf 3359007))) (node (node (lf 5570453523) (lf 837748701971038224) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 990896930777956364) (lf 29140480991253) (lf 29140480991253)) (node (lf 15906726091) (lf 909804095509397516) (lf 15906726091) (lf 15906726091)) (lf 3490139)) (node (node (lf 14698373275) (lf 9297915703657241051164) (lf 14698373275) (lf 14698373275)) (node (lf 12416630952) (lf 14966784056) (lf 12416630952) (lf 12416630952)) (node (lf 9224480056519836713138) (lf 8117396144929766834212) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878300893047848976)) (node (node (lf 88255274378863047984037892) (lf 927836086473179180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1974479) (lf 1004423676739420234) (lf 1974479) (lf 1974479)) (node (lf 1153060609606975708) (lf 11945951282) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 94568939520044))) (node (node (node (lf 11476885643) (lf 6862891436130552741904) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 1135026961187078234) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990885) (lf 129749620391944) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 990902975675990090) (lf 3457327) (lf 3457327))) (node (node (lf 10182836931263069331474) (lf 756690501989793816) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702322573461) (lf 1004413777510744084) (lf 134702322573461) (lf 134702322573461)) (node (lf 139104127639725) (lf 6789140490831622602772) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)) (node (node (lf 121506572181645) (lf 927827291588378652) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 778308) (lf 1564855) (lf 1564855)) (node (lf 8121147507) (lf 909817289648947236) (lf 8121147507) (lf 8121147507)) (lf 107214463729688)) (node (node (lf 56628540203047) (lf 819749698234925100) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970752647314) (lf 134153237332072) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056431) (lf 120958627840056) (lf 2056431) (lf 2056431)) (lf 13087014958))))) (node (node (node (node (node (lf 90119) (lf 138549404860462) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 927836087681400876) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443400341) (lf 738667307118723080) (lf 16443400341) (lf 16443400341)) (node (lf 1958079) (lf 909828284765208632) (lf 1958079) (lf 1958079))) (node (node (lf 1946263563) (lf 6346436645261274316816) (lf 1946263563) (lf 1946263563)) (node (lf 129753983254668) (lf 138546787582048) (lf 129753983254668) (lf 129753983254668)) (node (lf 1892547) (lf 1098999263142838280) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 1098999263142936668) (lf 3424565) (lf 3424565))) (node (node (lf 10537312403) (lf 1134992876326060056) (lf 10537312403) (lf 10537312403)) (node (lf 1098979476296319140) (lf 1062930883168428052) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135039063399416036) (lf 738671709728833556) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211631)) (node (node (lf 990878240020267148) (lf 85769960816668) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 13556768842) (lf 614467) (lf 614467)) (node (lf 16577880247) (lf 909817291662245924) (lf 16577880247) (lf 16577880247)) (lf 10939449368))) (node (node (node (lf 1597587) (lf 1135014320695902262) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 98964099989550) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510733439179) (lf 747687700647411720) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 1062950674377801784) (lf 3187075) (lf 3187075))) (node (node (lf 774704907278172292) (lf 7600833256674315042832) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583670289) (lf 6375899144) (lf 7583670289) (lf 7583670289)) (node (lf 7852564549) (lf 8117306059743079727116) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 100065692762246) (lf 98959536537624) (lf 100065692762246) (lf 100065692762246)) (node (lf 100617327796375) (lf 122606553202724) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175194343) (lf 9932685332) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 1237135) (lf 1080956277062221864) (lf 1237135) (lf 1237135)) (node (lf 58829979607051) (lf 12818366532) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980599003) (lf 11140628518) (lf 16980599003) (lf 16980599003)) (lf 819744752848519196))) (node (node (node (lf 90169886736517) (lf 138551552344150) (lf 90169886736517) (lf 90169886736517)) (node (lf 101166412513444) (lf 131949449314350) (lf 101166412513444) (lf 101166412513444)) (node (lf 6241869853) (lf 828755793682972680) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 134153975529546) (lf 3277077) (lf 3277077))) (node (node (lf 1140973581) (lf 6862999522521609830416) (lf 1140973581) (lf 1140973581)) (node (lf 133603213631667) (lf 860288693293219852) (lf 133603213631667) (lf 133603213631667)) (node (lf 66528037642341) (lf 828739304229896204) (lf 66528037642341) (lf 66528037642341)) (lf 3162451)) (node (node (lf 3959644171) (lf 131948912312344) (lf 3959644171) (lf 3959644171)) (node (lf 3825639465) (lf 105015306387506) (lf 3825639465) (lf 3825639465)) (node (lf 7986896979) (lf 91270471270436) (lf 7986896979) (lf 7986896979)) (lf 119859854393379)) (node (node (lf 303139) (lf 981877084186689576) (lf 303139) (lf 303139)) (node (lf 7315431437) (lf 115455096930374) (lf 7315431437) (lf 7315431437)) (node (lf 14020088513050675347548) (lf 11409063978) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 107213658783784))) (node (node (node (lf 2885787659) (lf 819734300642705424) (lf 2885787659) (lf 2885787659)) (node (lf 3020251173) (lf 1135009369001033786) (lf 3020251173) (lf 3020251173)) (node (lf 778319) (lf 557064) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 1062960569982206020) (lf 3178789) (lf 3178789))) (node (node (lf 14161191059) (lf 1080943082923016208) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 1098983321835044876) (lf 64325255864341) (lf 64325255864341)) (node (lf 16846250155) (lf 1098955282677530636) (lf 16846250155) (lf 16846250155)) (lf 3408225)) (node (node (lf 85837127537679366701088780) (lf 8855211860285916020764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1414197357163397146) (lf 909832140437930040) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 13724918087124272316468) (lf 111061680865316) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1080953530431176720)) (node (node (lf 125905692598437) (lf 1135001672419229740) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728595) (lf 122609640210514) (lf 1728595) (lf 1728595)) (node (lf 1056887) (lf 134152364916786) (lf 1056887) (lf 1056887)) (lf 94568939716652)))) (node (node (node (node (lf 1138821) (lf 107214464008244) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 981879283209945132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16443482261) (lf 76970377445384) (lf 16443482261) (lf 16443482261)) (node (lf 8658067569) (lf 1098979471933341752) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946263557) (lf 6862945479326081286160) (lf 1946263557) (lf 1946263557)) (node (lf 61026049777679) (lf 81370235961352) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925283) (lf 6789068428839538032652) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 12147990677) (lf 981877083783626776) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296204436) (lf 860288694903832612) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1135037413930598572) (lf 97866467393556) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178869)) (node (node (lf 221207) (lf 774711497971826728) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 14966997074) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528306077753) (lf 1062939679261524004) (lf 66528306077753) (lf 66528306077753)) (lf 131954482479128))) (node (node (node (lf 1409359877) (lf 102265521111098) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 100063611633710) (lf 7046766629) (lf 7046766629)) (node (lf 138003407855819) (lf 90164517175304) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 14093533252) (lf 3285391) (lf 3285391))) (node (node (lf 3154239499) (lf 8855211853688846254096) (lf 3154239499) (lf 3154239499)) (node (lf 11216124825265393434640) (lf 115455096930312) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 84626873552489231146975240) (lf 138546786975768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651925158) (lf 14966636582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080995317913796814) (lf 129752305074196) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3506557)) (node (node (lf 2214830105) (lf 7600869298665473605672) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 122609103093828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250203) (lf 11140923430) (lf 16846250203) (lf 16846250203)) (lf 107212853395484))) (node (node (node (lf 4764803079) (lf 131952334995552) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 1080962874132316212) (lf 32438747504683) (lf 32438747504683)) (node (lf 68725987057693) (lf 97861098684424) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 129757136912476) (lf 3424537) (lf 3424537))) (node (node (lf 9731956877) (lf 810727104206766096) (lf 9731956877) (lf 9731956877)) (node (lf 8929043885775664726162) (lf 9396019212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925227) (lf 9395814412) (lf 1925227) (lf 1925227)) (lf 3293523)) (node (node (lf 10537361547) (lf 756690502392545308) (lf 10537361547) (lf 10537361547)) (node (lf 3825541145) (lf 1004413779524010034) (lf 3825541145) (lf 3825541145)) (node (lf 16846332147) (lf 97867541135396) (lf 16846332147) (lf 16846332147)) (lf 107212047581200)) (node (node (lf 1351843) (lf 1134999473396383784) (lf 1351843) (lf 1351843)) (node (lf 1495254456089477132) (lf 129749620613190) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 139105067180253) (lf 11409358890) (lf 139105067180253) (lf 139105067180253)) (lf 94568939110444))) (node (node (node (lf 5033517067) (lf 79172890460176) (lf 5033517067) (lf 5033517067)) (node (lf 3020201997) (lf 113257751511118) (lf 3020201997) (lf 3020201997)) (node (lf 12987084341976450695200) (lf 851976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326245) (lf 1062970465587003460) (lf 3326245) (lf 3326245))) (node (node (lf 14161240211) (lf 9298140877041540218896) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530132) (lf 860288693830090772) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389501035) (lf 8707773006888699510796) (lf 8389501035) (lf 8389501035)) (lf 3514795)) (node (node (lf 10478164982626875768844) (lf 1080949679992455196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 138001260044443) (lf 1004423675531460664) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443662517) (lf 134151425392676) (lf 16443662517) (lf 16443662517)) (lf 89620666875928)) (node (node (lf 125906229502117) (lf 8043591158634331406380) (lf 125906229502117) (lf 125906229502117)) (node (lf 12470512453668972421186) (lf 1099000918718709842) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 14093889000144529899614) (lf 1098976173398474802) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 107214463729710)))) (node (node (node (node (lf 1138823) (lf 1135006073083625524) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 94566053838892) (lf 2751782949) (lf 2751782949)) (node (lf 12618104422856248573974) (lf 738671705165299720) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658034785) (lf 1062950674377523256) (lf 8658034785) (lf 8658034785))) (node (node (lf 95118293049483) (lf 756683908678221840) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686701) (lf 105015306240008) (lf 7583686701) (lf 7583686701)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 1677910035) (lf 1134999473395925016) (lf 1677910035) (lf 1677910035)) (node (lf 11437512781245968695318) (lf 90166329376804) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7584211047) (lf 101165002326036) (lf 7584211047) (lf 7584211047)) (lf 3252619)) (node (node (lf 1319063) (lf 774711501327269928) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 1564776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13872528070710125199416) (lf 97867675353126) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 756690501989851164))) (node (node (node (lf 2483134469) (lf 981897981551394894) (lf 2483134469) (lf 2483134469)) (node (lf 3825541129) (lf 113256140750894) (lf 3825541129) (lf 3825541129)) (node (lf 9224371956933029675162) (lf 1062939679260966920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 16375513156) (lf 3178761) (lf 3178761))) (node (node (lf 5301985295) (lf 819734300642885648) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 6980100104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7449944167) (lf 93467883945996) (lf 7449944167) (lf 7449944167)) (lf 3260743)) (node (node (lf 10330428900450345598984) (lf 98964099989528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 14966669354) (lf 1515577) (lf 1515577)) (node (lf 7584194665) (lf 1062930883168206868) (lf 7584194665) (lf 7584194665)) (lf 3408255)) (node (node (lf 2214797329) (lf 819747496929968168) (lf 2214797329) (lf 2214797329)) (node (lf 6241738821) (lf 122610311200836) (lf 6241738821) (lf 6241738821)) (node (lf 2072701) (lf 990883184466690086) (lf 2072701) (lf 2072701)) (lf 89620667629596))) (node (node (node (lf 11208417415) (lf 131954482544752) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 1135006070466150452) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832853149) (lf 1098976173398310920) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 134156257230956) (lf 3440925) (lf 3440925))) (node (node (lf 1812111379) (lf 819734303461523472) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 76972189859852) (lf 31339638579237) (lf 31339638579237)) (node (lf 7181262891) (lf 129751768203276) (lf 7181262891) (lf 7181262891)) (lf 3490135)) (node (node (lf 14698111123) (lf 756690505747988508) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974313) (lf 1062972119552196658) (lf 101717107974313) (lf 101717107974313)) (node (lf 16846315731) (lf 101166076067876) (lf 16846315731) (lf 16846315731)) (lf 89619861717008)) (node (node (lf 1351717) (lf 810742494416715820) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 1004418179181199434) (lf 16040714443) (lf 16040714443)) (node (lf 139104664527069) (lf 101167015591986) (lf 139104664527069) (lf 139104664527069)) (lf 927836092177694764))) (node (node (node (lf 13624254603) (lf 702640709794234384) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 138546787385430) (lf 95119232770189) (lf 95119232770189)) (node (lf 106994141370981130044981282) (lf 115454224400392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 1099008059235991620) (lf 3326247) (lf 3326247))) (node (node (lf 15944596496403) (lf 1080943083460100112) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 81370236354580) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389500973) (lf 1062926485121990668) (lf 8389500973) (lf 8389500973)) (lf 3260771)) (node (node (lf 88521223348365) (lf 810733701276532764) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004372998013082) (lf 1098983324787834936) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547829) (lf 90166933356580) (lf 16443547829) (lf 16443547829)) (lf 107213926793240)) (node (node (lf 8412526037914533249156) (lf 819749695953223724) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16309248211) (lf 1062972122370768988) (lf 16309248211) (lf 16309248211)) (node (lf 2105567) (lf 12348588088) (lf 2105567) (lf 2105567)) (lf 119857706909742)))) (node (node (node (node (lf 1204363) (lf 981891933365026870) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1135001672419835948) (lf 3825541159) (lf 3825541159)) (node (lf 104576584825608357357961290) (lf 81368424022024) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056865) (lf 9002920936257845018680) (lf 1056865) (lf 1056865))) (node (node (lf 95118293049477) (lf 774698303832293392) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686673) (lf 1564680) (lf 7583686673) (lf 7583686673)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 5838659603) (lf 94564442800152) (lf 5838659603) (lf 5838659603)) (node (lf 135802102669491) (lf 945846088077295652) (lf 135802102669491) (lf 135802102669491)) (node (lf 7449960495) (lf 8117396136133673811988) (lf 7449960495) (lf 7449960495)) (lf 3449251)) (node (node (lf 1269911) (lf 819747494782418984) (lf 1269911) (lf 1269911)) (node (lf 7181295691) (lf 15839518828) (lf 7181295691) (lf 7181295691)) (node (lf 8389615675) (lf 7453313359374526644262) (lf 8389615675) (lf 8389615675)) (lf 89620667023388))) (node (node (node (lf 4630814725) (lf 119859854393430) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 1135026961187029038) (lf 101716168335525) (lf 101716168335525)) (node (lf 6510321755) (lf 91264028819464) (lf 6510321755) (lf 6510321755)) (node (lf 3457297) (lf 15838576710) (lf 3457297) (lf 3457297))) (node (node (lf 13892706443) (lf 1080943082922688528) (lf 13892706443) (lf 13892706443)) (node (lf 133602945179827) (lf 134153237331976) (lf 133602945179827) (lf 133602945179827)) (node (lf 6912794663) (lf 101164465455116) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 3959660571) (lf 113257751363608) (lf 3959660571) (lf 3959660571)) (node (lf 3825655849) (lf 1098983323848310826) (lf 3825655849) (lf 3825655849)) (node (lf 140753663541484) (lf 8707773011286746021908) (lf 140753663541484) (lf 140753663541484)) (lf 107212852977692)) (node (node (lf 6509830161) (lf 8855274917277769089064) (lf 6509830161) (lf 6509830161)) (node (lf 6241738765) (lf 129749620613188) (lf 6241738765) (lf 6241738765)) (node (lf 114852675792889672658419804) (lf 7453313361573549899818) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 92369915854888))) (node (node (node (lf 22541666230281) (lf 756683904919994384) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 1135007169977778230) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1826911) (lf 909828284765110280) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 129749620408388) (lf 3408159) (lf 3408159))) (node (node (lf 82814444134824463330082835) (lf 8855274904083629555728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 1004423672578670604) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906726059) (lf 945832893065232396) (lf 15906726059) (lf 15906726059)) (lf 3178845)) (node (node (lf 8043618171440365453450) (lf 774704900902060060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416614568) (lf 105015709040696) (lf 12416614568) (lf 12416614568)) (node (lf 2007157) (lf 828752498369429540) (lf 2007157) (lf 2007157)) (lf 837759150552727568)) (node (node (lf 88255274414891845003001860) (lf 981879282806931500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695889) (lf 122609103339594) (lf 1695889) (lf 1695889)) (node (lf 1153060609606910172) (lf 111062620389426) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 94564442988588))) (node (node (node (lf 13624369291) (lf 702640713149677584) (lf 13624369291) (lf 13624369291)) (node (lf 95119165653132) (lf 9298239996915272777818) (lf 95119165653132) (lf 95119165653132)) (node (lf 1876163) (lf 990902974870536200) (lf 1876163) (lf 1876163)) (node (lf 3244337) (lf 8707854105766852788298) (lf 3244337) (lf 3244337))) (node (node (lf 10182836929063844724740) (lf 774704900767711256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 945837291984273428) (lf 101716973625493) (lf 101716973625493)) (node (lf 139104396091621) (lf 90169885884436) (lf 139104396091621) (lf 139104396091621)) (lf 3211625)) (node (node (lf 720662262378037388) (lf 85768350122012) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175930450837536) (lf 1826884) (lf 175930450837536) (lf 175930450837536)) (node (lf 8121147495) (lf 945846087204782116) (lf 8121147495) (lf 8121147495)) (lf 107214597963800)) (node (node (lf 88859811084653856798556166) (lf 9297978762848117375020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810643) (lf 134155384815720) (lf 1810643) (lf 1810643)) (node (lf 2056415) (lf 12348883000) (lf 2056415) (lf 2056415)) (lf 131952334995502))))) (node (node (node (node (node (lf 286739) (lf 138551552344110) (lf 286739) (lf 286739)) (node (lf 127005875298439) (lf 8855364991469339918380) (lf 127005875298439) (lf 127005875298439)) (node (lf 2007261) (lf 801717702841434120) (lf 2007261) (lf 2007261)) (node (lf 9445859000902036996286) (lf 990893079265837112) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3020005387) (lf 756683905322778640) (lf 3020005387) (lf 3020005387)) (node (lf 3154468903) (lf 76972189384712) (lf 3154468903) (lf 3154468903)) (node (lf 1892515) (lf 1099008059235991560) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 1099008059235991656) (lf 3359031) (lf 3359031))) (node (node (lf 12147925139) (lf 92362064068632) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 1062972117538930708) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298240007368016167084) (lf 91269397528596) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3285391)) (node (node (lf 990879889489035404) (lf 1134992876326617116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 680003) (lf 14966931530) (lf 680003) (lf 680003)) (node (lf 16577781943) (lf 8707773020082839044132) (lf 16577781943) (lf 16577781943)) (lf 13086933016))) (node (node (node (lf 7158066364012550996100) (lf 981891933633462330) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1135006070465789998) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003542139083) (lf 801730896981164040) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 9003074058645175894072) (lf 3195139) (lf 3195139))) (node (node (lf 774704907479523460) (lf 774698306516647952) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 335889) (lf 14965833736) (lf 335889) (lf 335889)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 13745439023113) (lf 6442827800) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 1062972118612672548) (lf 135801968418983) (lf 135801968418983)) (node (lf 16175194319) (lf 111060607123476) (lf 16175194319) (lf 16175194319)) (lf 3375485)) (node (node (lf 1564815) (lf 92367030173736) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 6375915588) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980598971) (lf 11140644902) (lf 16980598971) (lf 16980598971)) (lf 878301993364799516))) (node (node (node (lf 1105927) (lf 119859854442586) (lf 1105927) (lf 1105927)) (node (lf 12349415590) (lf 1135039055815114798) (lf 12349415590) (lf 12349415590)) (node (lf 68725718605853) (lf 11408850952) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 14093713490) (lf 3293461) (lf 3293461))) (node (node (lf 1140973577) (lf 7600869285471334072336) (lf 1140973577) (lf 1140973577)) (node (lf 133602945163411) (lf 828739303625916428) (lf 133602945163411) (lf 133602945163411)) (node (lf 108807751488355205487820840) (lf 8707691942095406694412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195219)) (node (node (lf 6107127819) (lf 8053850136) (lf 6107127819) (lf 6107127819)) (node (lf 3825639449) (lf 122607492431922) (lf 3825639449) (lf 3825639449)) (node (lf 8255332435) (lf 747687702660694052) (lf 8255332435) (lf 8255332435)) (lf 13087014947)) (node (node (lf 319523) (lf 9298140890235679752232) (lf 319523) (lf 319523)) (node (lf 7315628045) (lf 120952655151174) (lf 7315628045) (lf 7315628045)) (node (lf 14020102025498824900700) (lf 11409080362) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 107213658980392))) (node (node (node (lf 5033271307) (lf 981863889643962384) (lf 5033271307) (lf 5033271307)) (node (lf 3020251149) (lf 113256140816462) (lf 3020251149) (lf 3020251149)) (node (lf 1827035) (lf 573448) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 1098989367538040900) (lf 3195173) (lf 3195173))) (node (node (lf 12013723795) (lf 1134986279256768528) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1004392886789505044) (lf 64324987297813) (lf 64324987297813)) (node (lf 15772246187) (lf 990868890010042380) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 10478164982626875818004) (lf 774704905868115996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102816351084699) (lf 945860937456959544) (lf 102816351084699) (lf 102816351084699)) (node (lf 13724936101522781798452) (lf 120957285662756) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 1080971122617221136)) (node (node (lf 99517145063557) (lf 6862999537914772619308) (lf 99517145063557) (lf 99517145063557)) (node (lf 63228026216531) (lf 1062964968028889170) (lf 63228026216531) (lf 63228026216531)) (node (lf 1007735) (lf 909824986230325298) (lf 1007735) (lf 1007735)) (lf 107213927415852)))) (node (node (node (node (lf 1204357) (lf 981883685752750132) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 8855419034664868462636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134155184259220) (lf 909804095508938760) (lf 134155184259220) (lf 134155184259220)) (node (lf 8658067553) (lf 909828284765225016) (lf 8658067553) (lf 8658067553))) (node (node (lf 3020136461) (lf 7600815242275805528080) (lf 3020136461) (lf 3020136461)) (node (lf 11142328842320922066958) (lf 122605478772744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851)) (lf 3522871)) (node (node (lf 12147925125) (lf 92365419511832) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 12819136548) (lf 1499191) (lf 1499191)) (node (lf 1135039063399366828) (lf 801722102096216084) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195253)) (node (node (lf 221199) (lf 6641602578033813061672) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 14765514844) (lf 47834057990151) (lf 47834057990151)) (node (lf 13872528070710259515448) (lf 1098968476817358884) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087211544))) (node (node (node (lf 2483101701) (lf 107214866939962) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1135007169977434158) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410684874907) (lf 909817289648668680) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 14764703812) (lf 3293443) (lf 3293443))) (node (node (lf 5301723147) (lf 774698308798349328) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 122609640030216) (lf 1466419) (lf 1466419)) (node (lf 16443547813) (lf 747674508521160716) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 10330320810210796666888) (lf 819754091852234776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653869361651925142) (lf 860285396771553322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 2214830097) (lf 8043591156435308150824) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 115455096930372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250171) (lf 129753513033766) (lf 16846250171) (lf 16846250171)) (lf 981891931620196380))) (node (node (node (lf 4764852231) (lf 131954482479200) (lf 4764852231) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 981883681256456244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8389369885) (lf 945853783786012680) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 134155183489116) (lf 3490073) (lf 3490073))) (node (node (lf 10805715085) (lf 8855247882485865283600) (lf 10805715085) (lf 10805715085)) (node (lf 8929061900174174208146) (lf 14966423564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7449976939) (lf 111060070252556) (lf 7449976939) (lf 7449976939)) (lf 3359063)) (node (node (lf 12550643867) (lf 6641584557038233780252) (lf 12550643867) (lf 12550643867)) (node (lf 8120639529) (lf 945860937054306354) (lf 8120639529) (lf 8120639529)) (node (lf 16443662515) (lf 801730898189238308) (lf 16443662515) (lf 16443662515)) (lf 878287698908119056)) (node (node (lf 1368227) (lf 1080956277599633448) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 129757338239046) (lf 1695823) (lf 1695823)) (node (lf 141304224719085) (lf 129753781469226) (lf 141304224719085) (lf 141304224719085)) (lf 810742501865848876))) (node (node (node (lf 9597722763) (lf 1134986279256260624) (lf 9597722763) (lf 9597722763)) (node (lf 7315234853) (lf 1135020364117311566) (lf 7315234853) (lf 7315234853)) (node (lf 12987084341976450695200) (lf 15838576648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162407) (lf 1098999263142838340) (lf 3162407) (lf 3162407))) (node (node (lf 14161436819) (lf 1080943082923098128) (lf 14161436819) (lf 14161436819)) (node (lf 11363716797751741415444) (lf 1004403881905946644) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8389533805) (lf 9002920912068589207564) (lf 8389533805) (lf 8389533805)) (lf 3539297)) (node (node (lf 86322065875085) (lf 85769960407068) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 105015709335608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980549861) (lf 90164651655204) (lf 16980549861) (lf 16980549861)) (lf 107212852920344)) (node (node (lf 6641602578041397330052) (lf 810742497369554988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12470404365078690807826) (lf 120953259155548) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105595) (lf 945853785262669874) (lf 2105595) (lf 2105595)) (lf 102265520603182)))) (node (node (node (node (lf 1204359) (lf 1135014320561684532) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 1135001672419639340) (lf 31338833174565) (lf 31338833174565)) (node (lf 1794139) (lf 801722100888010760) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 8117477220718175928376) (lf 1056889) (lf 1056889))) (node (node (lf 86321394720901) (lf 8855193839290336739344) (lf 86321394720901) (lf 86321394720901)) (node (lf 385065) (lf 122607492284424) (lf 385065) (lf 385065)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 1677910023) (lf 94561087356952) (lf 1677910023) (lf 1677910023)) (node (lf 11437512781245968597014) (lf 122606552907812) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7584211023) (lf 828743699860488212) (lf 7584211023) (lf 7584211023)) (lf 3375481)) (node (node (lf 1319055) (lf 8855211866882985787432) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 852063) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2056315) (lf 101166210285606) (lf 2056315) (lf 2056315)) (lf 756694358065217564))) (node (node (node (lf 4630618117) (lf 113262784675918) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 6443155502) (lf 7046897705) (lf 7046897705)) (node (lf 9224371956933029609626) (lf 1098968476816801800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 13556596806) (lf 3211529) (lf 3211529))) (node (node (lf 9731956875) (lf 837748699420803088) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 14966128648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7047274567) (lf 8117333081340843999244) (lf 7047274567) (lf 7047274567)) (lf 3293511)) (node (node (lf 10330428900450345582600) (lf 1080963973643681816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825655861) (lf 122606955561002) (lf 3825655861) (lf 3825655861)) (node (lf 13577380161132323242088) (lf 1098959680724041748) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441023)) (node (node (lf 270361) (lf 8855256902879259574312) (lf 270361) (lf 270361)) (node (lf 7315480645) (lf 12818645060) (lf 7315480645) (lf 7315480645)) (node (lf 68727732084845) (lf 97867943788586) (lf 68727732084845) (lf 68727732084845)) (lf 107212853674012))) (node (node (node (lf 91269532598407) (lf 138549404860536) (lf 91269532598407) (lf 91269532598407)) (node (lf 129204227498123) (lf 1080962874669400116) (lf 129204227498123) (lf 129204227498123)) (node (lf 139103053766813) (lf 12348489736) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490077) (lf 111055641034820) (lf 3490077) (lf 3490077))) (node (node (lf 3422724115) (lf 8855256889685120040976) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 1004413776973873164) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040960235) (lf 134149814779916) (lf 16040960235) (lf 16040960235)) (lf 3359067)) (node (node (lf 12550627467) (lf 8855193845887406506012) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857256) (lf 1098983324385181746) (lf 101717040857256) (lf 101717040857256)) (node (lf 16846315699) (lf 828752495953510436) (lf 16846315699) (lf 16846315699)) (lf 107212047761424)) (node (node (lf 88253503491431971867082756) (lf 819749693805674540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197967) (lf 990902981514461258) (lf 13893197967) (lf 13893197967)) (node (lf 9445872513900345131228) (lf 828760192534904882) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 981879287706239020))) (node (node (node (lf 11476787339) (lf 6641530507245635469328) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 1080983764853325914) (lf 130303739125925) (lf 130303739125925)) (node (lf 1892581) (lf 120952453627912) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 990902974870536262) (lf 3162411) (lf 3162411))) (node (node (lf 15944596496389) (lf 9298239956233342550032) (lf 15944596496389) (lf 15944596496389)) (node (lf 99517816152213) (lf 122605479165972) (lf 99517816152213) (lf 99517816152213)) (node (lf 139104396091627) (lf 9003074034455920082956) (lf 139104396091627) (lf 139104396091627)) (lf 3309923)) (node (node (lf 121506840682645) (lf 8855247889082935050268) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 1099000916973879352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135041812513980596) (lf 1062939679261229092) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 10939121688)) (node (node (lf 8412526040113556504708) (lf 819749696624312364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569875) (lf 1099000919389798492) (lf 14698569875) (lf 14698569875)) (node (lf 2105535) (lf 12348604472) (lf 2105535) (lf 2105535)) (lf 119859854393390)))) (node (node (node (node (lf 1335435) (lf 107214598307894) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 819754091852234798) (lf 2751782921) (lf 2751782921)) (node (lf 104575551798932480008470554) (lf 990873288056143880) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050865) (lf 990893080071340088) (lf 17249050865) (lf 17249050865))) (node (node (lf 702640716170477700) (lf 6641602564839673528336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 368681) (lf 778248) (lf 368681) (lf 368681)) (node (lf 7852630117) (lf 738667309266403340) (lf 7852630117) (lf 7852630117)) (lf 3440961)) (node (node (lf 5838921751) (lf 1080958476085461016) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 1004418176631062564) (lf 101717107859607) (lf 101717107859607)) (node (lf 7449731119) (lf 828743702276407316) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 1269903) (lf 837761893560336424) (lf 1269903) (lf 1269903)) (node (lf 5302214667) (lf 16376127604) (lf 5302214667) (lf 5302214667)) (node (lf 8255135803) (lf 8117396146029278461990) (lf 8255135803) (lf 8255135803)) (lf 107212853067804))) (node (node (node (lf 10000375941) (lf 13087014998) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513444) (lf 131948912312366) (lf 101166412513444) (lf 101166412513444)) (node (lf 68725987057755) (lf 91264163037192) (lf 68725987057755) (lf 68725987057755)) (node (lf 3424531) (lf 120959835799626) (lf 3424531) (lf 3424531))) (node (node (lf 13892706439) (lf 79172890640400) (lf 13892706439) (lf 13892706439)) (node (lf 102816485367955) (lf 134155384815624) (lf 102816485367955) (lf 102816485367955)) (node (lf 16040911015) (lf 828739301813977100) (lf 16040911015) (lf 16040911015)) (lf 3408207)) (node (node (lf 6107144219) (lf 6443155480) (lf 6107144219) (lf 6107144219)) (node (lf 3825655833) (lf 860288695843356722) (lf 3825655833) (lf 3825655833)) (node (lf 1990771) (lf 8707854076080038838292) (lf 1990771) (lf 1990771)) (lf 107214463729699)) (node (node (lf 794657) (lf 927833887987056680) (lf 794657) (lf 794657)) (node (lf 7315480589) (lf 129757338239044) (lf 7315480589) (lf 7315480589)) (node (lf 14020102025499227619436) (lf 8117396148228301717546) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 837761900606865448))) (node (node (node (lf 9740061023700435124228) (lf 774698303697911824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 1080963974181027894) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 794719) (lf 990893079265738760) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 945866977925742660) (lf 3440927) (lf 3440927))) (node (node (lf 10134659219) (lf 927820694518611984) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 76972794044428) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040943819) (lf 990868890010025996) (lf 16040943819) (lf 16040943819)) (lf 3244381)) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 101161445654584) (lf 1531963) (lf 1531963)) (node (lf 68727597867123) (lf 8707691955289546227748) (lf 68727597867123) (lf 68727597867123)) (lf 107212048089104)) (node (node (lf 88255274414894044026257412) (lf 94564442816556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16174932113) (lf 1098989372571549770) (lf 16174932113) (lf 16174932113)) (node (lf 1139548161054703836) (lf 120958225186866) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 107213927219244))) (node (node (node (lf 13624500363) (lf 8855139796094808195088) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303844) (lf 1135026961187274842) (lf 129753983303844) (lf 129753983303844)) (node (lf 1876131) (lf 1062960569982205960) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 1062960569982451786) (lf 3162419) (lf 3162419))) (node (node (lf 10182836931262867980292) (lf 85764994203672) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025317) (lf 1004423673115541524) (lf 134702591025317) (lf 134702591025317)) (node (lf 132507057823917) (lf 738671707312914452) (lf 132507057823917) (lf 132507057823917)) (lf 3260777)) (node (node (lf 8117288054694580748428) (lf 981870487116922908) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1564742) (lf 1597507) (lf 1597507)) (node (lf 8121147479) (lf 1062939679261245476) (lf 8121147479) (lf 8121147479)) (lf 102265520603160)) (node (node (lf 88859811120682653817520134) (lf 8043618180232095678508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007251) (lf 1099008064269221996) (lf 2007251) (lf 2007251)) (node (lf 2056383) (lf 129754720993336) (lf 2056383) (lf 2056383)) (lf 131954482479150))))))
set_option maxRecDepth 524288 in
private def p26171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4639986908d0f1ccc34346f98e0e1c4236fc7150dbd19f638a867c8a431c9429046638e46198a311c7230c451b1639186c48bdb1cd42f646f78e7217b237ac7370bd91bce39885ec8a431c1429044758dea11d2378c6f308e9198e37884748cc31be423a465f8dee11d20c8c6610321196e33181908c7f197c0c846318cb6064206ec63f01b9002631880088c5f18bc004462b8c560022313c6270011188e311800888431184210441388c6104a20ac46308290fce1c383f29eb7117c236446b88be11aa7a0c4671e813d660df8f3c9e6f0de479b4ebd88ce3af2794c3791e513c5e0e68f1683df07340f74f1b89aa3c6a77fc3891dfd3c061c48f009e0f15647834ef187123bc2139c4a304e53b2e0e98eca9df30e2477c4ee187063b82777c4671ddd3a3e1bc8e8e8ceb010c33a41f5839a07d20f8c1cd03e10f6623483d884b3074412c425d83a2097212dc1d104b510c6233843087670e241d943ad87120eb21d5c38907553ab60e98eac865b0dec196433186f60cc2199c37b06650dde1bc837686e30de41b8436f86f20dba107c1cf041d082e0e7820a8423073c108425f83a2097a164c1d305910b360e982cc87f70e2c1fd4209839e0822195c37b06550cbe1bd832e85a3074c16842cb83a60b2a167c1d3059d09860e88260875f0e241d743b187120ec221cc467087110d623384348867119c219443788ce10da750c3891d4126e625689b8830f074c0c34f5782623d56373864d8e3a193232ec65d03213d4e01d838c9ea303fc78a838c8dab1bb436a46898e3a1a227a7c2090416002c23b81f49e9b15947a5c38d1e931ab43894f4781ae24e27a2c6470e253d0e27b84fd09253d060ac8ebc9e7f074c2d385a105a10e361c0838c9e7b117c30e846c9d2f055c74b4f3b88ee029a79cc1b1027a059a32cc6a50cb13cde2d3837088e3117c2384f358a4a148c2494f338dce1c6e38e871a92170d3c1a8834112151dc61a783510ee13cc660d8c0b02c231aa677c3b7078a33ba49cc381007603f478a838c867b24e419e4f2f8c3e14042ec47c78f8e1e3c02e87689e5b1f1c1a6878e9373010413d80a686e70de41b94939869a0cfc4dc433d92720cf44894f2b898212fc30342b583960ad2794c5a706e53ba630f8ee89e4f073425680a709f6124a792c4b7009a132c0308f238e0218e6370863886eb0de41ba4f2186f2169c1ba4eab8c16158c2e041f7839a12bc17c81f699e732d41348cd499db126c2654a4b839201941284935926a292c66f83b719e5292e49a8a4b076a338a66dc49b0719292e1dd893599da33a41e08cda925f3aac497833f06a2292a497ceab126a0d044974f1f8086044278ec3bd077239b278dc1c900da0942356c6e10d593c6625785768c8f1b8432341ef808207ba78bc04103ed3c5635786498d321922789c481090616ca788c61106f9178604d80950bc2014c0134f0f9d6a199233fc7230cfd3c3627884ef142d3c2e0e682fd008607d2784cf09094e128c73a4f099aee127c6bc4f0781de0fea163c0271d5e0b1c1974f0584ea3c0e02080a69e0301d41d64eff82a205341d646798e6619e2237c45f08de059477ec6e50ca71cac3294efb8b46168424941f389be14b2053c1cd03e5028e051800d014d08360e7820c9df301d41d74ef789c60ebc1d5801f0b52124a77ac5a508ae1772779c13f08453bc603a83b09ddf16a41fa84349ddb136c2844eeb8d421bae37686ea9dd3148c3034ee788ce0de42d88606830f156407782cc830b06140c981869dcb0b7c06b80fe9dc712740ee4ee1897a01441cb4edf80f6121c242848104c2054c0134edd84323b6e0ed8ed980be199c31bc7250c6d3b5e353838c9dab169c3034ed38d9e1ccc3254ed18466076a767c6250d4d3b36116826503b509ce0e2803504e6077a33bcecd0ced18b631687110acd3b3639186a69d97155c2d882ce9d93036407f4ec7894e0b9c0ef4ec583660644236865b0e661b8a761c3870a8203641f94ec181fe19a4322c7070c893afe32786ed0e3d3af62d284349d6f0e2475b4ebb8d6e044275bc4e700fe0eba747c5af06e11ade07080df035519d60e682fd047a07ba337ceb70cdd17860b78175012a06ac06f86748bbf177c2f785e08ceb073c04f802702de05d474746338c6619d2358c6e10d6d189631286b09d731ac475bc7230df53ad639186768d9718b43654eb3896e0e5237ec4cb0c5318a437e46b38c521aca758c7230cdd18f60e681f68a1f1ba4385863c8a17143c23c850a9d5f048c09080268e4f1a4439987269d5b0bcc07182cc9d570d2419b834712713aa613882671b9d3a9e66180c918bd3a960ca819d03053a8e7518e070772385a751c3bd07863812750c14d02a20ec274fce9f1c360f147024e9f877e0ee47054e9b87123a6c7218e9d878a38aa74dc3bf077238ca74cce9919aa0f0c7264e99878a0f046684e9586320d620edc1c503b51d9e3b38e94997332e464e82dd19ad1d9e3b38d6d05aa379274bc5f70bde094c1ba47ff8bee17bc0a783728ecf0b641718d4c8eaf1d5c3ff82990ecd22de14d82ab116d3a566aa8dd505ba3802749c34706921e3a3abc29b05561d5a748c0531d1f01540d54e8d85360aac45f4e8b847a0a12601ce8b180600ac0178c8898073a2c60a803518053a2e016803300723012744c1bf06f9) (q (ReplayFast.packedGroup 6 0xa644c64a918902141216acb2b15220b5455182d515222e9682c823315392a8e5d284b7154600bc026823303ba199433586670c4a18e4314839500be13241e79048a0d7046c7ec90699d7e04c2548cb1315222c8a833c52f09912c6626d8ef895232c648338213152212dc02683810e461a9c3128395079e1aa431486af0c7600c402f90490991419e1bd833d06b62c32832c04d00c1418e55e858d153141862c688d0a0bf032402f505d891215da16acb0f05a6417416a901316b1417682a8b40a09f00f4827505b89da198a81ec37906f6082410580172079416601e8a2503b9415e026812b00c11bb651286eca08700ec1c690430d5141561bc837b20a70b2c16484832033005c1084b4586f20dec5e09019168941460398260955312dc554504f944a076a826c4810421412e356838ca093030c29783e2a08b12dc822504789ce01fc13050458cce410e31490418a6a132281fc4d30cc53c2e11e8f0aa07b120c168503b88ca02d40c850398682219281bc62f0cd540d61d583ad20671204818c015042140be26d8ef0a05b005404f4391896e0e42815c68d0c9e04c2814c37906f603be077855905a1409e26d8504a04b0cfc49082911255408e1bc9010a0430dec4fdc33f13f51a061bc8f7a81fb150c06b901f056a1a0433f86470e1a03f41a88564a03f0d0419f80fd1e8a159280ec971052e256a80dc299144540662a782caa02f12b413d8f16a02b0f7477c501386f60d62808c07304b1403e25b900d809a0e5a805c4b719d940261bd892ea00f1be433450058a861592801c4af03e940062ce86f29fff1a1c34d4f878aae3e1a2e1c59d0b853e2605a8f8888eb1b2c23a4ffd8be2180429e4ffb8afe046c20a4fb7837a02ac7db84709ff3046c30a8ff783723fd6098864d0dce11c27f9c15b0b6210d2762c60f1d893fc605b80b9004d3fbe09e859d06c53fb62c383328827046c2bf84129fd719b43304fe9855e3f9e2ae830a9fcb11347af4fe39fc608e41158d5c9fc731841168c288d1f11c418b868f0ddd3f86757802705760cba7efc2bf06e53f7603980a49e1b3f747868a129de73bcc7ad4317868604642c083169fbb3c3427a8a82825b04f42ce812c920b10fc4824fdb837204d27ecc57f0b1d27d608c811b13e939f649a87251cc20f1473e40e981da03a40d549818892112c21e89809faf112422589049fab0f7475b4fd39d3238ba7e8c6151eab06e47aa4fcf801600540524fcd836e18441a3837c9f97053c1ba4fc985ee3e127e3c2d31f6a1d9a7e2c6930d39195626e825c825b1a441b240c5827a06bc32a8163018a032431f864d0259195632a86510c9a18c4063812c9f8712ac2bb4fc1809607fa7dfc167031a04b27dec59b0b853d867b0816c930b112422789849f770b3c765855908693ee6090832a9f6f0f4c360c6c10dd13ed607182c89d8b3d6c76285c09f670e2c1c484329f63053c0c04faf802e04427d6c2c709253eae0aa81aa9ebb3d740b44f5f827a16747af81688de318a43784fa98c521aa27d3c5ff0bb93e967628f5a94af094c52b4fa3895a18f27d0c6d30dcd3e7e36c86e49f3b05a47b7c6570d4128967b7838c91a323441f08a249f371b3c371847094af0b0c0134a2594ae0a6c5124f9981e604c27cbc24b1ef93e560a5814d004d3e4e0fc82468d7f1b6435f4f91829e3c827c7c14b020a06027c6c5f10bf21772468c8d1053228927c5c39b1f13147c1e94f878aa6181a7c2c0430c793e0e31486669f0313941304f7f827a05a275ec60f1eb5061e75e81871e513df609e859d06c93dee26e825a9ef306fc30e84709eef170c7bac7050d393d562388f5502693dce0fc82429ee305a432986e51e793dbe33686ae9edb167c1cd84229ed73abc1984f698b6210e27b3c4ff09253d9604c8093004d3d8e01f809e9ec3195432681309ebf170c7aec6590e5d07c625681f09e9b054421b4f2d8b36108a78ec15b0b6210da77bc6a10dd611c2779cefd02d13ba67758f5a9dcb01d40524ee38b4a10da76ec64f0d413b5e32486609d9b1b2c35544218b361082763c5c31d8b1c143724eb38d5a197a66dc62f0cbd242e0c886f68ee312947a647118b361c4239cc60f089a3d6a39bc0ef0ab20b3a39ac7050b8d1cce2e0849f0b85178601f85e08e63129476b42c786f60b1a395c45f1d8911be0d9846e8e5300bc76e446d8c2a11b2392c3bf1e391c8e0188cda8e3b168c77447158ee23cb219ec90b06791c462308ef28e170e0c759470980723b1a376c1c51dc51b861c48ef68db700ec77246a5893a3b320ebc1c503ad09460e48250849f0724127439187060e421cbc383072d07fe0e381fe83fb071c0fe41dd838a07720ecc1c503b1077e0e281de856f072c15b43f1870e0fc21c9c38307250e561c1839487db0e1c1f643ef870e0fba20fc461083d108e230842287a711941e9441d88c2107232dc6a50cb51a8e35286a28d1f1a9434741918dda064232bc6ed0cad1b0e37686c28d331bb436d464f8dda193a004c699001119b634c866c8c771a6431d46838d321a0a317c6e10c5d1b3637086cc8e0f1c2c38446c18e161b0233dc70b0cf5037638e80dc8d0b1c7434246d38e3a1b4a382c72b0e511b6639586d88d731cac35c46938e561a4a379c7330de518c639986308daf1ccc36b46cf8e661b3a35ec7330d79) (ReplayFast.packedGroup 6 0x2c960e281c903962c8459c8b51095a09dc7e44b03896e2f22283c4dd0a0d0bee2a780e305f60b3a570c4a916e12ade23384691e0125060c080a2816702cc2038bf117760ed483846cb8a82250476440b39776418c5ee83b915c20ed45f880b317f22ff42528467156e00c43658b03164a0ff45f2854101b23d2c2b385b5167e116a7a5cbbb156e2ff401884a51e951b2e5dd906317ba0ed4846462b8d9618aa848cf330b25423e2b3907d82be41f2846c40917e1422e08d81b90c1e3d5c7ad50898096188a316c62d0d5541de23b9076964b0b4c1738b24a10f119c23483ad0756007424483faa10b0a6c51e508388ce11a4840c07f09ce0eca83fc54f059d41f62da845aa0f7101c2ec40b3a0c60edc5ee40af815e02cc31150759eea16fa839c4af1e2d3d162338f0692870ccc1ac49419e8a159a480c90120e625042268942a0e711042238948964b405c5925071a0c62f72837cf07081d41b6021907aa0c7119c2348f01204a2b841e28bf8a0bf06fc30e859b087e3c4482acf750b811bfe37c86fea097038c78f4f0787163c1a81ec6a90c521abc31d84b7009a1324152805ea05312b47c2502588ce11a4810c4db0755407e30785c6a01316c40ad83749e9f11242c78f331eb524160e781cd04812406480890512053b5630f8ed49e7708e48204c2780a207f260bc31904212ffe5ff82dd05be30525ffcc1705ce309a5efcbdf01fd2fae760827297bf0fcc362864097a316942184bc189ba14225dbc4db075d2e9627383b09733054421c4395896e01341ca4b8989723f025bfc4b709952dd618c82cc8ae315c42ec4b71807a077a33ec035005e3032338c25302ae0dba156c1fd055a19f43384af1803a0292575c21503b52b96587821d16f22bac5a08ae505b62bc2572cb41095200f45788ae501ae199433586c50c8e03fc1ff840717122dc45c74aeb895200f45758a2515c92dc62228b6496af185c1be8b09969e163a575cb0915d60b9c5ab4b67803a0282584c2dd05b62c225b2c0db0a920fca5aed03b0ded2b9657282d4969f1a8c3904683856e1a0c3304b3f82be3d42589c41907e51bb619a83048c6718cc357421d8dda08745874a2d8c46190210ec37906f6087416482cb09120074130853f145a2c4c5bc838105aa071c59984d3153a2e5439184b91d6508761788b59169e28b459f8b1320522de45788b8915962d1459980d90a8200ec16982d5043a09a4143901f06f626740f089d6969f2d3c5cf4a2d969e28b45cf4b4f86f20dec2a782f9059528b65168b98968b09d48114a2d945a2b2a59fc37906f60bdc7da4a2da0e2405c1788b3316b209ec16a828706f62e542c6902514592c8e095893896272c4c2528b7896271bb45898b9f09360de41bd854f05960be45914b13855e2c4c5a282f917811bb60ea8bb70dd92cf600a80a09663003c00e809e8ddb1bb45ca4ae5842a0772376c2d506f20dec10d8b79007a2b947da82d30dd92cae02f8b2b03f92cbe2c6856495cb2de4572803d06f20dec5d282d305920b2c00e848904c22ba41c686af0cda1a92572cb79174a2de401e82d5097240a41bc837b05a60b9c16482cb01a6007429f84890a9e09845728b3d17d61a941c082d5038e1994362866307e6134c26a841717fe40bc5ef4b2b853a1322576c05f1e461322562c4b709912aa624482608ceb04ac8399064896700c483a4405850a09f426e826085ab2cac16a906d172a19d41318aa90966084c11e81e116ba2a645b19055070212dc59f81cb158a101426686630a8615245ba83ff16cd10165b18a99009a072c5ae803107022cbc5ba8b3100c6188c06d8b67080a035c5764b3196c618941ca83cf1d6a072c1bc82611e760ebc598866316ca01b478d82b30c452cbe5b18a99009a18940e58b5d00620e042a18b2f15da198c79d81cb15322d8c0268b5d00620e04031862301b610045b34ac5806218d437d8ac504f62dc2597c54303960e0406b838d0d4e1894331862300c63cea259caa9039e0dec7a7903d09662a648378b4f157912ce5bc837b0416120410480150966120c00b8047207a073c7a78aa920da00c45978b4f201215245e88b6316fe2d9a5e8c37b0416120410480150966120c00b804720de2f445f58b7f969617fc0d08395079e0ebc5bf500983960e041bd820b0902082400a84b3008e0e3435386250cc63cec8378b9e9e770de41308b6316620e5426a83cf075e2d925a7cb4f06f60d6c2ae8306969f0bf45ac4b4b8c4a2d26353838c8d6b18b435a4b2f80620e041bc837b04161204104801504c212cc2418017008e40f483685ff03422d2459781c9071a1a9c3128395072e0f3c1d78b4b09aa01b4331862307d62d3c5bfc3fb07fa10da554c37b067a19d40f090088ceb2e548368b79155208f45ac867515522a74018821316fe0134832805f05420d448104ac596c62b14026905e95530dec104800b1551227e44f829913a933b6825870095530dec79d820a8ceb18ec3819073005200c401d8aa9151619d454c907b20c608dc676507b895e0c0431e5079899a14225b8cb7116c612dc82050778902143283ac05f20e718ec357838ca0670de41bd825b20660962838c2770d0141be0e7837b047a0bfc7a7506d972a126c5bc42d585aa2ede5db849d09362c4a5dbcbb709522c8a16ac2d517294126344863e9547))) (q (q (ReplayFast.packedGroup 6 0x3ada6c2c3b71b0941c62c085929e673ccc6b983bb1ae13cce1db83c11b05278606c862293333ccc238498d829e0dca383c4ef13311ba63748997052e2782374c2a90536263229bc6e90e0e14da833c351126541964e78351122122b6456829913c1418e2b183491c01415e50c90458536278a667cccf076e332a821d0431ae20efc64f5043878a0edc6504f9b9f3638ca820c073014140fe18c903da0320b327f1c29b12b93a061ee852c9ceb064c0cf80d099ef39d474083b919ed3eae1ba8fcb02ae02927cdccd50772390a7c5c03100962fc4583805e9edb07040be4f4b932e13d44e84f3b87aa3be2787c54301ae0ada76ec1c101a119d606b86749657012c35386af0d523ac431d862916553b567d48ed097d70dc41b9807b04b917860e785e08e630e043984035806a2faa591c49b164503f617280fc858f123c1634b2f89322cba768c4971e753b0625090448f0f06cc3c34b3b893a2cea744c49b1ea537ce1bc8ed49bdb02d47c54d4182923db2236c45f08d92fde0918bf697cb00bc5f24b89844e2e2233ec03d0cf91ce60d987388e470e043914709838a1c2269cc61d1d110c0607983009a270a4414b87ba9a2300440098f3484533f8c114823718650c562c083149803054421a4bfd8c0217ec2ad8f3482ff06740ca817e97ef08041984bf5846a3f8a5f0c1c1017206aa5edc4b903f92f3e5e782dd05b634e25e7cd1105ce37b25ddcbbb1be60b9c6894bbb85ba0b6c6a04b7385e606025adc469017606aa593c1b702611e1e2208f5a8f0b1e143c38492964306c40dd81b710b52c4e58983c1076e38fa589ce2f077638aa294c52909252b26039825e9567119c7d54a9b8366059a544c1b11efd1f8e30a8fd8873b0e0c3128663073a0e5233ac5430569132e30a81b91f36104a22ec0d91625106e2a78576882300e476081dc872f2df41cb841104762a82208c397083615942088aa088370e5c37f849b00760e34357866d16422c42208c0311706126c33a439796b60e5c109822d16220bfc1ae4397872e00f454d849b071a1abc336841117762a22208c397007a126c5c1838d0d5e19b45a486a90c5213240ed804d054a12ca1cbca9b1706126c596839715862b242b282ff047a00ec544838d0d4e1abc35486250c7618a45b9439796b62e0c5a4849b0fc600cc1c686a90c52132c26486130d5e18ec35386c50c4a2c9c06c855d08ba2acc549804d072a41941cb84b30a2e049c09484111fb202ac38b87210cb61bcc20d854707e52ace5c1849b0fc600cc1c686a90c521abc31d86a70c4a2a6c59682ff047a2dcc20383c315652dce5a484cb0992184c079855d0336068c0269065072e04a47ec871f080e1bac0bf847112aa03e44d84b2787fe2e32590c2e103b92a6e37f8be116e62a6c5e78b21045a2c9a590cb7317b62fd42038b2097eb119c81783b516352f6e54d8b7317c208b45e7c03b1706126c1c686af0cda119c5fb902f09562f6c5e7854f0aee17545fa81db207a2a825fbcb83093600ec1c686af0cda2c9c0ed903d15752fd658d83b516412f8637f82d316e6126c01d838d0d5e19b45f08bdb83ba2c425b9ca9b16e626e45ce4b7397062cb42b2803b09360e34357863b16e61aa43148b4904260784264852f0ae6142c5ce4b7380822f6c25781f5202e084c55d905716e52f6e25782ff17e92a6e5968a9b17b612bc17f804117eb08f40fa4bdb88162bcc01d849b071a1aa43148bdb17c308b45884bdb969241025e7cb4305b62c4254dcbcf046e08e454d4bcf89362d24205904315e52f261ca8bb58d6219aa5b6c02d20ad2d567878f1a96a3419c1f14b49896e2e0a59dc23303b92ce601d838d0d4e19fc06b82b5062e24e2592d00703b9190e31b864292bf27b44f7844112bd2c1e75886349607122423d850c95ff15945884a7f89ba09e453ec07304b91bfe2058af28acb0c0457944c78aca1bfc263430188120c02505c1c9092e40fa180c5fd0bea0c042ee8a0b060229f42058ba3172616ec5ce4a7d860202cc30185f50a7a29f453f8b9294fb119c8428a7c94ff29fc29a8b9c95f70d1c56ec13115833b741be4a7f887a2a0a505caff06022c1c3f18ac108ce11a478083bb15f50c063f18af3095a02cc2fe85f514160e1453f8add16062c9480b89b904f60c0417b82fd0426176c5fb8b5116da142c28684990a86163429784cd0de2131a53fca0b14970ed45be4a0ba04a2e1a503c43d14fd1f8e59c90250fc6281c1e28af6940f1f8c2048a068fc702cc3f1849b177d1f8e0598b39160e1f8c593908717d2420c59d8a4b08ce11a41d584cd08f22efc01b8b49070e0724505866304c615247e48b5495f30a1c1564a4b896e2f3a507c01d0221282e1c38eb50cc6292c2a4854106be2d5417d8c008e53012c39447e3967240940598bbb0cce18a4116849d16721f8c57c9041160d1f8e30185f50a7a02cc20487e2940f0f141e38bb48fc7420c0ea808305022eec332826d006a07142338469210e0eb40318bf50a6a282c5078a070fc60f1c5f08bdb17912fd65fa83c3177d2fe60718110977700d424e826d045a076a59ccb3908122eea5f8c4b90096089c0fe4be5893a3b425ddcafb07722bda57cc4b715f12ce659c83c317752f7636183d297b70fa41c7862297770ef45d64b7185fa3e1259fc0e3059d2ce65ed83b91769) (ReplayFast.packedGroup 6 0x28143008355057a446c5fe819d14120f941fa8f290826283450086d1088a1b646a04beb8a4e28140db80f906fa1a8432b86c30fb204e409f8a0d0fbb114c77747d982ce058c1de8f888d0717ec2f985da8b3311642ee42ed88963d6a0fdc44b1a7104ee6bd90c90a22452450987db0fbe265450b85230a4e185c1a881b71e6a2814232813b03f644f4500837d0d3640042bf8a0883f7285c4f78fcd0d3e1c6c87483510c2e3f64504413b88ca14fc0db83510c2e285c4ef87d90fba17ec288896306fa1a7c350869b0d121c6c33c82ed05a62fac4fb81190b023ffc18a903b20021bcc0fd813b0b321a0c2b0858e97d702d42fd85110c020d5415e911b065a044c0ce81f920760a3c09e824b06ee2802176c61706a206dc50b896306fa1a8432b869f0d0a27bc87480f905da0abc8a58beb1401452e2278f38a2930d448a08d7b07c2286c8a3c4491a714516197832d0246083289ec14f2279450e0ab825ca26f183c07c91369e9f158c7a74b0986a23f342b18b08a28343dc89f90f921dd44fe48b885e9fa311647e8495d853225727c9c6151f2544f629185fb06e60dd40e982c104ba008479a512b8c1644aa822c211048d35ee8228d7aa27703cc0b2512b836644aa89cc48b0a59411682290f9210944de226912ca26b00fc08849db8536276a899c14f05720dca898c1cf03a60cb2897c4e114f944b60d68f5b0dce1b94326865321834304098512b889a158c889d1131eb544a636c85eca24f00bc76c8be4a24b0a6c4ea452b89ae1422294c52b0a512b760db8adca2470bfc2ec509d823206e419c909c95bb03e456e51218bf617cc2ec49fb86a227ea2acc1d3071615642494f939f261a3a3bac7730eea124a3f3c7e50fce124a88fc7db0fbe124a88ec1730149446e15e832e9fa315a42ed4d0183723d5c68086e68bcb0b141b945958ab2103a1c7c1b91eae1b9c369864d0afe046c20a8fd102620e3c016805e8b2316542f28590a23315fc2c9422997ea08a287bd0f7115d43be87788aaa22b183c88a5117818206aa88ac44908d5444e37386e50e361c142c791118bce3aaa887c07704b91afe6a086bf1bd928be5218a49144e42cc517510d83720464551510b86a23c427d2cfa50b8543ae38d87050ac643aa14fc29f0522241a884c29f0522269a10ac22d042a310a883c60b1f9a158c39a50fd86a20d2448c441181b210424cac995052e277a864d0fd07c243227a7c60b089206e476285e71e9d354e22481b91aa5441611c821f0456352287ed0fd220a440c4555105a1fa44140dc91090522441c45f5109837222bc883c3511ded4416880885ea2070a4445d51018522218287fc61d036e11247748fcca1fb0a8448b90f721f243ba87dc6f1158943e61a8909ea1ef0a644f150f582a2115421b50f19eae1bbc35190f0a1e7115c7a650f1837a0df248bc299122d43be14c89dea0d341a42c74f578c2a11c2551cf571e7922165518885053e0a5c44e488595462214148888695470a9c1508aa2a1db0ae44465071886e407e1fe84389aa73e9480f4d018232193438d8135047241c261bc1b9036a22525ddcbbb1a02354c6c74189831230da875c5bf0bce163a6a9c2df05ce354a874c9ef0ac6285a873c2b90615297e1a8833f14bd3b4e7698134a1cb113469c50e386aa0c32870c3550481437e079840ea1bb0ae4794463782320c52313c05f0c6e189a86dc2af0629436630a868f83721a3a682c61908e134065dd8d04979f2f3c68050d7922e0a6c48f50d585460a444944c27984e2b12869c04d21a33c8c56250cf8d6e0492866c3670355432e2c083430b254326287847908ee3a02863c5750961431619a9094958318747aa4133836e03e45608132a18703ac0d547358e6a1a7274fce9f198e32fc1db8cc093c3278433250858536277a7dfc351122d3bf60178be5009a3b6275fc1351d7e163a613c6fb1d62309a67ac26f04ca373a456c5fb0be61772287d0b5210a22b2065c50f0195309e25e8c2698ab39fc67a83b91ce1308e0d88f1097ff1b6434e46e9827e3d747de4571a17a1ba20c4c1d517fe308c16d8c5482d705ac0c4816c831700e40ed41378bf617cc2b84133826e062c09941af835e113439c8efd0dce1b94064864d0ca63efa860c18d02cd3bf622687391dfa05b2432d0c12186218c19d8864a1870d0c1a588c2a1832364468833910d942d615190b49b03360463082211871360611c821f1b4134066c08d0105be354285fc0750141361e6bb8ca70772361a85ec2a321793cce7998d871aee0ed46c550bd853e0a444d250bb984a0884619466f89722fc433784c8986f2ffc61b4fff8c2e06dc7ff50b9a12a294a85bc291147d42ce0dc90b2a16b0a8414888bca167160408c861508e21b9c858c64d0d121c6c18a813105be163a857c63500bd42b630585630b1d42ae22c85d6a153160408c890aa14f18540dc84709dc3166c37946b18ce61ac47704d7b8536245a6b7cd6f076e35ea852c04d09653ffe18b8fff06f9246e1a0891aa14700b461650a1815e1c3284fc1b71ded427607c8ff4a1370aac42f5099826206340b150978972132284ac1bf1ded424e07182cc9dd706940684d399eb23bac69c4ef78c3a3bdc69c4f239e46017a846c0f91ff1421e26589ea964f04645934f6181f206b47b0508585360aac44e43d587aa)) (q (ReplayFast.packedGroup 6 0x11c28e3c1f3027643148e0913d21294676816917a8043078c010919ca38b17ec2f9827b0bb1470e2818492a383078412451bf8e0a16f28a3d147118146961558299234a25b28d6c2ab23591a3e30a8f730d1d46c62248ee8a33b14040f290b1a2de3cd277ac8f9233a06fc30e8ee91e2129868d887688d8307cc8e091bf11a207cc09d86c11d1a43fc524850114c12b760dc8f3d21622a8a4b7c29912dd1b060dc91bf11a207cc09d85fb0be622fc56e8e8d0a4e187447090ff11f2140477a85dd11d610ec6f686c11eb52b760f98881237e234407c808303e644f430e8adca37f07cc8df91c1a34e21b28dfc13b03c2092419a909e8197032c7ad4a49853229228dec6ef23771a8c1be51b9869621aa777c6151ddd46de5989134a36b0a6c43a51b386a20a641a48924a27b44f41a3834910d944f6468835110c542662fd8601057244f41b948d7a132235a81cd1b306a240e28d9c86d067e23628d8c29910050086010809ea35f0a643bc509d8c3242723b2c29b0ec946b614c8a2aa1330a6c45a48cf919e22ca80dc2ab2035233e14d88ce91ef06b407c90989183230414d88f6a0a30744828898d0925469607c8add95ba06348ad519f916a42cc45948e5947222e647288b891df467c4774a39853228e28cfc2ab234928e61558a3891df467c47748e5853623928d5c299124d46a614c8a40a34f0a6449551a5853228fa746d1a51d1a0a6452251a59d1a23d28d1c94b12560a74436486b90d60aac14d8860a343265443f486b90d60a64494519f853622ea8b2c011003e027a162c3590c02461c75782c522c940b6005902ca33b23c447c844d1101466e0c1840902f94666081817ca32f02d4147477d86821df28c4c33f104133ae1da83c319d543860f090e0855b01441564fa5889a3e928afc2b90ce145662558504a25b078414251039bfe14d46fe412d825a1a6a861c61b06f9297e03d9186940f281c52f42e98c2e0df20f9c1f30a720ba252fc9851509281e4c28a0685d307cc26b813b0bf618041ee87df227214b425f910304860cd48c481d503c209dc73a8eeb06ea45941578b3f1eda0ba452f41f3a2be0f8409d83dd227244b4881824903e614b427090c294bf297c30b9158a1870a0c06680cf2185297e84a8a5ea3030c64121516d877234d28b0c29b148545567588b88a25b0f841ee91390fbe457c09d860106b245840e681e3047a46248bf8eeb22ca460414148ff889644b2174c61b11fe0df477b869f22aa45b48ae868501f20ba28c0ca572302461a530c5fb0be629842ec516187c20f7409d86050bf6180c2f99160a2bf0f8409d86050bf6180c2f981e104863cac09d83dd22bd46562a782cc91ff0a6c0db81b111fd464e05c8056a313078406680cf231145f625b8ed0a2eb45d48be5177809a3b6e0178eda94bf45548b68a7322ce260a49bca5f22ee0d0449b41d7805e3b640eb519180aa45228c7c34b2255296e7ff8a5aa31b2fdc7f050c38126026430286030c0207348c4918b125e2fdc75790c3065d462e6fc8dff076e37d28c4c1cd0126026430286030c020d6411e917f1d5e0ccc861d0c31ec9461e2708260a30b3b045f251838382026c0685181803a0b3a896c61922593bae0ca8eeaa2ff02e40918056a2fb23441a39177a2ee252a00cc019002a002c1008eaf00ad45ee0f0824304920d548a451799c02345416f8dd4a2ef0a6c495517586a20d248b9c933053624928b8c6170cb945be2fd85f30ad217628b6c9450536249a8b5cbf7058d45a64978e931f5b2fdc7d64e939d2623441a8877aa2cf046c56e516586b208f4199516383ca12c27b7c1d1039a0a020b6cf6f02d945861218f2b22bf14b4270827ea2bb260c14d896a9b2f365c1438db8a2b706c44ca8f6f02c529665388a750886296289cc4852271452630285fb0c0617cc8a45159a12a2a028abc4df075d4556529915385362882822d103208945462a78f1894c3101c2ee4a5994e2299c52c8a610c2e160436c514f8c0a180c8a6c07100de06aa88ec0712239452e03d81aaa2933cac1085103897e091a85bc16f014904ee09d90b72206435289ec19d065d42de09d8291216d430620383fd17f942de86090c9220644f44b6852b216e45062fd85f30b3142de88190c1148a04ec52381b722161a8437590b70c1611247ad513da182440c522813b216e44a61a881faa2070f8409d910322030a8488047278e4e170a881c13b054204ec8898351213e440a889c291054222fa874c5630c2a444a395c441027e1caa860c2a3027542c6372818d0ca60592848d0c90a5540ee6dc82691bfd3aa61348d4a99e73aa4679446f889611ba4c6c2c113193f4608c858121613bbe7ab857f212135ee21d840e97d7074c1994a019f9a37b436186a0932b06c41be495d8baa1432439c3491a711f7e24184890a59197607c865c8db311946a0859f225119760d6865d06f91b464ae88728cbb1a7c350864d0cae430209dcd7b228204ec1f0891e827745046bd813b07c2286220fc34711a104ee6bd90c90bf617cc09d90f91426277c3ed87df132a3cd420f8fd112c5107e2938a05016a1f6c3ef8f35036e0d4430b85fb0be62fac4f7856b0da227dc08c85db0a4e281423287df0fb610ec2298a0d027e0e6c32e863f0db21a2420f831507ca0abc5fe46d18fb61f7c79a856b0a4e) (ReplayFast.packedGroup 6 0x28c409e808922b522e68e68d10916f23dc4b788d1068e112c04480f915b921f63ec80c5027604b4280801b1ede17ec2f983090bba10ec43e88b922de3cd445b834b22e122e609d801b018a04b428083091ede149429181f314c2235a43ec13b00360314280912d1ede2344432cd1110ca0b143478f930532287a3ecc0c5027604b4280801b225a149c0f9913d036e22e446188dd0fb243e443e47d981f2185c4ca90f90d4222ec46f88db0cae1b0c09e87d891bb43e446648c3825a04ec062850103e6006c896913d1172230c2f985fb0bba10ec46e88730ec52376096813b018a140400d88d986123dbc85848d7a2de124a461c13b03e6006c0628501225a3dbc466875b058a1a3c7c988c2917323dc0fd8880916f0a643cf486585321fb23abc29912491cd622787348dd32d3c856468f818a1494291801b027618041428283058a078c0f282531f590b1606285250a46006c09d82850506078c0f28253058a124a2bac1d1039a09f2184c1e509fe0a120d7ca4911f104b60f9812d061206bc51491a883ff01440ff41af83e604b418491cd11a2469c4b78a4901f20d1c0d74309a27a0c2447888690c2e233443e916711c50c2689e81bf0612216c4378f110d421bac39c4309a1f23bd2144c44f0dd10a0614c8a42825b031409d81e1003614e414240c58036031409685fb0be611642ed840b030904b60f9886b025a3a3447782ab148e0a0480d91751e9d0a060f9813b003623bc14081e104fa44b426b8261002a45ec09d4281827603140f081f310d63a342fd913311ad04b60f988ef018a04b40f98281227a21ac00d81b90be63a3430b85fb08b206142ed80f30aba41ac45c428183e604ec43587571d1a006c0f0912d04fa074409682890d821a3c477412d83e621ac746812d11dd06d60868184826711ec878412d86a2451a062c1b503e621ac746812d0276006c4328757018a0c2480d834b0c2e0a644b68133019246920dac2ab025903160f9886b025a3a3443280c520360aac523860b06960a644b69167147103160f98e8d003604ec1558a4706aa42640da87570c020d4414c896d14663c4434d86911fde0a0415780f3065e23940898463018904b60f9875710ca006c09d812d061215d443f81f31d1a21ac30b913d119e459c45c457583e62194435812d0276006c3ab8309227a46d446780f911fe23ba184c60103c20d5414291310513135c28190e0825b07cc4358e8d10ca230409688cf11b221fc8c788ee825b07cc0db8e8d0c2e0d5484c812d10fe22f446e83511e223f14144412d83e63a348da835103e604ec1aa909903c23a3400d860102590a2609e859d0a2218047f78f7d055e0a2419788e50226118c2bf890a850318041aa913103c23fbc7be82af04960cb41848281040615d42b684d7092504b645b859d036e185c788812d0d3e1a6c34e824b0c9a1a4438282811fde13ac15785bf065e15740898f99061123ae3488f9691b313bc14d9107089e21d2393c7271ef904b614d8f11116e04b443a4865827623ac0f0892f03e623bc0f9886b11b2219409d88eb03c207cc36090b3203523660f98e8c90cb07cc47781f3027623ac0f0886511b2185443581bf0d82233c8cf8fd10d3e0a6c8d048d9827623ac0f081f311a2468c47a88f111b2427444048eb83e6238674688ef10d6235e34786c1a35a235a33dc2991259166646888e1117e23e450088ea80371b040f9801b004346ac434401b8276471c00d8501004217cc2fd8599003707cc360813b0042006c2fd91c70a4e148c77c88f70cf61b64514cd110532290c8e88a368db322ec46f88f3119a3f3435086c31bda43d4474467b86aa4702147c76305321fea00dc1f30d8204ec01088f7238e148c2938ef902be14bc10985fb0a220a3c0fc91492322014c8e5801b04f209ec2808fcb2392092430b82d3066a1b640da867b0b02046418b868d0d0e1b543278717026a04c42c9858f14b2016c24c841508262b1476486490e051b6630b88df11e6235447486d911b5006e010914100350a3e121824703c20d6200dc1f3238e149c09d80210d8223dc2918ef90a4a17ec288828f0cf60d0c514835923924114482824703ca09d400d801700a607e48c88fcb0592472c18b868d0d0e1b5438b861716422962688c29914412c862098fd907ca15745fe4a298bf607848bd827f0036431c828468b815602a451a467b853228a2147c8bb11be235481c80b5051e0d6412381f91ffd0a3e0f0824304fe07e41258317051e19ec34548f7a35223c20b6c07304fd008609d91c702da14048e981f322ca00848e481c323ae453c688809e82db1b0447b91d3010606ec14c8a21124e25ac0b68a428db3160422186d891ef07cc09d919d227a1b0404191d510d221f44668b2105d21a7c350864d0cae23da8ebc249063e090a8eac1f30d8223c2822c359208905b67e680f9089e05b28e9c13b03e646728e8c5630c1606ec1a48f11169e3f62888d111215947261ac8248a34b0d2c30b91a4a1c307841aa90e10406124c15e91c8a39f1c5c8564a478532291a8e3c1f30d8223ba878c4d70a093d5e0de8f568d8304ec8e390f10d8209240f091cda3663bda8e5c6050bf6180c0a8843702f206aa77bc1bd1ded43c636091c7066a43c2688c5fb1e5e45bc2b78d10a1e306f430a90f0a39315b41824471837e)))) (q (q (ReplayFast.packedGroup 6 0x724032862286730ce43604995838e265276cc0c914712c962538b2511b13b3630883491e221a7c875869c867715041f942c586760ac42c0859d239e1a1c34882c49d2311340d98ec49d0306cc779415582b2055273ecf5d0b8139962e08f7505d10e9e2d48493074e10da70ec15b0b620dca6c7c19502f905560aa80269a9f3ddc1be4d4982b63da22d4c5a90b5a124a69fc031191312946444d3580fa0ec2687c4ef1779340626c84db0861336e2408508965f0b945974cc984c6028a64cc31f0249299e232846308be299a644c38d1d9a31762a0846108c60fb21c8c46508c60e42621c46108c603641f745498c4a403a128c04d072505063368be480d73ad403582510282188a15ac549056930ce13b865495d712a45754c259a0a3e8420a4c1d8c323d6a5eec4f91ecd2d9e03f8ba4969f003c5b34b3b8022007c0504b219d220842578caf105ce0b746874af199fe0b7c6a74add9f0e0b2a551cd3f1a6a0ed469e45558aaa15443034a9b9d722b122a6c54d0a96181a530c1e10619297e27d91c2934b322416f8c98912f297c4d28299112d233e80d88ce94bf0aac14d888694b3065c0cf809b1eda46640848ff09493184482a8fcc948f138c1d54a3f88b2177a2f7c5fb0bde14f21cbc43b08d904061cb80b281f7040400080fa9473013429a8497047243420c7c18f07a525364a6829b12ad28de06c80d71bd128ae03f90471fbe009a512ca771506111c4c148b9946a22e2493c4e1124d246e254891a90b713ac42d4a1f85f245424fdc2f7209518de1a18636936f00bc59d498d8b5626324a3c5a521e5230e26f8f3a873b12dc1ce487d8baa0c3238ac07d085e057225fc9fb1939029e25680a683e70f840f94223869e251a0f9c5fb0be6230c0f98a1f10fa289411189b703d63bac38a84bf145628d614b82a9147d28ae14b82a90c3a29145158d01125112fe0f98715097e0aa484a884e936f289411183dd1dd6135c0f9860105e226da512c4d710fa0f74493821490fb17cc2fd887d118715cc2ec44bf8c0212fa43ec1f3143e21f40f58a2504463bac38a857311851c56300833d0e2a12fe88d8331097e3c9a461c5fb0be6176c21d88c2944b21f411181f3144a0bc426b8eeb07ba18044dbc35b124e0cca43eca1f04460a142b9887d03e6088c3008eeb09ae0f744938331067a17ec2f9830d0bb603cc21d89b71466443445c4a3392220a6c48349b7933a0a6c4db4a3185723cda29bc6190a6e3d6a43eca1f04460a1426b83dd124e17ec2f9887d05ea176c21d8335118707cc461487d84463bac0f9860110f928be24e8a29809a0772512c5fb0be6448a50fc1f30ae128060dc8aa293f735841dc8d6493333d045db499580a2336a4b7c1d1039a09fa111c3e1044524d662c83b718b924b614388f6844715cc1114215a20a085485d422384464482493c4bf0a59088e2b99091044612fc26b8e808fb32b84254803d1449086610c835a844b12946c742238fb217ec2f985db238a024c04c81f308120c34185835b03a60aec7578f651fe2015a10dc30d04330c6418542178432085c6198c25044a30a210bc21b0462085c621421b8436318210cc2190476088c1178d48843308646a182271ab9086611982191b41246e250849b1b19242e24e84a3095239c2481c4bf0419086e10d8c3891ff00c43b848f7844e3e2a47ac5430acd23760078af091b315042b348d783663dc2461cd391173272414d89a2916f01c4052487d86660d6a09bc5fb0be6176409b856b1e6907760178ed903b9219e01d877090cb00e460e485b89423c223ecc3dd22711df60e681e7004d1d5e4fd891b12411ba6008801f014919ee374867a8e6b04fc2208a9a8e4b07840f485088dd30d443be46d988120c32347cf3722863ca2345c1bf036e06c448142ad897a0ab233dd1890f1d175e39a89948b331ba4788441b8c2a26643f14363919a234c87288768613181430184e104c2297c03b81aa858b0c540c68362835f0aac523412d88a6175a062c9351cfa1c941e383c31cc9006e0628539025a450409d801b225a07cc0d782c50cf6469c30591b3053206ec17491b1124d0b16437913d10d221b43058449037e3ba417441af8276006c8968309035e106c68882810c2e031416285270a22158c34582991f9a28c451a86a10d3a167436187051d5616fc1dd83d2883704ec00d912d061206bc1a88ef6835f07cc0d74309827604b400d912d018a149c0f9913d061217ec288909511e622ec46f86d91f9a02d41cc8bdd0d410c2684f88cc858b04ec096801b225a3dbc06285270a4a148c0f985fb0c02053c7e5825306e60c241428eb70ab2106c0f18b990b321a3c33d91a7235e1d5c2b182c522d2332470e83bf1c4d1a3e437913d10ce21a443688630ac6417a2ccc13b03e6006c8968599035e1f641a5813b003603140968309225a053c2fd837308363dbc0f982990d1e418c16290f9051d1a3e09d801b225a3dbc51788070d1d1f6609d801b225a3dbc43241af91ee06bc87f88d08b3307cc0628527027604b400d912d0bf63f2c75b85230a4a0c240a783730ab22e642cc90f90db104b609d801b025a0314280912d03e61f6442d91af0a02236242dd13d10d207ec42d47d9818a04ec096850103e6006c89687d910fa22dc45c88c3053243e44b548c381f20d2c14c861721f2) (q (ReplayFast.packedGroup 6 0xc00381c703961d143a1811b21163fec7ed80ff0c82191431286ab072a1c8c1cd8de71b660c6470240d58c1e06e47ad86e70e36163c2b0855f0b261b8c36b86d306fe04bc2f484b5022a3f6c098802d028a104c41e8421083a03541d081659dae03fa0a2c02d096a036476486410c4a1b1433183f10a360e547fd411586fe063408d8115107a108479683f1074211d2097c60f03723d6c373871b0b1e1b8c36986eb08be04bc0fe8145026a046c0b241fd8372183c7ad86e308be422c0b2cee1107904be209812f1079051601686eb01b23b2432086c5067604be2cd86f6816b06e4307837f07161cf488587ad02363f6c09880f3005a103c21d8f5b0dce1b8c369871b0d7a3fec20981450b1e164c25b804d01b2158476486410c4a1b1433186230e160cec1d280af0a360f4a058c67b0372183c1c580b5081e10ec7ad86e70e3602c484c81350236206a05ac0f3021a04c408c87a6816306e4307845f05a60dfc1c586890162051405a81190b0218dc86583170262163c0e580d70932089c25c804b01e600b4764840f0c8210ec758867f0cc63d6c5ed812f0dc6147480040b58c1e02c40a286d303720b4c1bf838b0f4e1d04086840f08763d6c37286b9016a036401680ff0c82191432386c50d561c4c1f88ffb0fc6446425b8e890ac23f7c1ce83c8828b15142af858e816b422c40d40b18d121b4c0dc82d3082602c40988119103502c60dc860f08be0e2c079802d081e10ec7ad86e30dde02c406a80ff0c8219fc05a883d0292206c097c5810c6e0adc2c740b586fe0e241c58d4908aa1ea439e87a7028a422418b40b18dae10ec01683890716108441e8d4908aa1ea488587a72002164c31b865b062e0a3425a80d70092089c0fe80ff0c8e19ca056c4410f2621640dc8615015a10ec7ad86e70dc61934369871b016a1ee422a884b01621ee40868fb30c2a0b4c0a48831108a104c097882505720c1c19a83551fb6446411c87ca825f3ecc30a81b90686426486587ab026200b424c86ca816b0e241c580b5027e04f44258d49106102d63c981b910b21854056843b1eb61b8c058c7931f6606e422f88070c6202a405a876a815b1e4c7d988590c2a06e43a4844108be0dfc1c5840f01e604343dc82ed0dce1b9432686d30ca63fac2e08165107604c409783530056201c422872b082602b405480b107d2189a7d9c11b108920ee7f583890716212c7d98431033e165c2fd83d9108a20ec8a788069fd704e409f8fb31095170622587b88883110442c87930aba1702176c61503720bb22e0c61503720d442e087ab8fc621122e0d1bb0e4111062e084070aba0e241c587ab086211040df8f590dca1bbc38286a322963c447f583510f111eae2ae85970f563ecc2208e90a2a30d442c7510b8afe1eb23d5c5fb0b2e183c22f83890272067c1ec910b089a1dbc3db879f0f5a1eac0dc914f823615fc5ae510b8b2e15747484b5d8a3e2d722e0c55d080e11247ac90430c1e1b9437787050d4617040dc910b22973fac42445c1a0861e242cd85c0a28f46bc3a6514386a20ba2835d06b10793b168df86e49d233a4476281b90edd1dae3b583dd107545063fd829b109d44e614e875ea24702ec1ec511b8a321fea88bc3b91c891c461cd871082cf06c409f81669fd7166c30885c09017068c30344d1829e0dba251c1c5094613447f581de8fdb214c22188468eb71fb405480b50eb60f744054f8b85720cb419585f91f1515262a486a6a21b12a40ed51058a32200a0ffc4bd03fd43d62fc85d8a1c310f435f50d188a64382220d0d108821ee27e8cfd11f8943ce0af845aa1d7046c41f444190a6110442550e187120e2c5e850d1a1a2111c2268846a1a31ec421f87aea19f02247bf50cd821a103a85dc2b9060942c60ce81950301410e0a88fb29b0f410c6c3509f8ba617343034d378532268a5ebc3c307722f5a578caf11a6d26ce4d9829b1335427626b84d90c0d426608c83431fb51ef687288708ea31d4414c87bca0c7453488b505f91120a644cd4a9188ee2a42827c4a9209d417619290cc923711e482e487f90fe0a644b6490b9216246c6bb84971ae9093e12e825909ca0dca002c269050e134c5ed8005049d0ce619c886aa0b7109422d48bd85520a5c15388bc92530a5c49442b78a860ada1a0c341111505b60b68284a0b309d453e50558a0209fa828c4a920b1412e2ea9026a09317548ac4ed382363b4c7fd4d379a6e35e2822c2550b5e0dda76cc02b1db1109e2718427076140e603c83d70759406e2138a469fbf127c2a0905b11b13f4616e82e71a193f1669782db1bc923ae08c90490c6d19462278f5f1efe13ac32888eb04fd3bf61198efc9f832d1457242b1856237527d6cf8705a13ea623d85049f43176c7cfc4ab0a113e6625682489f2f07040c04b07809a087c25e805f160e3f025efc47317bd196e08c865a9f1706741b94423887a0e6c2114f7d8b0a0cc419982bd06b9108e7ad8f9f08453dde7d487229eeb012c7b8c49b09650ad612c80772295036e06d82b49ed3136c1d84f67a19e06aa7aec48d08fe14326f5cf3b1edd34de0ea8af11bd60b6c69b4f4f895212747044f418942126c2528e86844b126c112494b869a252a79dc48d08fe1412793c2bb06553bde79a853c9deb0de41bd82f3059121a60db81bb10d13bce13b80a69dd3) (ReplayFast.packedGroup 6 0x17a41e9408da1a220f41c483db106610f41cd8e771cc231f40588e7a809f001c41f401388b2103a003c00321a20e2404680ad000e1dec3c4876f00261af48a381f3016a448c3c14013800643443c486e30f1618543c34007815a000c868838b023603f42b980070f5e06b4009864b0dc6013c20780f30151013e868843b08da211a009c00321a202b400387af035a03f408d84630d0e1b3c0098631027204f441390dd1e52207415783430629004e7fd8413000643440038745015a1ebc046857f08c616d44238615214e1bac027883507a21bdc2a383511ff203cc07a8012809f0f7409787f6800f001c1478007000603f42b9811b015a15fc30b81b70f6204fc1ee883708c6123c23e848b090a1fec5ae859722820a44797911e800f000c07e8573023602342bf85b5071618540dc804f0186001c1a88135026203cc207843b08da1b9c369871b08263fec2c7859307ce013424c81430ace1c4c31c8239071d013e07e80ad011a000c0dc86150236013c07983511fe902a61a88130809f06e42b9811b08c60e2c207843b08da013c37386890dc61d3c07b863101521e7a07bc13902921ea479490dd055e18dc3d3404f837215cc1c5840f087611b437386d308260fa41f3861502361cac0dc85730716103c21d846d0dce1b4c7fd85b5028a1cec1a88013809e06e408d857f06fe004c20d8eef01ee12640a190a10acd05160dc846d0dce1b4c7fd804f0b6a02ac1a8841b1dde050e24c86b50e1503f608d80ad011a000c86887a31022204c30a875b0e5502b60468003015a1dec7498003015a1164409811b071618540dc841b1fea157486f40ad88b20e2c2b990cc811b0b4c749808d212a1e2a046c11b069615fc001861722ce06dc30b834b07160df457d869f0d4203cc38d86eb0b1e1574207843b08b23d643d840259d4a0cca009c38b0c2a06e483481310aba193420786e7072d000e0018013102e21643c9834b1f66123c23e85770716185c0db837d15f61a8407986eb081e10ec7ac8852802700940018e9300261e3c3c5808d215a1c7c375860b22561dbc0568789087e11aa058c5490e45004e0098003004a3a4c247847d0aee02c407e87b68027000c0128e93091e11f42bb8611002503f6056884910a210fc69c40b18ac6182c1c58b09002606dc2f3910b1cca02b421d840f01e6110c835402580061dec00188d10e7e0d4440990e5004a1e8c37386eb015a1934369871b1022166c21f880d08be182c1bf857f02361f8c845841322321bdc7ed85610abe0512012cf59087e439440880ad0f45004e01280130716057c32e81111af50236247847d091612142bf878480b30ae41814003800602343d88059108e02b622a904280b3023400187b1021a214c428878b082e02c442787ed01fa1ec43c5805907be20dc1cd80ad022b026c06ace751ed902b6429848f08fa122c2428389223e143427a8e4280b306dc2ae84170fda0d44230885321d61d1c169837f0ec602b408a82a70f8a078418590e3055e207c31b88eb0d1a050c0a3864f0d3204d4098802d00b228b406a41158ec6123c23e848b090a0a8488f40fd86a2166c23081150c16163c38b87190de61c142de84f309da06dc08a858f0e3e1b54875874705a63afc834802d107e0dfc209841507d20f9c25d81648163000c428811510a6182c29780b1087603f208ac57f107d03f62cd846122361bdc07e883707ba1fec14e876281fb1b0c34c839b031e3cb2058c003011a1ec4086884f2236214c428860b0f160e2c821840f108e157441f80b10b3615fc37a871b22a102c6231846110790236001808d10a502b605487fa811b000c30881b1089e057c3c5885106a20df4350869d0cae1c14046818d105102361c4838b1a92116c4238b131f79000e1c4838b088202b4001815f016202346a4845b081e03cc08a91291091023605880ad0006113430781b31eb61b9438286530dc61a440af90e5225220bc2ce8f7f1fde3ce47488733011a03f20c6cf7f0b8613ac74d412f81521d8208ac44d0c1e06cc7ad86e50ca61cd2058c0ad00061104226860f03663d6c372865302be0e241c580b10e9a433c04487811a921e2422d813f2276103a058c0b107ba1e0a058c44d0c1e06cc7ad86e50e0a194c37186d70d7a0e241c587110f1235243c08f7f0b860efc7c48778800702b430784410716000c3b7810d081e10ec22a87890b3602c43c1846b0dc61af405acded0ef102c63c7845f091e11f424584850ef20f743c2874d0afe06f47ad86e30de614641ed878c800702b4220838b00061edc086840f0876115442488430372183c7ad86e30d7a1b9c326859b023602c42f58583104202d441c84230736063a05ac1b908be0f744018769015218c40a4882f05720c1c19a83550f8e3f6a058c60f1eb6166c371845f016220e4379910507b62152058c60f1eb61b8c35e8ded1005000e00180078c9a1b9c8534003837202b4307844105a60dfc1c4838b01620d4405a810d081e10ec22a8f5b0dce1b8c38d86d7000615ec2be857f0e8620f400385910ac204547ed8131005a035432086450c4a198c35583a1071a403472b40d581fe3b240a18420800f15fc3a1857d0af6179c0dc860f1eb61b9438286e30dae0dfc2c585bd092e13b408a86631fb61bec76840038372183c7ad86e70e361b4c1c4859301aa))) (q (q (ReplayFast.packedGroup 6 0x8c0a3828b0a0205242258112851725bc01142898712051a011c0110046099414440238f361f6c248847f091a121c3b991290fcd004600881491a26051c0e681d104fe14042ba808306a6008c45c80118562051c0a481cd03a200443ed827f0a0208fe14d884c80230d4c0a381cd03a200442ba827f0a02020c011411385361eca011c61d02920a6c3d9813d08963a02008c2b106a6117c0e981d1029207340e7879b037e187409e8d931b6e352c145801103221a841be8335047d0046011801102261f3c16d811107410e2e14c875286a70ac40e981d1028e3cdc3e9833783a607440a38f370292073413f8501053620aa18ac26f1b9d051e0a382b1852205220ddd037136d05ae19b82b0828f05ac0a387e906a6124423f848d090e06ec3ba83550fa21f9419a8611039a06dc18a8f108377051c248847f03761f3a0b5c1470ee61f941a8816a828f0d4c0a38904851305240e681cf03a20f420b5c149039e07446cb4147892211fc0b58147102a06ee1c785770292073c0e8838a828f15d40a3809b02be18440b58335039a074413f84eb05120e3c1ce859d0b7e1cbc35181bb1e210e761ce8574871f0dfc0a481cd039e07441f3428982920a643ac41478c2205ac19a81cd0aea020c1c781b105120f2440781470ca220221e4c37f039a074413f8149039e0f241f3c2dd07a3352c1438d448793184427585d6874305240e781d11a120a1c683438f82d61e840a4849108fe073c0e88577071e1ed20b5c33506aa05aa1cec149073a026c14c875c82d707340b588230f22215c0db861705d20c56098869e82d707340e8827f09d615d4308816b03763c4434f869d07421c1418a85be8743074c0e681d10b2e16741b8877f103204c441643158aea05ac18a81bb837606dc3a5809b0ed90c560e981cd0aba0c2c0b58315021a1e9218acf110d3e19340e981cd0aba0c2c079810d164e1db20b5c1cd03a209fc27585750106308c350869d0cae1c1422781d3039a05ac18a80f31fcd0e3e2b1838b9b620a1c6e8437f8292074c0e781d11b6e0a1c6ca43538292344c1a98149052e1d442ba809b0f2d0d4e1bf838b06a605240e681d10c2206c414b857504fe1efc3e1808309d63f921c5c38b02910dfe0a4837f07170a5c3e4437f86a60dfc0e981d106de053c0a387c10f2e18440d8828886ff0a5c0a443539a260522189c5730bbd058e0e681cf0485044e0e981cf02260c4c3e88355065505260b187cd03a20d4c0a48cf5039a07447548d6a86a707340e8833b193a099c6a5433b84ca09b465a414982c611fc246850902c6074c00f848d06761e747ae8b3b0d1e0f7c3f787f90fe20ebc30e81bf128e1fd40a4859f08450cee0b1815f0dd1058e0e681d106761e740d88163100a184413e828901061fd40a386510fdd058e1c48162851307340e8827f04fa13ac041828886771fe419d843b02c6112421e88050fea187c28085a50bb90cee1ce87ef02c607340e883970eaa06ec3fc861d1eb61b94382827f09d614042e1880482c7058c1c7879c82cf393c6b382dd1bbd058e0b3833b0fde0e2c3fe861b03a607340d8813d06a60c2c18280f3066a0df4350865702c50d4e3f5835301f21dda1a9c16706761fbc3f581b10ffa186c1e8837d0d42195c79c844b0ff1059e1c5880506fe1e740b387eb07421a8434d86570d220f243fa81470fde3fbc1f380f305be0d4a1e4c3a10d3a1c14223859b1d5620020b3c80506fe1e740d8838b03a607341e48f110d42195c18580f307ce1fbc0a387f5088e059a1f3c1b1027a058e0b180830ae90f261c581d3039a1bb21bfc38b03a607341e4833506fe0f461a38776879320143fe83c90fd607340e883e909de0e743f7859d0c361a7438285bf0ac620021e4c38b03a60734086830a87171ff41c583c9100a157430d81cd03a20f443ce839d0fde13bc2ce85bf0e5e1a8c1f383e99e2206ec3aa809b04f90f9e0e981cd066a043418143d18ffa0e2c402855d0c3606c41f387f5027e111c2cd83d087cf06c43fe838b100a157430d81470fde04f42ce844f07a339f40418dea8793124423f857687433f343bb439d83a60744268438b871e1e740e981d11e6e1fbc09e87fd0c36073413e80830eee06c41c581630ca61a741be835110010e3e3fe838f072f026c2ba438f85561d521c5c0f90ae61faa1c4c1cd03a241521bfc3050fd50dde16f8d4c86a7074c0e68fc51ad9051e0ad81468677074c0e88f36862b171c2f185c48263160408c864d0d121c6c09886370b1e03cc7f442ed86e60dbc2728a7c856f01d47b1428f809a12f410f8af883fb09a457c418f8a7214ec2a6418d832e067c0c04165897a26520a3c1d303a216c41bb4145917a225a0a1c4a5071904be0268f7081fb07048cd40f79d46330a05ac5f90bb502c67358ce1077a398a056ccf719de399c1df8ce4811b2c4c7218e33076a3932003ceb916fd000e0038803000e000c14c87688007001c4288803000e000c86888490c3a11c437186bd053621541ef8ded1071013e24c866e800f013c0038003091e11f424584850f0a023442090d1107a429c37186bd015a20cc6f687f2815b0f7489c87f28153126c74484b71d650236027848b090a001c23e848f0f0a06e400190d1107a1854046843b08b23d6c3d686e3027e1af41f083db0ebe20cc055839b0846) (ReplayFast.packedGroup 6 0x1634357872317850ece1a7886c860306a409585648353167c55f80b3060216342cf8abf02022e4c1fe8593155e15042c841a38b3e00240808b93016615940d4858d07fa068a0d4c59f174615940d4812b005a02cc10984991e4a2e0a0d4c0b3169215942cf81a903d207841098009157e12645c1838307662a5c0e58543165e131c386852f0a6a198c83c8aba876702cc2cf8abf09322d242b28213055e13542a08b2f0dfa1c3a0d4c10117260ff42cf800911a202cc2b2858d03472afc5e18bed01b22c8a0cdc1011726101c0cd8565047a2cb45be80b3093600ec5a48033157e2df40cd80b3093608f459682130aca00ec5a48033066a04045c983fd155e150406c849b00762d240198009071a0ecc49c88670d4e1abc362864907e23b240d68ed283372df40d48565016600240808b930bfa17d423384690076066c02081a30bb20ff4780845b02be15dc07f86450d561c8c55d83b7155515de06b80d90aee0edc5f445c584ea07ba2d4c0d90d5e192487980fe8353119c234902113722b3c2e28b7c83470bfc801419b86ba066c18081a302fa0bfc0d480d10b51166e252859a8b5304045c985fd08ce22140a28f2f08b516460048aa70ee22afa2b0c53503f900ce110803289ab119c54b8f07155d0ece02881c701b22d241c1846708d23a2405486a71656133436286230922018c1d283b3155500262cf8ba300122c4417385bd15e50e1e01b838c80672cac39140098b5200cc5678387166a0724004438780820b4c13a863d08f24162004c4670b223c1c2b28033159e2e3406c8541070e02cc24c8b4909aa1984550802d0abe00240368065956e2e1a019c4670b223c1c2b28b8d01b215041c380b309322d2401985c7166a072403284d50cbe18bc2af8aa089ab119c23484d309aa15845ce45c796fa420c2e245918b222d0a2e2c3b9170d097e00e825e8b23164416f85a88b230abc2c845c180163eba2dec10108122e4a2c8c6ff0b222bfa2d4cba30b3f04042038b928b370b7c7a3459984762db45c145938b2600ec0188a8e8b272bdc0168aa68b232e8c16e8b428b173a342c1c86b11de3fe4472457d93da27bc21f89f28af7129c16e88f48aeb15042a18575163d15de2338b4d1e0e2f522bacf45161515868108b868a93046c7fb448d83720d2c20d4471891211ec28441018a92040421d85fd0bea11a423883bd076a158456783e301862a9c5d4804d091a2cdc26e82791f42142a246c0b304720e1423381c900da123458b856504f612b4016850900be122431a862301a603641fd8bb08ac3152423883b507762efa2a4d0250a9111c60808469175a0f8c0618aab016608e424d90a51705040630185f50a7a292c234846702020eac5d68a4b08d2119c08083ab078611c456b455f809a2e0a238c0b3093611a423383ab169214bc21d83e108e22c6c116803d19da1322246c2651dfa2e0a238c19b03460c0413d894088bb27342b189ca820311c426d8101170d10660058b3c82030ef456783b5070a11c405984dd09021224246841d08ce2cdc0e4806d07c204045a78029007e01041fd8af3154e2c5c5d88ba9009a2784352438f8a82150c5d88f45168d04061da847109ba2cdc0e484810912123420e838f0a5e119c1f08b4f01420fec00a8bb1083211745e18101050e28ec2248a3c88bb0e140598b490902133424c85410cc6197c37d86cd09921174109822d044215941068d4688e317d423c848d091211c22a4c46708d23c042a48bbf078e2b4a2a4c3c107862b8a2a3cf73004515166a086d70dc64452294c299054e268a003d00f0476001a1f8c0d907e1147680482d08a3711242218a4e888f11541d84421888e10820ffc119023607fa28cc4491839061e0ad818689eb01fc273825c89e7053c7cb437786ee35b2276c0bf004d12ee32a8f2089273f3c0684421827e10845ff8c22892303641f9448f88ea0db40ae448b86aa3aea243c51f232d121603890b683ff1ac40ff447f86921662001c003145511f60018a5e874f000c1d34475800616a2238c0031ded0556001815488db000c7ca444180062962211c0031ed510760018bdc826f000c09b441580061df21f4c00314ad0066001801887cf000c8c643df800614a21e8c00321810f260018bfc8743000c7f8439d80063f821cbc0031ec90e3e0018f428717000c79a4389800617821bfc0031df50df60018eae804f000c01343618006124a1a9c9a519510d0e08d8ac0858f068440541b383660b1a096c5a502590cfe01e8aea8513185c144424d892209320a3c491028d0cde01e910c844b12a411241bf837e21a218ac1211e4d0b6e0718ef4837b0d4452d40cb837a032a163c60f1f490ac63078d52851700f4398428986a2459a126c58522d508fe3088b08829308cc89341478b0a0b1a098c233145d008e19f8ffe803f0d2c859401182920a44011814900220f7c1c581470712008a008c023028e07340e89055028e0044246801f075e251c0a481cf03a21f543eb839b1b920a1c6d44023847e008c008839702621f8211fc1d102920d4c12681cd1a96008c008839708fe1234284831482630a6c0a44113a14e0d0c09886e68047052414c87648023008c0a48011051208fa008c1130046004419b836106fd044e0118147051614041588023022618742ba80831d01044e08981488563)) (q (ReplayFast.packedGroup 6 0x7a40e286510cc2444a0e2cc3309ba096c00a807b0a1a179427b8c3304b6005403d81c521ba130410846618cc241b432fc65f191d19863308cd28d87168c13188850d86099411e80410b46098c37680a1208201d481d808d02f616f4377c2691b8a0edc6e446ed8b4633222ebcc6f0bae3942361c265047a12b413185a3202e028c287853b0a7201040508015217e004437682030dd204348899101060e101c1a886c28ddb098c287853903f20b5410884c120ee131c88986c306a24402374c1f905aa06ec19386db89aa0d8235bccbd04e237fa2d1c6530b46098c35b86d799e613d4366cf9b0d9709c466746b784ca08f42d183e104c612b4285850909ba136c32886b70d9640a486a86b104ce302c0958c8e8d9739d411e801103ce1b3406880b707421b2c1f346cd840200440cb808107ce009c365c3270ae6041c18346b78b46099411e826307c212b428484dd0d6e194665e82671b71168e329826300220f741328041019a033c2d18075075e02942408eff0d59168e1f08265047a033c066804103f20b5400882630b46462c046911d00ce171c32886cd06fa0484192820321aa024436b8f1f0d951b5e00881e90daa15cc20483068dab116c23a901e8d9b098c1328041047a168c046911d2316033c0fc82d507121b3423b8f168d9b099406780cd00820f840fc82d504c6019c2e386510d9a1b3e00e81248d9b0994020801104c60294013810321aa1b2e35882690b7b16f472846b1988e04ac68445a387c2099411e80cf019a010413190170a1642442d186b10d864354151829106a22912361cdf51bf20ed46fd46b183f20b542ea84c7064e0ca4183848500cd168e1318265008229fc25683e10a12142c2d18fab090211c480b823d019e07e416a82110712005c7e7816f0d611ade15189368d6b00c42c846b185a215cc18346ad83f20b54033837d07111a960cb81808d4705e40b980668d370afc013469984da0a9447b469189562572334c4ab0cd21432173ce0105ce3452334c4fd0c3e063c2e486688d1f08b41158c6c8cf71274149433b9ace0ed46b2429f84220e240a78fce84cb194c109829f018609946b48c2b1ac604bc6b0426d809612e411c8031093609b214fc2651ad2098c442850f042614bc6158d631ac2126c149cf77158909be1438c2684db19bc26482931e450996329821304de0a7c13682430676030c1328a7f18de3944017849d1c7a013402f863b0e060a8c56242658676030c329821304ca3734623802f1b8e013402f863b0d5e1c8c6e2433b84c6143c051833b14fe44bc53e8073208214f424082590016305c3ff433b84c6143c2978653042609946e6849d1b8e2b1438086ad188e00bc6e6849d071a3712136c65304da09bc14f82630676335432a84dd002a01ec12d82430d1e0f8433d850b08ee305c794468f84da334c329849d0426098c287852f199a2b1438086ad04da302c0178cd3093a0e34665465384c6194c4424687809612e4576429f84920a7a33dcbc119a919d61728d6c8cc3163466b465194fa01cc240866104b10a7e14f86508ce7068c108466b87e20282334c1a306c1179600885fb21920e2c2f291488cc30044013821102a60b0c176465f8256440232ec26311090a7e8848351053d194e1f090bc8ca33554132826f04da36e46ff8a7f1979193e89289f08c8f0a644eb451f8a3e3eda322c155086918de12a84e88c6311d4218462f81ce049230dc2971175181e0dd82cc8c0711d421b45fd86da09822fac7371e3a3c1a2f5c1570bd3054c013427384e63f3a2f1c1e903c214322f0c12101e10dde7e8837719f9175e6ff906d1caa163416982f71bc6150c47f8e328b8f015402980668b7b34b46378e3d0b7a18ec3578e891c6516f611d8b6c8b530d9c033459f894a3d4a2ccc23909722caa2c9c2df0ce9164636d8f15028515de5cf82dd168115d603d80668acb0b9c3ec43e786aa0f9a245c3af075a138c21a40098012122a0c7c009031d157e0048adc8aab002475d454d8012418a26ac0092139131e004909e88d3002482e446780123d9a15ac00905690fce0048fac87e300248a643a5801215521c7c0090a990e260048b2084e700245f041c5801237ca0ddc0091f0d03a600480e88357002438e41a380123caa0cdc0090711040600486b6816700243034067801206aa032cc7d18e60f0c6074035801205bc75d4009833600245498065158602cc2de8ae700560fc2004caa1034604045c9800908122bca004caa1005e0714032819b001204045c9846708d200d48108ad3175a0e1403383fd17620364059855f037500d600481011726119c20383fd15a62efc5e18f09176209cc1c780d90cd200d437c908e860334e44f740659542066c03280b30abe2d2400485bd0b262bcc1f881c5093a26dc18086650cd619b4362838502022e4c20383fd17862ec41c780d907e619841d2862e87e300240808b9308ce2c5c24d840707fa1c8c5948b1f0d5e1aac2ba80d90c921be42b3907d01fd0c0625480090abe08cc0ee80c3095200242348b49046626dc333862916a106a633386291589068e004822b20a1066e0cd810107fa2e4a0cdc19b03462da40808b9308ce00242cf819b03462ddc2a08b61094a10242c981430d561be42b385b50b522bba0d1c3010352068c2cf80b30aca08ec2cc89130c76) (ReplayFast.packedGroup 6 0xcda3c5c61f0bb91e2603e83ac8f0f024404b80268f0b27bc468908712311e0e69c84491245036e63a80db1899128e0fc820b03470b540d14385870a128a3c0cc651bea04ac691477f82aa10ca3becd6718d608cc725477b833a02041be4779887a112c4a94777929e2424468912913611da622487688eeb0dac07582d08ee70dd40a9860706e109ae6e58cd104d6359a2d8c5b120e11dc61bd837d004e019c07583328edf055469a476d98be387c1198d5a8ed7271422289548ed3113c4aa4751935626b44d8899b21c226ba1a2c3450ea11d961bc80668ec70cc419982f106b91d861be835a8d0f089c343442980ea10a41d6425b89ca096a3afc04d0096369a3aec37b06c2197c0dd914482cb0e0c0b247598eb2333a3adc2590d9e0ad23acc3bf1d391d56484834912251d4e46889b121f224223a8c34f11a11d36101874c8e9f0e3c0dd830a8e9b13dc27e837f0ddd1d2e53c8a6d14c61afc520474987423b723a3c65f065d0c5e08c902b062d1d1633e8b248e5f1cbc52943a5871e0e923a1c4e906c11d061fa845a8e7f26ec2ce89cc8e7b1294254885b1b211cee26a8508890b00fc2424735820e009a398c5f90e611cce07483fa8e6313a432f472f928a03e44c1472b81de103a392c61f0a791c761f880a48e170e3c7e146cf802a1b3a0d3c70b0c0d03460cc81a701a11c662b1848c8e2f0e3c78c471393022892388c98112d6113c521429185222342104c5c704111c3e37a83f102b91c2e193831d048d1bfe0d183888dfb122c06246f3a066065c37946f5819e033403346f3a21e12041c446ef8cbe02ca36bc6d708b51bb678e86d787fa3522366c95b122a274c89489cc8d97070c1ad831f00cd03c607880268d8713642d583608d6f0f840e14545889215121d2c3a5081d001e2c680068d6b12dc87d46b18082410234cd16d1a7919866488c97076e325232fc5870b0a0d8232ec155086d138e27180b28ca711e4564463598f604c472e45a181d2103a150c86311923fe44664291926629342658a5284e323e44789137110109b682c84791e05099e445889521b22262132c5f70c0a14f20e2ca9d166624b45ca40a98062126c86940878a1a16841b0404f8ca6071412381c504ca098c027808704e212b431e800d1866099a043c26304ca013c78b901708f229f4043404f84ca013c0af82fd05fe0bc4148826d038a02a431a426d8522021c0e282630542099417882ff05fa0d540f3804f02be18d40508b4f002a1974136812507e11976027826505fe0a8485a835503d206640bc853b04c604ec0e280110cba176c2fc85bc8cbb098c83b850d0912168a31acc3b1b4a365468386b51b61175e26a84c70a1916f6261837e85430f841488087038a098c027826505fa079c008850b054206748c9846c854311647cb426d96f22a741368b94852b1624263429184c6099417881e9009e09a42de827084d301cc150814f04b1099e32f80a98152175c1338dcd04da3712043c1c50cba0a44043826d1b9a09a4728429198de09a462340879b8a09a4719404f852a098c0278213010e098c13281c5095a405c31e800d005230cc054865f0522022c2ebccd304da332a148c04b00be18d4758829110ea2fc40478cd2852b098c02785d70cc21b5a136c699052a09b2330c0c304c609940e280411e2e11e453e86608baf071412380c304c609940278213095a405c31e802907c2142426e80a90cbe012c02f86351d620d641878b89160e38ea027c1c5009e091a043c0a30dad013e0278263010e0f841ed80a319e63adc3664087a16a098c13282f1009e079c0e280c3010e175c67986618cba029403a86ef1ca231bc719892d1b9d19766c982691b5d175e13184f50d9a0a8603982ed04b1013e0e2804f048d021e45b8e74809f098c13281c503d2021c17885bd05fe0bf429782130cba028c32f80a904c6028c025804f005a0a8402f86350c763ac438186610bae3732330c267050e2f6c669465f9b26099c656465d87c2021a027cd2b1a1234bc143804e8baf12e413684c90932374a2dec4dd18663dec03d8f290a19021e0e28247216a16f413282f105fe0bf410980c30e4a133426e84db010d02a662382671815021e0e280a9010e334c6568c0b196a24b466545bda16a098c13281e71dca0bc417f82fd03d2084c0e280c314fe142405284cd00c602a6328865d038e16f46328c711836312c63680a918cd16f62eb85bd1a5624b4691465d9b2636946d68d071b6236546d381c90153150c05445d7809600b42eb90ae8ca30e0c1c28e368baf3ac4016804b038e16f4311828701ae2fc46f045bd9a1236dc6e38dd11b9a00b406b8543093205922d1c58909a907162d18263110a1b0c0e2827184c61b5a0e2c1c504ca12b411e86c30b46098c2eb90290c7a099c0068c330cba19420e2c2710d86098c132823d0b46143c0e286510b7a099c32ec6b1220116f636185a30b7909c60868270838b12b40e242718b4609c432e4507895a141a138c2630d8609c436b45e58c3e04ec29e427184e2168c33085d78b461b0c1318265205212b431e800d186608f432885bd8cbe302a138c265047a1b0c2f282630d6e099436582710bae16f2365c26319e613d43658cd4826f004430f81370a7917962d185e50cc3022c047829110e9179636182651816098c2d1850f047a))))) (q (q (q (ReplayFast.packedGroup 6 0x225430581b9003d012e2978d81050e23ac131804b028209bc62c82ad197d09be24d828f1872316c1378c44851f126c14780c91956089c659428f8062126c05486871b3505066308da1198a384c6e080c9051d012e0a0828711d6098c13b83371c12316465f804b1aae03240a44337850e23ac131814107b63adc13b8d81209e1ed2143cd81048e050429789b9110223ac13183371b32355c6dd8f4f050e218a19bcdfd09360cdc25c84c90e0619b419f8d54866f126c6cd8d43066e2b12475c2470fad220653f814090d334e444a4855912a21c444d81b31119050612383e1028221a433dc283110905061ed83e10a5e050402086b10cf601d4780809f08aa22046ff83c11c12215462c48819102367c1438dbe8cf719ec7128e0b1b46318c6e18831044d19ee49a867b1c1221566cc8dbb092e089a33dc831076e38646ce8dbd044f0a1c1134141848e0f6c6c083e1009e050413f88848283242c2978eb710aa24d433d8e091aae380c0a08ac4919305ec7b1467b876e3864707867b1ab1007e089801e907b425444a47bd912a1ef444d42ad819220f4156401f803e222245ec2df1bad1dee0d2877a916f22bc1a8885e809731640258d9880f301e4033489783760e3c18346778cee3c6a440ce071c3e317c6cf849b044d0f1e1e3887590ea0f0c1e28e2090eb331c1e08cc290d33a7c1ed8eb690c7382462c82271b31216e7e59009148d1e2679090090f11096e12d845b0dae056412c425b8dae096c3cb485986620674198884f832a466a2d4c62f0b511ee642c884f07821ee242cce0b1c420ed470d485787ee300242ace151c4a382c631867b1abd214e20484070619147e46889ad133626c444486150a3d15be2b4856f06c105060a0870290a3027404a8422909f381c1dd8e04909b070c1f8809e878f382c70383c7197d211e423885c9097211c1a8884087670d341d948499bea0f046ff48478532241a422c1030335210e41f837c90830a644d3483f80ea095c274483d98b2087c6cc483b802e0572383c707132d20e607382cc82d726444c7816b13250d061a08898906f197c198483587c2028a419c85d06a222620aec01502ba171a418c49b09423892417c03100763062321c0e705a103ee32180fa8e6b043c39a42e785ce3552416c0e7059d13c62788f4a8b474564548856d0b45206e717881b02c2332a099c3f302660b42399c45b0e66103a2f4d15f0bd20dba23dcf6908f6409a415c4c30e8510864ba8a4f084229520abc01d02ae019a414c5cf0b921bba413d1590c421352412c19d1b1d11ee23d851c9047055421c47318c021cc2410c03b1ea1207e51982a912511ede1f0857081cf039c3db481d87c2142a39dc73b0a152046202836704f91d563aa89b281ef3a8c07b8811076a330240dccfd0d33413c69146618cc21a641df83c51a61138e02784e282af0ccc0ab907e9033137c1d5481786f60df455980670296116a40ad1950a9e1d9607580e70eca0b2a3aac2a90ea9138e116904e89bf137c2714807a2ae201a409c91b22b11d5614b8a22883f04ec2634345868a1d541a8841e90233a8c65f480f8536267a406c7690d991bbe1bd86ee9017139c1308e1d16cd202675b8282900f1b84059480589f6197c0f947ed8fda0aa44a641f383e6131a401c36715520b42400d065069e252a3fec2f90f911fee0a7879a8feb1fd482347f996ce387482347f78c0217ec2ad83de8feb387484047f3853626a23f8ceb920151fbe4ab89d1139206cc4de47ed929a0a5c4b6473b8956173c39d47eb9e26068a3f4c1a306c11f9e23b8cda8fcb197c21147e389123ea23f0c31903761f523edc7db0fc235cc1de8c9e8fc30ed41dc8ca48fb732846b883c31b05161e00884230b0a161c20e8ffc8f6b356464d83b91aad1dd615c83708b2300ec2c84679808619e22d5c5ab0f691ac613a86b084db09d4136450784ee141a19fc04f067d19be2ab8774834707e40d1406b839201aa147c04f051d11a61bd8468844f089c33743e983a60fa21ced13107391f5e1f088848fab13fc008841d0716130a3e9cfd7089611241a6895a8fa30304033476f821a3d8a001c4e70ede000a3e7d0091e0d1d0e00887428d1f1a3c61582391ad11f26197913106f9088e11187c88f4f1e9c36647478e8e073c19547cd8f2e031233cc2f7167e11ec0fa44878cf21af42438f8904960e6427447a78ed234e44aa89bb027a1e9a12ac25504fd1f2e1a7834d1279088e1a682228f93272c1a8890e8f8f31ac11c8e4a8f8b45fc1cb47c394f629bc52186bf14c91f063058e64884744c421142ad9b76380c1568d988f7f356c8288e068f730edc70b47b781d6019a3dac2c106e11ece62f82391c3d0e8600883a08f6337f411c8c5683fb012c25c81fc888311048c147af9d6e09f23d3c7a7184606c42278f9c8f5b1e5c36b8f808f5724c452a81b70f5101961de80648f5318446a747a792d60a5c4aa454794ba151c54247a58c2241d478847a388ea156a395c72b061510ae215845a8b430554013845b0b411d0e1c587428f43156c20e479f8f3a303c1db8c128f3b0f141dc8c7e8f3701ec1304797a03e116a1eac28307aa03123c9c449089640723c8c60f1d8e44523c7d0fd083e2482156c28705591d3630f81f905aa073c3a6478d923a248c87288fc8f071e0c48e43379f06) (q (ReplayFast.packedGroup 6 0xea4405415d83a2137428187cd07c609e413b835906ba197c12182031d2a0dfc23e855b08020fe41fe83f5008a02f43418b67129504ce4a1816304f6020c0ae81330126026404d81dd0486085423d8ae50022020c1ad833b0ec245fc2d0447b84f61f1219dc33505ea456474787a683bb05740b1813301360264049894304f607740fc82d50fc62a4400880cd019e1ab431088270b46084418580170a3a1cca0eec1630266026c008815d0812250c07981f905aa1f8c54880c305a609ec13183dd019a033c58c8101072e011c2e381390c4211ec10983550b1213542828495067607743ec8c6488f7020c30e413382c626640ae894302c609ec2a981f905aa2a4431088270b4608441858015002e014c816847b0266252c2fd8fca904f07e416a8321104e086a2a9c163128621144c9415d9286058c13d815d0486154c4cd827b01062b9400880cd019e267c2b9830a933f026404980e7072e1d848c9499b9286154c0b1827b02ba1f161218011020e1f141ad499984f6265a2a9c16304f6265c0aec94302c6004413d81f905aa15ac4cc83dd019a033c58c815d0616039c1cb80110ad6086c18581f905aa0d6c3da820503e6154c23e415d813607e416a801105e610040808f37072e05742048bd09333058c4a189991f2200444cd856b8b92173c2b5891c9337211413d830b043603bc009484583f20b5442249999286058c8168b31132615cc13d830b043608448a4848305a21474790902f033e252a4c9cb31205a07e416a803f193221324a1c1631286264c13d8243013605124cbc2430289264e0b18943013609ec4cb899515221f8c409903f1325265e0b18943132e26622f0c46d004e0fe42f049999f2213ec281809b002226643e6809b04f6264a4ccc31920a5265e0b18943132b07e416a8991820a066a4a1c16304f6250c4c7461d91721fb430e846e8e67067c0c987329287058c13d89430fc6204c4c889950132024c00881f905aa204c1ac831f06ba08042d0c0cd019e168437a499596622dd44c9c377119d26460fc82d5130744d48db80df01c21bd24a1c163128609ec4c1898f84860d724c1c4fb0a0600441ac865f06320d741018201072e11f42b783f9129d250e27d850302c609ec8db88cf028a090c00883590f9a0c641bb491397922f920b1c16304fa078448949419c7e33441dc8e2e92270cd484a88b88a8f151c4a447139a12348c6958c1b125a341a0b1c27d0e26244c38985c90b9e13ec13e84ad02c51c4e4a1827d128239d407e84ad039a030c1ae8a910a0a409c109823d09b21b5421b871118d638bc725875f1ee11c46388829b0e25250e13e89411cea3bac790894309f612b40e683590cbe0d7411e83330e6e103c2e685d302c5250e13e89411cea03f42568eeb08123c2c4fd80b5128500ce66b8c0b19a6332c6568499006200ca4b7c7db12db413c4aece591dfa31da4add1611505254e190835882c70d641ae801b02c61bba3e8c5c7063e1f424a7c47d06fe156a4a6c67111d5252e1ec83e292830cd484a88ee927b103c1f284ca927311640c2458b81e60cd42c5493793f63c7c06f833292270bfc3f18f18867f0b545bc833f038905f60cf819702f924360fc82d490c706fc3d44749820a042c3a4467d9b5631ac7178dcb125a392a319c31b063a0dac1638066870f35a43ec8e3085bb24c416e8d691a8a35846158b890c660e1a16ec67d110224da0a4c4bf197223fc1dc817705ba377206dc7db10c61f6433280b10cfe052406d443f922a243421f890e89db244c05940bd817a13b249bc1db209e19947188da522aa31923e6c5690ae60f8c3e68358926b15cc1ae457ba09e23fa0efc67d164a37a433e84a703be401c2bd476b8ef21daa498cc9d209e332a48bc917097e38d45928e2c925341bc18545f38be6130a05ac5f1016924864cc9020923b068c23e45778aee2c3a48bc1770fae159425f4177a22e335a0b8c17702e2019a489c1a30a5920161bd8503100924261bf85da91ff35846ec82dd1c6923de7da8ead11eb155c7e5436b80ce0dac41648eb86fa0cca440c225094e127473948638fb619f457081df093a02c23bec77d1ace413c71748599d963002424c3bd078638aa41cce6b19e20ee473d48338a36295238ac15108650cee19d8d6081db03b438a47d7991e0ee469347738ee60b2c3ef855e8ee70dd43b9819f0fbe20e21c3c225070d1f3e3ef874e8f9b0f7c41447b58616103c3e7872a8eeb136c69a47658eca0b32376c3b9078a39fa343c5af0ee919e60fc82d502f205cc2e3854c8c1f05d4335454d82f205cc2a6422f845e08ec6c4425f89ca0da412f83f2887311d421c4587848e26e22bed0091d6e1bb22bac5010fad1326455808912c50ece4248dfa867f2a740648aca85b3315c0648cbc85af0b5c17282d91a190b5e69782d71bc90cde4208898865b31940648cca860301dc2ba42ad876620ca147c0c918ed0a1e027891684df183c7628ebc828315f4180404b8022012c4758247068a0cf40a084f909fe197c19682bd0fa90506025824711d60d1419e81411ffa0cc419682b9033a17bc09b828310b2411c3e64141809623ac123833d068a3ff44288331034a0cb415c82bd032a067412385ef06f604dc0a0827f03d619e450f85870e6601d4838414180e6411c3d6808c803f222c44d889910ba) (ReplayFast.packedGroup 6 0x1f8401241b3854209ec13b80c109f213fc27581b30a5e14ec29c82c883673c7c4fd80e101be1d1c1b7892f03650b261238409042619d441482c88ceb19d449786c31bea0f0c65e46c398be38447038e1f1d4e02a2150c0c1048609242cc827900220a8439986c306b10a860608243049216641ed8eb704f20cd4200840901e6098c38a8e9502920a8415f851b0532289a414c2030a291b0e12185390a7613e427f82030dde1b0c20248278192334240dcc1b1a5608cc67e48119166232c46286bf118d16c622a81b48463301461783b9185908be1178c81046230c2171c2e31bf50b0e16185b090170194606408182fa02023ebc7d71a45200e2b485c90b9e24720fec21f03f909ce1398418806b068401a4133806204ca247c1d1091d001611080048f9b3f1c17041dd889607723e2ceb710b51e2675b87888f5b01ec401470f88aa215a379c19f0de5069e2f881a68dd3033c3874669839e19a214fc379053d07f629a81fc8d5b073c356451583a61ba201ac193006900261bd8008891f01ec24745138a26145433147a985c22fe43b3469b8616011434d43f99e6208e41fc8cd28b0b197c2c2477b826231aa147c28f19bd1dd642f88a1062e22ba3a4c46d03051cce0068a0e8e33042c08280268d0706040a5815107f5058668a8dfb02c232f20d9c2d903650b2607182c88ceb1d1c0ce884e8593424c47a82c886cf0d9c2e34631833e00622c2c77b065d160e0278756898f11144b1425f84be02ca03cc0790d9e3da2166c2cd059603ac7904495809e1e3a03cc77500f23da2060c50f00060302241c4830b0a4512060c495098e043406044c7892a29840a2449580060304263858304f618c446786750cee23bc0d784950892388a33ac0f3087619dc477886b035e422c472463189d60614467843b10d606bc8838e8c833707e416a819a841f171c10742e78c622342171cd6705c6393a170c2e705c219d467e45838006233c26380c104f624e40798e8d0cee160a263c24902890e9e4838351134d03060608144828f1b343b48dfa8183000c00887190e660dec3a481c30f520794060829d00361a0c27d865f098e23944358e8d127a23ba060c1e304f607941bd80110b8210245fc8f1f0aaa3ee400e80e10182080c0a383a71ed219dc07b47a9800609223a4c719119d1cce00188ef1d1a1b047c9886a85c30b841718d2e8e33000c8e04711a05a18bc42642d785ae45e2341c4951c010a7689e829d0cef46e4746429d91a2419c14e863186a22492144c0e70591077622781dc829b220c437828911f102060a680808c3b0dec18e84d48bd310f422589728b5716ac2f4820706c116c674b80268b4707e416a86728b4318c4219820702a916660fc823d05aa09f44c891b68b1f22041128d79093235d22b5c3790591147628e89768aa71a2c275843b0f51147614d8968892b3a344678563035f06bc460447b83c2090a226cc81043e36d2162c0190ee107762228a7a8367077446688d310ee06cc46241dd84e20774226888310f20b1443d42a18542234207dcb79209e2c3a030c0fb00c1113689588e7211a21ba1fcc1611a5509c6138886c877b23ec4aa84cb12a10ea64e989cb089a256219dc72b1e3a24a2089c1b902250c26448889b1132217438c8894857f059c15f829085bb116c49442c19892032465b42bf8192086a148cc770fb230c210dcca519e2138c66f41df85be050c2528d951bc2166462541dd91e6235416288da83b300340fa41778c2a163a0b1c1771c6904ce2cc8722822f045c67f8d0b1a622d540ec4117a09e0e3467c86771a05036e00d80b280ff00c401d8c148007045c09981d104f2000c083807f0186137413b826307ba0d6c8ac8eb701b608540b140db86ba0b4c18783350632209c07984090802036a0b1c35b061e0b7208bc5030266074413c8003020e01fc73a80d10186137413b8263066a0f7475b835b061e197c1ae893503e60b4c771892901e6100417980db9172036c3f6881f022e112c500415d842a0b72083ce750e923db203fc003026609e41ee8eb704ee090c03f84dd22b22a441098e7501a2030c13184eb0c4203f40ae83591d2a0c842768597020e098c49888490ef9041e19a843b07fa10246018377020e1eaa0aeceb70486084c13183550422005420287ad0b621c444b78838820f1e4448b407f8266000c13b824304f20f744938eb70a06084c73a80d109ba0744131807f01fa0d6474a882904060c844a784c707ca10041bb82910fb60a6c827881b12d101fe099800304ee090c13c83dd124e3adc2da82131cea034406181d104c60b4c2b58355020e3b8c494840105e61f6c82780b103be01fc4ae410783e6174c20484c10e9e162205fc95d1cd501fe73383bd19c9000e0a2801b000604cc13b80bf00fe2d9c823880b0c423b9c18e88e106b502fe0a28003026609dc12181f905aa02fc74a86210e1609e413b894b033e065c03b919b080a1eb478e88ef119e26040b340bf8266000c1aa827704862a441f1894b017e0842001c5030266137413b81d10f9a05744cb83e30a0609e413b81d1020e011449c830b0436070c0b1800300ee02f415f8404800707e416a83e301ce252c79f800282c707441ef919105820c22001c1f905aa07445b383a9000620442e3410783a20bcc0878107081202f434183d916ce))) (q (q (ReplayFast.packedGroup 6 0x2de40c08bd7014603ec56d406187fa101c83b8b0306aa162429c82130606163c12181f905aa1354059901b061211542d9830b04be01840bc829e80c30d7c0af804f05a6004460180810d36045c0238231067e0184616841118e901860278061019222844578353a1b222aa19fccdd0822327a118d051071a08c435784b30c9203247648ca2861341dc58185890a7207e416a80b30d6e10ac1c44303895a0bc42f185d709b2136c0d082d516f21e5c0af830317f604cc55e430385aa0c0c0998a950b222a2a181cb530b222c020c4c58f17762f3c578829303110506027814085f31d3c2c486da85bb04347d8872a84e342544f742678012142a129c0091109081e26a84ec83bb06a40ed418f83ba20ca00fc18915e2032482783528013063c0088009003e081c4018246840f007c0d9c5010005063e00f8501028901e64ca91b6803f01e4004801f102501e603c91c1003e05120a3c5f10be501e600f8002804b07e416a802480ef081c1ce405d88da03c200fc009003e3f0c03c804b03f20b540c7401f80f2470400880090ada1074255838b05a6101c20583ff00f213e42ae804b03f2130429d83db00ba0194181822900ee0ae4773833d003e1efc21f8c371a6e210486c841b136901de025826300ee1c540a3405d83f20b540088009080e01e427c84ab09d609dc17c89b903d606d40d98e1d0b5601720d9c1b304a61ec210fcc0b19a632b4099c49b026501e6004840b00f2002429d853920261c2a0eec51b087a294203cc07908f613e400482ff07b6019400882f503ba0ffc20381b50e2a09e4268807683bb0044004856d083a01e429d81a30b2e0bfc1aa83350aba13ac34590950f4a151a03cc009081601e20e1c4bf209e0cb203cc07906b90576636821f1b5901e600482f500f205742688279080e06120aec07900120bfc27c801107b601942b6841d05ea0bfc1ff840706b642c438a80771fd901e603c800905ea387407d845b00120bfc131877c81f707744c08987088625fa03cc00905fe0cd427c84ab002215b41ad865f0faa13e4004856d002214e4255853b0dde16cc1ed806500220ffc20385a1008a020c34787a680cb3be43d740098012140406040258e220c944264009804a002406084f90bc603ec1ad804b03f2019442382671a6e210486c82991339019615382971176218445a90d9117d017619e835b0386116c03c805d0f7a1dac753405d88b61ecc0ae890100ba019460440fb804a00240f58277018213e427f80110cbe03ec15c85ab1299075e21a843100fa0f6c1d740fb89d6030427c80250012178c4dc80fb03ae06cc13882d98f260a9c30d42718f8e06ce40681b283af030427f84f9004a002407d85e303ae10ec1298d390a52186a129c2a70559075e21d84eb00221b3429d85390dde165c2a98791044506ce164885481f70094060801109fe13e41bd80090bc626e4275810d036a16c421d83db0a7614e437785970b66225c19a8d3910c61f0a004c0fb004a0024185830d018213e427f801106b6197c33a415d836623a422188f281f7009400490e308f60c2c06080fb07b605742be82dc82bb07e416a853b0a720fcc00e8b31080903ee012847b03f20b54871830b018213fc00880fb131a10741c58205098218bc29d83db01663b9c1b489290a9a09f207dd0e308f61cac22a807783f20b5427c853b0a721d3c20e85b3034500260128263021a043c03b84091ec601c420082b7086601bc81681c3028e00241ad837b0d9608543b5877c8013084c00480fb08cd051e124814680ef0094086868b038610040878409018213e427f801104fa01dc1bc82531fe61cd41ed815d03ae0bcc1ad865f129a1f44103836d0f41075e1bc830506ce012a0aec04701e60b4c131821308f6092410081f9066a0bcc0ae81dd12022604503831712f105762c78291057e12cc0eb8d7280ef09f40e18025018213e41318271028e0d6c187837b080a1e6c03b86cb02b9051e114814704461f4c3be427189f211ec12481f906aa0b543cd9047071210cc29d87ea829b26144c5844b150902a61d483bd0ed2112c4e6402589d603040a680a9004a0d141ae804b03f20b5416c827b130608a41708776829b00941ae80c10096053413d8229132a0b8482f414d804a0d141ae82d9068a0d740a687b1061105364448297116502a689e868b06c609c4766814d11cd009601280c100220dbc13b827b07ea0cfc054823d06b213fc27c865f0a7614e433a84c30faa17841d240a986de09ec13b81e30182084c297858505b237d46fe8c57015237da2c2c24709f213fc008892f040614ec29c83db0dde1454370858487eb0dbc13d8025018213e427f8011104a0fd411e83590cbe0ccc33ac37b0a7614e43f043f581820dbc012827b030a11541fa892f07b64084210cdf5197a0ee46fc43f58182091c1b78277004a09ec0c2845503c613e40088203083a093404083db07550dbe01280c109f213fc13180110492090c19a83591d2a197c101820106ee10741b785e1081e0f941fa84210bd21df22f0c45b0e821e8a2ccc45b02aa1b521b7c3770022030420e84ff09f2197c27582a1030a10ec1fe855b0b2e34e43d542a1813a02542f041b3889210f44764025854209dc06081b30b321024008853b0a7200941ac42c9904e31aa012c27b09f213fc1bd865f126e) (ReplayFast.packedGroup 6 0x4402b8095013a0df4078840f022e3c1c199823d0402080c2588189054211b41b0818f208a00a208bc1510e1e009c352801881e3115421d8679048609d47e580da80af00cc01180251ffa0f6c0c2843b08aa202402b40db805234e43e1874b0ac606fc23f85e70f81015e1ae8359066a20940be8283050a3a2c00c81e306660fa405680291a721f0c2b1874a8053204414c8d391441009601985ef1e5e0094019802306ba17bc1ac837b0d6e098c1ed852f0052103c06d80751e0210bc02b40db8066098c011835d06b2009429783db0d6e17bc0468029a05a0dec00883fd005201d42148057813e01043e882428053116c20b8213104600a4020858f04860c641bb838700ae065c71a85431bb1009601985ef1e5e00cc011835d1ffa17bc1ac837b01b600cc01185ef07b600941418eb7018900961ae83590022009202dc0f100b6469c439894923a224fa078cd39053225aa02dc0f901123d8464981ff1915009614182851d163adc0f281e3028e1e5c31885988047009401983350022016c25880f106aa008c079840908020bcc08683c90d16028c2ef82430a7a013c0fc86090f1a0a7c15f89f5022e0532011c05b061603c41aa83db004a00cc19a813704ca090c0fc8125014610643178165009e008a0b2ceb70de61a8c19d40238f6a10ec3c18d39142a008c4fb412581e2016c12181f9006617bc09b83550426163c1ed8025066a013c14f81651d6e0cec1fe812502be0b4c3308d870fb20ef4064833e82cb0a7c1ed87b5087604942d88fcb0429049621d8309126103c6012888480b70094019826500b601045a78419014201d44428355024a0da4046405b804a016c1aa888480b700cc2f7813705e20bf41ed8025066a0d6c0f4823d00b61fe402783710f0605941fe81b501e1059609b840f087605942d882f9042b096c10c821484b734e45024219853227944ef854513b1085614c89dc82cb1e0c078c38b06ce43e4264405b8022085410c85ef1ffa04dc00883c90ab614f42618361099a103c169825b02be16c43ff825900c6013c3c182f9015a198407883bd06c628dc064805b19c2337466c8ce3092e15040b240f19e8203c418b83a8842b085410cc3fd018908562f78ffd0792156c41540f19042164406c8dee81530e0c35a4057a0a20e3435386a90d8a18a45628d5116ca35f2012c03300ae17bc79783db04ca11ec0f0835504c60a1413f816d01521dbc75b833b004a05e40b985c70c5e19e2012c03306aa084c297802516621b5c01482d10a7e163c1698387032e41440788c2a832f35847158e291c6612dc1c240f1a0a21c8c3548629158a35bc6bf40a9850a05b43b7830a80af00cc1ed85ef1e5e0cd400880a9050a05b4041876f0616086410a835b21ce0aec18d87a7013a009c02b819f032e0b645b940a98bde3cbc7fe8335002207ac17e82f101e20c7c20783e506b60f443b1894d21621ef405487a701060b221e8c3d10a460f5477c808c87a307e419a808d1d6e0a0c77c8847107a210469b8f5709961b8c4df848713410c7e19a82d9887621a484a8d3681e30bc417e81eb03da17bc7978ffd002203c418f83d106b61d8c85882d887a3113411c822118810c7e2f78ffd07fa0f442ad84c306b61d8c1b0876104af20fc12b828281e30d6c18f82f105fa07ac13280f105e20bf40f5808d1d6e0a0c426815f07ea0fcc63243f587ea107411c8e8507823a1a20ecc87078232121fac3f5047237842c88d2a87eb0fd42c88c210782307a1facc5307823142187c3c1076e34ea078c30f07fa03c414187f5083a3d041fa40f1802221340bc817307e2171c078441d8cc202b41fa803b071a1a9c33f8593083a08e43768cba883b1e7460343f5877a0fce11c8e30877b31ec63983bf18190ea601d8591071a1abc35486490c523b246f88c4f1da237ba1c5c04f21ed0dbe2ea80c086db16541bb4369814605e43354367843e332a1b1ccaf019230f2019c0330012143a181c43d142101862b58606806700cc12980610606090c29c874d06b10c0e29c825300c2187c01984fd002208f418184f70dde0d620e1c95f03850d4e45388af10be132c45542f99146227445288a921c222aa0e1c9e913aa27b435f89e68067094c1aa80610c3e0f6c27e8009002215cc01982430a720be42ed824303f215cc1aa8213066a169c2d2872b204203cc08680a30d16013c0e1877485f307e416a84090b9a068c17c403384a6018430f857306aa13f40048335002208f418185db087611640518033062e36b425e8e3a862f013c25c84b7187e32c4064829e8067013c01983099a721322181c5f90bf616f214fc8a1115e0d4c42f40618a76018212fcd39115508c6027889e82c7136c81883ae80c3094c00483db00c2020412181f905aa102420580f304260cd4027816306b23a548eb818103be15ec0b38cb9078635820efc0a3007e183a0c0c8d1123227ac7fc89ee82c7013c04080f3066a0d5408682f301461a2c3c6877513ea0afc0a68617022f0c5c7fb89f6810312b45b840618a5e01841ac8b031f86084c027808104863a540c4889e8103013c5818fc3066a12b411e8f170a1a18f426d861d00521f5c0b1827105be077c6ec406180c241dc58183550b1214e4040824303f20b5426a80b30cd2103c19d842d075502062f184d909b6135416384370332)) (q (ReplayFast.packedGroup 6 0x40e0e08183020604240b84079802600d417e8285009e0d54121840903f20b4c1f080c300f2054c2258180817f0d643988332806b02fc0088013007e03340678983006a019c04881d6817f004c17e80bf0486033c1aa83e1028212143f38388817f004c06680cf05fa0bcc1aa8243017e12142e38466817f090c06680cf02020b4c00882130186098c04d839704fe011c2e382050ff2431c24782190802102421885df01f602fc148c4b3052107f67948e1d08b5054e0279085142501e6027896712c223f486c89628027004c151918103fa0a8c0a9807900260f8412184710fce40f2151c1fd00260ddc0a9822f87c20a7a0fec013048607f4185835502a601e41f084710fce08440058015002e195479f82d11f5639d41ba41fd82a6207403c415380f205061f08002825f0c643b240db8876061203cc0db00f205040098243043e004c185835504260f7406780cd0b1e04bc02a8fcf0d460b72097c04f05a60f8406182110c5e120437a8ef90cde068c304822f02a607f4828812e845f27e450c8113142507f60a9853520a2361206dc07906aa050406780cd0026090c0e7827f0616039c06d8055072d04be6c68d7f025e30d20a9c1530a6a396c63c8a291ae9054e73886351aed01e603c801303f901e600981410132090c0e7833506b23a548eb820106ee1bd40aa809b00f20f840a98d3922a5086e4f2829b14350506009821b06aa090c7458213009e39d41ee830b07c2050427a9035201203bc11786210f9e0b4400e80170dfa406c339422f88a6177a10dc01304863a2c0fec24307c23a541bb829e8283030c13280ad0cc2361c0a08565009a336472b83bf1cb9060605f821b078a07f20a9cd3914a5015e1ee89268027015c0a9901706aa09ec0208012824b0f840278167014a0f3435d86591512276414d8a02814b112c092401387c211c428580cf014a004c22c868282a7054c17881e100ae010411e821303020142052c0a50d9e1c720c0c07304b202940a782ec80a3030c0c0875f18760144633415380ae010411e81cd019a054c31e847914fa0f84027864f043e11e4061871301f2059c048822f1f2e3a84046422f8d46075e1be835882cf013c117415380ae09d404d8153047a0cd40b383e1018619f484a915d089e256a0b3c05702a601040e68093019e03341ac881700320e5a0a9c057008208f419a85df087611640a980a500e60f84061804f043e193c027871301f234e44b1415380ae024c11e8041039a054c0b3835882a7015c13a80932242033c0668041047a07347908f3702a6069c162835882cf177c22c8453019e03341be86e9002e06240eb405782ce0f84001850b07c2059c00184ad039a041c73a823d066a0aec1f087e70a122f041bf84db086e013c06182a3057e19f422580568577059c1f08003095a14ac5e081cd020e08f41f08003043e030c3898335052a0aec1aa80f9053d087e02783e121ad059e11e82d90426053427a80c302ce060410f83c50ebe31ba16cc28307ba0b2675b814c858f0e0c0268626857f42544b142bba12a4572151c3e10543247c50990f9143107be11e81ee82e30e840b8429588e21f9c14a429f809e193a138c617139e18644e542658f3e0ef205fc0bf1ae5097e73585351cd9096e40789bc816320e467580b0846301ec16384e50bf908be7f1896484331cf478442159c72392c3bd8d6683ff464c0eb41fd9906362c73c81311d0501f603e83ae83eb08bc3b641df85be394a0ebcbeb0ee1065e45c846f0fd9063e45c87ed025a235a0c4c5f10bf241ec7c6418182ce06042598f71094239420c0cc3b18da311c63784b90ac1059e0b38e3282fb17dc7d341679c6231946d281fd1b890596172906082a317c42fc8f8d081a17620a6c7591f35051e252862c8283129c76d412d8fda112c45c4125898e283203cc5e900f1045e28587e7121103c61cb8eea81b7019c07387ac80f325d42228a4e80af11141518a0c804b272427789cc80470fe43e3401f80f2007c02b82db07b600942008409004600cc1ac8e950636077c07182431f0a27ec23c88590756031203cc033004a007c02b80e307b6100420480231d2a090c4fd885900f23c04019808c80f30a0c5b380c480af009400f84010812008c02b835900f20dec10980f300660cd48eb81df009e06040b388ff0af60f0c1e08ca680f300cc7c2823d08f217bc7fe89370666075c752805b9de2023202bc01f080210240118033002217bc7fe855b22c60f241ac8057048601e4142405783c608f449b84c306660d844218ea4804b008c1ae401f80460d6401283db006617bc7fe801f00ae028c02d861f2155016e7808b4f01460d7419a805b081e42c42fa83fb066608f41b6814080b71064051837b066a10ec0b9854d06360bb406d4057806600942f2801f0066008c01283db066a016c07881850f8a10ec027838b0462015c05640f181f6116c7e9405b80b6061421d80da80b703ec06d401f806617bc011835906ba009402d801f014611542078f4d07ca01d4050804104860c641bb804f0f09016e30f812c80af158c69c8a16803f00cc011802506b2015c027801f081e3a641f2832d06a5007e19a827106ba084c21d825f00b608f418c801e80af11540c24029808207d2012c0330bde3cbc0198023004a0d747fe85ef04260d641ed852f066a) (ReplayFast.packedGroup 6 0x12b47e481e7022e0dfc2078f070cba3c745fb80ee82130f84238806300220c3412280e3021e04242d2813f080210d209fc15b02b20b42099c0131cea018c1f08471002603f42fa840f0e6612ec59f407d80c6136c1ee807d204224843c483f71f75045e1f08eec8213018c1518013016a011c01a83e1095a142477584db02120cbc07a41099f9241ba040cd731cd21d147374047806a0922009c01100c60f840238109026612b404089b9022e17dc00941338212011c15d87b682130504023c0470022018c1f083dd019a033c3f384711632019425690171372079c5e0811706fe091c7d586090bee04cc183810902a504ce073864305a20c941f84109809e020c0798485021a3b8c0b3846f027e04f44ff406584921eda023c063010613ac1f080c309f6041c13c809304f6092411483dd0d1609c40328047034204244c1829c821304e41148271061a03cc0cb404784c600447908ee30ed60b8c08487511eb60c3437287350d72011c1e68225052104c6252856681eb013c3ab80f680c700442e685d300c6068c098847d0a0613ec07a83e107ba04cc12481a309461f7c3ae413388a60f7481080110b9a174c03181a3026211f428184fb01ea09ec09981e1100a082a099c01107ba10841f0892f0fbe1bba098c5d301ea018c0fc82d50b9a068c1f08409026214ac14a8515060e0b5c14f4131895a21f41708125809e0afa07ac06303f20b5401a81f905aa03d40f9835c81eb0c841ad406382621164229843b0386091c109868b09d60f840618335006a0dec0cc837905aa03440a481c7010623741219017082a018c027815302ce087c0928f3d13ea1b9c500864d007603d47ed82c702662f2a0e1c7b702630c040a08503002213ec229843b07ba04c44dc82771dd639d441b8f21067a360469c810882630c040a0850309f61b640988eeb1cea061a098c01107c2030c04980990fca0cf409881c3053904c61bc8b6316de2a6458687cd02610c061f08003048d08861ae9013006906ee0dd8220849f00443ad83010bd616a4127430f85ae0c1c15fc2bf13dd0c2e1a6834f12750af615e848286031b3c180407387e201cc18d88f685f31ec411b823518d9021e04385db0a19021e26c8086830f0d14281817d002220dc0c38733080a3ca484987dd0762102407b418784fa0be45b3904708a6061a17cc3450a0203dc824829d85c21d520d4c04f04563b6a0c5c49d0352062a149c3e1001105c60b8800283eb1edc442417d820e0a740be8459078d05f618b830b053a0be408382630136025422c8f8d02fa1ee418783cf03ea12bc01482931c12316470184b7072a3ae47684293842620c41e08e1f18be384429a829283eb0c7c1e08e1f18be07d46ad91851c210c7e7048c591c06244c6ab4317853a041c18b8e0b08b221d218bc29d020e026c6318e0b1c4a08e441883170526385218bc0310a5e0f8c1e78e1516960e52187c3e303560eba185c107147d0a7617c892f05f2041c008837b08b228fc7c683450616080c2b781ab061e026c14e42e785ce0d241a3892a861f041c51f840b12710c2e4288ea506610c26025814485f31164083831285e7004422041078012026c008810685db448439242dd8a3e26bc1cd89ac85a3009c10082d085b717c487a42d995460c3c69983bb1a610b261ac801906b90b1606c802d096e189436285130cc60e5424883a3015e0f4a15fc78f21290aee01a890d04850a8e2fb85ff0bb50966227844b142d0886319876484330f8400f42078da20f840b341d789b63e7a0e1c17b1305047e1f0889107c2226444a811f1136187c29e8527110e3de444786e30d7a3e241cc839b1126251c438844b10e604dc444411f87c216d408f853d0386217208fc3e10a22226c2f78207023e075c438420787c21bac88a8894823f22642bf860b08c61a3438f86f70b3a223408f8889069242b208fc14f113244cc445834106e6047c86d41d787c222642bf86110a4a14442318ffd03ae081c37b833506820d242ce914521da22220ebc3e103ad081e1f08c230d42075e37587391129070e1f081b70a5e182444a8899055a3de42a48eef08360d0c373802d09321b4c8698ffa831f0ce4467418381660c742af418185be3c3a0b8c3e10065044e30a811282bb3bac15a415189e21c1a03cc079022b00d43db4079822a00d41f080790ae1052605c8492821326ec4e089a30d7e271203cc3dd00f20b2414140e582ba08e41108c3a80f300d4049801101321d8437a813901060f840c74051838239d40c140358026039403c805120520f84285803506b204240e083e11cea3bac121818316b60c842e985cd040d042603c801301ca0144814835907c2142c01a8e750486013c74a8321083e1ccc32a83e10a163c8481483dd176e3b8c0a481c280a300440728079006a004c1098359021208f473a81070e6627ec49b85f906e609640284109802200d40838243096201e41ac82030642004c399803507c20f740848621100e0532084c4090bbd03961f08003006a01e400982851d1607947b781071e3e27ec07281510211039614187f901ca3dbc0838eeb1cea0d647f6843908b60312084c93706b101e60278079002600d420483e102820bf43f3835505a6084c06182430422011c1ee81630b1e02c43ed8edb12da41444054079802600d473a8eeb00f2)))) (q (q (q (ReplayFast.packedGroup 6 0x219c2dc85b70d4e012435440ff893e03fc2698119015e150c054ce3100d202bc0e582390a6a02a47144119815e16440cb40ff815e065c2c8819700d200b405780d705a603fc320867f03020d7c66581191b8901a60388c6f05fe31c424f80af153e065c169833518ca167c35386ab0d521be403441358076051a098c04104ea3f7208cc2ff034e066a057c2f105fe379403881971bc2312c05784b71bb502be6ec802d1bc6127c76a838c80d3150c09885b7200a182c33f85930b02166c08c8591035a060409e8381009231b4057813506ca192c0e28a0a809316442cd81ad0cfe060409e85930a86035c0e5803b070202bc1b284d30cc601240e184b52151012602480690c4502be2c0811901ae072c01d83810d2a1a5c34986890e3606442f68b39219602bc25a8531099e0a3429041cf827a170c7af87270e5a3ba40248190838f3b6471441c5896a40020e1c65b0e42432a06ac49f094a38ca038c2fd00e2070c13d80d50065070e01983e100e20bfc28581c3137200d422c82a2838701c417e80d480e301c40e281c2828f051c0a141c585fe0714019407184f60bfc05183e100e107160688034832f0bf40cb8d2d03860bfc17e8033018600d400a82d516f22ba4580892d1515070e01983e100061eda0d3c2750ca5066e13a86b1204600d4782419785fe0bf469782f1032e066c6938d2b1a46306c68685430396069c26684d31de2342470e82751591069e1c0849f047214d469284b70de2055a0cdc2fd076e348a0cbc2fd1a460bf41e28c8e831f159c7a48722830f03e41774175813e05b405141599c820edc71840638baa018a0abc49b158904de0e78802820317fc080401587c20052099c37b02ad04b630081a6820b00443a441018aae0daa07ac1a11305032e2ea8d28814b0f84142801504f90206019853c80f700d41ab401580f6142c052807b0a0e005400182490812214c14e4015802a01ec53f80810006141c05280ca81c71fcc4e840cb81c642ec1a280ca81c70cf4065cfd501ed005653f80810006411c07a807b01021374130801514fe3bac0658507000608a4071801d01860cac7be82cf05a61b343b4821481c704cc1064081800601ec283824880f701ec001807b01c6029413b80cb010209243aa812d05c5020603d8a7f014a038c13b8305061a020415c84011fe647045b380f4810301ec0528277061a0b4c53f8e7501c616d406590471dc6100412482290fb61dac828808081eb0cf407b407b80f6029426e825d002a1a045e087e7095a08442b88035048901ee0528f7b09ba097403d90dd0ae200347d18681008d038e0528062819713743fd8a7f01f902f60e88ff3208e1dfa052c4ab178209dc001824904f239d477584dd03a245642b98803030d02862b98012810f135c29640718026142a030c03d093a013c11681dc80ab126c11c8a9b0729014e0fc82d5205a014c02a86a2803f01842b9861f07b613dc1f0801109fa00cc00f85010a72012c3a680710bb6169452380f480e307e416a840900e1018630f84f707c213f40198501010e18f47c2800f009607e416a85390cd21d34030804f061d021e1f08033049101c62e688970fd1007e0cb83e10a02028c22c84fd09ee187c00f852500e1007e28083e1003e028c22c8b4f09fa13dc30f8011074a00cc1b0808707f6103c2e485730346405c12040878c3e16940d1804a80e702941034071802215bc043401f8816102420080270022068401f90bf0142005403780710efe028c0ba810d003e0fc4233808d0182012c1ed832523ae08a43b382dc803f04340ba806f004e00440d08033003e01cc25880bd07c5028601f80a0817b1fdc1ec4027804e028c08680bc817f11dc0f4820c817b02f4013906d003e143a05ec027202e02f40bd8495076502f601380a281573a3c2d58f8a804f009c055809502ea05bc05f80bd04f6068401f8ffd0f92032c0868029009611dc10740cb817e02ac4ca8246815746dc0f080bf017a09ec0418f63056e40b4338806f00e2012c48185ef026e14f41ec860901c6088c15687d310961f2c05582350195038e3cb90710f4e03ec3d940bf84f63ff417e80bd002200fc8db8095132a23ac1ac40bd84f602f42f780e305ee09d478f8fcb05f6007a05ec0e305ee3c7c0cd804a804f009c0a280e303c2233c13d840b10d63c7c51f81af1d1a23942bf823e804f10240a281e104f600440d0803f038a05bc0ba8095017a04040338027081628fc09181af031e0d640ac40bd84ea02540b7814503c2079413d803f038608f408281a50802004405e848b017d070e0a281e1119e09ec0be81af0816070a0e2c14503c246da0e1c67702b106862048b8f0bee102c2ff85db032e070c0d0815312b6026c227915c8343065c04181a10bee102c2ff85db0386013c10e84490896071404d810d0aee27ca0e2c971053626220e1c8ef089206ba0d0c197081617fc2fb85db034223bc0d78449171d06865a2819981862de40e282d4832f18142fb853d07c20b540fc8033009505667008dfb0b7637fa0a4d04d04c104fe52983e1119904ce240847700120f842824117879e3be2081c0d51cea3bac081410f887a110c4e64109821230a46ae8d571eea350a084cf4f209e31643948d9880fb042403e81328213042403182a3022904263db8063016a0f843f380110212) (ReplayFast.packedGroup 6 0x83c2008bae841f2e842dd849f08c2117c62e86c90d8a1b7c386845111b2057c16980f48287083c0188ba107822f1c0ee8ecf0285083e0038b05000e083c2008be6841f34fc5d041f381ae2e840f881f303e2083c0958ba105ca0cd41f08007177a013c5dc8535042a24cc8e0891e841f07c41f080d7000e083c5de8b5f006a2ee410ac45f0a6a08e44e4420f974207ce0f9820f07822f1a107c007179907ce0ee8ecf0b3d07c606b81ef800e2a9455883c11571035e06b8b7a83cb1c2458a40d788122e8406b8c89042a2e8406b8c8903ca0ff457e41e58b3e1a9c1fe862503ba2ab206bc03100762a3201bc00703e22ef45d38bb91db22a92003cba103de083c06b800703ca00dc1dc823519122f4c26d850917c612b458e8bc50722189414541e595b232240188a86800f2e840f7820f01ae0794252846303e600cc5638adf15aa001c54341e59742083c06b81ef094a1194230845f0456136c11a8509095a0f0c0f2801507ba29a4502842504d50796231803303ca10945f78bc71562001c5b5423588ca117c1f081eb07b6022c46f422b81ae089e1dc8b8481af083c5d0846508c6117c5dc8ba7154a12640038b5f006600d41ee80d7138208cc58a42258a76174c285421d809e118c22f8a08841f2dec10781f1974200dc5cb81f1170108561fe8bc4841f07bc0b88ac715a22e8456f82370b1a2b543f883908413029400441f182863b3c1c841ef83e200240f8827b03de119422f804707ba29ac15489c083e7119422f83dd009e28120f8c1ef0a16004c28781ef87c2002402783e108be43ba0f5c46508be0f841ed800914090796230845f141a23a41528a7683bb1194231825083a3013c11581da839f013c01e846508c608ac02681db176a0e4a030c53500c104062fc8101065d072e1ee8008838f0ca4191804a838b099411d81b182b231520ccc1e104fd046e05985a5033100b60dc811b0afe184c6828c251eaa1b9c371804d0e361af408d857f0372309426586131fb23bbc2a48f550a82131401682c5215d02060d8820680f7020403d41c38102093a023c081008d040e0408102806b020401a41838102060a0ddc08103750576040815c80f3020403c41ad81020a220d5c08106d106a60408772834f020435141a3810220b20d0c0811075039e04080e68337020426f4199810220620cbc0810e75064604086e8831f020438b412d810204b20c0c0810e39051e04086f4827f020437f413d8102171a09ac0810bad04c60408272824f02042aa41198102135208bc08105690456040838e81d3020407440ff810206aa059c0810165019e040806681af01a40f840d5a0ee0832055c1e1067a035c0f083e11002026c05587ed089e0352055c06903d607340f0833d07c2200404d8275010607b408a80ab01fd0456400833d057203fe40f87ed01aa06b4277860d1ebe0c2c12d40d7810207ac049809b00d209d413d8a3101ae06242298423073a033c41d40d784f607ac03485df1f1a1ff203bc4c100ed035615487f28197344409f407189ba0054004850c80bf0f840048ffc80ab068c123402b9a4600ac60d4005a12e1bec75a8eb1000900ae0388cfd005634b4250805f1a560f1429a8c8f07821ac46948d0900aa01a41138d0700a608f4068405580be0154123830880ab0204008802b00be01c467e8d2d078a323c1e08d29076e349c02090bf00ea032c04f817302f2014c068805504060df435683d70a9901560158d2d1a56017c1e08d29078a323c02983b71a4e14d41088d250902045c02a40d1805211dc10640cb8102010403a809f02e605e40f0830900a605141048ffd073901c60278d2b03aa206c0158d2d17ca3b04692405f8186306c6918d2b006200ac6968a391a4900ae06a800901860f8460d80d7191e029401584ad1a4a013407f805f0c761c0c69180d10fae34ac1e18d15204e126c06580711a5d03fe11a80031a29035e06a80091836030c13d8d2319fa12a40d4804d1a49035606a8d2301a234ac60d8d2501ae101c69483b51a4e2c641ed81d681af126c68a8d2f1eee01c206ac7d709b6306c6958239191e03240278d2301a20f0c68a8d290d2234bc34c858d19fa12b428483e1115d0346040803307c2000c06881d702290346040803307c2000c2858d231a4e0ed40658114815f140417640a980d207ba042c081006a091a040c08101060684572808500d2404a042c2d503f202a4042808101060684572821d0c0a17dc1bd827b0a7a1b0416a8b5906222d02042c081010a0662054c24703e9020605482d503f203448098069132e18142fb83e1010102a616a81f9048e012c0688144810b020c0d08fc080e3163411d8b7e80d301a417f80711caa38d42508b9f032e02bc06b82fd05a60f141db8cd71c8a010403a8079013e057c410406985a6065c05780690152021402481c71c6102160548069015e01c40cb82d31c6616440418e3307860e042a180d70396057c042814d01aa16d409a40d59c9a00b482d845b1c7a392420b804d0c563b0a054c07101522e6c0578543032e01a401680d705a638cc06a83811ca2063c39185910b36219c30586a70252049c33f8181089e073a054c0ff02be127c057854300d2065c16980490232134c0544049805a0f040248b9119120ff45c54119999604c46e24049893e150c01681470b3e)) (q (ReplayFast.packedGroup 6 0x45e1f08835034a003441a81f503d201a41f08041002210642368051009e42fc8c5853b20ee178c08c8587022e180c0998dfa836f0f8405d415d843e05720a0c5af0c6d035610f80d48143026c0a0402f805e074201ec03d014106ce0db91428357084c0fa41a980220b0a0d2c04f21dd067e0cf83e1066d067e4e7829b134d05061f081408327007c28640438086064a0caceeb065d060e0218183032700fc1428183008600fc1044185809e086a0c1c1f5008609240c1840b0069060e02181f50492143c2058218830322f4706404985be01220b5c04f20ad0576027909b123d022e04d80a4811302240458206829713bc29b858d056101fe01e807e807300ec01c90a282873efc4f14121889243a2087c01110462e6481640d7821e035c4e340f1824203c20a0c0510a1504fe1b7826682671124181412f87c2207a06ac04f227d032648a84ef122101de68b8d1f183201dc64680c904723dc40268d1880ef035467d80771a42306468f8233095209240278253018645dc68c40d581aa01dc6908041095a09ec4dc813b044a04d412381178bf2447408b80cf028e0ca409f41178bf2014c0d5850f038e168a03bc82f1832347c03b86a90c5245f468c40d581aa323468e83c31a2d035668e8d1701aa345c68e8133022e0f6c0974133839604be58c83b51a35045e68b8d1d0a16014405183b507ba2c6468d40d58782348205fc0bb0a15029e2ac874680ef12841c6400fa0220572006c3e100220034007800900be01dc053913d05320b9a053d12d03c205b404e83e680ef00340078335238224ba007c3e1009e22dc1c58351050d003619a804b066a0f84156800d0452212a006c051001a0a4c053800b01a900367fe800d066a0f841568345067a014403b80bf004e010403a87c9073a287c0298223001e045c2248e4b046e16344238c85025634ba05fc3e10cf501de00683e10cf617bc0068335068a0cf415e83e1017e01040f6809500ee1d0a05fcf03083202fa006c345067a00342f79133208e0034136814c801b30cc0068ef2822f0d3c1a889148217172c2e880b2820b07047c780110f0e061408581048213101c10c40d78892271201bc8af006e22aa05dc05101450286017886480cf0a64478401d855646d2007c2a71081000e17a8003095e0302001c2f50a9e019c0c98195000602842d382cf001e00747c08147050618f406040a1814202ea060ce95131d02860338193032a051c00180a0817702ec0338193032a051c00182f50a9e0b3c165801d063a461c82380d7016502ee0338193032a051c00182f50a9e0b341ba828306320b3c007835d0c7a090a001c067032a064c1f082f50a9e173c2e4801506ea0b3c0c1800f028e02ec00181f68177029409d406787c20bd42a780670b9e172400a80c103520c7405981410275019e2a782f501762054097831d0636019c0998e75021201040ff410985ea02ec2a7812f131d02ee06680bb01720bd4052828302120d641ae81e307d1042605d8283016e0bd48c38f81208e060c06bc5d1018902ee0cf80d71e42042417a8737017602dc0cf84070df904262a782f5033e035c79082cf001e01440d2818081af069408b80cd014103060e983df017606ea050c407018a0f743c44065842e0422028c05100ca07d2028c0c100ca01440504001800218fa060c0c10e4a035a06dc24912a6090a06bc05100ca143a060c13b00cb05f422c8051036622b43928e8d00ca06cc456872500a221ac06088cf0aba23bc24688e4818306cc456872500a201a40a288ef1d1a21ac1aa81130d810196032845900a203042ef406585da007c03240a1803e143a032c06500a22212032c051015e0512028c45900ca01440508312811f00d43db4065811e102c047856900ca116402880cd0122025c0e084f30346035c1ac835d01b6019c0a580111f1a1e1c10088ea81b7116485840d780a2023c22c84f301ae42c40478051013641cc11480cd038215a40d1806508b23e34027832f02d5035e04d90730491023e51f806580a2116400881c11f1e1e1c1f0809b019a019400c857080cb405c1ac806480a311640284037a1f2217a003c3e102a500065c08001000e2ebc01b8b1d0952073c55640378002001c01b8be7155a077431286fb22fa2f8a01bc08f04f60872003c3ff000d00060008007006e102c57a403798861b1c359800103ba2a92000c0010d4e189401b400188c2118c06b83ef07da0004239838c81af1b1c3598036811f2b3406b808f01b60f140eb81e51736050c00341e5959a089c06d40d788be035c231897c83af035c56681d707c20f6c232845f12f6022446f41d783e2098c00381eb03ae07920f8c1f107ba299a0f8c0d7159a117c264800903c9035e06b818508c2118c22f845514e107be1ee83db04cd07ae06d8acd07720f0c5ec41e581b62b341e283c317e5036e566846308be036c4be8a6707ba022447140db81b61184231845f14e2299c22b83dd07b629d41338d0f14e5036e06b80db1765050e25581eb2095035e2058006806f0e440ee8ab4800f00dc06b83c1000e2e6a06bc0d7172100de0a180d7006e001c5d0846108be2b445de8bb30b760eec5d5807503de199436e845102be0adc04f80a315ea010413181e483df18940f881dd174d050e06b81ef03e6035c01b800702862b445de8bb315ea) (ReplayFast.packedGroup 6 0x246a001c047001e0d741ac80130006001c005801b0086042c0088019066608f4101827f0ade139c0464057a20600b2023c047000e05f4009800f068a00542058076808f002c00984070766001c482804307ba004c20383ff0ad209240f184af048e002c007892f00322fdc101832f014e0dfc2b785dd115a06a412b82cf075a03ac0a380c48087002c0c44013801e004c011c3e122e9004e1ee8013000e002c00780231d6e177c13f845307560eb423c81d88047003c1108013000e002c007817d1d3e03d400a80768027004c01a800b2315004e75b801308a6001c0058f010505006609180f0800f003c11783e102ba054c003805102ce0d1c0fd4007801e08bc1f0808f000e43fc0ae40178086008a007c00f0ae6003c00b80250bbe102403c80178032002c1ee8017008e015c14140478016003c00c85df002e0f740498453075a462a00bc00b07ba011c00c80170156019440480ad038a16340cf4065901206c2023c00f0016035a00bc047002e003c0f0800b0bbe10ec027807c80af3adc74f40478ae6003a00bc00f0ae6011a007c01900ae005c007819f07c243e440f4057a382431400740459cf20edc73b40238132011200bc2a9001e0f8410988012129003e098801903c2008c12483e10c4200640f08025006a0d5400880a504fe090c0078397040a015c0678397027a04542c48230801f00640f08035014a026406780cd004a09fc17a87f9048605b41aa821304c6003c00b80e9042205246a48edf03fa03ec12f904f1e65008e00c802303c20f844a28a8123820d547b981bc80470f8451a802c8033003c003804f040e0f840ae912902d5003e028800f010e0d5400c806905e60f84011804f1e1a13bc0324087803203dc17980e28033014400c402387c2008a00cc2f3009e001c0078069066a0bcc1f081f5006a0d542ae80650f06445422481b90dce09bc38d816b0bce05da007c00f009e040c17980f7010e1d5c0488097019a0bcc1be814708da00640fa4087920a1eea007c04f0206024417980a100a2023c1f082a109de001c2248e21010605740dc85190dca1ae41e5800f1b8607246318e0b006205cc0fa80f70382030c1ee80870a2e14dc4968da304920e7c09e84151c2a034c163400f81fa091c12481e705e60704007814f020604f4066826908d2070a07ec2f303e903de17981aa80f3009403c40e387c2054206bc8530625030670f85351c4102d650f80c0814f11d432240058a6a125c002408f87c20612043c04f13b501f61f082a10536054c0a18d3880e70f1c07b84db001207d409d82471f321424286853b07b61d3408d84c102c5019650e8923022627f2031c043024d01664778e8d0836239201cc03919fd00ce00582528013002c00440138026177a016c9c9122243e40cf401d803a21fa012c00b0065008e02782a0802b0f8440f87ed01f21d52005c00b07c200542858051032e15cc0118495011d008e83980db03e9005600583e100e6101c00a83ff00462a443f19159102634048e0862102321624016820d0652005c012809b0d0e0642012c3e100462a4400584ab1026101c8138f3b036a39d4012402d87c2008c54880730fc6002c8ac88130c4204642c491c10956101c1ff8d01204e3cec2058263018613ac18a917f072e06d434580fb005a085c032805910721fbc0cf8223025e1b34299814a805b01cc50f8eeb0655008e039800b07fe098c20383dd018615cc09b8921048e0d1407b827b00c9002e1f080131e762a4403e800b204e008c13d8e7501fa009636a860301f62502011c3e100262a4400590f10a0a13643f186210166162400983e1001643c403e807304922a4413180a70a2a1d9c1828754801701cc03e84ad04920f840098a910016082c1248022801702d4039807d00260f8431084ad049200b45488263010e083400580b90246035c01280e3064e02cc03181010ea607043d440e38ece0c143a940d780e612b411440b5895a01cc03e82490026098c053c217018601941a2802500c7214c3be402384c6008a016c01303dd008e061833d00c9004e1ee807d016a00b400a8023002609f2011c07300c647041f08801067a041c27d850304f63bac3a382f7014e008c3f640a785360e9a016c07300c613ec0838503125e0d141238249040609ec0f1802d1dd609340538733081d02d603e807300c60f84083801301ee24843c4840102c202d48e087ec816b0f8439b82d70a3901f61f0850b00a20f84285801300e602d4047858300fa0652047c3e107ba142c0398063009e081c07b892108020582039c171011e05c406b83e10baa065c2558509002a014406180e306b20ffc1908d010cfa013c03940e38ae6035e1f081710a1502d605a806305b500b6482847c804b038c06b802d087611241f089c90c1a243c012819f03661a7c34e86d30e0a05947f9873f0b7e157422e90cd1361038e1f080e2805b203421d802d0ed604c444a816f055627220b7c5a503ea14043c5416587ca104c4e1413187c222e2016c43b08961de42d288fb0262067c3c5895702ca0d440cf88fb0f2a1e64016895082cb1e2c1558956826315d447d825312a2030c4ab87950f32067c1a8802c821b02b43308e9f02ca06c2082c40b0432162c086840b02f605bc04d81050262048c03d413383be378208bc3e1009e045c3c790950349))) (q (q (ReplayFast.packedGroup 6 0x397a001c3db000201b40298003001e2024092400f800201b400183350036004c007805506b201ac02b805f003e0084142847f1e22158c0ea823d0bce15fc34f8a490d0a10ec17582ef007a0abc079833302fe25f2029c0530002031421d806d066a006c009852f00aa01ac065805f05d21a7c34e871b0e0a444400fc281003d01ae862806c80a70004036800380d20d5412181f9050a013c029805701aa01ac001406d849201b40f080d500a60d44124806d03c2425402b406d8036004c000806d07b63adc141802280db0004062840700020314204810c8047013c02b80d5024a43fc011804f053243fc4f2406ba1b2191a02fc05f1481019e03a802e80cb00042f740498036005201ec347030d005e021804b0ac600c200ac0150532005414b80170091005600a89a3033e43e4483403980fe00f401c405d8066012c0908030808b246c77c40379e660b640c580451cb1000e00180368023004402e4063800605d202cc00300b10186001810e80bf000c03340218006008200ec0030039009e001802680b7000c4a540578006069202ac003037d014e001838a809b000c33b404b800606ba024c0030289011e00186c08087000c467403b8006239201ac00310d500ce00188ee8063000c746402f8006027a014c0030145008e00188b0803f000c4794015800a08e4005400598ca001460580290012001460580290002001e001850e800b002c0028c2b000e31bc632806118cd001600a800518d20edc632400589d6007c0028c570082002c00190bf00ea027c29a82f9001a00b40cc9174803f000c3584005800600143588c46800b008c61d801f004a31bc002800a804700940348003047a02a42e28c650046311a00fc01f01c9005600a8c6e80530f14637401f803e084c001802500d231bc63281ab0046311c13a83c51815008e637824b05060f04635805301a1007e005822d1855006600c81b700021c94292805f01fe00442b74019815e06da00bc001023d003e0008ffc8017002c71883c5001e334a005ce510002000c09f80030002099c004800b1c96334c1e18e308017002c05d400f8006005c1e08e4b02b201d4464802b007612840278083001e0064729400f801e15946b440198806391c06c838d0d5e19b400f80510031007e04f8c6d008200bc6b4401982be2084169891b088d005613d8014802f3944003c0010006001a00ac001000602fa007c00319a6003c728800104f6143a007c0030d62009c01580410aba05641e080751c96027c0bc84271f96003c169813308aa0ec481c84890345003e0018075013e057c01584a50022003c1eb81a706fa16444108de101b203bc723400f82be00ac01d8f01082e10940078e4680270004392400f81b22f7c410400180120f8429780250a7214ec019821304923e6408b804f002601cc007800d0162081c00f80710a1a09642668081116e1944027828f01120b0424d8ce7182233a40e4806d009a12dc0ab80c700621bec3808eb50c4a198c311806b0c723c6c80782b307d604740008b6d01b9004e00f802500123e6409a83e1009e2c0c28684db002610ec0d2838b0c2a11ac0df91bc8027012c26085f9049200442c4800d04021e5c22d815503ce1e3a007c4db0325001e00480be8007001c0018018800f005c0e68015000e078c009800f0136460c77580b701721c6402e400f8026000c01a800b001e0f84011802900ee010c70481811c1614d485c4013802617e42f88003006a0154042800f064e40640964043800600d4011802900ee002c7008dff18ae01246ea4029802e001c0f18003006a008c005800f0222038406f8147197a37fc1e28df48047003c0114003802e004c30085f10006003c0c740178026003c06d80030086003c00980170a9600a4114855d0d1615e41a28b57033d010e0458006802f003c1ae82290ea6003c00380170f51005600180070016003c1f080150136010c023824904520d14016819f0d9a20343a984ef0182158c2018e26808f004c2a88003001e3c6400c80130c02001c00a82750aa2000c0078f19039a010c06680cf01d2024c04d80990bf217c40058055025a091c8b183710d5a0d8407684e88087004c30085f10006003c110835d031e036a00cc00f00160f84110834500310056005800707ba0ff4404801480530d7478c80da8027004c005814d07ba002c0038013101100663d88056802b002c06240138026002c00a9015011900562038013000e033404d800f019e018c049800300160f8400a802900860ecc8c5842711860062021c02b00160be4021812b0f0231bc1db901518d1010e0158011000e033c06680030016003c1f0804305c20b5c172827501ce3954804839701922fdc0d64043801e0f848b9402988b6016a00ac00701320044049800f00f60df40a380cd0136033c03180030016005421d80fb081e056c076808c802b001c00780990022024c03d837d028e04e401a8335000e033404d800f019e018c015868b01060f8469c872f21861a8432b816905522552009c00f0006246c0098085000e033404d800f019e018c00a802a8027001c049800300160f84009827f04aa13847c080198c4202ca009c01308f2120400380cd0136003c06780930132000c00583e1005200d4356819d0c42006c0cd8481016605042d6810103420842009c003001e) (ReplayFast.packedGroup 4 0x38cc8be8e28804f00540ea8248801f03e41a58077001b001c0078015001a0922007c00d004a003c142400d800e00340f08014801b1024013800d00e6008c00f400d800e0034028833500aa0004015400d8812009c01280c50306100439985c1001a02f45d2402d80d2007a006c00d0505005e0f0801e8003000400b402b80020162014c00100590076000801c8047000402640218002011a00fc0010085006e000803a8033000401a4013800200ca008c0010061001e0008006801b09fc000800d00a20124020802f00de019c02d400d802a0784020827b004e00440008043002e01348c5800d1c02246c7784011800200ac19a8005006a010c094805c801b462c1d9845500cd000e0258001802a000c000800d004e0924007c105007e009c031400d80060064032800f0492010400883fd001a116c0338060801b0004007824900060f6c008800d08aa3c048c5401180060004008800d0765004602080670119003e00183db0002086408483ff001e00a400881991d6e0232008c00300320004022808c801f000c00c806502be06348588c011e02003c00880950045003e00082d9009e002c109852f00d2003c79984e303163972008c00300320b24011809d016a0042007c00b092e000416c804f042614bc16980691e6600dc27184110776)) (q (ReplayFast.packedGroup 2 0x52000c01f00aa006400886170026006c0158549000203e4028801c803f00b400a801f048607e400c801100264364010400b800a009c0058bf504920092000c2d30001007e1aa801e8017002c6ae40278016357a012c5350051002e00a800d03aa00e40278213004e009448581db0cce413c31480050016) (ReplayFast.packedGroup 1 0x1c000802300020cd400a8017049100060068001000a01dc00480190022003c094801d003605f42bf847f00050026004800b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26171 : (runProg 6 (evenMask 217) (s26171,get4 s26171 0) p26171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h30 h32 h38 h87 h88 h94 h96 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26171 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4362 u87 87) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R Z5359 u112 112),Z951,Z951⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6712,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3257 127),(R (R Z7642 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z244,(R Z4766 u124 124),Z244,Z244⟩,⟨(R Z1125 u88 88),(R (R Z5869 u112 112) u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,Z7817,Z3560,Z3560⟩⟩,⟨⟨(R Z485 u42 42),(R Z4916 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1334,(R Z6158 u116 116),Z1334,Z1334⟩,⟨Z2794,(R Z7044 u99 99),Z2794,Z2794⟩,Z3799⟩,⟨⟨(R Z720 u94 94),Z5186,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6499 u30 30) u94 94) u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z3025 63),(R Z7264 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4464 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z977 24),(R (R Z5427 u87 87) u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2318,(R Z6746 u68 68),Z2318,Z2318⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7683,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4786,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R (R Z5988 u30 30) u68 68) u94 94),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u49 Z2547 49),Z6909,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨(R u79 Z550 79),(R (R Z4950 u76 76) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,Z6220,Z1376,Z1376⟩,⟨Z2829,Z7116,Z2829,Z2829⟩,Z3864⟩,⟨⟨(R u79 Z749 79),(R (R Z5216 u87 87) u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1879 38),(R (R Z6531 u30 30) u94 94),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z3151 127),(R Z7340 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4684 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R (R Z5504 u87 87) u112 112) u124 124),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2352,(R Z6775 u68 68),Z2352,Z2352⟩,⟨Z3412,(R (R (R Z7709 u30 30) u94 94) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z349 u87 87),(R Z4812 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1268,Z6032,Z1268,Z1268⟩,⟨(R u113 Z2635 113),Z6974,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩,⟨⟨(R u15 Z630 15),(R (R Z5047 u76 76) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1401 32),(R (R Z6406 u30 30) u94 94),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2920 49),(R Z7171 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3922⟩,⟨⟨(R u79 Z786 79),(R Z5288 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1941 38),(R Z6566 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z3200 u30 30),(R Z7431 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4234⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4736 u76 76) u87 87),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1075 u87 87),(R (R Z5694 u107 107) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6826 u68 68) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,(R Z7744 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z437 65),(R Z4881 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,(R Z6092 u116 116),Z1302,Z1302⟩,⟨(R u113 Z2739 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨Z689,Z5075,Z689,Z689⟩,⟨Z1464,(R Z6456 u98 98),Z1464,Z1464⟩,⟨Z2976,(R (R (R Z7238 u30 30) u94 94) u98 98),Z2976,Z2976⟩,Z4032⟩,⟨⟨Z901,(R Z5324 u87 87),Z901,Z901⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6660,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z3229 u94 94),(R (R (R Z7585 u30 30) u94 94) u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u87 87),(R (R Z5404 u107 107) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6719 u68 68),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3264,(R (R Z7649 u98 98) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u38 Z262 38),Z4770,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1132 24),(R Z5956 u68 68),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u113 Z2534 113),Z6884,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3575⟩,⟨⟨Z502,(R Z4923 u76 76),Z502,Z502⟩,⟨Z1338,Z6166,Z1338,Z1338⟩,⟨(R Z2802 u102 102),(R (R Z7071 u30 30) u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3829⟩,⟨⟨(R u15 Z726 15),Z5191,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6510 u30 30) u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7287 u116 116),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4500 u112 112),Z35,Z35⟩,⟨(R u24 Z981 24),(R (R Z5439 u87 87) u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2330,(R Z6752 u68 68),Z2330,Z2330⟩,⟨Z3320,(R (R (R (R Z7688 u30 30) u94 94) u98 98) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z308 15),Z4794,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5994 u68 68) u99 99),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u49 Z2551 49),Z6916,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3633⟩,⟨⟨Z576,(R (R Z4963 u76 76) u87 87),Z576,Z576⟩,⟨Z1387,Z6232,Z1387,Z1387⟩,⟨(R u127 Z2846 127),(R (R Z7124 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩,⟨⟨(R u79 Z755 79),(R Z5221 u87 87),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R (R Z6536 u98 98) u99 99),Z1912,Z1912⟩,⟨(R u127 Z3162 127),(R (R Z7345 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4704 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z5508 u87 87) u124 124),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2362 38),(R Z6789 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3420,(R (R Z7721 u30 30) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u24 Z365 24),(R Z4820 u107 107),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1282,Z6056,Z1282,Z1282⟩,⟨(R Z2670 u36 36),Z6981,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3701⟩,⟨⟨(R u15 Z634 15),(R (R Z5053 u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1407 32),(R Z6414 u99 99),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2932 49),(R Z7185 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3970⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5307 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6588 u99 99),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z3208,(R (R Z7436 u30 30) u94 94),Z3208,Z3208⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4747 u76 76) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1080 24),(R Z5828 u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6831 u30 30) u68 68) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,(R Z7755 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z447 65),(R Z4894 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1309 u30 30),Z6110,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2750,Z7012,Z2750,Z2750⟩,Z3761⟩,⟨⟨(R Z695 u30 30),(R Z5088 u87 87),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1491,Z6472,Z1491,Z1491⟩,⟨(R u106 Z2997 106),(R (R (R Z7245 u30 30) u94 94) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4044 u124 124)⟩,⟨⟨Z905,Z5332,Z905,Z905⟩,⟨Z2096,Z6668,Z2096,Z2096⟩,⟨(R u63 Z3238 63),(R Z7591 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4404,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u87 87),Z5411,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2203,(R Z6727 u68 68),Z2203,Z2203⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7656 u99 99),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z275,(R Z4778 u107 107),Z275,Z275⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5962 u68 68),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u113 Z2538 113),(R Z6891 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩,⟨⟨(R Z506 u76 76),(R Z4934 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1343,(R (R Z6192 u30 30) u94 94),Z1343,Z1343⟩,⟨Z2806,(R Z7098 u99 99),Z2806,Z2806⟩,Z3847⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5195,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1786 u36 36),(R (R Z6519 u30 30) u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z3095 u44 44),Z7292,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R (R Z5450 u87 87) u112 112),Z985,Z985⟩,⟨Z2342,(R Z6760 u68 68),Z2342,Z2342⟩,⟨Z3327,(R (R (R (R Z7694 u30 30) u94 94) u98 98) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z317 15),Z4798,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1236,(R Z6015 u68 68),Z1236,Z1236⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6923 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3642⟩,⟨⟨(R Z588 u44 44),(R (R Z4975 u76 76) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1392,Z6302,Z1392,Z1392⟩,⟨Z2860,(R Z7129 u98 98),Z2860,Z2860⟩,Z3880⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5231 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1922 u102 102),(R Z6548 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3166 127),(R (R Z7352 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4716 u112 112) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z5580,Z1048,Z1048⟩,⟨(R Z2371 u42 42),(R Z6814 u68 68),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3451,(R (R (R Z7730 u30 30) u94 94) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4824 u124 124),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1287,(R Z6063 u98 98),Z1287,Z1287⟩,⟨(R u49 Z2706 49),(R (R Z6988 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718⟩,⟨⟨(R u79 Z648 79),(R Z5067 u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1413 32),Z6436,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2952 113),(R Z7218 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3982⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5311,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1996,(R Z6598 u99 99),Z1996,Z1996⟩,⟨Z3215,(R (R Z7443 u30 30) u94 94),Z3215,Z3215⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4751,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1092 24),(R (R Z5853 u107 107) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6838 u30 30) u68 68) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3501,(R (R Z7766 u98 98) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z455,(R (R Z4899 u112 112) u124 124),Z455,Z455⟩,⟨Z1316,(R (R Z6126 u30 30) u94 94),Z1316,Z1316⟩,⟨(R u38 Z2769 38),(R Z7031 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3765⟩,⟨⟨Z704,(R Z5101 u87 87),Z704,Z704⟩,⟨(R Z1495 u94 94),Z6486,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z3009,(R Z7249 u98 98),Z3009,Z3009⟩,(R Z4056 u76 76)⟩,⟨⟨Z912,Z5337,Z912,Z912⟩,⟨(R Z2107 u42 42),(R Z6692 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3249 127),Z7621,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4338 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z5415 u124 124),Z973,Z973⟩,⟨Z2300,(R Z6736 u68 68),Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R Z7664 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z285,(R Z4782 u124 124),Z285,Z285⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5982 u68 68),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u49 Z2543 49),Z6904,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3613⟩,⟨⟨(R u15 Z518 15),(R Z4938 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R Z6198 u99 99),Z1369,Z1369⟩,⟨(R u63 Z2815 63),(R Z7109 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3859⟩,⟨⟨(R u79 Z745 79),Z5207,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R (R Z6526 u30 30) u94 94),Z1871,Z1871⟩,⟨(R u63 Z3126 63),(R Z7333 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4123⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4644 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z989 24),(R (R Z5496 u87 87) u107 107),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2347,(R Z6767 u68 68),Z2347,Z2347⟩,⟨Z3357,(R (R (R Z7701 u30 30) u94 94) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4807 u87 87) u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,(R Z6023 u68 68),Z1262,Z1262⟩,⟨(R u49 Z2598 49),(R (R Z6960 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3672⟩,⟨⟨Z618,(R (R Z4989 u76 76) u124 124),Z618,Z618⟩,⟨Z1397,Z6336,Z1397,Z1397⟩,⟨(R u104 Z2888 104),(R Z7144 u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3885⟩,⟨⟨(R u15 Z765 15),(R Z5245 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1931 38),(R (R Z6559 u98 98) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3188,(R (R Z7423 u30 30) u94 94),Z3188,Z3188⟩,Z4188⟩⟩,⟨⟨⟨Z146,(R Z4732 u124 124),Z146,Z146⟩,⟨(R Z1070 u87 87),(R (R Z5639 u107 107) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2393 106),(R (R Z6819 u68 68) u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3458,(R (R Z7737 u98 98) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z415 1),(R Z4836 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1292,Z6079,Z1292,Z1292⟩,⟨(R u113 Z2731 113),(R (R Z6992 u98 98) u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3735⟩,⟨⟨(R u79 Z659 79),(R Z5071 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z6450 u30 30) u94 94),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2958 113),Z7230,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3994⟩,⟨⟨Z886,(R Z5315 u87 87),Z886,Z886⟩,⟨(R Z2029 u99 99),Z6615,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z3225 u94 94),(R (R (R Z7578 u30 30) u94 94) u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩,(R Z4297 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4755,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1112,(R (R Z5864 u112 112) u124 124),Z1112,Z1112⟩,⟨(R u113 Z2526 113),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7792 u99 99),Z3536,Z3536⟩⟩,⟨⟨Z471,(R Z4903 u124 124),Z471,Z471⟩,⟨Z1323,(R Z6136 u99 99),Z1323,Z1323⟩,⟨Z2783,Z7038,Z2783,Z2783⟩,Z3774⟩,⟨⟨Z712,(R Z5123 u112 112),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3018,(R Z7256 u98 98),Z3018,Z3018⟩,(R (R Z4064 u76 76) u87 87)⟩,⟨⟨Z917,Z5349,Z917,Z917⟩,⟨(R u106 Z2119 106),(R Z6704 u116 116),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3253 127),(R (R Z7635 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4354 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4364 u87 87) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z5360,Z952,Z952⟩,⟨(R u106 Z2168 106),(R Z6713 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3260 127),(R (R Z7643 u98 98) u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z247,Z4767,Z247,Z247⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5870 u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u113 Z2531 113),(R Z6879 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3561,(R Z7849 u116 116),Z3561,Z3561⟩⟩,⟨⟨Z491,(R (R Z4917 u76 76) u112 112),Z491,Z491⟩,⟨(R Z1335 u94 94),(R Z6160 u116 116),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2797,Z7045,Z2797,Z2797⟩,Z3800⟩,⟨⟨(R Z721 u94 94),(R Z5187 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6500 u30 30) u94 94) u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3037 63),Z7268,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4466,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,(R Z5428 u87 87),Z978,Z978⟩,⟨Z2319,(R Z6747 u68 68),Z2319,Z2319⟩,⟨Z3317,Z7684,Z3317,Z3317⟩⟩,⟨⟨(R Z297 u102 102),Z4787,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z5990 u68 68) u98 98),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u49 Z2548 49),Z6911,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3619⟩,⟨⟨(R u79 Z555 79),(R Z4951 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1377,(R Z6222 u116 116),Z1377,Z1377⟩,⟨(R u127 Z2834 127),(R (R (R Z7118 u30 30) u94 94) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩,⟨⟨(R u79 Z750 79),(R (R Z5218 u87 87) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R (R Z6532 u30 30) u94 94),Z1885,Z1885⟩,⟨(R u127 Z3152 127),Z7341,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4688 u107 107) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R Z5505 u87 87) u112 112),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z2356 38),(R (R Z6776 u68 68) u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3413,(R (R Z7710 u30 30) u94 94),Z3413,Z3413⟩⟩,⟨⟨Z353,Z4813,Z353,Z353⟩,⟨Z1273,Z6036,Z1273,Z1273⟩,⟨(R (R Z2645 u99 99) u116 116),Z6978,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3686⟩,⟨⟨(R u15 Z631 15),(R Z5050 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1404,(R (R Z6408 u30 30) u94 94),Z1404,Z1404⟩,⟨(R u49 Z2921 49),Z7176,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3950 u107 107)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5299 u107 107) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1942 38),(R Z6568 u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z3201 u30 30),Z7432,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4737 u76 76),Z194,Z194⟩,⟨Z1076,(R (R Z5703 u112 112) u124 124),Z1076,Z1076⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6827 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,(R (R Z7745 u98 98) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4890 u107 107) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1303,Z6096,Z1303,Z1303⟩,⟨(R u113 Z2743 113),(R Z6999 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3758⟩,⟨⟨(R Z692 u30 30),(R Z5084 u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6458 u99 99),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2978,(R (R (R Z7239 u30 30) u94 94) u99 99),Z2978,Z2978⟩,(R Z4036 u112 112)⟩,⟨⟨Z902,(R (R Z5325 u87 87) u124 124),Z902,Z902⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6663 u116 116),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3232 63),(R (R Z7586 u30 30) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z965 u87 87),(R Z5405 u107 107),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z6720 u30 30) u68 68) u94 94),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3265 63),(R Z7650 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4771,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1135 24),(R Z5958 u68 68),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u113 Z2535 113),Z6885,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3577⟩,⟨⟨(R u106 Z503 106),(R Z4924 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1339 u94 94),Z6184,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2803 u102 102),(R Z7072 u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3830⟩,⟨⟨(R u15 Z727 15),(R Z5192 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6511 u30 30) u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3073,Z7288,Z3073,Z3073⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4502,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z982 24),(R Z5440 u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2331,(R (R (R Z6753 u30 30) u68 68) u94 94),Z2331,Z2331⟩,⟨Z3323,(R (R (R Z7689 u30 30) u94 94) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z309 15),(R Z4795 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z6000 u68 68),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u113 Z2572 113),Z6920,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3637⟩,⟨⟨Z579,(R (R (R Z4964 u76 76) u87 87) u124 124),Z579,Z579⟩,⟨Z1388,(R (R Z6250 u30 30) u94 94),Z1388,Z1388⟩,⟨(R u127 Z2849 127),(R (R (R Z7125 u30 30) u94 94) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3875⟩,⟨⟨(R u79 Z757 79),Z5223,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R Z6539 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3163 127),(R (R Z7349 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5519 u124 124),Z1023,Z1023⟩,⟨(R u38 Z2363 38),(R (R (R Z6807 u30 30) u68 68) u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3432,(R (R (R Z7727 u30 30) u94 94) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z375 u40 40),Z4821,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1283,(R (R Z6058 u30 30) u94 94),Z1283,Z1283⟩,⟨(R Z2671 u36 36),(R (R (R Z6982 u30 30) u94 94) u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3703⟩,⟨⟨(R u79 Z645 79),(R (R Z5054 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1410,Z6418,Z1410,Z1410⟩,⟨(R u113 Z2940 113),(R (R Z7191 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5308 u112 112) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6590 u99 99) u116 116),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z3209,(R (R Z7440 u30 30) u94 94),Z3209,Z3209⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4748 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1082,(R Z5832 u112 112),Z1082,Z1082⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z6835 u30 30) u68 68) u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3495,(R (R Z7763 u98 98) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z449 65),(R Z4896 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1310 u30 30),Z6118,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2753,(R Z7013 u116 116),Z2753,Z2753⟩,Z3762⟩,⟨⟨(R Z696 u30 30),(R (R Z5098 u87 87) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1492,Z6479,Z1492,Z1492⟩,⟨Z2998,(R (R Z7246 u30 30) u94 94),Z2998,Z2998⟩,Z4048⟩,⟨⟨Z907,(R Z5334 u107 107),Z907,Z907⟩,⟨Z2099,Z6670,Z2099,Z2099⟩,⟨(R u63 Z3241 63),(R Z7596 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4314 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4408 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5412 u112 112),Z970,Z970⟩,⟨(R Z2212 u44 44),(R Z6729 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3269 63),(R (R Z7657 u99 99) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z276,Z4779,Z276,Z276⟩,⟨(R u24 Z1185 24),(R Z5964 u68 68),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u113 Z2540 113),(R Z6892 u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3591⟩,⟨⟨Z512,(R (R Z4935 u76 76) u124 124),Z512,Z512⟩,⟨Z1355,(R Z6194 u98 98),Z1355,Z1355⟩,⟨(R u63 Z2808 63),(R Z7104 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3848⟩,⟨⟨(R u79 Z742 79),Z5196,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R Z6520 u30 30) u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z3096 u44 44),(R (R Z7296 u30 30) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4628 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5451 u87 87),Z986,Z986⟩,⟨Z2343,(R (R Z6761 u68 68) u116 116),Z2343,Z2343⟩,⟨Z3328,(R (R (R Z7695 u30 30) u94 94) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z318 15),(R Z4799 u87 87),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1254,(R Z6016 u68 68),Z1254,Z1254⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,Z3644⟩,⟨⟨(R Z589 u44 44),(R Z4976 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1393,(R (R Z6306 u30 30) u94 94),Z1393,Z1393⟩,⟨(R u24 Z2866 24),(R Z7133 u98 98),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3881⟩,⟨⟨(R u15 Z762 15),Z5232,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z6555 u98 98),Z1923,Z1923⟩,⟨Z3175,(R Z7354 u98 98),Z3175,Z3175⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4720 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R Z5581 u112 112),Z1057,Z1057⟩,⟨(R u106 Z2380 106),(R Z6816 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3452,(R (R (R Z7731 u30 30) u94 94) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z406,Z4825,Z406,Z406⟩,⟨Z1288,(R Z6064 u98 98),Z1288,Z1288⟩,⟨(R u49 Z2707 49),(R (R (R Z6989 u30 30) u94 94) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨(R u79 Z656 79),Z5068,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1414,(R Z6438 u116 116),Z1414,Z1414⟩,⟨(R u113 Z2953 113),(R Z7224 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3986⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5312 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),Z6607,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3217,(R Z7452 u98 98),Z3217,Z3217⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4752,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R Z5857 u107 107) u112 112),Z1095,Z1095⟩,⟨(R u49 Z2511 49),(R (R Z6840 u68 68) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R (R Z7767 u98 98) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z459,(R Z4900 u112 112),Z459,Z459⟩,⟨Z1317,(R (R Z6128 u30 30) u94 94),Z1317,Z1317⟩,⟨(R u38 Z2770 38),Z7032,(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3767⟩,⟨⟨Z706,Z5110,Z706,Z706⟩,⟨(R Z1496 u94 94),Z6488,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 Z3010 106),(R Z7253 u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4058 u76 76)⟩,⟨⟨Z913,Z5339,Z913,Z913⟩,⟨(R Z2108 u42 42),Z6695,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3250 127),(R Z7631 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4348 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4448 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z5416,Z974,Z974⟩,⟨Z2314,(R (R (R Z6737 u30 30) u68 68) u94 94),Z2314,Z2314⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7665,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z287,Z4783,Z287,Z287⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5984 u68 68),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u49 Z2544 49),Z6905,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨(R u15 Z519 15),(R Z4939 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,Z6204,Z1370,Z1370⟩,⟨(R u63 Z2820 63),Z7110,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3860⟩,⟨⟨(R u79 Z746 79),(R Z5208 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),(R (R Z6527 u30 30) u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z3127 63),(R Z7334 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R (R Z5499 u87 87) u112 112),Z990,Z990⟩,⟨Z2348,(R (R (R Z6768 u30 30) u68 68) u94 94),Z2348,Z2348⟩,⟨Z3359,(R (R (R (R Z7702 u30 30) u94 94) u99 99) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4809 u87 87) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1264,(R Z6024 u68 68),Z1264,Z1264⟩,⟨(R u49 Z2606 49),(R Z6968 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3679⟩,⟨⟨(R u15 Z619 15),(R (R Z5000 u76 76) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1398,Z6344,Z1398,Z1398⟩,⟨(R u104 Z2899 104),Z7148,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3894⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5254 u112 112),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1932 38),(R (R Z6560 u98 98) u116 116),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3194,(R Z7424 u98 98),Z3194,Z3194⟩,Z4190⟩⟩,⟨⟨⟨Z152,(R Z4733 u76 76),Z152,Z152⟩,⟨(R Z1071 u87 87),(R Z5647 u112 112),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6820 u68 68) u99 99),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3460,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z426 1),(R Z4845 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,Z6086,Z1296,Z1296⟩,⟨(R u113 Z2732 113),(R Z6993 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3739⟩,⟨⟨(R u79 Z660 79),Z5072,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z6452 u30 30) u94 94),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2961,Z7234,Z2961,Z2961⟩,Z3996⟩,⟨⟨Z887,(R Z5319 u87 87),Z887,Z887⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6616,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3226 u94 94),(R (R (R Z7579 u30 30) u94 94) u99 99),(R Z3226 u94 94),(R Z3226 u94 94)⟩,(R Z4298 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1121,(R Z5865 u112 112),Z1121,Z1121⟩,⟨(R u113 Z2527 113),(R (R Z6846 u68 68) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3540,(R Z7812 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R Z482 u42 42),(R Z4904 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1324,Z6140,Z1324,Z1324⟩,⟨Z2788,Z7041,Z2788,Z2788⟩,Z3793⟩,⟨⟨Z715,(R Z5168 u112 112),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6495 u30 30) u94 94) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3019 63),(R Z7257 u99 99),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4068 u76 76)⟩,⟨⟨Z935,(R Z5350 u124 124),Z935,Z935⟩,⟨(R Z2135 u107 107),(R Z6706 u116 116),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3254 127),(R (R Z7639 u30 30) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4356 u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4366 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z953,(R Z5393 u112 112),Z953,Z953⟩,⟨(R u106 Z2172 106),(R Z6714 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3261 127),(R Z7644 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u38 Z256 38),Z4768,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5871 u112 112) u124 124),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u113 Z2532 113),(R Z6880 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3566,(R Z7850 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u106 Z492 106),(R Z4920 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1336 u94 94),Z6163,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2800 u102 102),(R Z7050 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3820⟩,⟨⟨(R Z722 u94 94),(R (R Z5188 u112 112) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6503 u30 30) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z3057 127),(R Z7269 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4468,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R (R Z5429 u87 87) u124 124),Z979,Z979⟩,⟨Z2326,(R Z6748 u68 68),Z2326,Z2326⟩,⟨Z3318,(R Z7685 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z298 u102 102),Z4791,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1198 24),(R (R Z5991 u68 68) u98 98),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u49 Z2549 49),Z6913,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4952 u76 76) u87 87),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1381,(R Z6224 u116 116),Z1381,Z1381⟩,⟨(R u127 Z2837 127),(R (R (R Z7119 u30 30) u94 94) u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩,⟨⟨(R u79 Z751 79),(R Z5219 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1891,(R (R Z6534 u98 98) u99 99),Z1891,Z1891⟩,⟨(R u127 Z3153 127),(R (R (R Z7343 u30 30) u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4692 u107 107),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1020 u68 68) u116 116),(R (R Z5506 u87 87) u124 124),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u38 Z2357 38),(R Z6781 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3417,(R (R Z7711 u30 30) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z356 24),Z4814,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1274,Z6054,Z1274,Z1274⟩,⟨Z2658,(R Z6979 u116 116),Z2658,Z2658⟩,Z3697⟩,⟨⟨(R u15 Z632 15),(R (R Z5051 u76 76) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1405 32),(R Z6410 u98 98),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2926 49),(R (R Z7177 u30 30) u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3954⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5303 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),(R Z6579 u99 99),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z3202 u30 30),(R (R (R Z7434 u30 30) u94 94) u98 98),(R Z3202 u30 30),(R Z3202 u30 30)⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4738 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),(R Z5704 u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z6829 u30 30) u68 68) u94 94) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,(R Z7746 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z441 65),(R Z4891 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z6098,Z1304,Z1304⟩,⟨(R u113 Z2744 113),(R Z7000 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3759⟩,⟨⟨Z693,Z5085,Z693,Z693⟩,⟨(R (R Z1471 u30 30) u31 31),Z6462,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R Z2989 u42 42),(R (R Z7240 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4038⟩,⟨⟨Z903,(R Z5326 u87 87),Z903,Z903⟩,⟨Z2083,(R Z6664 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3233 63),(R (R Z7587 u30 30) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4400 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u87 87),(R Z5408 u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u106 Z2181 106),(R (R Z6721 u68 68) u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3266 63),(R Z7651 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4772,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1148,(R Z5959 u68 68),Z1148,Z1148⟩,⟨(R u113 Z2536 113),Z6889,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R u106 Z504 106),(R Z4932 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1340 u94 94),Z6186,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2804 u102 102),(R (R Z7096 u30 30) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3842⟩,⟨⟨(R u15 Z731 15),(R Z5193 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6512 u30 30) u94 94),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z3086,(R Z7290 u116 116),Z3086,Z3086⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4506 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z983 24),(R (R Z5441 u87 87) u124 124),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2338,(R (R Z6754 u68 68) u98 98),Z2338,Z2338⟩,⟨Z3324,(R (R (R Z7691 u30 30) u94 94) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z314 15),Z4796,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1205 24),(R Z6007 u68 68),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u113 Z2574 113),(R (R Z6921 u30 30) u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3639⟩,⟨⟨Z586,(R (R Z4965 u76 76) u87 87),Z586,Z586⟩,⟨Z1389,(R (R Z6252 u30 30) u94 94),Z1389,Z1389⟩,⟨(R Z2855 u87 87),(R (R Z7126 u30 30) u94 94),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3878⟩,⟨⟨(R u15 Z759 15),Z5227,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R Z6540 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3164 127),(R (R (R Z7350 u30 30) u94 94) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4710 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5574 u107 107),Z1025,Z1025⟩,⟨Z2364,(R (R Z6808 u68 68) u98 98),Z2364,Z2364⟩,⟨Z3434,(R (R Z7728 u30 30) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u104 Z383 104),(R Z4822 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1285,(R (R Z6059 u30 30) u94 94),Z1285,Z1285⟩,⟨Z2700,(R (R (R Z6983 u30 30) u94 94) u99 99),Z2700,Z2700⟩,Z3704⟩,⟨⟨(R u79 Z646 79),(R Z5058 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1411 32),Z6420,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2943 113),(R (R Z7216 u30 30) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5309 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6595 u99 99),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z3211,(R (R (R Z7441 u30 30) u94 94) u116 116),Z3211,Z3211⟩,(R Z4254 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4749 u76 76) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1088 24),(R (R Z5833 u112 112) u124 124),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2477 u44 44),(R (R (R (R Z6836 u30 30) u68 68) u94 94) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3496,(R Z7764 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z450 65),Z4897,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1311 u30 30),Z6122,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u38 Z2761 38),Z7014,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3763⟩,⟨⟨(R Z697 u30 30),(R Z5099 u87 87),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1493,Z6480,Z1493,Z1493⟩,⟨(R u106 Z3001 106),(R (R Z7247 u30 30) u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R Z4050 u76 76)⟩,⟨⟨Z908,Z5335,Z908,Z908⟩,⟨(R Z2104 u42 42),Z6672,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7604 u99 99),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,(R Z4316 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4418,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z971 24),(R (R Z5413 u112 112) u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2214 u44 44),(R Z6731 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7658 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z281,(R Z4780 u112 112),Z281,Z281⟩,⟨(R u24 Z1186 24),(R Z5978 u68 68),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2541,Z6893,Z2541,Z2541⟩,Z3593⟩,⟨⟨(R u15 Z513 15),(R Z4936 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1364 u31 31),(R Z6195 u98 98),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 Z2811 63),(R (R Z7107 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3854⟩,⟨⟨(R u79 Z743 79),(R Z5204 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z6522 u30 30) u94 94) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z3097 u44 44),(R (R Z7321 u30 30) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4121⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z987 24),(R (R Z5484 u87 87) u112 112),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2344,(R Z6762 u68 68),Z2344,Z2344⟩,⟨Z3351,(R (R (R Z7696 u30 30) u94 94) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z320 15),(R Z4800 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z6019 u68 68) u116 116),Z1259,Z1259⟩,⟨(R u49 Z2595 49),(R (R Z6935 u30 30) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3647⟩,⟨⟨(R Z590 u44 44),(R (R Z4977 u76 76) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,(R (R Z6308 u30 30) u94 94),Z1394,Z1394⟩,⟨(R u24 Z2872 24),(R Z7135 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3882⟩,⟨⟨(R u15 Z763 15),(R Z5241 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1929 38),(R Z6556 u98 98),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3177,(R Z7392 u116 116),Z3177,Z3177⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4724 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,(R Z5583 u112 112),Z1058,Z1058⟩,⟨(R u106 Z2381 106),(R Z6817 u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3454,(R (R Z7732 u30 30) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z411 1),(R Z4834 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1290,(R Z6067 u99 99),Z1290,Z1290⟩,⟨(R u49 Z2719 49),(R (R Z6990 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3722⟩,⟨⟨(R u79 Z657 79),(R Z5069 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1422,Z6444,Z1422,Z1422⟩,⟨(R u113 Z2955 113),(R (R Z7227 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3990 u87 87)⟩,⟨⟨Z864,(R Z5313 u87 87),Z864,Z864⟩,⟨(R u104 Z2006 104),Z6608,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3220,(R (R Z7567 u30 30) u94 94),Z3220,Z3220⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4753 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z5859 u107 107) u112 112),Z1108,Z1108⟩,⟨(R u49 Z2524 49),(R (R Z6842 u68 68) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7768 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z460,(R Z4901 u124 124),Z460,Z460⟩,⟨Z1318,(R Z6131 u98 98),Z1318,Z1318⟩,⟨(R u38 Z2773 38),(R Z7034 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3771⟩,⟨⟨Z708,(R Z5111 u112 112),Z708,Z708⟩,⟨(R Z1497 u94 94),Z6490,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z3011 106),(R (R Z7254 u98 98) u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4060 u76 76)⟩,⟨⟨Z914,(R Z5346 u107 107),Z914,Z914⟩,⟨(R u106 Z2115 106),Z6696,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3251 127),(R (R (R Z7633 u30 30) u94 94) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4350 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z975 24),(R Z5417 u124 124),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2316,(R (R Z6738 u68 68) u98 98),Z2316,Z2316⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7666,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z290,(R Z4784 u87 87),Z290,Z290⟩,⟨(R u24 Z1192 24),(R (R (R Z5986 u30 30) u68 68) u94 94),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u49 Z2545 49),(R (R Z6906 u30 30) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3615⟩,⟨⟨(R u15 Z525 15),(R (R Z4948 u76 76) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1371,Z6211,Z1371,Z1371⟩,⟨(R u63 Z2821 63),Z7114,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3861⟩,⟨⟨(R u79 Z747 79),(R Z5209 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),(R (R Z6528 u30 30) u94 94),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z3128 63),Z7335,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4676 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R Z5502 u87 87),Z998,Z998⟩,⟨(R u38 Z2350 38),(R (R Z6769 u68 68) u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3395,(R (R (R Z7703 u30 30) u94 94) u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z341 79),(R Z4810 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1265,(R Z6026 u68 68),Z1265,Z1265⟩,⟨(R u49 Z2610 49),(R (R Z6971 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),(R (R Z5034 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1399 32),Z6346,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7150,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3902⟩,⟨⟨(R u15 Z767 15),Z5255,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1933 38),(R Z6563 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3198,Z7426,Z3198,Z3198⟩,(R Z4194 u87 87)⟩⟩,⟨⟨⟨Z158,(R Z4734 u76 76),Z158,Z158⟩,⟨(R Z1072 u87 87),(R Z5649 u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2401,(R Z6821 u68 68),Z2401,Z2401⟩,⟨Z3462,(R (R Z7739 u98 98) u99 99),Z3462,Z3462⟩⟩,⟨⟨Z429,Z4846,Z429,Z429⟩,⟨Z1297,Z6088,Z1297,Z1297⟩,⟨(R u113 Z2733 113),(R Z6995 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3742⟩,⟨⟨Z669,(R Z5073 u87 87),Z669,Z669⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z6454 u98 98),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2965,(R Z7235 u116 116),Z2965,Z2965⟩,Z4002⟩,⟨⟨Z888,(R Z5322 u87 87),Z888,Z888⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6620 u116 116),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z3227 u94 94),(R (R Z7580 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩,(R Z4299 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4764 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5867,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u113 Z2528 113),(R Z6859 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3547,Z7813,Z3547,Z3547⟩⟩,⟨⟨(R Z483 u42 42),(R Z4905 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1328,Z6147,Z1328,Z1328⟩,⟨Z2790,(R (R Z7042 u30 30) u94 94),Z2790,Z2790⟩,Z3794⟩,⟨⟨(R Z718 u94 94),(R (R Z5179 u107 107) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u63 Z3023 63),(R Z7259 u99 99),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4072 u76 76)⟩,⟨⟨Z940,Z5351,Z940,Z940⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6708 u116 116),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3255 127),(R (R (R Z7640 u30 30) u94 94) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4358 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4368 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z963,Z5394,Z963,Z963⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6718 u68 68),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3263 127),(R Z7648 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u38 Z257 38),(R Z4769 u87 87),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨(R u24 Z1130 24),(R Z5955 u68 68),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u113 Z2533 113),(R Z6883 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R Z7852 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4922 u76 76) u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1337 u94 94),Z6164,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2801,(R (R Z7057 u30 30) u94 94),Z2801,Z2801⟩,Z3823⟩,⟨⟨(R Z723 u94 94),(R Z5189 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6504 u30 30) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3062 127),Z7270,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z5430 u87 87),Z980,Z980⟩,⟨Z2329,(R Z6751 u68 68),Z2329,Z2329⟩,⟨Z3319,Z7687,Z3319,Z3319⟩⟩,⟨⟨(R Z299 u102 102),(R Z4793 u107 107),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z5992 u68 68) u98 98),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u49 Z2550 49),Z6915,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3632⟩,⟨⟨Z567,(R (R (R Z4962 u76 76) u87 87) u112 112),Z567,Z567⟩,⟨Z1382,Z6228,Z1382,Z1382⟩,⟨(R u127 Z2840 127),(R (R Z7120 u30 30) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3873⟩,⟨⟨(R u79 Z754 79),(R (R Z5220 u87 87) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z6535 u98 98) u99 99),Z1911,Z1911⟩,⟨(R u127 Z3154 127),(R (R (R Z7344 u30 30) u94 94) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4140⟩⟩,⟨⟨⟨Z88,(R Z4696 u112 112),Z88,Z88⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5507 u87 87),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2358,(R (R (R Z6782 u30 30) u68 68) u94 94),Z2358,Z2358⟩,⟨Z3418,(R (R (R Z7720 u30 30) u94 94) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u24 Z359 24),Z4818,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1277,Z6055,Z1277,Z1277⟩,⟨Z2669,Z6980,Z2669,Z2669⟩,Z3699⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1406 32),(R Z6412 u98 98),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2929 49),(R Z7178 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z3958 u112 112)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5306,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),(R Z6587 u99 99),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3203 u30 30),(R (R (R Z7435 u30 30) u94 94) u99 99),(R Z3203 u30 30),(R Z3203 u30 30)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4746 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),(R (R Z5824 u107 107) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z6830 u30 30) u68 68) u94 94) u99 99),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,(R Z7747 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z446 65),(R Z4893 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1308,Z6104,Z1308,Z1308⟩,⟨(R u113 Z2745 113),(R Z7005 u99 99),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3760⟩,⟨⟨(R Z694 u30 30),(R Z5086 u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1490,Z6470,Z1490,Z1490⟩,⟨(R Z2990 u42 42),(R (R Z7244 u30 30) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4040⟩,⟨⟨Z904,Z5328,Z904,Z904⟩,⟨Z2095,Z6667,Z2095,Z2095⟩,⟨(R u63 Z3237 63),(R Z7589 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4402,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5409,Z967,Z967⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6723 u68 68),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3267 63),(R Z7652 u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u38 Z267 38),Z4776,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1155 u31 31),(R Z5960 u68 68),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u113 Z2537 113),(R (R Z6890 u30 30) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩,⟨⟨(R u106 Z505 106),(R (R Z4933 u76 76) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1341,(R (R Z6190 u30 30) u94 94),Z1341,Z1341⟩,⟨(R Z2805 u102 102),(R Z7097 u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3843⟩,⟨⟨(R u15 Z732 15),Z5194,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,(R (R Z6518 u30 30) u94 94),Z1783,Z1783⟩,⟨(R Z3094 u44 44),(R Z7291 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4508 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z5442 u87 87),Z984,Z984⟩,⟨Z2339,(R Z6756 u68 68),Z2339,Z2339⟩,⟨Z3325,(R (R (R Z7693 u30 30) u94 94) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z315 15),(R Z4797 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R Z6008 u68 68),Z1235,Z1235⟩,⟨(R u113 Z2576 113),(R Z6922 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3641⟩,⟨⟨(R Z587 u44 44),(R Z4966 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1390,Z6298,Z1390,Z1390⟩,⟨Z2859,(R (R Z7127 u30 30) u94 94),Z2859,Z2859⟩,Z3879⟩,⟨⟨(R u15 Z760 15),Z5230,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),(R Z6547 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3165 127),(R (R Z7351 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4712 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1046,(R Z5577 u112 112),Z1046,Z1046⟩,⟨(R u38 Z2368 38),(R Z6812 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3437,(R (R Z7729 u30 30) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u104 Z394 104),Z4823,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1286,(R (R Z6060 u30 30) u94 94),Z1286,Z1286⟩,⟨(R u49 Z2701 49),(R (R Z6984 u30 30) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3716⟩,⟨⟨(R u79 Z647 79),Z5059,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1412 32),Z6426,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2947 113),(R Z7217 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3980⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5310 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6596 u99 99),Z1977,Z1977⟩,⟨Z3214,(R (R Z7442 u30 30) u94 94),Z3214,Z3214⟩,Z4258⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4750 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1089 24),(R Z5834 u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2478 u40 40),(R (R (R Z6837 u30 30) u68 68) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3498,(R Z7765 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z452 65),(R Z4898 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1314 u30 30),Z6124,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u38 Z2767 38),Z7015,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3764⟩,⟨⟨Z702,(R (R Z5100 u87 87) u124 124),Z702,Z702⟩,⟨(R Z1494 u94 94),(R Z6482 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u106 Z3008 106),(R (R Z7248 u98 98) u99 99),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4052 u76 76)⟩,⟨⟨Z911,(R Z5336 u112 112),Z911,Z911⟩,⟨(R Z2105 u42 42),(R Z6691 u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3248 127),(R Z7620 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4322 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z5414 u112 112),Z972,Z972⟩,⟨Z2295,(R Z6735 u68 68),Z2295,Z2295⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7663,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z284,Z4781,Z284,Z284⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5980 u68 68),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u49 Z2542 49),Z6899,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3595⟩,⟨⟨(R u15 Z517 15),(R (R Z4937 u76 76) u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1366 u31 31),(R Z6196 u98 98),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u63 Z2814 63),(R Z7108 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩,⟨⟨(R u79 Z744 79),Z5205,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z6523 u30 30) u94 94) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3124,(R (R Z7332 u30 30) u94 94),Z3124,Z3124⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4636 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z988 24),(R (R (R Z5495 u87 87) u107 107) u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2345,(R Z6763 u68 68),Z2345,Z2345⟩,⟨Z3352,(R (R (R Z7697 u30 30) u94 94) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z328 79),(R Z4801 u87 87),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R (R Z6020 u68 68) u116 116),Z1260,Z1260⟩,⟨(R u49 Z2597 49),Z6942,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3649⟩,⟨⟨(R Z591 u44 44),(R Z4988 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1395 32),(R Z6312 u98 98),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2880 u40 40),(R Z7136 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3883⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5244,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1930 38),(R (R Z6558 u98 98) u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3182,(R (R Z7412 u30 30) u94 94),Z3182,Z3182⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4730 u124 124),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1059,(R Z5584 u124 124),Z1059,Z1059⟩,⟨Z2384,(R (R (R Z6818 u30 30) u68 68) u94 94),Z2384,Z2384⟩,⟨Z3456,(R (R Z7733 u98 98) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z414 1),Z4835,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,Z6072,Z1291,Z1291⟩,⟨(R u113 Z2727 113),(R (R Z6991 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3733⟩,⟨⟨(R u79 Z658 79),Z5070,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1441 u76 76) u96 96),Z6446,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u113 Z2956 113),(R Z7228 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3992 u87 87)⟩,⟨⟨Z885,(R Z5314 u87 87),Z885,Z885⟩,⟨(R u104 Z2007 104),Z6614,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3224,(R Z7568 u98 98),Z3224,Z3224⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4754,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1109,(R Z5863 u112 112),Z1109,Z1109⟩,⟨(R u113 Z2525 113),(R (R Z6844 u68 68) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R Z7772 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z470,Z4902,Z470,Z470⟩,⟨Z1322,(R Z6132 u98 98),Z1322,Z1322⟩,⟨Z2781,Z7036,Z2781,Z2781⟩,Z3773⟩,⟨⟨Z710,Z5112,Z710,Z710⟩,⟨Z1499,Z6492,Z1499,Z1499⟩,⟨(R Z3013 u124 124),(R Z7255 u98 98),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨Z915,(R Z5348 u112 112),Z915,Z915⟩,⟨(R u106 Z2116 106),Z6700,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3252 127),(R (R (R Z7634 u30 30) u94 94) u99 99),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4352 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4456 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z976 24),(R Z5418 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2317,(R Z6744 u68 68),Z2317,Z2317⟩,⟨(R u127 Z3292 127),(R Z7682 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4785,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R (R Z5987 u30 30) u68 68) u94 94),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u49 Z2546 49),(R Z6907 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3616⟩,⟨⟨(R u15 Z531 15),(R Z4949 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,Z6212,Z1375,Z1375⟩,⟨(R u63 Z2826 63),(R Z7115 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩,⟨⟨(R u79 Z748 79),(R Z5210 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),(R (R Z6530 u30 30) u94 94),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z3140 63),Z7339,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4132 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4680 u107 107) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5503 u87 87) u112 112),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2351,(R (R Z6770 u68 68) u99 99),Z2351,Z2351⟩,⟨Z3405,(R (R Z7708 u30 30) u94 94),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4811 u87 87) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1267,(R Z6028 u68 68),Z1267,Z1267⟩,⟨(R u113 Z2633 113),(R Z6972 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3682⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1400 32),Z6402,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2912,Z7168,Z2912,Z2912⟩,Z3918⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5286 u107 107),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1934 38),(R Z6564 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3199 u30 30),Z7430,(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4206⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4735 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1074,(R Z5650 u124 124),Z1074,Z1074⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6825 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3463,(R Z7742 u98 98),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z434 65),(R Z4879 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,(R Z6091 u116 116),Z1298,Z1298⟩,⟨(R u113 Z2738 113),(R Z6997 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3745⟩,⟨⟨Z671,Z5074,Z671,Z671⟩,⟨Z1447,(R Z6455 u98 98),Z1447,Z1447⟩,⟨Z2966,Z7236,Z2966,Z2966⟩,(R Z4028 u107 107)⟩,⟨⟨Z889,(R (R Z5323 u87 87) u112 112),Z889,Z889⟩,⟨(R u104 Z2066 104),Z6626,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3228 u94 94),(R (R Z7584 u30 30) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩,(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5868 u124 124),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u113 Z2529 113),(R Z6861 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3553,(R Z7815 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4906 u76 76) u87 87),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1329,Z6156,Z1329,Z1329⟩,⟨Z2792,(R Z7043 u98 98),Z2792,Z2792⟩,Z3797⟩,⟨⟨Z719,(R Z5183 u112 112),Z719,Z719⟩,⟨Z1659,(R (R (R Z6498 u30 30) u94 94) u99 99),Z1659,Z1659⟩,⟨(R u63 Z3024 63),(R Z7263 u99 99),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4074 u76 76)⟩,⟨⟨Z941,Z5358,Z941,Z941⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6710,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3256 127),(R (R Z7641 u30 30) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4360 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26171 ok26171)
