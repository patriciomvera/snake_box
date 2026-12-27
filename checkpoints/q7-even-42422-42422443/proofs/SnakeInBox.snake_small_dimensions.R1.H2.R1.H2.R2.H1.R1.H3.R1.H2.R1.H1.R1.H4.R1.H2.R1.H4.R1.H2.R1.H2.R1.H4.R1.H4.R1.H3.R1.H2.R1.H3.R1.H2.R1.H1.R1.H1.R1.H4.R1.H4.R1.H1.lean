import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s26041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 9298275991627431346204) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1098989367538212938) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187076642734132) (lf 972885282792177702) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9597722763) (lf 981863889643962384) (lf 9597722763) (lf 9597722763)) (node (lf 12416622771) (lf 1080959575597416494) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439131) (lf 7748461248061741924360) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 9002893914660080746552) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 109955994976280) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 8043681241621995257920) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 9002776796880513089548) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 8707908145663846449220) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230797) (lf 1135039055815114776) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 909804096918732812) (lf 1630279) (lf 1630279)) (node (lf 138554573168874) (lf 8707628896098669903892) (lf 138554573168874) (lf 138554573168874)) (lf 3326259))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 1351139265865949226) (lf 100061195714604) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 102158438002440724053245970) (lf 6567671468958578475016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798647) (lf 1044928579018129450) (lf 7986798647) (lf 7986798647))) (node (node (lf 79174300680324) (lf 1134986279256424464) (lf 79174300680324) (lf 79174300680324)) (node (lf 101717107957911) (lf 7896071253637961613364) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 972885280778911752) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 891820483057057852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 819754091852234776) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 8855365006862502707272) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 909804095509331980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 1062968273408983122) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 6862972507520915324956) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 1062954525352886292) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 909808493555843092) (lf 16040911055) (lf 16040911055)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 16174817455) (lf 963880277192015916) (lf 16174817455) (lf 16174817455)) (node (lf 64327672045589) (lf 666607515668217864) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 882803388063383602) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7600842263877932630150) (lf 900799095949033488) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 1080962874132299828) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810593) (lf 1044953869933412360) (lf 1810593) (lf 1810593)) (node (lf 1153060609606975708) (lf 127557845188668) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428900450345598996) (lf 900822184887795736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516151) (lf 1080977167783460942) (lf 516151) (lf 516151)) (node (lf 1080992019110461640) (lf 972888579582279692) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375389)) (node (node (lf 4362346525) (lf 7379517370382741323804) (lf 4362346525) (lf 4362346525)) (node (lf 15638012041) (lf 118760074985514) (lf 15638012041) (lf 15638012041)) (node (lf 16175177961) (lf 8560181044298291658772) (lf 16175177961) (lf 16175177961)) (lf 3293511))) (node (node (node (lf 1677795333) (lf 3506559) (lf 1677795333) (lf 1677795333)) (node (lf 133603213615283) (lf 1117024657037197356) (lf 133603213615283) (lf 133603213615283)) (node (lf 972895731106496662) (lf 7305676339897124077576) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956185305) (lf 990910677223440434) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805715081) (lf 810733698323546136) (lf 10805715081) (lf 10805715081)) (node (lf 8120639513) (lf 1080963973643927606) (lf 8120639513) (lf 8120639513)) (node (lf 7315726437) (lf 7748299120674179547148) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 8117477227315245695044) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 1135017065582231576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 882810539452432392) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 9003074034455920082956) (lf 16846250155) (lf 16846250155)) (lf 3326251)) (node (node (lf 15302295684) (lf 7896107269240841109532) (lf 15302295684) (lf 15302295684)) (node (lf 6241738765) (lf 891820484734795844) (lf 6241738765) (lf 6241738765)) (node (lf 16577880243) (lf 8707854076080038838292) (lf 16577880243) (lf 16577880243)) (lf 3195219)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 1080959575597105196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174932169) (lf 120960775348316) (lf 16174932169) (lf 16174932169)) (node (lf 139104933028069) (lf 972886382303821862) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476787339) (lf 702640709660016656) (lf 11476787339) (lf 11476787339)) (node (lf 16443154611) (lf 7084369478396991160372) (lf 16443154611) (lf 16443154611)) (node (lf 120410684874907) (lf 9002839845076273135624) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 8707773031077955321912) (lf 16846250203) (lf 16846250203))) (node (node (lf 46732801155093) (lf 119852807585816) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 927847081992372288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 8117369110137863028748) (lf 7047274535) (lf 7047274535)) (node (lf 2105585) (lf 1062968272603676742) (lf 2105585) (lf 2105585))) (node (node (lf 121506572181645) (lf 819740897712635932) (lf 121506572181645) (lf 121506572181645)) (node (lf 98530627489893313900199942) (lf 990868890211549196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211051) (lf 972875385979420692) (lf 7584211051) (lf 7584211051)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11142112669538808283150) (lf 864793387331960876) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 7305541231908302716936) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 7748515309948968140842) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 7600869285471334072336) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 9298023803242437673012) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 9002893888271801679880) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672121417788) (lf 990899676335603772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 98961684070424) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 1080973869248577608) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121032807) (lf 1062926485121630220) (lf 8121032807) (lf 8121032807)) (node (lf 3490065) (lf 9003056058540317540434) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 8855220867485170778140) (lf 1319063) (lf 1319063)) (node (lf 1477237857281687560) (lf 860288695038050342) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1974385) (lf 1044916484390223892) (lf 1974385) (lf 1974385)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 16107552912) (lf 1135017065582231596) (lf 16107552912) (lf 16107552912)) (node (lf 12544308438262509764628) (lf 7748299118475156291592) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775554793) (lf 1062947375842558002) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784716) (lf 9298059812248247402512) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825655833) (lf 9150548929844295155764) (lf 3825655833) (lf 3825655833)) (node (lf 942181) (lf 8707854069482969071624) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 1062970465587003452) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 900825483422728216) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9298140911126400680014) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 9002920912068589207564) (lf 1925227) (lf 1925227)) (lf 3522845)) (node (node (lf 10805813393) (lf 7379535384781250838556) (lf 10805813393) (lf 10805813393)) (node (lf 5302214667) (lf 990889780932476978) (lf 5302214667) (lf 5302214667)) (node (lf 1974509) (lf 8707773011286746021908) (lf 1974509) (lf 1974509)) (lf 3539273))) (node (node (node (lf 4899151881) (lf 138546787147820) (lf 4899151881) (lf 4899151881)) (node (lf 1089973376486105234) (lf 810743596075876398) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14564384969) (lf 8117333079141820743688) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 8707854092572713254962) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812111379) (lf 927827290380009496) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184565) (lf 8855301948771138011194) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315693637) (lf 8707529812508821061644) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 972892981386952772) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 1117005965339246616) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 1044909887320743944) (lf 1614019) (lf 1614019)) (node (lf 7584194667) (lf 7231871355800711905300) (lf 7584194667) (lf 7584194667)) (lf 3506477)) (node (node (lf 127005875364007) (lf 9298059818845317169180) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315431437) (lf 990899676537126980) (lf 7315431437) (lf 7315431437)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 128655344124075) (lf 98961684070444) (lf 128655344124075) (lf 128655344124075)) (node (lf 1974473) (lf 134154915668084) (lf 1974473) (lf 1974473)) (node (lf 1135043461982863588) (lf 801734196187250730) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624500363) (lf 7600761199080276983824) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 7379535397975390371892) (lf 16443154581) (lf 16443154581)) (node (lf 1126020867820241050) (lf 945830694041911304) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2072701) (lf 990910677626093624) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626131) (lf 810743593928343576) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026797) (lf 1080969471202066496) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577798375) (lf 7231952416195958210572) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 9003056051943247773766) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 927827290380140572) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023060679) (lf 860278798225293332) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 828743699323617300) (lf 7449731119) (lf 7449731119)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3228021) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 1135009369000722476) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 8117197971152999383048) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 8707746001783609655338) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 9150395787665754980368) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 9150485879449511854132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 972888579313844232) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245789) (lf 118760543928380) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 1135006070465789976) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810925) (lf 9298122893429356281928) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121032777) (lf 7748515293456293724172) (lf 8121032777) (lf 8121032777)) (node (lf 3293461) (lf 1062977069904658536) (lf 3293461) (lf 3293461))) (node (node (lf 1269903) (lf 7379508363183486566428) (lf 1269903) (lf 1269903)) (node (lf 15638012103) (lf 118758396649510) (lf 15638012103) (lf 15638012103)) (node (lf 13577380161132323242088) (lf 7453367392674450538516) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1117005965339246636) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 8707529810309797806088) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 8117450195821876772914) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956877) (lf 1116971880478834704) (lf 9731956877) (lf 9731956877)) (node (lf 35737953542169) (lf 9298239976024551850036) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 9003074032256896827400) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 1099008059235991612) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 1080969471201902616) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 1135026961187029076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7181262891) (lf 1044953870201847820) (lf 7181262891) (lf 7181262891)) (lf 3522847)) (node (node (lf 1319057) (lf 9297996768450533867548) (lf 1319057) (lf 1319057)) (node (lf 1053962173398212802) (lf 108858027065404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 8560235087493820203028) (lf 7852679251) (lf 7852679251)) (lf 3539277))) (node (node (node (lf 900799099506311300) (lf 79167790186512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 864786791604420654) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354006221000) (lf 801715504489578504) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302006923448) (lf 1062950674377441336) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10134659219) (lf 1080949679992307736) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 8043681238323460374586) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638241477) (lf 972868788372684812) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 9002956971651933814852) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 131948912214040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 1098953083654496264) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 8560036929110215540756) (lf 68727060930605) (lf 68727060930605)) (lf 3440943)) (node (node (lf 126456052375686) (lf 963856087936303132) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695823) (lf 1098986069003329604) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 972878685722312742) (lf 68727597867061) (lf 68727597867061)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 837769590141796396) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 1099008064269221996) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 972878685990748202) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3020038157) (lf 810727101253910544) (lf 3020038157) (lf 3020038157)) (node (lf 93696104730989123407855654) (lf 9297996781644673400884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 1062924286098374664) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558077) (lf 8707854095871248138296) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 98966516703378) (lf 981880382318559256) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064504349) (lf 9150666030031676768320) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 8560117989505461846028) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8560280153176907939914) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 1080949679992438812) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 909808494965243924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 8117396136133673811988) (lf 16175194319) (lf 16175194319)) (lf 3178813))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 1116998268757737516) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 6124985639985762959368) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1062968270724628522) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 864770298930003984) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 8855364995867386429492) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 972892977360420872) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 1062960569982206012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143619751945) (lf 100061195714584) (lf 18143619751945) (lf 18143619751945)) (node (lf 95509714830349899919687724) (lf 9298239987019668127816) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136904835899593) (lf 8707745985290935238668) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 9003056064037875679324) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 8855247889082935050268) (lf 1564815) (lf 1564815)) (node (lf 15638012101) (lf 1098983323579875366) (lf 15638012101) (lf 15638012101)) (node (lf 1657395039200706664) (lf 8560172037099036901396) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 136347495596076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441649815) (lf 972868788104249352) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283577) (lf 972888582132416562) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940489) (lf 9298239956233342550032) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119897) (lf 9150449851752004452406) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 6789068428839538032652) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 8117459212916736180292) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 109956800512024) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 630578720997998600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726059) (lf 8707854071681992327180) (lf 15906726059) (lf 15906726059)) (lf 3522857)) (node (node (lf 1474692) (lf 9150449837458353291292) (lf 1474692) (lf 1474692)) (node (lf 6241738821) (lf 120952655151164) (lf 6241738821) (lf 6241738821)) (node (lf 16846332147) (lf 1044953870738718740) (lf 16846332147) (lf 16846332147)) (lf 3457359))) (node (node (node (lf 2885787659) (lf 864770297587499024) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286613) (lf 9150485876150976970798) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 8707664918298619166728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 972885284000137272) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 98959536521240) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 1080966172667183162) (lf 33539064487979) (lf 33539064487979)) (node (lf 1941733) (lf 6789167508031340363788) (lf 1941733) (lf 1941733)) (node (lf 8657969217) (lf 1098997069488488516) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 1080983764853276696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 109964384813188) (lf 76972189777932) (lf 109964384813188) (lf 109964384813188)) (node (lf 139104396091627) (lf 7231889370199221420052) (lf 139104396091627) (lf 139104396091627)) (lf 3162419)) (node (node (lf 7046897673) (lf 1134992876326518812) (lf 7046897673) (lf 7046897673)) (node (lf 12322920488879339913230) (lf 945866978798223434) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676557187077582389300) (lf 1062940778772791334) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 900815587817930796) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165199) (lf 118761349439570) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 8117450189224807006246) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 1080943082922508304) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740181) (lf 1116988373153251374) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 972878683709046792) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 972886383511781432) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 113254932512792) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 8855337980866691924032) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 801717703512834060) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 9003056050843736145988) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223348365) (lf 1135043453861691416) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 945832893937762316) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554371817700) (lf 801722101559345172) (lf 138554371817700) (lf 138554371817700)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265865949196) (lf 963870381587218476) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 102158438020455122562727954) (lf 6789032397843495747592) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 1098971775351881770) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771571798154) (lf 783705505637187600) (lf 85771571798154) (lf 85771571798154)) (node (lf 135802102669491) (lf 8043645206227906461748) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 8117450172732132589576) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 909834881834975292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910035) (lf 864790088797028376) (lf 1677910035) (lf 1677910035)) (node (lf 35738221977645) (lf 9150512912042392404040) (lf 35738221977645) (lf 35738221977645)) (node (lf 1908841) (lf 118756651532300) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 1098997070428012626) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 7379481341585722294300) (lf 778263) (lf 778263)) (node (lf 57729259986953) (lf 1062930883168428052) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 945837291111677972) (lf 16040911023) (lf 16040911023)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 16174817425) (lf 981894675969933356) (lf 16174817425) (lf 16174817425)) (node (lf 64327135043605) (lf 7231790284410349322248) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 118759201669170) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187857) (lf 8043681215233716191248) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 1116991671688134708) (lf 4362543159) (lf 4362543159)) (node (lf 2105561) (lf 1062968268442927112) (lf 2105561) (lf 2105561)) (node (lf 1153060609606910172) (lf 129756868476988) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428896601853558792) (lf 102260219002904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516143) (lf 1135020364117213262) (lf 516143) (lf 516143)) (node (lf 1117020816129425608) (lf 8117477196528920117260) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391773)) (node (node (lf 2214797329) (lf 819740899725983772) (lf 2214797329) (lf 2214797329)) (node (lf 8560262138234951729288) (lf 118758665084970) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177961) (lf 972888580119150612) (lf 16175177961) (lf 16175177961)) (lf 3342663))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (node (lf 837769598330101906) (lf 1135039055815114796) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1108004270019068054) (lf 7453250292487068925960) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956185273) (lf 1044953872751984690) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187977) (lf 837755296490422296) (lf 1187977) (lf 1187977)) (node (lf 106115288719541) (lf 9298122883533751631926) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852597349) (lf 972858892767887372) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 8560199085085080240196) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 113255335444504) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 882780300131205128) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 6272640663966070390804) (lf 15772246187) (lf 15772246187)) (lf 3375405)) (node (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 909834883244310596) (lf 7315480589) (lf 7315480589)) (node (lf 16846315731) (lf 9003001981259928535060) (lf 16846315731) (lf 16846315731)) (lf 3277139)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 129205167055019) (lf 1116988373152940076) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893181585) (lf 127557845188703) (lf 13893181585) (lf 13893181585)) (node (lf 139104933028021) (lf 9002956955159259398182) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624270987) (lf 6641530507245635469328) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 819754093865517108) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855771) (lf 882780298319200264) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 972892980581646392) (lf 16846250171) (lf 16846250171))) (node (node (lf 46732801187861) (lf 131948911886360) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 9150512907644345892928) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449927719) (lf 8707664920497642422284) (lf 7449927719) (lf 7449927719)) (node (lf 17248952513) (lf 1098997069622706246) (lf 17248952513) (lf 17248952513))) (node (node (lf 720662262378037388) (lf 837755296490553372) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 1044912086343999500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 8560090972305744085012) (lf 7584211047) (lf 7584211047)) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 900822184887795756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 7453115184498247565320) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 972885283060613162) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 810727103401459728) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 7600959377255090946100) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 972886380290555912) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852565098911132447113276) (lf 1044942872669356092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159251) (lf 981883680853491736) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311917) (lf 1117002666804412488) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642313) (lf 1098955282677465100) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 9003074072938827055186) (lf 3522833) (lf 3522833))) (node (node (lf 1319055) (lf 9150368772665060474908) (lf 1319055) (lf 1319055)) (node (lf 1477237857281671176) (lf 105014501015590) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 62129856946281) (lf 1062930883168141332) (lf 62129856946281) (lf 62129856946281)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 131954281660560) (lf 113255335444524) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 972858892499451912) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 1098976173398392882) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1224996691971784712) (lf 7896134284241535614992) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639543) (lf 8855419039062914973748) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 9003001974662858768392) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 1098999263142838332) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 927847081589604376) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1080981565829988436) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 972892977628856332) (lf 7449976939) (lf 7449976939)) (lf 3440927)) (node (node (lf 12953329821) (lf 837755298235498524) (lf 12953329821) (lf 12953329821)) (node (lf 58829174300683) (lf 882806688410271800) (lf 58829174300683) (lf 58829174300683)) (node (lf 17248952553) (lf 9002920916466635718676) (lf 17248952553) (lf 17248952553)) (lf 3244363))) (node (node (node (lf 79791760533807327459983364) (lf 1080973869248479267) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1089973376620322962) (lf 8043591159733843034158) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711885015) (lf 8560054936911655288840) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 9003074055346641010738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 85767544340504) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897460) (lf 9150449853951027707962) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852564549) (lf 9002677717688710758412) (lf 7852564549) (lf 7852564549)) (node (lf 1153058960071049406) (lf 8117513256112264724548) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 51129237020685) (lf 1135020364117164056) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 1062924286098661384) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 7748380189865518874644) (lf 8389501035) (lf 8389501035)) (lf 3522861)) (node (node (lf 100067236438150) (lf 927827290783072284) (lf 100067236438150) (lf 100067236438150)) (node (lf 7315628045) (lf 1044942878508122180) (lf 7315628045) (lf 7315628045)) (node (lf 68727597867123) (lf 7231889380094826070054) (lf 68727597867123) (lf 68727597867123)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 128654538793098) (lf 1080962874132037676) (lf 128654538793098) (lf 128654538793098)) (node (lf 1646737) (lf 1044956066809110620) (lf 1646737) (lf 1646737)) (node (lf 1135043461982863540) (lf 8707664936990316838954) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1155085) (lf 702640712344371216) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319124) (lf 837768492375031860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820175514) (lf 118756383096840) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732084845) (lf 1044953873154637880) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339626117) (lf 900815587817930776) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 1116998268757901376) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 7453313345080875483148) (lf 15638257863) (lf 15638257863)) (node (lf 3195139) (lf 1044953874362597450) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 85767544471580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489772093634) (lf 860280997248581652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110620845065368920025317422) (lf 7231952420594004721684) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 11745452175) (lf 900825483422728236) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 8559919828922833928200) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 8560181056392919564330) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 9297969740255699828752) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 9298059832039456702516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 8560199052099731406856) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 1044943972181000252) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 864791188308672536) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 8855419050058031251528) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803303) (lf 972885281047347212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 1099005866923688040) (lf 3326229) (lf 3326229))) (node (node (lf 1564827) (lf 7600869292068403839004) (lf 1564827) (lf 1564827)) (node (lf 13490512009) (lf 990883183862710310) (lf 13490512009) (lf 13490512009)) (node (lf 1657386792662171752) (lf 7748515297854340235284) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 117653516222508) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 9002677715489687502856) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 8560172053591711318066) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956873) (lf 1134986279256752144) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 9298276004821570879540) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 6124985642184786214924) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 7453376426261984362564) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 1116998268757737496) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 1117024657037197396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 1062968268711362572) (lf 16040960235) (lf 16040960235)) (lf 3375401)) (node (node (lf 1581217) (lf 7379562406379015110684) (lf 1581217) (lf 1581217)) (node (lf 981897982089117834) (lf 111057050353724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 8707809040083765051412) (lf 7852679219) (lf 7852679219)) (lf 3359055))) (node (node (node (lf 109960827576454) (lf 810727101253746704) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538661834773) (lf 7600959373956556062766) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 7748434226463977652232) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 1098979471933276216) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10403094675) (lf 1116978477548142616) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8855337977568157040698) (lf 136352328261814) (lf 136352328261814)) (node (lf 1908965) (lf 8117315066942334484492) (lf 1908965) (lf 1908965)) (node (lf 8658067521) (lf 990910678431400004) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 136347495596056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5704851525) (lf 666609717040283660) (lf 5704851525) (lf 5704851525)) (node (lf 7584194605) (lf 8707610881700160389140) (lf 7584194605) (lf 7584194605)) (lf 3457327)) (node (node (lf 3825524745) (lf 981870486714220572) (lf 3825524745) (lf 3825524745)) (node (lf 12322920488879339946054) (lf 118760544133190) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 66528305913909) (lf 8707691956389057855526) (lf 66528305913909) (lf 66528305913909)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 864791188308672556) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 1099008059235991647) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543))) (node (node (lf 3020136461) (lf 900799095143497744) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407855638) (lf 7379562419573154644020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 1098953083654209544) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 9003002001051137835064) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966046916740) (lf 1080959575597105176) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860085) (lf 927851480038883400) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 8707854105766852788298) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 1116978477548273692) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 118760074805268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 8707691946493453205524) (lf 16175194287) (lf 16175194287)) (lf 3277117))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 1135012667535654956) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 6272559592575707807752) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1098997067743658026) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 9150449830861283524624) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 9150512901047276126260) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 8117513223126915891208) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 1098989367538040892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 1116992771199516696) (lf 31337759285257) (lf 31337759285257)) (node (lf 95509714816837451367415836) (lf 9298276015816687157320) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136905372803273) (lf 9002893890470824935436) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473689) (lf 9003074078436385194076) (lf 3473689) (lf 3473689))) (node (node (lf 855771900466610318) (lf 9150395794262824747036) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13490495625) (lf 93464864194602) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107241) (lf 8707745989688981749780) (lf 132507192107241) (lf 132507192107241)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 138546787287084) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 8707610875103090622472) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 8117477217419641045042) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805715085) (lf 9298275985030361579536) (lf 10805715085) (lf 10805715085)) (node (lf 4362543129) (lf 8855337975369133785142) (lf 4362543129) (lf 4362543129)) (node (lf 1990891) (lf 666609714691473420) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 8707755023276515573828) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 981894675969933336) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 860280996443275272) (lf 12953526433) (lf 12953526433)) (node (lf 16040943819) (lf 9003001976861882023948) (lf 16040943819) (lf 16040943819)) (lf 3162411)) (node (node (lf 1867956) (lf 9298023790048298139676) (lf 1867956) (lf 1867956)) (node (lf 7315480645) (lf 129749620351036) (lf 7315480645) (lf 7315480645)) (node (lf 16443662547) (lf 1062968269248233492) (lf 16443662547) (lf 16443662547)) (lf 3490127))) (node (node (node (lf 5033271307) (lf 900799095143333904) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299797) (lf 927837186387722286) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 9002812823478508863496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 8117450199120411656248) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 100059182366744) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232307) (lf 9150666026733141884986) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443547845) (lf 7231889365801174908940) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 8560280149878373056580) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 1117012562409111576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 882782497342480396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399416036) (lf 7453250299084138692628) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227955)) (node (node (lf 162734700691494) (lf 8855401011470265925660) (lf 162734700691494) (lf 162734700691494)) (node (lf 13893198023) (lf 118760812568650) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187077582258228) (lf 1098969576328626214) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622626) (lf 927837185984806956) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071970524325265550) (lf 990907373118521426) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641320629) (lf 8707745999584586399782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476770955) (lf 1116971880478343184) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 1135002771931168814) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 8560117987306438590472) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 972888582535069752) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 5637505048) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 9150485886046581620800) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986815079) (lf 7231925394598193938444) (lf 7986815079) (lf 7986815079)) (node (lf 2105593) (lf 9003074065242245660740) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682645) (lf 783712100156801052) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 118760074739724) (lf 56630687899719) (lf 56630687899719)) (node (lf 138554573168868) (lf 7231925398996240449556) (lf 138554573168868) (lf 138554573168868)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 1080963973643681836) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 630578718649188360) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 7305793452179133595690) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771370446980) (lf 7084360451406527102992) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107859607) (lf 8855301945472603127860) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 8560172030501967134728) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419772) (lf 945863679390810172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691192343) (lf 900818886352863256) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977629) (lf 9298086864632337252424) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642343) (lf 990868890009960460) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 8560280157574954451026) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614215221262) (lf 7600842270470639566876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 860280998456541222) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 118757188403220) (lf 16040714415) (lf 16040714415)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 12886327440) (lf 1080973869248479276) (lf 12886327440) (lf 12886327440)) (node (lf 12544308438262509879364) (lf 7305577260705321746440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259417144) (lf 990889780730888242) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035172900632860393480) (lf 8855337954478412857360) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 1135006070466052148) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777825) (lf 1098997065461956616) (lf 1777825) (lf 1777825)) (node (lf 1139548161054703836) (lf 134154915053628) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330428900450345598984) (lf 1116994970222805016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581247) (lf 8043744299713359953998) (lf 1581247) (lf 1581247)) (node (lf 1117024664621465800) (lf 8560199054298754662412) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473693)) (node (node (lf 4362346521) (lf 7896026204447548293148) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 909824987639660594) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 8117477200926966628372) (lf 17248952557) (lf 17248952557)) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 79170474631184) (lf 40133852274697) (lf 40133852274697)) (node (lf 1089973376620331187) (lf 1135043453861691436) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1108004270018969750) (lf 7748398197666958622728) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956054201) (lf 1062968271261499442) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319057) (lf 864776894657298456) (lf 1319057) (lf 1319057)) (node (lf 136901614297269) (lf 7379562422871689527354) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047258181) (lf 8117234002149041668108) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 8707773037675025088580) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025429) (lf 981897974504865816) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 118756383383560) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 6567788569145960087572) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391789)) (node (node (lf 3691372583) (lf 8855337961075482624028) (lf 3691372583) (lf 3691372583)) (node (lf 7315628101) (lf 945863680263340100) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 8707908119275567382548) (lf 16846315699) (lf 16846315699)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167022219) (lf 864790088797028396) (lf 129205167022219) (lf 129205167022219)) (node (lf 1974479) (lf 129756869156972) (lf 1974479) (lf 1974479)) (node (lf 136905641205941) (lf 1044953871946678310) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476885643) (lf 7084252365015470014480) (lf 11476885643) (lf 11476885643)) (node (lf 12416622741) (lf 9150404814656219037748) (lf 12416622741) (lf 12416622741)) (node (lf 1126020867820241098) (lf 891787497708158984) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846119099) (lf 8117513249515194957880) (lf 16846119099) (lf 16846119099))) (node (node (lf 83418980840614172431630340) (lf 136347495268376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 963875879145603136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 9002812825677532119052) (lf 6912794663) (lf 6912794663)) (node (lf 2105537) (lf 8707854103567829532742) (lf 2105537) (lf 2105537))) (node (node (lf 8117288054694580748428) (lf 864776894657429532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 1062926485121916940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 8707664924895688933396) (lf 7584211023) (lf 7584211023)) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 1080966172666970156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 7748263089678137262088) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 8117450191423830261802) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 8043591143241168617488) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 900818887158333492) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 8707754990291166740488) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 1062957271447273532) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 1080962874132037656) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 1135017065582329928) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098345) (lf 7305793435686459179020) (lf 8121098345) (lf 8121098345)) (node (lf 3178773) (lf 1062970472834891868) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 6862999529118679597084) (lf 1564833) (lf 1564833)) (node (lf 13490512069) (lf 882810541465698342) (lf 13490512069) (lf 13490512069)) (node (lf 70926084186217) (lf 1098959680723976212) (lf 70926084186217) (lf 70926084186217)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660560) (lf 981897974504865836) (lf 131954281660560) (lf 131954281660560)) (node (lf 12617996332616565440534) (lf 8117233999950018412552) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554745) (lf 7453367409167124955186) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971768328) (lf 963849490866536464) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136281) (lf 9150566944242804670516) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 8707908112678497615880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 1062977062656868412) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 105558753935384) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 1135024762163740756) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 9002956940865608237068) (lf 7315742795) (lf 7315742795)) (lf 3473695)) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 118760075100216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974505) (lf 972892978165727252) (lf 1974505) (lf 1974505)) (lf 3391821))) (node (node (node (lf 79174032212100) (lf 1080973869248479299) (lf 79174032212100) (lf 79174032212100)) (node (lf 1482805) (lf 9150395804158429397038) (lf 1482805) (lf 1482805)) (node (lf 136903762043081) (lf 8707628889501600137224) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812229816) (lf 882806686598266936) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570207763) (lf 963856087935844376) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780468) (lf 9298023806540972556346) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15906709733) (lf 7231871351402665394188) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 8560235113882099269700) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569877) (lf 117653516222488) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 1098953083654234120) (lf 1663171) (lf 1663171)) (node (lf 7315742765) (lf 972868788909555732) (lf 7315742765) (lf 7315742765)) (lf 3359023)) (node (node (lf 126456052433063) (lf 7896134290838605381660) (lf 126456052433063) (lf 126456052433063)) (node (lf 1495254456089526284) (lf 1044942872669577284) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 68727597867109) (lf 8707628905994274553894) (lf 68727597867109) (lf 68727597867109)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 128655344099466) (lf 1116991671687872556) (lf 128655344099466) (lf 128655344099466)) (node (lf 1974417) (lf 1062970465587028060) (lf 1974417) (lf 1974417)) (node (lf 1117027414004498612) (lf 9002812842170206535722) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 24740957921293) (lf 8855139796094808195088) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 990866690986704904) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 1062968271664152632) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 810733704834072708) (lf 927837185984806936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 1135012667535818816) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 972878683977482252) (lf 15638257831) (lf 15638257831)) (node (lf 3219847) (lf 1062968272872112202) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 963856087935975452) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7896134315035445444742) (lf 105013293056020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 7453313349478921994260) (lf 16175194347) (lf 16175194347)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3309941) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 105558753935404) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 8707493781512778776584) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 8707755008982864412714) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 7379535378184181071888) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 927840484922605620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 8707773004689676255240) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719085) (lf 990902974870536252) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 900819985864507416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570745373) (lf 9150566955237920948296) (lf 68723570745373) (lf 68723570745373)) (node (lf 136904835915977) (lf 8117450174931155845132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375385) (lf 1099008065946943596) (lf 3375385) (lf 3375385))) (node (node (lf 1237135) (lf 810733700471226396) (lf 1237135) (lf 1237135)) (node (lf 128107668906183) (lf 1044940128051331110) (lf 128107668906183) (lf 128107668906183)) (node (lf 1657395039200723052) (lf 972885281584218132) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 119852807913516) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 6789149491433807593480) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283625) (lf 8707746006181656166450) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1187983) (lf 8855401004873196158992) (lf 1187983) (lf 1187983)) (node (lf 3825639449) (lf 7379562420672666271798) (lf 3825639449) (lf 3825639449)) (node (lf 1876163) (lf 6272559594774731063308) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 7748524331441874059332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1135012667535654936) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 1135039055815114836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 1098997065730392076) (lf 16846266603) (lf 16846266603)) (lf 3424553)) (node (node (lf 352291) (lf 864776895999770652) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 14497079356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 9002956945263654748180) (lf 7718199347) (lf 7718199347)) (lf 3408207))) (node (node (node (lf 109960827576452) (lf 819734300642705424) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325524299827) (lf 900815588623450158) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961290) (lf 972875385174114312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 7453367412465659838520) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1134992876326060056) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261812) (lf 9150485882748046737466) (lf 136352328261812) (lf 136352328261812)) (node (lf 16443613413) (lf 8560036924712169029644) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 1044953873959944260) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 138546787287064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 860278797688422412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389500973) (lf 9002758786880050085908) (lf 8389500973) (lf 8389500973)) (lf 3506479)) (node (node (lf 7046897703) (lf 1080949679992766492) (lf 7046897703) (lf 7046897703)) (node (lf 12322848423038629232654) (lf 990900776048754758) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727329169461) (lf 882796790993616934) (lf 68727329169461) (lf 68727329169461)) (lf 3473751)))) (node (node (node (node (lf 873778601320824964) (lf 3211631) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 59927477723149) (lf 900819985864507436) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 5460866824533992112136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 882798990016872490) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 79170474704912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407757334) (lf 7600923348458071916596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 7453367386077380771848) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 8707908139066776682552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 810733704834072708) (lf 1116988373152940056) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064438813) (lf 7896134315027861192776) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 882782497342455820) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 8707908148962381332554) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 1134992876326191132) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 118757188689940) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 9002839851673342902292) (lf 16040943823) (lf 16040943823)) (lf 3326269))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 8781505959233624260750) (lf 927851479636181036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 6567707497755597504520) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 8707908131370195288106) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892706439) (lf 9298023783451228373008) (lf 13892706439) (lf 13892706439)) (node (lf 3825655861) (lf 9298086853637220974644) (lf 3825655861) (lf 3825655861)) (node (lf 1810649) (lf 8707809033486695284744) (lf 1810649) (lf 1810649)) (node (lf 9445872513900345131228) (lf 1098993765584617532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84626873552489231146975240) (lf 1135007169977434136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 532543) (lf 963883575726997582) (lf 532543) (lf 532543)) (node (lf 9150666052579048063176) (lf 972886380558991372) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490073) (lf 9003074085033454960744) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 9297969746852769595420) (lf 2214830105) (lf 2214830105)) (node (lf 15638143177) (lf 882798991828877354) (lf 15638143177) (lf 15638143177)) (node (lf 16175194345) (lf 9002893894868871446548) (lf 16175194345) (lf 16175194345)) (lf 3227975))) (node (node (node (lf 1677795335) (lf 3408255) (lf 1677795335) (lf 1677795335)) (node (lf 100617462112403) (lf 1080981565829988396) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 765686707470549000) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238713) (lf 8707773027779420438578) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715085) (lf 85764859985944) (lf 10805715085) (lf 10805715085)) (node (lf 8120705081) (lf 9150485880549023481910) (lf 8120705081) (lf 8120705081)) (node (lf 1089999768121016514) (lf 7231790286609372577804) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105535) (lf 9002902928456405270596) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 1080973869248479256) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 105012487749640) (lf 17248559289) (lf 17248559289)) (node (lf 16040943787) (lf 8707908114877520871436) (lf 16040943787) (lf 16040943787)) (lf 3244331)) (node (node (lf 1867908) (lf 7600959364060951412764) (lf 1867908) (lf 1867908)) (node (lf 5033730061) (lf 129749620613180) (lf 5033730061) (lf 5033730061)) (node (lf 16443662515) (lf 1098997066267262996) (lf 16443662515) (lf 16443662515)) (lf 3539279))) (node (node (node (lf 2885804043) (lf 927820693310210064) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950966136882) (lf 963865983540953134) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439179) (lf 7231952413996934955016) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 8560172056890246201400) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 102258474057752) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 7600959383852160712768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2007269) (lf 972870987395973132) (lf 2007269) (lf 2007269)) (node (lf 17249050865) (lf 8707854102468317904964) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 1135026961187029016) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 882782499154460684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399416036) (lf 8117333085738890510356) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277107)) (node (node (lf 1333122668064718856) (lf 9150666010240467468316) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16040714443) (lf 990902975072010314) (lf 16040714443) (lf 16040714443)) (node (lf 112434528969722038816768052) (lf 7453367402570055188518) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3293533) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 95663149137964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695945) (lf 1062964968028889170) (lf 1695945) (lf 1695945)) (node (lf 139104664576181) (lf 9002893904764476096550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624254603) (lf 1134986279256260624) (lf 13624254603) (lf 13624254603)) (node (lf 12148170901) (lf 9150666020136072118318) (lf 12148170901) (lf 12148170901)) (node (lf 138003407855819) (lf 8707691939896383438856) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 8117477220718175928376) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 117653515894808) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 9298059838636526469184) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 972875385442549772) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 1044953874094161990) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682637) (lf 810733698323677212) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768226848834) (lf 118756651819020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 7453286327881157722132) (lf 1957999) (lf 1957999)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 1116992771199516716) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605092909203) (lf 7231754255613330292744) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 7453367404769078444074) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771571798148) (lf 7379508356586416799760) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802102669479) (lf 9150449850652492824628) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 8707745983091911983112) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 118760409694268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838675991) (lf 927840484519739416) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 981894675970031688) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584161895) (lf 1044912086343712780) (lf 7584161895) (lf 7584161895)) (node (lf 3457297) (lf 9003002015344788996178) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 783712102706954268) (lf 1319067) (lf 1319067)) (node (lf 1477220814650114056) (lf 860285396503117862) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855513644349823500462) (lf 990873288056471572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 16107700398) (lf 1117002666804314156) (lf 16107700398) (lf 16107700398)) (node (lf 12544308438262509879316) (lf 7453151213295266594824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710125199416) (lf 1044932977064640562) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224988445433233416) (lf 9150485859658302554128) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023607) (lf 8855401024664405458996) (lf 66524816023607) (lf 66524816023607)) (node (lf 140752254075040) (lf 8560280116893024223240) (lf 140752254075040) (lf 140752254075040)) (node (lf 1153060609204256988) (lf 1044956066809086012) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330428900450345582600) (lf 1135009369000722456) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564859) (lf 8855419053356566134862) (lf 1564859) (lf 1564859)) (node (lf 1117024664621449416) (lf 8707773006888699510796) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490077)) (node (node (lf 4362346513) (lf 7084387479601361141788) (lf 4362346513) (lf 4362346513)) (node (lf 6107553867) (lf 118760075051058) (lf 6107553867) (lf 6107553867)) (node (lf 17248952557) (lf 8560199058696801173524) (lf 17248952557) (lf 17248952557)) (lf 3424585))) (node (node (node (lf 4899086345) (lf 13086916632) (lf 4899086345) (lf 4899086345)) (node (lf 1089971177462849682) (lf 7600869301964008489006) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108003719927611542) (lf 972870987127537672) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136904835801273) (lf 1098997068280528946) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 900805692213133336) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 864793388674187322) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852630117) (lf 8559955859918876213260) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 9002920942854914785348) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 1080977167783411736) (lf 33537319477269) (lf 33537319477269)) (node (lf 680003) (lf 990866691188293640) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 747678906030800916) (lf 1941613) (lf 1941613)) (lf 3440941)) (node (node (lf 100617059360903) (lf 9150485866255372320796) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 118760409915460) (lf 6241689613) (lf 6241689613)) (node (lf 16309182643) (lf 9003056024455457079316) (lf 16309182643) (lf 16309182643)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 102266259726474) (lf 927840484519739436) (lf 102266259726474) (lf 102266259726474)) (node (lf 1695889) (lf 129756868477023) (lf 1695889) (lf 1695889)) (node (lf 139104664461493) (lf 8707908129171172032550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624369291) (lf 7379400270195359711248) (lf 13624369291) (lf 13624369291)) (node (lf 16443187381) (lf 7084387492795500675124) (lf 16443187381) (lf 16443187381)) (node (lf 990912328639266970) (lf 909801896486076424) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9298289549712696230074) (lf 9002956965054864048184) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 83418980840616371454885892) (lf 138546786959384) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 981890277923520576) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040927463) (lf 828739301277106188) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 8707908146763358076998) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 900805692213264412) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 1098955282677751820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 9002812830075578630164) (lf 7584210991) (lf 7584210991)) (lf 3522871))) (node (node (node (lf 1122437) (lf 3178869) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594819598) (lf 1116994970222805036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 972854494452875272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 8560172049193664806954) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 8855247882485865283600) (lf 5301723147) (lf 5301723147)) (node (lf 135801968320663) (lf 8855337974269622157364) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 9002902895471056437256) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 1098986069003108412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 1116991671687872536) (lf 12282159239) (lf 12282159239)) (node (lf 33538661785629) (lf 8855401035659521736776) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584161865) (lf 7453367388276404027404) (lf 7584161865) (lf 7584161865)) (node (lf 3277077) (lf 1098999269853921372) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 7084360458003596869660) (lf 1269911) (lf 1269911)) (node (lf 14564270279) (lf 882796792805621798) (lf 14564270279) (lf 14564270279)) (node (lf 13577380161132323242088) (lf 7305793440084505690132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 16107700368) (lf 1080977167783411756) (lf 16107700368) (lf 16107700368)) (node (lf 12618104422856248672278) (lf 8559955857719852957704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456473) (lf 972885283597484082) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731956877) (lf 1080943082922999824) (lf 9731956877) (lf 9731956877)) (node (lf 4362543157) (lf 9150666023434607001652) (lf 4362543157) (lf 4362543157)) (node (lf 1892581) (lf 9003056017858387312648) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 1099005860212703292) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 981890277923356696) (lf 6107389979) (lf 6107389979)) (node (lf 35738222010401) (lf 1080983764853276756) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315742763) (lf 990910674673303564) (lf 7315742763) (lf 7315742763)) (lf 3490079)) (node (node (lf 12953329809) (lf 9150422815860589019164) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 107758515421244) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 8117513229723985657876) (lf 2105585) (lf 2105585)) (lf 3490125))) (node (node (node (lf 900799099506311300) (lf 702640708586242064) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 819750795330633774) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885001) (lf 9002776794681489833992) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 118759604322360) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570453523) (lf 981870486713761816) (lf 5570453523) (lf 5570453523)) (node (lf 1116998273120780468) (lf 900822185693216826) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443580645) (lf 7453232280287582666764) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 8707809066472044118084) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 119852807913496) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 1098983321566609416) (lf 1728707) (lf 1728707)) (node (lf 8389533805) (lf 8117315071340380995604) (lf 8389533805) (lf 8389533805)) (lf 3408175)) (node (node (lf 126455515504774) (lf 8043708243428550230044) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495254456089477132) (lf 1062957271447494724) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 68727597867093) (lf 801731997163995174) (lf 68727597867093) (lf 68727597867093)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 1135006070465789996) (lf 33538124898317) (lf 33538124898317)) (node (lf 131955221397648) (lf 1062977062656868447) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135041812513980596) (lf 828755793951522858) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946296333) (lf 9297861653864642740240) (lf 1946296333) (lf 1946296333)) (node (lf 31339772796967) (lf 9150422829054728552500) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 1044909887320457224) (lf 6241869909) (lf 6241869909)) (node (lf 70926889558125) (lf 1098997068683182136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85771907383428) (lf 95663149137944) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504365) (lf 9150566950839874437184) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911047) (lf 8117396131735627300876) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 1098997069891141706) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 981870486713892892) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 882786897200971796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 972878684514353172) (lf 16175194343) (lf 16175194343)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3342709) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 1080969471201902636) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 9002641686692668473352) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 1044953872215113770) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 7379562399781945344016) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 8043708256622689763380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 9002920909869565952008) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 1044946171204288572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13745439023113) (lf 927841584031383576) (lf 13745439023113) (lf 13745439023113)) (node (lf 95507501207548606221221916) (lf 9150666034429723279432) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136905372803301) (lf 8560172032700990390284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408153) (lf 8707908158857985982556) (lf 3408153) (lf 3408153))) (node (node (lf 1564823) (lf 8043591149838238384156) (lf 1564823) (lf 1564823)) (node (lf 14564270277) (lf 1062954526560845862) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723048) (lf 8117450179329202356244) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 131948912214060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 7231871349203642138632) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 9002893911361545863218) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731940489) (lf 9298122862643030704144) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 864791189650931766) (lf 8120639541) (lf 8120639541)) (node (lf 1925351) (lf 6567707499954620760076) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 972886384317087812) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 927851479636181016) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 9298276037806919712880) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 8560280119092047478796) (lf 15906726091) (lf 15906726091)) (lf 3457321)) (node (node (lf 417827) (lf 8855301932278463594524) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 14496292924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 990910675210174484) (lf 16577896691) (lf 16577896691)) (lf 3440975))) (node (node (node (lf 1138699) (lf 837748699420622864) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 8855337970971087274030) (lf 64324987412501) (lf 64324987412501)) (node (lf 104575551798932480008470554) (lf 8560090965708674318344) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615707) (lf 7748515317645549535288) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 95660598984728) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 9298059835337991585850) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 8707610877302113878028) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 1062968272469459012) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 1117010363385823256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357748953282) (lf 828739303625916428) (lf 125357748953282) (lf 125357748953282)) (node (lf 110016824881924623630630956) (lf 765693304540315668) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3522863)) (node (node (lf 7046750217) (lf 1116978477548601372) (lf 7046750217) (lf 7046750217)) (node (lf 12322920488879339945998) (lf 1062958370959122502) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676557187077582389332) (lf 891803990382575654) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1351112876580225036) (lf 927841584031383596) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 102157552558725185994768402) (lf 6272523563778688778248) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 118758664798250) (lf 8121147447) (lf 8121147447))) (node (node (lf 702640716170477700) (lf 1080943082922672144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 864790090139303988) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 7748515291257270468616) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 9003074058645175894072) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 98966516703364) (lf 1135002771930857496) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570860077) (lf 8043708267617806041160) (lf 68723570860077) (lf 68723570860077)) (node (lf 15503777959) (lf 891789696731414540) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 9003074068540780544074) (lf 3260681) (lf 3260681))) (node (node (lf 221199) (lf 6641611578635998052380) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 990873288258060308) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 882786895388966932) (lf 16040943791) (lf 16040943791)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 12953444497) (lf 109956800512044) (lf 12953444497) (lf 12953444497)) (node (lf 51132995510293) (lf 6789068426640514777096) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 9003074050948594499626) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892968591) (lf 7600959357463881646096) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 981883680853753908) (lf 31339772813337) (lf 31339772813337)) (node (lf 2105565) (lf 9002956938666584981512) (lf 2105565) (lf 2105565)) (node (lf 1153060609606975724) (lf 120960775323708) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330320810210796666888) (lf 864793387331960856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516155) (lf 981897974504915022) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 8560181039900245147660) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522841)) (node (node (lf 2214830097) (lf 6863008536317934354460) (lf 2214830097) (lf 2214830097)) (node (lf 14564270217) (lf 909820589593149482) (lf 14564270217) (lf 14564270217)) (node (lf 1974511) (lf 972886381095862292) (lf 1974511) (lf 1974511)) (lf 3260743))) (node (node (node (lf 40133852209159) (lf 3441023) (lf 40133852209159) (lf 40133852209159)) (node (lf 133602945179827) (lf 1080983764853276716) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108004270019068102) (lf 7231889363602151653384) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641107641) (lf 9002920932959310135346) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1187981) (lf 783712100156669976) (lf 1187981) (lf 1187981)) (node (lf 66524816023577) (lf 9298059833138968330294) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 972888583340376132) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1117002666804314136) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 74773166522376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 9003056020057410568204) (lf 16846250187) (lf 16846250187)) (lf 3260715)) (node (node (lf 15302295684) (lf 900805693018800156) (lf 15302295684) (lf 15302295684)) (node (lf 7315628107) (lf 134153237332028) (lf 7315628107) (lf 7315628107)) (node (lf 16577880275) (lf 8560280123490093989908) (lf 16577880275) (lf 16577880275)) (lf 3162451))) (node (node (node (lf 5033517067) (lf 79170474541072) (lf 5033517067) (lf 5033517067)) (node (lf 93091568025198314593337364) (lf 981880382318870574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139091) (lf 7453313342881852227592) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 8707746009480191049784) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 105557411594264) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 900825484228100160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876165) (lf 8560054939110678544396) (lf 1876165) (lf 1876165)) (node (lf 2105597) (lf 9003002007648207601732) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230805) (lf 1117024657037197336) (lf 121506572230805) (lf 121506572230805)) (node (lf 125357547602052) (lf 891789698409218060) (lf 125357547602052) (lf 125357547602052)) (node (lf 131957302051044) (lf 8560054943508725055508) (lf 131957302051044) (lf 131957302051044)) (lf 3309875)) (node (node (lf 162734700691464) (lf 9298239962830412316700) (lf 162734700691464) (lf 162734700691464)) (node (lf 13893197967) (lf 1062960569982378058) (lf 13893197967) (lf 13893197967)) (node (lf 112434676543674628493180980) (lf 7748515307749944885286) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p26041 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95c331810e8e7320fc39c5017837e0254309819f02e1405642581f10a2a0f0a7d6c51f1f59404e0148374a023043c7e483748eab20fc3aa47f790161fda3c4c83f0f11403e0aa818aa01b17f41ba900b8f6a20d26bac0eb15b135ae6b58d74a01308cc803c08904251d4e7d387529dd31cc441a4e018a3a1454335415d82ba047a6e6c04d00b20f0a26ac0590a3e0e6a05dc0bb016e00721bac36106e9005600a84d503b92b5656a843b086e36d256acdcd08863ba249acad505b624d256ac94905922b52216c36f085935b670084431ad935ae8038d6b088637fa803c43b086e35a2802c02f1fde133c0ee50038a2a3d6400781f0a00307041898fff829605d2775c43b1dd53ff6221843b1dd91d263d687489ff71a0c183420b84160c1a1bec03106f93fde2cb859509b920f641f883c9f8f0b8416582dd12653af664b8c3302d2313a626cebd189a05b40b78c1c989b31340b48c309e4f145429f4ebd988230940b58c949a930f6c1f48d489c1713fc7e34e079bc63bfc21c8f2695b30d84014810d1f920dd2216c5e7085928be56c8ff6939f28bc4ec89cf0622266a6bacd751c1610e47034dad9b5a3af421c8eae885b04042164aeb92be018c4634a2f95d628e41898a2e86130d1c1844ff9805e013403647618f3e1d8256cc2db05922b627fbc93b0586254a7fac0f7085d3fce01681171fe300640364fef809a07c27f6c51d0a321baa12bc1d704ad2bae18e832915d53fae1b780f708593fa634183089f031bf47c0435f8e020d7a7f3c36f085924d649a82c312913f9627c81dc9ed314540f6476d9ed21db27f1c0ab045d0c2e1a3830a9fc30d1c341830a9fbf05540c84fdd8ac6024410a4fdb8b46167c26e4fd983aa01e41044ed79fb23bd41d18ed69fb30e941d08f069a8f345409d8ce29a87350c6a38d3507b635626a3cd431a8e0f6469c4fd7874a13941ba4d4787be350e6a38d4307ca34ba15fc2bf1fae3f6454482df15193f6616282cd154d3f5e15f892f12420b1c4914fd5807204527e9c6df0dae19c27e8c3e107ba3bf27e7c1d500fe08223dac8090f693f3627f803d03bd1cc640487308b97172c2de86ea9f9700d40ec41e1806a07827e4c7b70e671e7c3994fc7807a077265dccbb199610dc6514fc587ca0f9c61a4fc389a2134c347484b8a3e212a7e0c3450e1a074c1af4fbf8b1e0d0c055822c9f7b1bc433b856f093a1aa42da8fbb909a213c4114fb98b1e15c42da4fb78de60d527dac2911f65198e3bc872c8ca3194433186ea8ef3211c3bc4fb38072077a7d8c4dd0c0615ea14dc34105353ebe1b58053017e0e6a7d6c059047207ba7d5c08707a53ea60ab815307a53e9e42d876c8e87213c3a14f858c3e3e127d2cf690fa5029e33f867d09b9028e0518011014d3e8e04383d49f43157c1e8868509b93e7e1a2835e9f3b067c0644f9b829a11ea7ccc58f03ca08ba7cbc08707ad3e362798f89806a07727c2c34103ca163c11781a105393e0e33d814f05f93e062ca86ea9d2f0d1c34686ea86f700ec1bd41958bce040413341938326069c0ca4e8b84ee110c075810e8e231c447c14e8581860922388cf8d19063a2c3888e8509f23a5427f83db1cf119ce34186ea8cdf19cc36c866e9d17008c74547119f0a1354268871106c63a0c1fd83d48e231c44745c4ff1cf11ee63f7885b0e691c4627e8e971f0a3e3464183a51d161ebc38887b909aa13447c04e8b89be13542688375087a10dc74583d69f0b3e247c24f959ece1eba7c6cf851f1a3e2627f8f891cf13e4e34d84410bfd3e367c6802f1f23038c0364f8f81b201b27c6c4ff1cf213e474a800f07d2345406c80a0903320e440c4f8b8d3a17fa7c4c3db07d23a140438d149f030f541f883fb1d06141c022838a9d2300ac7c04e8b9d2211f474547198e3220cc2ff4f878c6a04cc1594f8589f23a527c1c4f31d253e0606c806e9eff10ec076810e9efb18d409984628e5f207c39746498c9219543754f7b824e18740a28f798c8a198639e880b108512461a081250c3e0a74322878710b620ea08fc6810921046627981da813b047c009811880eb021404e407380ea003c039464f877a14f432786610dd53dc61b68f709eef14547bac2a51ee701540f84f718ac602441ea4f6f8d160c1a7b6c0f301e206ea363c5a508091b1636286d70d8d3dae02b801c8f8320243e0437986d20de27b4c85b10413d9e38887b89ecb03d408d437f86d213fc1bf475b908e1d6a1bcc3b706f13d8e2a7854d1c4d1f8e38c87e29ec3141c1c54f5f81ee045a3ddc01b022d1df638c877c8e2b1c543dd4f5d86d20de27adc28d03b13d6627981dc9eaf0da41be4f5586d20dfa7a9c4f106d20ee41bd4f5186d213ec1bf4f4f8b9a15027a6c77b0ebb20e43ae472790521c9a2c2c12d026200722c0c58509a21602095c12f025600727a5c0ab01953d262ba809907d9212e02c81f08c331e4442d884a86af0cf41ab4613812a0312160c61909a6184a15fcf49057e0b641608932857f3d2456c82bf12a53d2616982bb05a224ea7a3cf471cf60f747434f4787c20f9c73a4f459e8a3a241f48e749e8b0f8c1ee8e7e9e870fa47514e8f887a10c47474f419e8234a41f38ec89e830fa41f28d2499570e7c1d28caa9e7f1b7436b815506110476019811c9e5b3cfc6a983e71e593cfe1f483e51a9d) (q (ReplayFast.packedGroup 6 0x2b243eb885f80c6217a692cacf1162285404c85731a4a02b455d8407156242c629780670b663e140664d2591622b3c50a80990ae63492857c7fd0fa942ae09390aaa15b070c49750ab828a42a683b80caa14f05547f050a58de60cac84150a3892a12bc2598acd15a60f1c7a450a18dfe1a0c361509f952e2b4c2598fde81ef03dc08d509d8c5a1baa84dc3c7213316441fb45e18bc21baa831c591045940d6345830a8e8b22c44dd80970e8a173c2df8411081a2ac455d903514da09045538a150146019c1948863184940d60df8097015a032439087d31f4e164441f822d1f8f0fe41fb8383078e2b247e38acca0531a0425686c29f8f28540f28203151a2a5c31a8e968e8b26ec81a8acf21322b4c45889bb012e06fc50a80a30ae61d1454b90291562101c7e38abb0e42163405687d320c540a60df852f00ce16cc7c290289a4b03247c987290b1a20ac55d85b3080e14bc5584745863a1d146925099959e15bc34888b11376025c50a80a30b02425e19a8d28a0b30cb482c50958dca08f2849c67905fd42462ac8210a11f13ec7ab508d8de6422e1ab86a9211320cc3d1508787ee42161e283c7159a1a0482a5083838e026483250818fe6114283fc413081e2ac481c8abaa0fb019406550638d06418a83dc0371eb9418e1fb83c5078e2b342569062a0f3051483bc7390e4941d633d9073878e11ea838c35520df40bc0a2506d82560ad2835c0b307f141a60838140a083163482050678066027a832c357208a0322831c15f0925418635487498e92215a82fc1771fc73f8c06440c5833e031282ec4f706ed416e0938144a0b31bcc1ab505789f2076a82ac1570925414e03380caa0a3147c1cc504f829a1284815c67708f5216633c88590b1e080c4108fa70f2240ac116480382be1a3424945b98e7e200a2d9c5b90d9a16ca561c373158541360e0904b8df20d5a824c6a9208f1b442da50458e521ea2821c02f03bd410605683f6a07f1c9c065503d904e16da81dc087014940e62c6838307f11d160df84ad159a025c0a681770e8a1c9c7e38ab100ce03327e3c4071f8e032281bc7ab105940d62528ac2a067026c2b98222a0631d0c39b502f8e7a1ea2816c383075140ae0cf82fea053025c06650278a5e40962c685b6a0473e1406550218fa61c8280fc0e300e540362c8822e8eb31d644164ffb81963e142db4fe38e4e1d127ebc7e30f65217e093885e9fa3004c7f34fc7815a2aea7dcc7610ea13ede024804b03753ec638d874e9f431dac42b4f9d89da14fa7cdcf9d02ed20560d288149f2703242da8f858e5620b27c0c01700d93d86275900c9d1719dc4144a2f815a032a431c02f03b1218608085e704d1217e39c814490bb13d47d8485b85963e1242cc6f11f7112461668490909f139c7c94613837e184a105c34b041521361f18fd09093008c7eb48478cfe3e0241fc3431fc520e67e38a2e867b0cf47db4829896e3e6a405c3631ec120261b68fa0900300a47454359867a0d62116c343045908160ea820484130754104420783aa081a1e6c36507991eb60e38f4a870f0d8c1c3438d86c60e3214ec341053908be1a1822e84530d0c114429986820a62115c343045509660eb825884ab075c12a4355867a0d521a9c33d06a50d4619e835088430d9c210438986c60e221c5c36307150e3e1b1838e883b0d9c20e441f86ce107a23bc4b708ed11ee25b847a87ef12ec1fb4475896e11d23a5c7ad0e951eae3d687aa8f1f1eb43c747778f5a1dda3b5c7ad0ed51d663d687588e7f1eb439f472b8f5a1caa0d2c80b03491d1e40587468f9f202c3e747db90161f6a3cfc80b10011ca640587288e7b202c39e400d8f3e00323cec79f0f391e063cf87808e37202438d48079012201a413c829104d1f6641487d88ee720a43b9475790521d5a3f5c83f0fd51e1641f87848fe720fc3f947c7907e1f1a419c84f10991ff642787fc8fd3213c3f447cd909e1f323c9c84f0f251d9642787649023216c40847fb90b61fea3f7c85b0fdd1f4e42d87d28f23216c3c8478790b61e1a40fc81f10651e6e40f879a8f9720e43e545939092164a406c84710191c3e423870e8fbf211c3ef46d590c61b5240ec85d0da9205643086d49027217c36a481190b21b522c9c81d0b25133640884cc901f203c266480d901a13323a8c81509991d3e40984cc834b1d3c0d2474d8e9a06923a5c75103491c763a581a4801b1c74006471b8e36003238bc71700191c4e389800c8e1f1c3c0064f5580763d5217ec33f05f90bfe19f82fe88f312dc23c444f8972113a226c4b90899114625c845087eb12ec1fa43f389760fca1fcc4bb07f1108e1b3842286fb0d1c7fd436986d20df21afc34506bd3fa61a38fe89feb0dbc7fa4fcf8aa23f3a7d4c36d1f513eae1b68faa9f2f0db47cb4f83867e3e0a7d1c36d1f450dee1b4837a9edf0d1c7b74f5b80723d6a80ec03b06f108f61a5823c86ef0da41bb43d386da0f4a1e8c36d07a10ac61a482b0856b0d2415a42b786920ada214c36f08510c361a3830c860f0d1c1834305868e0c12215c36f08550e661b5839885670d24159439b86d60e6a1cbc36b072d0e4e1b58392872b0dac1ca43d586da0f521ebc36d07ad10be1b7842e89ab0dac26a501b89f23e227dac4fd1f693e1e1a48f869ea700dc7a94115805a3fc408a501981d6) (ReplayFast.packedGroup 6 0x450612c8801064217fa89fc01b014129b60e08a6ca27b037c051513b81de175421140098012096289cc65f058144de3d588449037207c40d513584b21e043a851338ef21e624dfc1e5137d44c637b8641108a44be3d58358a25b1bdc1ac4a31865a28c2895c0d9212144a6387872ca24f0fec20b5125868e0d2489250a5868e0d2414390a4a24b17741448264a247005c050509180564242890c0130036027a88fc43b0ba23e2a88ec04f00dd16e62dc8144a237004c00d80df013d000e17c8002a1fb13fc7c4426fa1fa09ba3a7c7c10e9d445e2a88fb91f9d43f61a4834b21fa445a88cc4d70b05445e1a4834b03d6445600781dca227135c2bd511189ea184426d857aa21f00b41df806ea21b049c868910b8cc20502884c4f50d7618426bac4431ae943fe0078019023543f626781eca1f7153c40650f989ae0f52389c7150e2542460378bb9802e027a5dbc3fb1ee10e1e2838386976b11f47cb4bad876e0dda5d5c5c30b012ea627d836987760da23c6c78d0e7a05025d3c3b906ed2e96278837697230d1c1a48b758202179c13540058aae15ea001c003000a08247a68258944f11f425a4777904216da36ac58f04561ddc36a426fa0ca09ba4c5c4fd03b90b1e268801103b909be5ba8ba7175209bc1a381ad03660d241a28bab174a289c1488b91031605a44c4898b131a0b1c18a89cf0c162672513cb7517562e945d38ba9035a06cc1a48345144e2e440c5816913120b0c4c64a2797722dd45d28ba717521b7437380391eb22ed4335863b144e24325d2c21d042e2e92513c349068a28e41628a26974f09bc1478281051a2eac5dc8ba7172241945ba8bb71c162eb25dbc1690ba603ac137826d10021cb43bc825907d20be45d2cbb715322e92832c34b068a037c1224a99868e0d2c84845fd86262a6226fc2f90a9e3f62210c5db15610e364d789ad062a26f2176c3a30a0e01141c642718baa03bc210426f959a41945d38fcd175a137c1378349068a2ee41388b9121fe00a422182ed1512174c12b877f0ef21cc4417810d0bfa0b7c87c42eda0ca09dc5d3427197720d1c1a48345214a00e487e8ba703be09c42798ba921f60bb226fc4df03b509be1a4834505d609ba883c5d30bf944160718244a1ff0d1c1a480e701d6098c5d3426f84de0d1487f8ba8a2070b0c54f51018bb63fd287fc2c30592248a87ecbb906920d1401c81df09e62ed487d874505da18ec5d450fb8dba0d24373834505d619aa137d065174e0d241a2826f177209c487c426fa0ca2e9c1a483451f6a2e4413790f985d62ea287bc02f09fa077a832c3470692099413184d30026077a408c58f0b690cfe19f86791021179637c8467838e4192213c4d9072e109c23345e18bca178287ac6790d5143ce04b81bf02ed18f630e863ca13302cc84c50f187d236d2877c19f08f53dae0dd80fb1ed543b6382866ca1d71c148725045a08a0d62874c14b21cf19e417e50e5839a131a871c62302520a72870c1270c3a113a86fc7890f2941861909060a1bb04ac00e825d0565436e2c685b4a1b31b442d750d7859a049430f829ca1ab05b40b78ce2a04b14b481250d38266119a868c61d0c81288e092812714453c6e0a8818a9dc3350c4268ee107d23c6a07dc0ff01f606ea78acf151aa60f7477b50cf8ae615bc5324f2d921e15bc48547ed8ae626023f3cf2d1de500c61dd8030888f111c3f387ed0ff61cfc23c819d027d43363798677093a422a865c34702aa06ea864c1550615431e03287d0a12704a484950c5850e3eca861c08521831564109454782aa3fa22a2c545099e151a7cdc1bf0e521d1c7cd50bf837e041403290a9028d42f60328144a177067417f50b9820a06f40ba50b78cee1aa285ac02d00dd42ce1298f82a15b094c17e50a581ea098a851c13308c91e3e3c786d4a13f05540c750938c460a6a38ec71d0289420684087d6a10f1d2c3ee5061829619e483081768e3b1ce438e5083808614247d8507f9d8a36942218ea69f6f3edc036403180623d72818c7390f4a0d627e3c1bd020e051c818817295a7055c2578190959f134426d8614959b13f40ed4ac983b2076c0088abb89a2084a558c4ef0c292a9e41385b2952f041c0b94a8d8386018c0654a6d86ae05dc50ac7470f5124be05680c88e8b1d1420a892e937713cc2a1492f925e1d1406f8acf14da2a9c37c840f157616340e88a150ae616d441687ab20960ca41958311213e26ea497ca6d154e07144974a6d8e8a103c55d8413156207445678345047e03545368a15068602cc29785730b6620ac41087db1f4e41fc84d8f9920c62b245668a8d040604cc54b815f037522c60a588b09587163c7cc876d0b69054e0a88153003922c619090928fa304940a2474591621d1456185cf0b9216fc208840d15622aec05687d1038e2a9c7e38a150e42019c04c80c68fa302b43e88a150132032439087d31f8e2a9c8528ad30d86421c34186cd152e0c448414fc78fa63e9c1208a6d0b22418c7e3822ea10b055c0c847d1815a285404c90a301921cac3e84ac3916242b45614d258e561f22561cacf11622b0c0568abb080e2ac450a80990ae642c2561cacf116234942038ab10a5e019c06587250f8e2b0c1d54d259a4a1bb43a281cd159e1bc456984b3098e1be45538fc105721b344588abb082e421423483f7125e))) (q (q (ReplayFast.packedGroup 6 0x469e2d091a6a4c70984184526193320cb4531525f8dde17bc32051d99d724764756525786662632911d2572445497614786bea4b700cc08b413188c6117c098839686df0dbc1b5845ea4b30604052467b84be0aca0a7c67b029e11e292bc61d0fde20ec3224147821214b437a85f3028d23e68f488f9120a042c46e50f18b0a1192323cddb21e2338a321c6470d96190a92ac5ef0d4d494e1f58d328feb11943fa845ea15f2cec59685f3156541d683a90af213542060848107133d04a60598129210149462f785f112511d26353874902e949369268a83249f17d43a2524d8be217bc5344179813605e291bc5f1246d42061c18623210111262518373021217d42248140a49717bc90852198dde17bc90c524986e60fba3f4c4bd0cd1112622487e90e6d415625890549ab3354c25e8d58a48f442c3205245a0ee050a921c097131d030600d80190181490684d8a42a47f096c7c3523d82660ada91dc129089d26e691e923b137148f60828107158148ee08489f4a45f1b6c372922ea3d348ec8f48986a47704140838a10a4730b9c33552378d4a1b3c32052358e7a210c8f3478f8682188c3c790e2a46704148d55081a1020fe2918c41b089d41ce0a69072a45f11bc334522d824a0b3433091e6a3bf0dcc1d547f98dea477a3fac12d085d1f6609283830c4611443fa87f90fb21cfc81c819b028936fe6da8dbf073e3762911c127244548ae12d8fe8a44f096c9138fe8a4530f1c1f65227835e0ada14dc125053548961b984a507dd40be81791aea4470e0c910c61d08a1487e0928140892712b42494ed78f120a72655ced7195505e60828178a43b3db409a521b8c3e0b34322521989461ab290bc0fd0375198633081449e8b3d1468d8d1107b6344a659cccd19660f8c61952158a1a0e3a909c15f02b210ba908c1450cc21902907c133056948362358670a41717bc3234f0f999a3c041d08f0ea413482425e8d43109a3c7477183e51e3148267988d5107d23bd2903c7fd0f45481607d842e9e13330c77b83a11e1105ee333854482f305e40cb817aa2971b8436d914a828f191c421873d0287051c0cc8142a40706740ba520185c22542838c1c520e147fe43082b6a3fb1dac416430d82be0c328fdc05903dd3de630f8f79218d47e62f890d0995733046558ca0995f32bc667839f195147de6dc91b31bcd205630f8125102947d61f183f68f8b0e0c81684510fde1f128f9c56f142d47c61c18450a3df0e8c1d28edaa3db284452d85f114b147ae0fb8d72a3d304244c951e78c3e19128f2c2830315478e1e08072a3c305541844813902619128efc5af0c8a477641e8824a3b7209c2d74d219a420f6c68e51d987ba34a28ebc085014144a6894810ea3ab17d42f98a649e3f3c1478f83dd1ac1474e0e4818a9f470ff47d151d18052110c2e98f60a39f013c1cb51cd8ba603ac12c51cb85020c2212bc0eb04ad472600b82129eff10ec7bf511786ca445a2fbc4e70bed447e13d911ea2b7139c8ad50c78386431a42cc31f10b146ee28791baa32b13948ca4673868e19ca26fc21909bd426e059909aa0eb053c83a4f9986863e62103c21b040d471e194904ca1d30c84874505983824162569c1cd15a5082e345820a90930d8442451c5805e3d62103c0790a9e081a8e1c47d07ad428e31a90a2a383143c28886ea8537187c14d51bf8036004c06e8187013d46f602b8394884f00640968426a377154c27684dca373145c1cb51b78dd21b94098846500a7014c0dd51b5815a0fd28d9c43d0886377a8d8c5e104d146be0e28140a35b07040e381c510dd3ad68d683e507b63ad28d6cea907be3a8a8d5c8f3021227da8d4d1a923562a7c082894ca357042c0838922a35323944d7810913a9469e2ce84dca34b15c437885b4a34702b42c683f8a343074c38684c6a33f023c24283d6a33b021410a519b8df619a28ccc0631139465e0e58f9e84af174c12b5195873e404a8c9c4fd051e076a8c8c7ef1075463627e918c83c313f414781e0a31f13f47c45103a2062a2a5d6c4ff1759463614781dea317038c7fc516d8ef2075c40682590a9245b28c4c28f21ed3e3e026802b1f1d0a7e14f82670032455a56cc02906ea1ebc3bc80eb04ae435c56c518781ea00cc08d5185810a084a87dc1d509c243ea2fbc69b0bed460e07782588a4f149c4065087877e407a2eed08707ed0a2e2ee80f5051609a2409c83d10253dfe2e8917b1efd46061708f7aa233134410a47198e321eca7aac4cf223102c627b8f54815f02bc058870ea2ff13f40f0517d821a45ee77485fea0c702cc83151798df216340e3903d86b240f43d35089a1121a9a7eac0f51fa93ece27c8fb2a287174c07583750f5e1edc3d987790e66450a8bbc02f1fc945d62ab83d0a2e71bfc25990e4a2e31a340af830aa1171bcc33b908aa0a3016482846738dfa19ca331c66304b145be07d8fe6a2db0bdc10a516b8cce150a8acc2591e9a45628b4c513072d1236340848ca2cf15642bf51658b9215fa8b1c55707a945862b183d6a2bf1e3c14e515d8a0e0e8c022838aa2b709ec88f8169106a1cc47bf51598a9e086c7ec5157853e07c28aac6830d7d454e2078396a2a312f479d514f853e099a8a6c6df0db2452e30786bea1a718d4869514989a2133c1fd8397228f005c1ea51458bb611f47fa5143903e) (ReplayFast.packedGroup 6 0x4cf63148668a677021c01980a0a673114c2144fd7886e0dd47eb841d896e12e42e8841ca66f021c00e4387897612e41c353358a02150220fc4b7097203b420f53338d3a139c2bb45af816616ba998c6030c12469a993c3490c561baa8c0c1c300c646028b0c09122c1016602c9326a65f14dc29984dca65b18a4335513f802644fa80ed01d03194cae7128e2f0746317a921c09924854ca64928063114d4c9e28f8396a64b01a40338872a15f42bc9278aad0be22caa991c06311cd4c860318940a63f37846dd83d91b91493e2f7924e8bbf178c2ef86eaa63b14540f8531b8bb2175c375531989fa185a98bcf970d16158c18553158cee1264351531386560d5a988c2db0df24882829c1c720a54c3e088811301754036059900c979b2f340dd530d8b22079441f530b8da61912984c4ed0a791ee608381410f72113a983c6270c4a1372982c35903421e9439c90bca607071c1629031218d4c0638382e9232d41160e39044a5ff187432252fd8c5611ac09991fb08c60adc1728860a443071c0319045a08a032a320c1270c3a1bdc1ac87a50e721fcc41e91af21c210ec320519b824e488285ec1c3217914e636583588a6b14d429c43918d0219f436f846d233618243fa8391014d4bee01c81d88a7314e405346bd8df61af297cc6d30b6d4bde301919aa5eb18a423252f389d620042e9917a9eaf13c47ab52f1899e134c09887f5085e00641cb52ef87264a24976c51b0dd54bae8e0853c9e173be47858cc49e5310c421e8f28a3bb14ac93a92aa8c7b14ac2c791dd0c791db62c7822f0eda4aaa974c58f0b6a1db411752ab8dea4aaa2d7c591213216bc11752e7a08a0322972cefb086a3bb2971c4d90a79379e6f38f02a5c316349635113899e444a96fcfc1049d47768ee85b68c870b7432152dd80763d7296dc55f07a112462988490a3ff04cc8518f7d1f4647fa96cc2f51f0d4b5e83190990b5f1f6c3ba447b878e1634378856f093a19dc2d7882b0f3e1f6c23d92b7833e0fda94bc52f0b65447e273911ea2b700948ad526f83124ada835c1c3252d3f561438fd489271a04249467b8c5e19ea14dc2cd053518b62c8906a884f18b4213520f8d0e49ba82ac68120a947ee31a920e9f47147c8fd4f6b8ab63e8a1b5c36b1ed5177625d85dca26b075c89a46d586861b52561c343158546e620091b8a56b16ec95a52d585b60b744b952d383fa1d543d252d18ab60f42244c08f0912058295ec43b1a61379e79484391bcd49762df925c8a3314640f64117822e4a9a897c6f9038a44bc416529d84b60df292ed2bd24ba4ae400a929ca59f13cc2a052cd994a07d462b5203820e480a965c4950d854a7694e824698b74b2c66681f518b54b2e0fc81f31c1d497637086db24b94b2627c857ea58f045c82545a78b4e4992962c069028930a6614839f18653c461d283a11e214b0e298852f16a54b06298852f12fd045e81b8116a57f273451b52bd89f249920aec15d22c54aee21e8431197d4ae60e7835e9ec3008c7b04c738ba2174c6394c53a572310c624843718a54ae695c8443087232fa95ccca90876327a95bc0331ebd190e2968642a56b143c959c4ed0a81452e37086db0d7e452c3038ff69be337c474981f7190546de1c991b925524acc24091b6847708ec2ae4f219e6a10dc79052b3a3724aa400c842ea56300a42218f608203179c08052ada55a274c519831d15c94abe7d39062a55b4ab4194831314554ab64c7831113912bc60a6814b15e1190e37b864306b14a7e07d842a939b4a7c4cc831113994aae29585b6a5531b9428b81312511373e6e784371b6d4a9e37c8358822f1be42da40f581ea045a69fc3a11a7d4a9614e929904552a5e0de8a96a5471b6c372860b0cd54a86305866ca53f0ca41898a2ca53b1b8436d86bf2296181c7ed444587b61112770c6db098e350e25688b18ab60ff41e8484d9a863b8442683eb07ce3b92321d1370c851986093866121a1186630c88b0a5370c6418d89daa5331dcc3c55151a2a23cd294bc1c5037a2232080c101085d49f693e929711760b6443c529785a20b4c442527d8e8a229416f8872a42b096c93e8308808f011c90a406f805601ba785c3a11e152ee60078bb8a307174c8c152958222062a741ce831d260e7c73c529387b20f9c6a2529186322b928f2c15523ca0c22947ce9d1a320fa473e528d862a2722919c3dd1b7546ae91991aaa5173b0475383a519254a2628b8392a50f074426345a7899e169a919d233021625ca878c5f324a225d21b7c36f21e14a161878325064e2742704c5091c11169e26885a6a507156c1ea5281810602040dd455d8aba084a849c253212549fe04681baa4fb06bc159527b874a30ba93cc011042505d61668174a4ef0b7c19e46198c3243d293ad1dd0c85442e30e812722161912939cec3097a3b220bac6ef02e9270e0828109138505d60de81070bde05d2938c03500e949be13091e0a4db070c032813ea1c70794871413f8706049c83587d70e721f1c3f9813f074e10e422652478a1e1502901c1bd24060d5219ec107038a0cb4253833d24071e943d487390e8e480a0bac1250c3e491a0b8c17502e20f8484c5133a2660cea097c2b3056204bc0f74749894e1d22935c46b214548d691a8140a4d3154c2be5203a4060502933c6e10db61afa932c5530afd)) (q (ReplayFast.packedGroup 6 0x56443f8905032e23ac04a81bf0ae642c429689590b6620ac39480c9015a101c4b1424382b221fc0cb88eb120a0254051887f0822256403980670a62173461942218e02080410189430d0619cc18382a31f3d07ee0f981f70c89068e343926282b3241411f815912e6068c100819711d6245c1018943048645c44b8896f0dea163c0fd822112ea402419a8571216e214c29691da8443090c4b8858f02b225cc37a81a30402073c380929d0d060df41af893904a20a1415c81e50c3e1afc29682990ace476c3c541fb8346245c101894303f61a0c3809057159a1afa0fdc19711d624a4197824312e205644b98975058243c42b88ed122263e7414e4159839e1c1c9a6823f03f625d448281a30402073c48b820312863f841be835f02b20b9c13384d303b507ee482822103f5157604d8575044508862ae82210da915762b886f11252065c47583332012068c10090f5216e250c8b8896e84fb1c1c115c1cf1f3d08862c78853104e46920d1c905047e245c12189710b1e08ac4ba86f10346065c47583350ae23f0417389730a5a0882115c23f0346073c11582e706bd08ae4b9824312e224140d189170b1e1bd4296819711d6073c1af82e312520cbc2b98221844247f42d841a3834607ee12189708347388c4ba89050e0224e40e7819711d60d140d1934d12520cbc15e855d0456186c369862312da09f436a81e503f509f643385230a5e256423683910dd619a497b93310bd218244b1827d1fb61e0c95789168abb1c040e7934d12520d14128825312861a0c7f4837d06be023411f855d21821bac32686be8457388c4ba81a312721c040e7934d12520af411586d5847e245a115c58f03ca4a6411541a392e6388c4ba86f51272187c380823f122e163c0f2852d05964a9411581a30ee23e9c36a883d104219d431f85b10bd2159c35f4e239c462412804c197095223aa711c24312e215c40cb88eb066a24e411f891703ca163c115876f0eca0882116c7072699065e0cb8e2312e1087e0f681eb09ae47220cbc22d12e64c04494821f12ea16a40cb856f047e24142c0887f066202647e58d28845b3f041168e238482065a116c22d120a25c4296821f12ea15c4171893905721bbc2d98825107a479a116c905043e25d4494833124a218e4160822d05ae39ca116c905043e25d4494833124a218e416081cb03b23f2c0ed822d002234ac26884f902aa0854345ced10436388a14ec52d1d9d065e0cb890484531c1c9a441979f82087c4ba8575122e072c15c819712520b8c980893912e6079430f86ef0452250c14e868b0f161dcc8068f9912c610344b8429d8c3e07940d080ab053a21fc3c58243104e25c42c7934684530c7c33c820326d2067c0d082ff21be0a720cbc21f12ea15d448b83312012250c33c8203045208844b887690ec6090c394879110fe0bfc0558099032e0322804c26d0396055411647f18b921602116cf5b1f96062a10fc1cb06be430c494821f10fe08fc1218905122e25c485385730fe208a62c7831704421d8c3b28fa70f22208c116822b033e079417f89390d920b9c2d8852d12e5087e861892903960d7c061933b12de4db41208905122e02ac04c9009214e1da43ba821f045a08a418b858703ca250c49c8547054619ca804c0ab0e521f6c063909b00ce40244b1536d92e2430c49489050396030c99d896f06be02642b9936d0fe3250c25987f0a6db0c5c11187630eca1e4441190b30b6624e429682e712e54cee0ab90550962063c99d8190a14f080410190a712854dae05f92058bbe4812861c1cb06be0ae41719301127225cc30f90c3048224144b886f50a5a1914420882724ff15cc2d950c3a186072c93f835e83f708ac3b8875503f549fe2598f5b0325430e48b870103960d7c8618943120a080c171893903ca4c044b9861f0572024c06f887f015608a43b887750f121ca414e819901914796107808924fd430e34190a70a8e479414290c30d7d402620489588d17055414c829d04a20484184830521961a2c8045369863e080c33c82290ee21dbc3c48793217742ec14e5299a5320a629b3c2e323f509562e982f904a94d9617393638c5619c29b0c47f085112460f28490a6bf0b541708744a6bb14b40fe5031838a40c29adc55707ad19060e28640a43b48740dd44e589d213942758f3ca4030b749004b1992fe0b6c58c53598ae615d45aa50cfa19e29842ba8b56a6af135c268853ea6ab428c7d191faa6a70d2c384859b0dd54d4631582b2a20b054c0c54beb897a21324dfc26f068e0d244df49ad84e605a44d64b6186960d145f5910516c12fae137834b068a091c2e681f717d504a62c881289ebb00e47ac407983aa01e438745d1807a3d72076c0ed0876108e2e88422a69f072c0c750d9a1b21a928c3c157039a12bc0c747f18a8e05547ef9187031d11e6314845e889f1b2c364841b089e11e43fe87f0a69b0ba47cf534b8b9a19c299bc02b266d4d261739196a68f14b42d8534585723f0289bc2e31f81057e0af868d0611215e42b87ab06ad431689b863e9ef313ec1bb436d86da13d48624a15859a3de21aaca1506a93d7e0168f5e8d0b1a1434484dc9faf13ac7eb47bb80221eea9a1c45308fa470c26d8428a68310f460450c58aae13727b2d0c5173115461438f64879b12ec25b807f0aa20f3299fc4d70afd) (ReplayFast.packedGroup 6 0x145c9764015802a429299bc015266d1a1600a8684a20b00548824153802a054a29ac0150a690e4600a8390a60f0054983530f802a4c3a836c01520d94cc600a9330a65f0054997514b802a452a8d3c015234d46ee00a91baa1bb005486e4fdb802a3f6a7fbc0151fed217600a885c814f0054053412b802a04aa2c2c0150b09007600a801c89bb005426e53bf893a16342b786f10cee40ac42a86a2a77b12bc8d053bb87c60fa46fe53b981d6174c89a536f83661baa9b0c32b26dd3a2e24e8e8a8bfb0d342fe425584ea0952829c0ad20a5033628d80cc8bc7178c9b053b7805e077297bc62525ed02ee00a80ba902b0d0440a51b78a2e46da09fc591027d48de37792368f1f12e43c7414785c2051a905c6ef2415445e0ea9116a5370c3c94d5295859a431a0a8c15125293b5e76b87a4a76b39549d9cb9b1a094ec61e392d68e3b049c38e50298dfe40a29d7c7a906a11d260a58748a10b072c84253ad894645423a9c1e51f321d4c0fe53ab8a5a16da9d4c0ad20894e9e297903c8d5b02b435653a5838e4a9a9d1cbc708e12a9e5538840a7430b74296903ca73f06d411e52e1838e4b82910c2db24414e76082939b80c6050a9ccc6810d814e5e37885710d494e560e1806302794e4e2e6853e8d5b1bdc82246ab8d5a1b24355539185c6465a957c6df0db24abc18451f187061f4c3f783f90da647c28cdc45320a10c1618483050ac246128c8d2ff2322466a9c7c231048d195e49685711261192e32586570dd5419e0c4808720cd4e3621f84391d19422637286db0cd11486313852098f71bcc844835298e731cc63d85d5197d4e2e1908aa8a07b1be481e5389a712322c1d18eaaa7130e841cf8c96a6e3018c0a2512fa25e4dc29c3c4eb06e942a685490bca47714bc0348c4e98ab079462a46238c4648ea9c2c1a91f3d4e0e31690210f5938ce1d28e32a70318ac15a537fa6fe3bfa78fcf471a2d3b9e77d8d3707c23b8a14ec14d093e0ca414e4d499e3e352477383e31a754dfe25e8ef89d930ae48cb4eb986260d5a75aceb51d723ab41ec8ec8942b1bd42958a14a6fb071495352038dee0b7c901523b883648ea31ec6f50c7905e61978178a56f1c2c8cb502b8fb61e7c1e392b720554dee5f58f14a6f3096c1494fff86423ffa9bbc7e504e108861968220a6eb1bcc8225373870618b29b8c6f90b6d40fe056903e9d170f1c745536f8de60d4a9b6c6770de61a9a536c09514d930466088d32a6d317241274f4d85f209647a68fcea6cb0554182534d9d620e7c76051c98b9215ea2fed1c90bf93c5678a934d1dbe0f8c699534d87b60fa46a05349994232c41ed8cc2a5431bec9505347838a0b6c9534f2395aa3be46ee84391e454c3636f86be87db426c1e387d50f9a0fb27fdc6f5015a16342968ffaa5f30a9c0f852af834e3e7a952c46f23414a660e5835ea50b0ba47e051818dea14b48c04749821617d43a45263835e06a40c75243835608f291ecf250872377a8fecefb194638061d18ed88d8f02fc363412f8c560ac4700812ea3cf41ec96e818c8d531b3c35451c9865a06e22fec1b9250a17f28d2c2e5247d455627a857ea24b1bac2438a988d731ae435986ea8c330c8430c50f187f6458a86fc25b05e9430e1b983a68aa7154c2aa86ea981b0ca444b4565937223c4085892c825b04b460640898112022c2b250a78dca1b6c33850a58c06182426e50098e0e4d927d9c33315d9118e09684629f3b18a431a82f09c471c048aa4d4b9bb6110c79a4c119a9610dc6aa4c0d8c52118a0b2c165181a3ccc1478e92981b110c6ec4165851a3a4a074c16501d2043a4a6c1591299002617c800904112f564308f86979b2f34033806910e12f3644d806312012f1e31a923c97370fa47058b9b1c9d2f06921889a97370fa470583eb097a3942103c225040d2e462af848307ad2e161fd80589533177c2174a1981160ffc1e949bf897a393a29ec4d909a614f24d6c48325b5268628a84f31e9d219e2e685448fa3003c00890f9072d1e2e1fd83968f07176c36ec47d085d179676584431d5105de0a5832102ed13c626884db0c2d0e3616287d0852f13c45d341b9871a4a1494d89c6835b06b47058b60835b06e45e3829717361e0c04985e5181a2a645e08347035a06cc1a58bd5031605a417c89bf134106e63c581b703721b740d681b306921b9c1a2912505022f3433688388f170a5c5cd878301260dc40d681b317aa062c3c58169178e44945c88c1115aa09ec4da478b8bca30345ea8a9917820be414b8b9b0f06024c1a381ad03662f540c589ac852f17946068fb30f0617946068a9917822f5410b90a5178e0be413781b7068e06e40d681b306920a345e6829714311e0e2f28c0d20362e1236ac0e7085d184e27685c10af5179683283e9170916c62f0826a8943134c2bd429d813629b214cc23703dd033622e839a818f031c0cd80cc850b1bd43d287a7107a209c97c864484870d04092874a84431bcc0a684a114d9065e05685e482b3056443f824312e2090448b80ab03a610444ac819711d6019c0398905012a184c3908fa7014610342e485bf12c630d498690630aea24e41108974848724140cb88eb048625cc38381d3269a24a419781d302b221fc0cb88eb012a090c4b98707037e15cc8588959206611bc3b484c7092a3e6a121c24312e2)))) (q (q (ReplayFast.packedGroup 6 0xcb455940d381c2034c0dd46318c621baa506ca172892283247ec8fd11fd495ea1e92571475154601c85509c3707b470d81eaa89f023c1e95443a88623faa26c2db058623ea514c32114512ac698d8ab0a8970b3c16e874494630c4c5185449865a261aa23c6832851511634086eaa1c7438c4c45069837a41a247ec90f062a23f2a21c90f065a2372a1fc127287d5106524832d131d50fe0a291f10e6950f6193832513390d4e37b8352947350f451c82db121950f616e82e111fd16562ca85970c0a4292a1dc1e303da3fb61378feca78b4f145e3502f838a40ba4e8c9d112920b744af5439a84a26bc19589bca79310b4791527983ca4032320c2df0c81474674b84b492a74d7c8e882cf05ae254a8e8c74505c20b744914347868e06ea8a4cc9b191631048e88c70a1bf005435f4f4389fa18140ed4abb801e005c55d81dc9c43133c26b927903b90ade15a90df056d33e610d8e20960b076c0ec84cf27912bb667c82191a1d276e17082db13b1274617082db160915862b08210938f2bb44e889c7063e276a6fbc045008637da690cf431a411166029845903751f468a487d103b93d0e1f18f42a86f3ab464c83a51d9933fe10e821919fd44561c983951c37133c88a4df99bf232640fb8ecc9c2f385c10e82171c35385e738821b1c2d50d66148c61043632b2a19c1db03b2134400883d4858f0f4416383d29c33386474a821b1a2950c67388d0f07d239b2a17cc29195a0874759542d978e0164851542b826618d412d82b693a30c4419589d095db0ca419a831d15d9509ea138b07063e2b92a14c6fd0d7d509e195831115ed5096191832f0662276a09ac62902691e36092878d21ad508e2208ca28c5f18bc15b5421811a0852a0fccb519920f64653541d89da15faa0dc6f50c89420684088df02162442373cf2302b1119637286db0cd906de37381b708c90c36346830ca833177c7f34565937215944b84bd597aa3df291cc70724715046029839880ab01540f54d3f85ca18143354c29a82230a41d28d3ea82f014c1ca54158df64c9a97cc1d903b6003c97c54139fda07c2a08cd2d1a6e0e8c6134fb1808a141c7d8540f887e36ca84ecdb30886381a318d09d0c62137276cc4db04293b561d283a31daa3b742198ed8a81b00d48eb540b802a42926a3cd47185d502668d8d1307be345aa03cde51b760e946284d4d8872110c6a654058bbe45ba670ccdd19d610dc6705233a466372266fccdd19d20f6c66f47ed8aea1fb2a01d403087e110474054039cf6110c74d5401887a36629ffc44308823bca9fec517072d31166228db9189e0e846e04c45a7fa0e941cf8c44a7fb310c1d18dae8c5f18cc31784dc8abf157c37553fb9ea219ba9fccd4b1ded4cae268919c8cb3193432c86ea9dfb110c2208efca3df04240a151858ca61994375517ba30a13447c44f0f866a2552574d25d24d1275e4eb831d15d138ce8bd810e995b3c3c8f78ca7073e32b2630d32b27f238cc63053f9873e0e8463545838b0619f426e5389813602644474eb3a7123acc750527b9aa249ec69953f78aa61ae42c153f5811e458a9f9cf711e294fc6315866aa5f3133c0f848bd8a3a4be2446c8bd11194fbe649813b1b494fb66318c6907b2317a92cc08324b1054e37d86be825707c40a9812b03754fae36f86d70cd54f969f593e513a54fae195832913d130360c38181037522f61958c0c911b223419a88bc9d673acc1d28c8ca7d31ad498d53e7a63613729f2c335160d116622c8394a5034a0405053e3810e0282067c0db019e06ea9f0d3e127c621cc085886ea7c7041c084888aa7c321fc45581051125203e2a4880e8b7b16f4923448b89164dba969d2d306b14f7e3408160a7bb45c40804777a3e21dda9edc06303860b6c83793a4a42b096c90a44818dfe12b4263445b88b611fc24086eb00a646e29ecc4a720011aae2f784a70d551a5637786cf0d2a18fa9ebc0bb04794b8e1d7919a80ab015402881baa4ab47ec2165013805e262a7e4c4eb2025095e13b82569bc7110c4008fc9270d375600d811a9b9f05f40dd4db39b9e378c6ea843d1b65378e21884331b79373e6e78de2a47318ac91c46118396403a2ecc5d9148a15bc52445d98ae615d459c45d787660efc23245cb8c2249542eb85d90b9549569718610a0031bbc92a435583820c4c1aa9000a7ab014c1cb533d8e0a11ac99e45b9824e16e22eac5d504b14f4e061824e9aeb13ac6ba53d189e6170c9ab857ea79f0ef42a253cd89d60e846ba539389b2185232ec65d09de2ac426c9392a79709b408c53c9801e07ba6bac2771ae94f1e16a82cf12914bce28a8540a51b09dc9795123a51a27a27c9c0ad0b1a15c47c940718056448c038538589b6134c2bf536b801e448a957c5a506964daa946d28d13a5485617192af242a0acc36b93849f0300447c0460d80563eda302c60d0c0a13729e2cfa321454f0e2e984e70d3a153c2ff882f0eb61de400448118de215bc40853c18c5219b27f4c56f022d3e6e1e281250bb9119e61784bd1861014e02b80528427025c7cd40bd812a119a048c0910ac6084a00ec0bd00391d2633c87488e9f176c9098fe887171d3c1c552ed8d021afa815c49d0b1a40aa85bc6f10ade42da852c6e50db619aa817c10905a2049c8178350a047070c0329023255503de01d80f68a2f) (q (ReplayFast.packedGroup 6 0x17241ccce0b27762c641cc846503ea3f041278c590e0a3c7c7e98671081e037c50d861b0c52320c977928f1d0629144808a33143a07dc5118ed726f93166232839916323f040fa8a391d252e962978a609633104c96f839988ca104420a81f5179a3f041cc8f1f1436320a1ccc1f5082a10441cc4465911a2e9458c8705111a3f042e6944d049e1194207928701be3c5438293bb1ee20f541e885fb002e120ca2f4b19911a219a1cccbcd1472320a105c0971a8d07d610581f50e0a0e642dec66f1f82172412792870a831aec2c043998416087e27685c31f82093c209944d0afd082e44681f50a8219bc7bc81f50e0a150433886290c4e19bc78f888d231e262c5668f4305123f040078ffb048a0e64105821f284e24d473745419f8222340fa870502323e347ac8f5d09e63fec00885bd0b9a093ca26854103a24a1c98385152486085480791d0911b3f0495f46b381360264449421f995a485461441f5843e3f04209840f111a07d441c89d10a361acc82e8caa8d67087c2078fc1082607d441c851b082a2c642b989d1111a382c656451b80b2146a0fac21f1f82091405a81d11faa223420a93bb03ea16049c286ff098e1acc8848fe509f2003c01c81db1fb631649fb8293055a504a7eac0df043d223610f84150826151210fc21f1f82093c384840d21ca17242578fd5043e3f04127870921ca12bc2e682450b3607342068411277644fc83d81811532223441c89d11efa505c655488d8e223e2210fc88d1f82093c10f840d0146491a9b1ce0b1e29491e8148fd59c160b1c78a421f843e22367e09368843f3f04127924701461034208821f03ea20e44e88e0b1faa3e1c446928a843f491c7e0824f0822028c10f8e0b03ea254c41c89d10526096c4e3928a83eb3f041228aed046207d210fd2470146087c566488da22a2234950c0991851491e7e093629aef35dc66d821b1b55119623284ef248d3a4e6418e931cf20e9491951bd83ee37ca71cc48b037538668e084dc9be3354476082171c6d146e8fd8393237a146c15a4c59a2ce499411e421f83ea083c10f8e1903f2514c71c41f59be207d49508c58a8d3169410854539aa2086c71b41f583ea07cc66052a183f207cc7065215843a4a2a71ccf3103f2330a70fc4150145319e6338e1f1c72085c7614e1f843a086c70f4c6799fa354c10c8d22843f330c617821b18cd084605f823c841f08c410f8245242a0844a29820e86230cac1888946843f08c410f52438bf61c1c13e8f9f2486092270bc95d0a5a257a576ce1715da346a7abc03b1ead3fee95086fb0c164c322fdc24f0bf60912300c06303863fea2fdc0d50479132630084c90bf541de83b9394a347436c7d291a2a6af13d49c2861492674d5ca0e4921813a3692161c93328d2248c1618920a8d30b6c1648a88a8cf3f6c124451d9efa212c22f84610a3a3dca9ddc345069609129cbc5710b65401e1988571272e3eec2d94269816a401a07cc0f904d14d8e2e6824ea6bb407c95fc4130822093a936c0d71e8d06160c28b070666274a123c41100e509161228415048d21063b9873a830b0c9c19289e8805700ac7c793d6805b00b40c2817f1f6d1d5e9ae852d0eae2104a0d5217a42e34d40b68cdca42f05bc0b48db6a02306bc9364f6d8aae467a7a3c02b1f020282778c029202103e607c921693af27344eb92be9c0f154c2c046b9882a1ae42c0411b9eda046a6d9ce071b6611047784f1f8e0a4d8a175c2f505d61c1431586689a273d1c78f93bb07b2344a919ca470a5a291266fccdf24660f8c1f48db08a4307a429054658abe0f42245c48b24090d1e07e80f9068e0992a31c7450a6214b455753c38abe0f5a7c2cf8521b524ce16a82cf057a24ca8fbc6fb0cd546ce8fb91b3278551864ac8aad020a277aa22c7012889157e2ad855ea81f11f421553c7a78e503c54d5415a82a0baaa2fd3272825517619a83291551516e16782d512994eee7a38d109c074eec6764dfd9bfa380c1f08ceca36747dc8d9843f1e714236368908ca8835134a0e51cfa88228ca87cc3fb21f2473a3f4c7050fd1375e0af91608d134a0c1ea83d30d1219626a7cd4f02d2375a35cd25d0d713f9e7f38f22a4030b6c4854b19a4022c62a26c4d709a2150250dd44d14360b2447f4dd99dea37642218f32a8b31b7c36b8668a8af05a46f14ae5865a2b92a12c52f0a6227f29e1cf0308823bea2a9c4f50d6a154c2bf533f899e4cfa250c4db09413fc60098ff0a51b1bcc9d4526d8352062a05ec3290179495e13a93c28e930c6c3a451f38b2249b23dcc1bd0f7147be2b991f2a16f509492b502785b247ba574c41515d1378e0148de28d0f127485b455d866a157229ac6f9204d0e4629a839084c3110c94640cd8d0e098202bc05701993fb60f18fec8f73049c3dc50258dea4092536c32914d947fe31a91fe91770b8445d54559de63be42208db4a173052c85c540f85b624924ecc70f0f5e0dd216bd44b135e0b5c4ec4ef1886a503c778545389ae07be00b81ee8bcf179c9098860a8a30b64589544985a60b444b94e8787b63a1a130c261060d50f6381866aa7170f8c743442784c6109c132529ba7162a3a7d9d29b1f653a2e5548e8b154542761898af69dd73bac61583db18693bae1f483dd19692b7653c81e515b9381e703909d1dd636ca070c9b11536) (ReplayFast.packedGroup 6 0x2792595d2c3165547561db907a89f7493c8ea8a1686f713ec1bd4c598d3a3162948ce7b271a3662272c4f922cd138627284e109ce3c0a919ca3f0ae62ca290ac4cf27250c061808eb29db3153480a430198c2085c614408d811a0c0476c80f8a16f09dc7674dfd89ca37f478184e71e0137f627084e31e09379e94889d2819b3dbc0664a0da16e37f45064a2b9456379c4f4831f139128ae5158a489a231a746884ba5a46614c45d24485890a513a8ecc26f07c63b8a79bcd2123b11c6627587189cc7398c69b8d5d07ca355a731ce631e020f9c79b4e6387d60fa477d42858a560a1271bc581267e4852066c0cd09b9045671b8f332422398a016c02d02294dbe7578e4104ee367a9adc27727694d3666883e5199537161f283db1b894cde6538c9d26270f8c61353078146061c940424b868a092a6fed45d287133be6fe83d907ce33ba6f7cd6704ee37ba975c27504f6359292bc4110b01154e2a990568c6f4cfc0f845538b92154c174824e8c2b448492d4553a6d2154c30a92570d76468230ac5c92222495a2a9d3bb0b92093c17784f50b024cfc9c2855308d218541718636a5c32b043008ab49da70d841b18ed2a35b46b447252d9886a39da33dc1b50cf53ca637786a29e4b3ca479252cd8dea1bc4500529b8e0a11bc33852578b920bba7c9c6f11f2536265dc8d88987f3dc461f45218b46148287cc3b321f1484610c925682f717340bd4e838e0a3a0a8bac3452889437e37993128eef16343bb505f837e417a1c5c36307151f461fd87d09a7f18ac69f45cb89de172a80ac27727713af637d90de9d0316242c5880c9be30b849cd4cf1865e0ccc52d4933942226d419a8ac48dcf3a3c74042ef92020bba108d1610421117604b889c85df16048a386ff1266415c1278345226e0bbc8b980a309f23f94705917724ca459c00780131532405479186e708ba1acc6f88c2f03ee33c222ec99314ae227452c80630a5a3af2177c5810dfe4cfc25e86c109f2029a133c45d0375092e1a5824a84cb4b6417740fd84ce099407e8fe0a28f1bfc2569398997702644454211a2ea4d6c2d28211002e07c2644d147197532066448c7d086e32028b1cc27185a10dc61b51578786101c1cd44d59f5e135411e514f84261ea2891d34d1d4d1366009914f09b2455a71cc45708aa38e27d9c61f024a484279cd3a913b9399e0e6818a96572ca42968b2a9b13448499b439580a60e523fcc61d0ff12c9e35786b525d52b965728ec51bba09cc7334ae595ca09ec13b8e4295cb362413a8da4892f10a47914405880a2c9c24f89de880b125c25289e286db128488984f506da49a42024a9195222a6c18989b0954f2a7c573831913a906ae0d881ab03150c0e045916285470a84151830326de06ea0dcd1231e7206e457245fd8dea14b4553863e83730bdc1909122817302e40dc85fd1f6502e62fe929b0371007605c801ca57b0c3c4e452bba50e105a0aec15d22e94a8635d9110a51f397c1ee8d0c89132f1c2448f7c9bab00446ea5289978e12248695247862a31ea921cc53248635aa141c28327460bca921c1f71a99485605386c0860706ec18180f8a41b27d44ea889325c227aa55fc9b5093e2afa8fecc4d213a485c1d28ddf02d2355a8e8c28526f90e56237846b0729473e2ef8feaa13b325475483a51d8d3ca67948eed08663c0a79cd09d160d3c9679c8efb086e3c928a3d2bb193e10cc6544f419e824a9a884c95900c623022f2c5e51b4d40de29685b29ff73bec6ab83dd1e31123e0ab848e89131224080417b877a05ea244d17110c103fe07f84889fab3c4420b4fc5877e131a7aec097018d33d60f28cf49e8340dc2d94347868e099a78ec2e326b93c46a34884b0d8d3c3e9ee8b7484df0f741f48f1c83d70b7447940558e8a249c16f8a9c803307b47f6868303c609bc0f681eb00aa3fb400b801927bd3b767e28ca707d6309a6f3c31d066a2bda6a6cde71ffa374421b8db8995f32bc7888edd07463c0a670cce11a9a4af469d4ed7848a16fc11e44638b92118a741c629241939d67418e7511c93a0e1948f0e92e725cc4a682d31251118e2e684631eba3b5c74181f508d610341ce8beb1ee20e4c7a04f5d9dae118c74181f508de10342df8beb1ee23f0449a8245273e4e027acccad18520fac1f491fc87270e4c1ca84d7228d3b5e2318e830b9a105476b839d081a3f0441c821f1472146c9504f41985232b41ce8415286a2f341f492cc9daf3a0c2088fc113a13a4e944851b08d620e2741c5c91d053a1e9f291ce97834e245e04e8383ea12f445d84638b7e105489f8fc108c6091273fc8dd058a262273ac32b11e937ce09d93ed0432507a515c98f064228aa6cec4532511351e1f48ca2830b312c2218cc481c306140704d17a806364ca008d9c9a23087462cc169133922ee45d8c5907ce0fa474c4c599a360f9468b4c3f9fc245c4a274a239e82347475683eb1d5124fe49f8a2307ca3a1a49fce7f1d320f647444463a81a08f401a80ba86230c444aa831f127d09ae1358b7508c52c666438df303ee3a72511ce7b07be39d245dce7f1cf60fac68845bd991230fc21d8c8088cb4b544a682e116250e662ef8428843f087c16d88ba843f21e416e888483eb0e640fa8705043e16f20fac88d073241747e081f51472119444685451d25240601c8fe488cb))) (q (q (ReplayFast.packedGroup 6 0x1bac0398e0f0a5e0b9c174898704d61a0c358867d013a06da135c999133a16042b78119199906de1358ae4826307f44cd846b0c521c1420a8889038610444c78065081a264405681b702624684263898d03524bd41c08a2f0e421f4c1fc86cd244106de20a8889002a1bac9a98345036e26144c68381270504c620a80a3081a0054208846b0c521c1437189ad0b6e04c4267853327ee1fa47bc80731dcd16de33a8495082a22242068991083211fc4cb83c708ea40fc3ff41fd83fa263c2db86cb88222662302c58d1fd116de0fe898f0826222420386011321169684d899683fb07f42db88890b4a26340e98605133209044c285910ce310344c84605868a222403286d3073a18e42d4852b142a163c2c68989130a264405f80730a8a0b843ab8c8503c60b8c95694688b6f10544cc852b0b1e26142db823f131916de16f91d083fb07f4444841513324aac4128755082a26641a4c52b0b4107f603281c30b4a26340fe8989142a4a544cc873b04821c9c7a5898483fb16944c6870d03a6070c0328015069207f40f191fb178e4d9c2f08987054602a406587250e72409c4c941fd8b4a2634032839d0c7216dc0558985048226645d292ab05c21d640fe45b78b4a26340e180652046032c4cc872104823e9c41f45a58386019437b82df260a411200ac0150b7e266200ac0151336161c783898f2556209429588dd0eaa1686034855b85c207fa00ac55b002a10062078990802b2374200846b132a005429185bf13323c1c4c7858700d2049c81687c50f8e1b2c41285b68ab72374200846b132a049c783898f111201940e1855b132216760568a2f23e21c822adc5bf0b4a0922200c0150b7e10042ad859d01460a5c1fe941d1e29156e783841688033c1c4c788dd13260054071829706e601a465040158db61b942d0866911ba00542cf89850b3a2644200855b09b613442df8f0723d2027430b8f2501be3de462c45a191ba00542cf89850b3a26442008f07131e1ba437086db08d626549778604880302cc2df89991e0e263c2c38670802b23742df89991e0e263c2c380150b4616844c2899101661004338d0951d064a8c4ca899d024e47c437888210ade16d2200c0150b4226442d189850db61ba4370851711ba3c1c4c7840108d62654302c99323d202748f9888901c644447bc8c448803005436d86e50cd21ba4370851711ba3c1c4c791e9013a3de46df401591ba1b6c37284010c0a19c433491a1212a005450691e91241181620088dd1326444400a8605133a47a404e84a30b7e2664783898f0a5e377a888c8dd0b7e2664783898f0db61b94335909523d20274843923aa12b0ae42df89991e0e263c2c382e9131a14bc8974401897a2374783898f0db61b94334860523d202742608f791b7e10048db85db25513f569d3898c9e0f3c1c20988889e0f237420389911e0e10447d4c60113313c4608b87a90e521f6c8fa80c89e0f10444cc8f071332266c46e846f082648bc4448407132202b47928f1113393c9697b860928cd3c462c386f11e1f15bc2da882b0e522a32783cf07080e2642783c8dd0826222403181c30a46161c0568a2f0e421ca43e9882b07ee16cc8f183b901460f6c989483f907e261276ac55722a908262a782089c13147484a845e8fcf38243f34e879f4a4262710c5250bf1382670492531ded383e03981f49c1b2edc78a4e0987ce0f946a9478b8a260ec43c54dd981f61e0a6dac4af21c9172e32d83bd0b9534462e693ce99f349547874c8984ee4732118c231041e2b222acc34b20ae139420a8558849715642e4824a98b3338c6e183dd1b6930a67068e091e0d15662a982111852130c32f84f518b2181c35785c926d209241718fdb08e218c42ac85571fa931661088c290cbe17248884c298422172412782e925424682108c5c904224da417482ee83db0a9c0f642118b024cfc20b936905c609248a3821109ca3c424e7c9cf25152aee6448ed51e4905ce0df809702e528ae4ee80b31345045608a80df23a6064c20784bd1f524d8a3e8ccf91d990c062ec8df8822b103c20980df18520c0406f823f05c6104c20784150ba20a0470d81150bb21f4455d8a2b02be0b1c9bd4abb9d9a34a404d92c28fa328745d28a0303ca383a08ac4130ba2105408a942f0fa22aec5f5927b043a501c0b492c31e612aee6909436822b104c2e88415174a31643e88dd917d6045455d8e2122a50c06209840f01be0c04614c6c51dd6451c25e92db0ba23c52180c0df05e6104c20784150ba20a047438301178e44546148c45195a32bc6888eb286034e3c02c830118b330a46228cad195e31647594e879d0e17646948eb79d5a0f9c9394dd99d6e349c1f18ecc822b3cc46ec81149d9f326c75783a51d9d477626883d4a1ab04940de86f524693afe2c791dc939f275c4e7852b059d353e75f90d51a9d3afe6d28d2302d63afa865d0010d9e497a150d01123ca4044865408d85420232956cbc70266023604681ba8fdb10543f652939332129452b51538826454a930d261146d28ee6d984bd1e45115e22b916e945328a451d4e0d8a0e14347064d499a92337c221935aa2071b3c31f4e87a55a3a1c7fdc6831dd71bfc35f4a919522379e6f3832525793b9e775933695af2cd42968b32859f3fec9498ee6857b440c16782bd15ad4b0ea1289e70a5a) (ReplayFast.packedGroup 6 0x1c4e1db8ddc8dcf406c675468f806a037c9f18dcb203637a41ed8dbc8c2b13dc5d3417d808a1c4c176406f80de4244024804b181900ce30a8fcb051a41940be8183006618340fa40339f960a34019868f256e0922347c0330489044608886e71d3504460888e8d086e39ea088ce8f086639da019c03302220282188c31111f904467e5818320ca05f498781bb03120a1c7da8085010e4d940888f892036134426986c50d1e115c2474111810a3f2c0c1906502fa4c3c0dd828d022208f47c484cf1ee60abc9a992de822302147e5930f02220a3401982390af326148cb92b70db615e24c2ced7049d25ce7348921897a399223fc4f508fe2c9a46ec1d105924a1a444cee9220d062e8ce9421031521867778f05087636ea133c2670dd5178627585fe83db0a9c0f6823f05e50a8e2f082a28db31a74366463389e64bca313c6270c660bc20f6c6df0db23fb40f6485f878e41047d290248b0713d42c1864a87db127c1f645838aaa160a420c2811f9520fe2218fc8902313cc1de92f2809b013474847d9875e2e123cdc62b23ed084610887d88eaf0ef40fa4211842239ac3cd87568fff144c7a7479b81be08443cd47ad9c16118a108c21112020a4a2acc0110ab108463ec8e4b051a363c3d6901b1a1a05a47058fe50022156470a8217002a064c72b821123a63db494745598ab243023ecd0570f5b1eb46868b9b1cd51f1623e9160876b13cc28983b522d51eb606f879b9cd6382c72b80350142021c1ed8e5e8eb34d3c9ae4757973634323a9c39d203d1ba677c83a51e651b8e4308bc6884f218486984268d9b137c17c875f0f360cea365cd0b04c233a2342d3c300362a62338d08708c518f64b9863d2892514231ec74505be2a7a2dec6d92619125e3fa84968b77485427e93e68b6f4c7c6e28db707be36c22d2cd8707b636122bcd3d7049114ee259853b0326037c259853b032645cc262818f0366498c01a928081e303c4067451b8a36434a29dcfb5096624043624537a65e51621a3c6f71e710a8e1518346853f134c267829e8a67064c6a7801488ff1bf427786af0af216ec9f48e1888bf06bc0e583451eb6062c06b860c8803166c9344391a02607d209ad32702690d2e7bc829726790b2623f9204850b28bc0fec3c70e421f4c82041b7850a4e9200ac01511b904fe2e980eb1c6504c616d8358802b06dc4448413036e22244c98415133204fc0e980150bd207f44c28131132a263c7bc83730c7a266c11691e9013a01a40718c42836f04fc9a281b713360b244c7840708223ea44c841b78592263c09f8411080e26640db8990859307f44c280ab038604c44ca812700ca42a209fc1fd130a04c44ca8127131a0e4444482db027e263c03290bd0e761c9c3d6413f931a0b6c1c88889027e4e94365413f826226544c682db072222240e2885f0f4904be09390bc802b04c44ca8015133607f44c2812f111202ac0e1806305c242aa097c0151336117c1a540158a662224209898f082a26643828131132a005409f8537025e4fac99389890b6e1f64200412f8a6622240718537027e104c382899303fa04c4164812f085a14ec16d8fc1131914ee2de8f5719010b264c289891ed20b2462a45378a6622242098069131d04fe29988890826263c0348533111207f44c2813f057210544cc819b038a263417482e723d226240a188411f3104fe29988890826263c0988995132607f44c2813f080114ce2d28533057207f44c281c302622654031905b0e6a1e1c122923921c514ce0618705026226544c980150cce06b432886710a7614dc29980730d0a2f344cb8399083632e2338c1fd1d09169606181fd0b4a11bc337853b049116960fe89850156070c0988995024e263c03290a903fa26144c780650156070c382801501961c943e385a50756148c9f593270b6f0b244c445a586e6264a22fc415133214bc098899505c21bd4911840083fb117c44481fd131a04c44ca812705b616944c790bd27b61cec4cc872720a619c22d2c45f111207f44c68131132a049c9ed86ca88bf07f44c68391838a04c44ca841513320b6c9be87a50e7209ac1a5c413131d09ae09392c483fb07f4120899904d6266c0989181132909ae120826b132208fc7e0888900c62664174834b080e263c039852f023233021a5c88900c611bc333898f00e602748f4852f189d09ae1208999036e07f611f8888836f074c09889950386018c05680cb0e421ca43e9882b207241044c7846f078e265c240899d0de215bc86d4131802a07f44cd87050c5204c44cc81b7131e104c2038889132202b4135834b0dd60e444ce83f98de215bc7c28a8c84d704c44cc81fd133606dc4c784131112101c4c880ad130a09ac988898c84d7005420389910826222423586290e0a0d1495286eb072226742b786f11022468c41583812056117c23f8996836f04c44cc81fd133611ac0db8889081e2644135852f047e01a44c280b307f22624164875287f30b9c9aa426b83fa266c23581b7111204c44cc840f132207441ce898d038a09ac4c283f9057239fc28d926a87f31be41ac86050f5226743ed84810b4909ae4c6840f132216340e8839d002a0d2c05a826b1cfe3f52135c46b0e0a49aca1680590a361784151942b25f906de09893d303fa266c098806501860e744cc846b0c521c1400a83452342)) (q (ReplayFast.packedGroup 6 0x38c06f87550b42208c419882b0fb620f437a870d082a15cc09e8581133a21040b881b3126e25ac9c8892706623b320d9c82b0fb642641e28e0b241105c604d88e911ea4264831900d07c2085c35481fa827b006407b857310ce0184048840f0246163c36488250eaa16844108fa710561f3c3ed813d013648940ac413d8a7623a484c909b20c60f144778203095a200c471412381be038c11f8415027a048c48a80691866210404d85810a76269209ec415123a01a461988410136160429d89aa8247037c11f9025104a20ac3aa87cf0b4215cc09188df0136489448b41238a76247c23d8ad3123103de04880610032103c11f80f7141623dc502902500d220943e391df140d03de04880610032219c20780e30b1e03dc52889030dea1b24248806905c2209450f8ebf190a1ce41718143192e09ec50740f78122018400c80df01c6219c07b87d70fa61f1c4109297204a24340348c3307d20eaa07bd099078a03dc4868069186632cc1ee905d194903de316838126e602cc812876d104a20840f181e51f4e418c100834911f6241c9b3928881230184297801880c3048c207801901ee024420a8ba500c208fc2968e1714f206f40d98745065e041481987670ed21d8c39c87470fb63e9c0b8900d033a07dc09e41b3882a03dc00c8ba501be038c2b98061081e024404d823f0a5a29e41f68ad702461c340d98581257212b434082e3228e50ec56e8ed51ef233bc67941b39a3630d417181f71c3633da091c061082a03dc5d280df01c6026c00c857305724ae42c081f9186903de00c870d10ce103c11f812301ee0ae4115412381e615cc1e28a47147a280c743902481ef018400c80df01aa219c207823f039e0d142d98825105620843c4883d0fb63e9c07b8a47147a280c37a92ff10b6426c316900d14822874521838103c604cc869842526ce2f1c0dd9213084d03de04d8d191aba349c18e8e0b20ae240427c9193050234dc6738d5f0afa110c57740618032103c11f841500c214ec4ee801513ce4b0c4d188e7145615cc37a903705c22b0c9748825105627040f1883d0fb64bfc84d90990c5a27844f183c50702434c9b38bc70bce124a030c01910ce103c11f84150b0217644c4806113ba00544f392c31346239c51589e905c22b0c42c847b1d3a27044e489e305c62b248b840618032262420a80df01aa17642c0870d10ce103c11f81cf1d920184048858d0b6a20ac3ed80f70a5a29e207bd09b21322b5c1e284af1b6a055c80e884c812314b45914061868a16cc74e882b0fb62b4c0308a3d2482280a030cecd1aba085c71e8f5b0541006606f80e310ce103c11f8415123602445228b2100c200644f2853b0b0217646ae8ad303663b3200cc415148a1c3411f81cf02c6026c693832f066a2abc59c913715b6006467a4061847e038c06f8867123610542078091164202cc2c884bb166e2574522886d10d60d0c233806103ee08bc2d787710eea1dbc3b983c507920f1c3f987890fb61d9459990d70c5a2b6c07b89e5037a157459c84ad092612340a484190e9a4384091817c81ef1c340e784150a7612bc6da8157091e4e442c08beb01ee0632233ca4508ce279429d85810bb230d45698c9903672ccc10b93b0812308fc07180df10ce10540d98a6112fe01a4048899b2586119e04d8b2b094a119a4cdc415047e038c06f8867036625fc03480910a7616048678b571656128c66184bd1991024653080911866160404d853b13f906ce06f8867133614c420a890b1352026c478853b0b0226040d981590bde128c1b991511ef23c024d4c415133a14ec4788159094a354425e8d56933b10542c081b31ab9266e43380df01c6105429880691866330425e8cc7192e0fac0b78ccd131a1604635853b042e005248dc415141229dc48d8a870a6201a461980910136160429d89a89333325c4c6821718d50d263aa8348932b0cc491b4669a32619a23e8c2e904f902466668cb31866024410e87d0908314bc2b98ccc8d931bd49d545798d92440a13cc085014903c6078925a81e703cc1ed83df04f2382c77d44e181d6174c8be427981e60f8c1ed8e0b1a6e09e46dc84b181be00ca13cc0f307b60f8c69b918f01e60f6c1f18d371d5626544208e7d04f250347178219006a2d8478184e10d3a265c72980a3260e44fc0da84b1194a3e3c2bc44b18146058c73e802102763dfc776890f09620402420c035231a3aaca068e2f04323c0c4cb88411ca5265e13d80eb0ba63d324cac3db07c6037c69b40f381e635142b38e0b23b103ce78989951dc60f9425e8f1881e303cc0789120932b47547894993830e115c606499181424c1c040845683671fb420a8f2c834f06cc0d34131838a04c21c8c6ff25d90a668c9839080a3014414c44e18ace13824c7c3651da5263620a84e48307060c8328dce89170ae474941a7834e122a3c6c2d527391d06166878c8da339d4a21457d882a13947b7837d0af90fde056814d078e05cc3a087d30ff60fdc368882893131bd43788b3a930f06f40df81c110f115662ac8fe48e273c8c07dcbb508fa136c50c842f237e03ea347c7131b7a1a3c6f483e907b633ac6e586e7806a037c9f1464f814e193a347c6e709f21c4c6de868f07ba15fc2ab8dca8eaf1d5c97948fd8a761602389c7130ba11a3e2e48de91c1636f41f4868f19d5) (ReplayFast.packedGroup 6 0xf5479b422b81c608aa027c02f009e3e42115c39d223a448a0fdc1fb1ded080e7278ef91d4e3bdc2e98f8a83f7086471541ed843a35046838ed91aa9075664d8c8b1bc631c20b7c16f1fca003c27c8559049615fc2aa858124ca4eec00c85fb117a1bfc375416f882a092a06ac719270d0146991888e803f007c028855909f23f9400782e9048a0b9412585c901aa2ba431b823c810b13e403ac55722c90146705828f051a1a3c02882811b1a174c00f82e926ba31440428de51b5618e41368dbb280e03947b080751bc210dc32986651ba62e840b78cdf039f11f4458868482df2e8401a81619f12134c89e80df030e2642072c4e303a9033692c80cf260d007e066828f051a01445d08085039e045400f80351bca31447c490fd0dce133c0fb8d731eea4c1c2db401f9c160144066828d19d202146f281cf18a2007c10791ea803f0a3406681cf010a0144a038dbb18a2007c147868f1bca0a046c68dab04da058414a80e50f5e05ba0b0c68f1b76007c0b0816fa70e0f9c6a584bd1bc105861798dab1b1a360417c868f0f5e1de48c18dd3042e1d6c7e78dc90f6e1e741a683370672058c0b78691144e3782072c77903ee09546b982311b01033606684130aa503369dd8559203613e414680cd032607b412540cd851a0a0404281cf09f2406c7f2800f0022004c01e855901ca0a3c9dd8161019a07ec0f6c41515d21ae40f680190bf507ee5e08c1d19b6335c66a82f903f503361be8f55019907ee99088b483ab1a7c21e80ee82c317242c086ff1c6d03969dd839d188a092c2e480e501aa00648dc90f10afa0bcc2fd851f1eea0a9c0dd85810d72064c4e7816125c612320e7d08700a20a348bb8dda81cf4cac7c44085810a4f4404285c309e60ba4172855901ce400c2a98ae90bf5039e2e192b50c6617ea042c17b00a20a346ed40759a963d82028c05107d20a34042805107ca339402cc4bd19c501461468051010a382c66e405180a22eb414680e71b720a046c2805103aa073c147868f00ea139c8438c4300b236bc1b1850703f6057c6bc41fb83ae153c7dc84de80b30fec1d7805903ee35a2073c17b00a307ec70581d5039e01d4028828f051a1a3c140826d01ce057e8b0815f1fb9039e5b0869d1af20fac36682f9242236dc0b1915915aa039c23e86dd116212d437f85de83f70a341408e0b1b090756147828d0d1e0a0404285d31736335a0e7c085051a159c7058cde810b43f47c686e7006a0a3c146868f00ea1a7402884e7050209b407985a503ae174c0e78085281a3e24052841509a2058c8ce82f70a8e0cec4348a630f3215a429341cf8ba61a74273826d039e36c46bc8f6305f2002488b8817105e388499941cf8ba61a74273826d07b635ec2a78009102e20bc999852d0bf100263ad87790ba600220b2c035207501d6146807502ca1b9c6d041b38ac6375c8ce4165851a382c1ed8d9e80eb0a3403a81239c16367a06bd335101901d6146813a80a30a3403a80511b5205ec6d24051851a01d45ca805101ae31049db84d102ca048c8ce4165851a01d409ece0b1b3e04ee1f48cda81af08c40fb8d6680eb0144146821d1c164eec11880751ad233747c68f891b7213448ce812303ee310a03ac05104624eec10e828f051a1a3c14080750ba6035a03ac05104624eec146821d050201d406bccd71aca3e347c48d8b09a2467409180d383ee30f203ac05104620a3c146868f0d3a0874273828104da034c1f280d701de01d40fb8cd280eb08c49dd8e0b0d1e45ec01a8f89010a08cc26884d303ee46746b7815f1ad635b4909842913261614067807481df17fc805884881af0a3c146868f04da0f9402882311c161a7427382810572035c7c68f891ae2377c26884d3233a0bdc0af80ef0a1a370409d85ff105e1de48c183db1ba22ed46e3413b9a9a4ce40b240efa33a0bdc34784e7027a35345da813b0a9a371a06bc28d043a339c0bd8ce281a70874028828d01a6035c8e28f8d1839035e9dd828d189e339c06b8f811f12048c88c40d380a208c4705828f051a1a3c34e821d050209b40778c1d19a600bc9db850909a2134c069817181c63e02069d3bb042a057c09e8ce1242610a4217858501a63fc209ec1d706c2139c2ff882f0ada2032077c36100a208c49dd8e0b051e0a34347869d09ce0a041368f89010a1344269821505ee057c0918c390a1203bc09d854d0dce311a09dc3610daa44d2077c68f18a631242ff80ef22da20ba091c28d01ae49c40aa8759030e1832028c28d02760a3c34784e7050209b47058f8d1f12048c268805103aa08642a78d9f1b060d842e9926d18820f946d3813d10921ebc3d9880d103e139c2949106827b367c34784371b462ed41ed8da080a30a3409d805124da30ea028c28d1c1635e409d8f89099e3e3409183e51afa037c5c981f71ac63dd40288c0d014504ee2b38d770432087466a41239b5208646bf40f79916086462f409198a231e46688de3194d01867a28ee70276337a00cc4130032103c06f8e0b20ae07640ed801109a20f549bd40198fa2103c06f80e3047e1054433801900c2024407b8123027a15cc2d9882b10421f6c7d3817100d225a4059909b26e606cc7cc897b12ee16042d3893b0c6a45d20b8cc331332210209ec019081e219c030809101ee048c2c786c910423e9c412878910b6))))) (q (q (q (ReplayFast.packedGroup 6 0x61c0c081d510021cb43ef880d04e2140422583852822323207bc6390ca2461494592b081a310542a28114812300fc00380030ba2322c03e83e5192a2d7407d400780fa000c2e8801f044e00fc0b7828f0572001c04880e904d102462e8826d0ba6139c34e80910052110c1f2837904c2484401284e10bc2058c0b38c6916b6307c41780350ef21f7c64483db05ee0bec6318087013e105406880dd01ee319489d82710b7220a207bc08701fe2ed41b5944d18c1024634e85d301d6317c07b82f9132e456420c8c9d184e058c0b2400780fa000c2e8801f044e00fc0b78281051e0a34048826909ce1a7419f8261000e0ce4651433f82c609646264269a69a32a2048c03f051e0244074c4bd1989024603e80030ba2089c01f816f003e0a3c146826d0ba6139c34e8091105e17fc2218c5319422d843e28ee7067e039c7c4940d241e1344057c2691325024603e80030ba2089c01f816f003e1de43ef8c8905ee039c0488c2722b6102c64f409187d20f6c61591610f8a11cc0768c2c80fb000c2e88227007e05bc00f828f19a23264653809118da01f413088010d3e1cb466487790fbe322417b80e71dce45843e2847301da32f2048c28f02de00fc668801f000617446538443044e174c64c826d05f208546448c350efe1de401a8731105e20042f08163066a265c81d8cb48007089c01f816f003e0a3c1ce800319a232640488c6d05f232243bf87b5107e382c653409182de00fc0018c99073a007c140828f051a01f4705809080fb058c0b482591869000e705828f007e000c64d84e7044e174c5af839d03ae007c140828d04da0ae464581d522920d84221883f1aea0de431c87af0f6e1ecc3d881bd0d2e1f7c399881f015e148c2798f7b04e2324403e8c5d0a9e203428084110a7d01f601f8c8b07ca32540b78f8d0815000e1ce8227007e05bc00f826d000601f42e984e70d3a0de40748e0b184e05a410e80250d9a110462f8ca308171f1477340e984da007c1ce807d044e174c34e8379007e03a40b18e0b067d0de6014844301a90cfe12c8c5f01ee265c0b28c9c81d301f434e8003073a089c01f801f04da378c87e8b61000e03a462f80f704f30be420c40e9806a0a047c4940d01ce096426892590612061c79f82690dc20b22003c69d09ce089c01f816f003e0a041368ca30882484462f8f8d0366001a03ec003003e089c01f828f00fa43f401a8ca901d2058c0b68ccb07b632dc043847d07a6102c04f4259806a09e2074cca909d20e74075826d1de210fc6658b6f07b603ec65b4003807e0a04147828d18e60de419f8cbf000601f661b83e91c1632a2001c03f051e2db45b8801f044e03ac140826d0572109412c87810fca09c40018c6f1f1206cc27f8cb707b632a2001c0eb04b21dec3ae877f0e6208642a780030412043408780e900fa06f438e4425844e00fc14782f705f2039c637433f851a0a3c01f8379044e007c13684e70d3a009419f43799c16314a19fc69d09ce0a3c01f828118e60e74113801f04da48442ff882f106a1de43da8c89107e0bdc19f8e0b184d0cfe01f80e721fa317a012c02502d204fa121c4f30a260ec42a14227850205bc11389211c160a041138243137d0bfe0b1913c84870a0411384bd07b62e6c72c86e71a0d089e140816f044e3924722824307ca3902121c281175a390a113c281051e08440b782270d3e1a7473442278502007c0b7828f04220a3412182ff050205bc7328b9b044d0bfe7278e6507ca3982121cbad048639a472a816d07ce0f6436586e71cb9090e5d6824307be0f949d986e71c99090e5cd8d09006a090c1bc8e5084872e6c68483db0dce396a113d0fd1a0d0696a07801b268502be22185d30bc21a4c88386ef0ef2095c30f8d75024a378c0de8c89029601b41b08041192e02bc0a282ff0e6a0cfc87d40419bc635d40de87791912052c12b85d301d6075c221802906c202bc17f854f101a0104121850310290106020807d0e1d02be30f8341024a03ac0eb802906c21e543cb87930f1220f40d2881d15b2486c05785030b56152c113859280f3052c87a90610c32215403c8041034910668998c8887db1de464443c984320be403f820880db110c036400d81d6075c3c0800d04ae011414a884b1d410d2617b80e6867f140c19f433988820ce4136869b027e0fac682400783ae098409f85d3000e00842ff8ca7193a329440f92110a9a317c26685090462315a1a2c5d320310ce601283388677206c2644339804200a461343378bc63c8a121c243108a486a150c4e709d63ab212acedb1c4a1b64696422f838244b2115d45527fe10fc797421582d2009407585d305f2198c08741eda422265c772406d89d603ac2e99140809f393c77c8edf132e38aa01fd08724da01b49ae835d06b6013c01f802f03ba13440b7828f238a382c6fe8f1d200a007c140822b02be038c7c08215131e01cc17b839d1f8a125461481ed1aa63bdc4b994571e6908ae036816f18cd01b69ae82e9005e07742698e0b1e3a4014147828d203e038c036936b04564d7420880e300da012c7f8824928d24f5c37285d71fce05645258a5714b2180444e422b9c1605bc140815f1e2900fe01781dd09a2382c8e2816f003e0a3c146804f01c608ac0368f81007e4dac7588ea720fe37f401483750f5e3d9c760880b07e2) (q (ReplayFast.packedGroup 6 0x8407581d7007e05bc147826d1c1637f400680d502d2039478080f7042a043c718872d1ece01ec76d8363008a141c8ae9129101a0fc41e58f711dc903de0b7800d04da007c01f82270006001c0208e0b051e37f40728ef7097a3bf203dc01f000e05a402080030042089c07581d702de09b410a8345021e38c414a872f176e212c7728e0506ca01ec021871681cb03540b480eb08863bc410a8cad074a09bc5db8e3c81ab174c01080eb1aba34e422183a501ca3bc41ba80ef02ce1ebc34c906107d900360b7828f1c1637f411380410ba6001c01f801f051a09b434e800d00f249ec1bc8d3280f31a740b4821d004a1b341f1826104563c8c76f87c51c55003600380410d3a05bc1478e0b1bfa089c01f801f051a09b403c800d02d2087401286cd07c609847fe91b31c5e1f14771400d8d3a174c69b837907ca00341304079800e010434e816f051e382c6fe82270ba6000c00f826d00f203540778cfb2422110425e8d3481df0e941bc40d58d3a00840758169043a456c01286cd04c211047148e2d01aa0f8c71340d58ba6075c23e808304aa0354225940f0852006c26d83d681ab141c1b1817d05da01dc38a880f07ad020e22981a480f3382c04180788123205c9994083803e0104003869d044e05a413080030502057c11881f71c0501e6003804102de0a3c7058dfd044e007c001828d04da0ae403c8443000608c40fb8cec80f31a742e9802101d6075c09f84e10bfe03bc90b8137105e20c45be8b7b0ef2206412b8c8905f60c7403c8d310f8a34bc1b2854d266620342d68e810a0a14248af40798fbe174c0eb8367084609c423991611a5e1534999880d0b5a3a04284878e808305bc14780790082382c6b08f0507ce4542020c28f00f205bc06f913d05fe01045d68035003e000c11380eb04da02840408f0518323e347c48f3d1bfa134c1d28ef1087210fc79589931e7501f610c821d1a0101e6705809100820a3c146807900fa00d405080a3010613140c740919c16037c1478041097a01f603e83e507d634ea03eceff07d2356a03cc4bd008101ae25e819280830a3c0208e0b1df101060b7828f1e6a0dc4001803f051e01041ce86e91e1613cc3ff4041803e089c146828f0006001c1b8826d008208ac0d6806b07b63c5a035c3710e260fa46aa404189d200840758ef106ea058c0b487af1aaa1d6c01a82591c760f2481d8f16800f382c003828f007e0104767816f1da23abc2748bdf003e089c075828d04da0fa41f283db1a563b2c75d8035010e037c04f816301f636b47784041851e001c0bd8ec4801b12f48fe40078082007c01f80071c1605bc00683e905023a9c1508093097a0ce47544041801a382c00f800707d205ac75484bd1d4d0036705800702de3ada003c16f000e34a487e816f000e2f6c5ee82270ba6007c001802101d600fc1368ead05420d84221800d1d9a50dc07788491bc635d495886ef0f5e04e409b8779191212a403c400d82de001c7c68d28800f09b400f8227001a0a5c001806b000e041c03e8f8d16f2347468f83a1008101f61da809080d7003414b800702c6139c11385d3003e000c01080eb051e0a34136807d01fe090c3bc8257052a0a5c279802101d6075c07b806b01a903fe07586390cce41fc444810c80d71054010806b279e1c7c83f872f021901f6396882f021a213c03e40f79a3a4f3468f40d5806a0352035c0c3082a3c9c2a28df7073a01aa06ac09f177201dc043931d131e37dc38740919f1a348a006ce0b003e0a3c146800d088201f683f84bd0bc90036003816309ce089c2e98003003e09b4006839d01aa347403e8ea70a9e3aac00f80030042089c07581d70dce0ebc751898f1d4201fc7d8400d844e007c001803f04da00341f280d5251612f484e400d84da0a3c140801f02de00fc1138003000e058c07b8d1d00fa3a9c2a78eab09ce089c2e9801f0006008407581d70dce3a8c1b2807f012237d48cd9051001a3a94225937681ef139c2e98eb301aa3aac750807d06c6141c87d882f109e080c25e8ea881ab0f940208bd9097a2f5a03ecd1d04b23872020c4e70ba6008406a883f25621a5c34987af00821ec2003c0070a9e01f407b82971f1a347207bce0b09ce001c2a7807d044e174c00f8003004203ac0eb826d16c2347475580350dce3a8c1b2807f012237d400688370ea2213c2808ea91eea0332057c0df010e0fec04f918707a502461b2807f210501f627382270ba6007c00181d704da0d8422183e51002378c3968731073a0e9440688350a02441c31c89bb1d8212f47634007844e174c00f8003004209b415c807d0886378c80c83a106820f6c0038bbb17a62edc5e8407d803e000c010822701d609b403e810f0e5a1de464482f71c1634740738e1c80fb007c147828d088210ec70585e51d4e2d8468e8e1d1d4a3e24a06825909a2134c057400789ce174c01081d706c2110c13088011bc6406434b86930e5a1cbc39883a50ad61de426688351912188488388130c8a142c41d87870f2242ea001c03f0502000c2e8807d000e322c04883e9184a06cc1ed8c8e812301f4003803f18ba153c00185d119160a3c64d801f04da089c2e983e5192a05bc1508b5d05020a341f483db184a323c7b58035010e2e440488c9101ee03fc068809e81ff326c645844306c2174c5ae81d702c6) (ReplayFast.packedGroup 6 0xb69dd802c852b4eec983428fa77638e2146d3bb239d0a069dd839884f34eec6064271a776506207cd3bb01f109be9dd93c284d34eec8b74261a776157a12bd3bb0d7109569dd946484934eec3444243a776517a115d3bb1c0d089e9dd9204842b4eec3184209a7761162101d3bb27f907ee9dd865883e74eec8c241eda776116a0ebd3bb27ed04ae9dd812a83ab4eec9ea4053a776014a0ddd3bb1f6d06ce9dd8516835b4eec32541a5a77644920c3d3bb153106069dd921c82fb4eec2d8416fa7764a7a0b3d3bb236105969dd931a82c34eec8e0415fa776211a09fd3bb0c9104f69dd86ea82774eec0dd4139a776501209bc00720ad048e97d80071f3d04563a292e11155043e0e1907c81fb03f41be40f1938e03c2086c1c5071903fe0e3858d015a3c449d240f7a2e240a456980f1802a28c451440ef81ce084413d8d85187a0e946c540e784e609d434740e5a77603c206dc1bd243d035e04e832f01ab041400140cf84a217a404840cd8c0e183c26e40af87f60e4a052c007053e077a048c007052501f600390428007048c0018c41210e3692001c0031b5604ec7c68da9004a01f2041c05b03e901fe9dd8ab080f7000c6d580df0279000e00191771881000e03d8da91c16367c001807d83f2364203dc5c3238a3104276861500f636443ab81f31acd01ee0018d9e80f3091400c824880ef01f471f82171ac1000e001905680db15e4352405f85b247e2027c2971e89010e359845d0029010658a856f162100fe8518fa3285500960038fca804340c48d7401f930e41ac8d6400d800e3f32005c8e100c6222a004c119000f382c0018009001605bc0bd8ef680070104003801f00060084113826d09d6110c006802500d21382012c26d003e089c0018021000e0104006844301d600943bf873100d20432012c007008205bc01f800b09e600241b8826d003e089c0018021001a0e7422184eb01d63224190810f0e6220d488386390a86144c0bd8f08801b110c27591428013002c27982270082174c00381d7003e09b4273869d001216a4006882f1c16010c1b08379073a15a406b400d84da089c0038041001600242d484e70d3a174c2ff85f90c724f3c7058041003e110c1368227000e002c147828d1f1a0032004c041000e089c13680250432153c0048090804b09b400f82270006010427380070d3a002c2e9816f1c16010c22183790bc20984012839d074220bc3bc8c89063a013c3338545082a2f32027cf8d19fa383469e4043801609b4146828f003e089c00380411f1a05ec006c4e700f234ca005c2270082001c00f8003004209b4006804309ce1a74036800b009e0bfc09f400b8d3a139c2e9821905f2153c64480090ef6205c417875d0aee17e4104852500164052027c07700be007c020826d0006089c2e9800700861a7403680ef004201ec716804f02c62d84006803524b2028c7c481f7099e37ac7ba80ce809f01dc00f80410876013c02f826d0006089c2e9800700861a7403680ef16c2008403d800d006a01fc7148e2d0106496405180a501023e2426980cf01b6115a041c07700be007c020843b04da000c11385d3000e010c34e806d01de38a45b0800d006a020c0da80cc81070034027805f04da007c0018041044e174c00380430d3a01b40778b61006a264c26981dc80ff1a7410c827880ef007c020843b009e017c1368003044e174c00380430d3a01b40778b61001a0a041468259281a039c7c481c902aa483c18284cf213e02d40fb8c0d13263dd46ff404f80be09b400f80030082089c2e9800700861a7403680ef16c2008403d800d02de0a04147828d1de601dc791804f02c6060403f940d01ce3cfc18291cb016a1b8446e407f9c5607ec13c404f84b205940fd804e80ef1a742739211027e38ac0b1825880db01dc136801f044e000c01080070082010c03d805f00da3bd203dc69d09ce11040b6813e80ef017c003804100861a740068035044e174c01f801f051a09b4221837904c248440b180f304b202bc630406d80be001c0208043001a00d4113801f16c23bec0368c890ef220bc88f81611dd901b602f800d000e089c17b82f901ce38ba02fd0fd0019010e00690fd001a00d4020822702de007c1478dfd00f6010c03b805f19121dfc398880102c6029202fc00d044e01042e98007000605bc00f826d05ee0be40738e3d074a03bc1908de28087010400f8443000e000c010822701d6075c0b7826d00fe01b4021805f0ef2095c644829505f20d2471a884b1bd9017e22180210e5a1ebc086805f107d01b61b080eb03ae1c3c38b872d105e1df4036407f86c201141d089d880f705bc1478dfd001a089c02085d303ae007c1468f011dee0394644877f0efa01ec77e886100fe0354043808323863b6c2a4850706c6133206ac01f0006008411380eb03ae05bc77283650e36010c0228e0525c63b6a03fc28d051e05bc4308041003e3bf411380e519121dfc3e080031dee002c03b80f7030201fc76d850722ba40542a483cb176a3b9203fc16f0502020c2298ee50bc601fc18480d481ef00d4052407b803e0104113800d01ca32243bc816f051e37f4003800304da01ea072c007044e05bc17b82f901ab039c718407b806a174c01080eb0e5a20bc08785ff02c60cd412c8e31207607b2006c2270082174c003801f0006))) (q (q (ReplayFast.packedGroup 6 0xbbc1de83e9182d0d261d782ef8002095e1f48c0e80030aec80d8349073a0d8c1b082570002009c1ee84111fae2fe42ab92c880030e7425d84b9170610dc7eb841d0002008c3f08b590e2a0ecc1c48b7e84af406c1a482570826154c5bb8b87077a0efc5c581f916b1095e1a482570aae104496442578b920aec1b1836106920e741ee80270b020f9c5fe8bd304ae4e1c3d7875b09f215fc8b38549177e085c7ec853b05f200545e281691ec9095e15d834906c60d842c0938508862e645fd8ff51fd611b422a905505de095c04e436386920edc27b834906c601d45fd436387720eb41ce8bf309ee0da425d84b906c60e1c1c4804516d10d8e3de87cb079a0d8c5e1436197ce0d241de83bf17da2d8c0fc813717950c2627685c117564cfc932830886934174042901b06920d845f1836586ca0f9c5fe4365897a2fea1b1c5c909c90d8680d808520ba0d241ee83e117d20d3e25e8be686932df45c083d917120d1625e8b86815f0ebc22980ae86830e7c9c3833f9f2a0e1a19cc46b0e0a4f0217dc43d08862e7a15dc2bb18360bec80d8b8e85f70bec60082bb010a306a17dc2fb0576306c1ee905d17e10bee20382bb1836406c5c784bb096e495c29d82fb149a026c4f742fb8576306c8a3925685770aec5c782fb07b61b9c60042fb85762e3c01a837f17e10aee1f48e0b17e10aa625d84b9008a0e841c441b7855e0aa4231419ba3de284c2ba8ad08333258416d8b0682f3071c97341318a760b0208bc917022e04c49a2811682630b6c5384117826229c448b81170082228c0e9819902f22a14116853b14d2269c082819b14ea11bc9528481092a0fdc53f419b822e04c45388179150a14ec4d381d3045a29a40cc8041114602b485f891682f304c453881990082228c0568917033629d408787230e861f3408b89170082228c0e180ad14ea0194a1f8a7d08d6468424a8a071e920f1c53f93bd134e05e49428a688337010445180ad122e10441fc8a80833329ec48b80411146045c2038a7500ca066c2358a7d025e1cec393819883370104451813114e2101c53a891700ca103454081b7150a15bc0cd8a7d025e1cec4139296836f468424a81d3122e045c02088a3045a14ec2408a69134e29fc0828f5d029a1c8c3a18172833704c453891a1092a0104451891700ca045c378856f0336269c7ae87291056411c0db419b8ade04c453891a1092a045c9de8a7f0cee066c0dbc6f1105621542d986a30a4617a499e419b8082228c48b80650e5206660638099140d04c602088a3122e070c08b813106a21e943d487a30e721ca44198705033229d4032812f14fa11ac51780c714f6025c4d3853b1b6a10340cd8a848333101c2088a7b03322a020cdca7f0d0e2a020ccc04101fe228a098c131140d045e0cc8411022d06665408917022e06642038a7a8333010445186011505045e5418a75122e01044518065022e29ec056810f0e4a1d54298855a82db014c8b44117822e1034540413186560ca4542853b134d045e53a8a83022e29c40b68fc10082228c171813082db29d402088a300ce16a42a28a830a5605b429d8a85058249347999087199d05b653a80411146019c4d380731982325c04e84bd189e05b4663413194de285448b41178082228c53a8a8305ba06da086c3c51005010620981310082105408682db12e2256408b81990f4e209c20782ba8333437c8e389750a7623aa08bc41505b625c429786f925aa1c140cd8199069e0704475853b12ea1fb494b882310661a1c4b78db5081e11ac4b1877712d90436207810d022e07140e082bb11d620b429d87ab26c225d208bc117254e1e9c413852f24fd0aee4ac853512c5045e58d858d082a48cc08b410d882a25c459481c505f61e9439c810d04d62d2a086c415081e0aec4b881c505f61e943aa8739165201a40868ae124d62cac0ff42bb882a25c40e282fb0f521f6c3d28b2900d20aea17dc35121be0ca45aa853b13e90aee3e38739070210544b881c516822ca41a6814503424d741d383a907ea2cac1ee846b01be30ba0e4c1c5024e09ac39a87390fde1e9429c845082630104209841514ae1be448281310f4e209c51f8535081e292a099c13312720aec494413385a20b14545407b827a1a0412a4041803204cc0208a3500f62c4c31e841516222a7c29d82c1162a17c42b8858105ea3a7a03dc07b153d010654f8a35008201ee4ea809d23520cbc03d4041946a10545888a9f0392104c382853b15fe2c542c080410de20cc42078b090b1a16d47de882b161e1f6c0ab84af1b6a479c23582fb161a0e0c76d8f0d07b20fca179c31921710b3e1e38dc2826704cc19c8019146a10545888573081e104c57f841516222c241678b0d0a5e0e0c20a8b11129a16cc41287c700d20ea2167c46b01c6001c0fa4133803218e420a8a711622104c57f852b129a2bfc03484150a8a119405a8b1103a2103c0718c85198212f41798471026604ec51a884127ea417480d82ce86732c4c11f8a828413131410442fd9f060bf40a589f28643048409d431d91562b0454f8197156906ee0d781ba839f4eec0e740fba77603ea133d3bb04cd046e9dd811a86134eec3274305a77611fa037d3bb00dd0bfe9dd85ba85934eec16442fba7760e52176d3bb0b050a8e9dd85ca811b4eec04642a1a7760a8a14fd3bb1bb1) (ReplayFast.packedGroup 6 0x4c9a072c1070216249205ec107021226c204fc2691e45023e2878415259d011623c85db0fe900de7e585cd000e00dc2ca918f082a4dac38180451e8e118a01bc0371ea647549fd408b8d3a0cec999407f85c647fa03ac683060e08d409e406f82021d3a02dc3250005012e1eb8f148093182c87b400180021d2a023c13f00fd01169f58242805302f40cf8a6c804746ec01184d70a22444c03786af0279008e8dd84ef2612008c26e40058cb63442000c0011f120012000c4fd0001001602280050096012425e808f0116016c5ce8439083e00a43f08c0b0e2a0aa402383e916ca2ec460783c101c9016e000805b0092130403a82ee811f000402d83fb009226b425f84c1090a014c10184110a8212f400282570089022e02484bd17e501d623e8a19053d012602d8049000213d403a404b8096016e002804507ba0d92025c04b009200042ab806f09ea016c2ed8feb2202121c10a8ff724c901be27a86b50b8a15ea02dc0010096016c2ab84f502ba472202dc001081a3b52025c00100960ffc02d404b80024514037804b097a11840da805a80df012c4d68485098212fc0378a191162099a037c4bd090a26b40028045098212fc25680530406495c12b404b800a011425d84b709722d1459e84af06e6027c58e4049800a01141f48206800b00140258001073a3de2002c04b008a0d3c5f4808f17da022c5f485cd00020e7403784ef0aae0124002865510ba1abc0b040e58a2a1704959408f869e2fa4022806f17ce0d3c5f4804b073a01140478b6307462f8404583fb06064fd4104408f8ea6012a026c1610a85012e022804b1c16013404784bb096e101c208853b24ae2fbc03e8b470ade2d22047cb97080e104c25d808f112202be04c8014813f12ec25c8413080e27b404b88ca80fb12bc0ab81cd031901360258e0b172e011400084bb096e12e403e809f17d205ac4ee89e3081e10341f083eb17c62fbc1e784f5000a1ad4340804c813f382c1a7408f82d22f3a03ece0b069e01f47058be90096011425d84b7039a06340ab8b1f07f6022e1f08be280fb382c5f4804b008a000425d84b70a7607340c681b102ae2c7c206836d00df0fac5f7405b852200e4260811a809b105c29d83fd042a2782025cfb50001011600080451f6a2dca024c557060a184a022c001068a2e245c3804517160ef4151865b060a2e341f2804a808b2e1c1a28b89008a2dfc0248b7d087e00a2024c001076e3de2022cb87068a2e2400083af008a10d421f8b8316fa176c2298fd1211d01160248b59170e0ebc1a28b8900020114025cf7916f901161d2804480932e1c1a28b8900022ea45be83af07b22e0487c83fb0116023c104404589762c6c1ec83fb170100a61cf833f2329009e4d684bf0279008e2aa813e8003382c01382bb00de03ec000802316fa2fa42208033172d008e00080fb00de009c15d843d05f600cc5c4400181f601bc02280e5006601bc02280290576012401181d50fbe012c20e8001009a0f946078c07015e0f645ff404d800230546048c0507b602bc5fe402380de01140148023057613ac02d80fb00021ebc4248375073a0e84025807d182a302460983db13420ed40268bfc80fb00a4022805b01f600041f283d9182e00245ff89a1009b118c893404b80022fd41f28bf6809300045cf83e51745011607d806f004e000415d84b716fa2fbc5f4869b07be2f8c0438045100a0122022c02716fa0aec0008bef00de2fa41ef8be3010e1a6c07d84b7008a01262558163006a027a022c807106a0aec7b3800117de01bc5f483df17c61a6c01484bb096e01145f083fb167e0e445a14045897612e4022915d07120e3c5f6839d0a02132c2fb8639137500a607d806f004e000415d84b700522df45f78be916c61a6c02483df17c6021c87c8d8917c2058c25588051ece011c7fc8bae809300a45b1806f17d2009c5be80fb057611042198be7172e01245f2402981f601bc15d8349005210f421b82fb26822d9c6028049a21e3d7c0258049030500a61a480fb00de0d845b3802900662e7a014c00100de305407d82bb096e00a41ed8bfd010e362487c816317ea0d0460983c1009a2ecc02387c30f7e1ccc3f1880101da2f2460284f3281a01f467c436180020f945b59087181d0d2603780e481f701bc01380fb01be2df20eac3a105523e5441f40fb81be03960138001171a0f945c4406f80de0d3a06ec18901c901be25e8349057601bc5b2802301ba2e741b080fb1fae20fc60187af08fa3d9c7d582a907f62fca07dc3a1074a2fcc07d8c0a81bb2d940118001181e0d8c1ce83a1074a2fcc605851307b62fec83383fb01ba07521b1c2bb1fae49bc60141d5890a075207dc3fb0f161214260805280df0d2406c80fb073a01ba1b0c001181e0f6c5fd40fb8002303c1a482bb06c22e740148fd707b6300c07d8bfa86c303640194349804e0d12177c4bd1805009e1a482ef004e17441f48be6869312f41a44047897612e4023434986c20d2417783e917d10d8601385d086930fac177c02700020bbc2e88bee85df00046078001097a081e1f38c14804f0e74000802705de0edc1de83af077e2fbc5f08bed16c60e1c0fc87c317961d8400381f7175e08c4582820717790bbe0138e0b17cd009e00082ef04ae0d2415d802700020fa45fb8341087a12f460a42ef8002)) (q (ReplayFast.packedGroup 6 0x36c0678a610e0a36d452f936d0bd217d419c8a1305720b94512812520e2056e0348063148a104c44f40db818a01d429d8a630de607141ab87a310661e9441e846b14c2033e16f90ca818b01d429d84a314c501d600a807514c6031451b80cf144a0b1419e8a56819f036c530807514c600540628a3720b21e8c41987a10f221ea43a3926114ae033c8d281ba81b701d45318015018a28dc93b8a56818b005403a8a63018a284c19981ba818b3f0403a8a63002a0b8c1748a2514c205d452b4075834601d4509860b000e0ce203aca5714c2031400a81bd020e056c51282cd0e82036c39a87370e721e1c3a187a5053608bc1288a3725260794504823f00ea227c1558a2c82b71bfc53080c50346284c00a81bd02b644dc51b826913ae08ec1ab849b0f4a297c39c829484772734901415b8d0648ac913929d027a056c11d429594c2005408386ff018a068c5098681027a497414a42ab802a052c0578a96852b37c444f40db859a036a062c0150c6a18a45128a61024a0b340628a37045e1e9439c906914ad031631a8a250c5229841668125002a06f452b9293020e41a43a087370e7607943a18727141208fc44f8063015e03140b941a384da06ec136809d002a04141648a37052a068c20384132052293c44f831114bd0a5600c8a45113e028c0398065015e3072146c89f014602bc9498ce485133f7c258909e819f005453184a7146e1bcc93081c1145a19e47ff874921d21a9c08180cf142509de10486c084e74d642b78a5a846f3f344318b0508c508668408116831f0b7429693a106b21b4c86241578396055c84284b1031d083e82c9207209d057e0af86830ce6165c75e4205850e321c11891bc83e3001c17a408b9dba022a075c063018d028611b8fa2811730c46a38cc8810f039c13b800281030204347800304ea362a040c0811c8e09ec108408184e642da019c00704da382c0158463041e00cc4c582891f6a004c0fc8081044a3f04122403380661bf40038e0b08c6083c136802b0b5250a497680870cfa07e46138c35186e307c31d854f0432022c8b184431fea3072019c2ef0065021e0fc8c248067001c7058463041e09b40158245044a00cc4c582891f6a004c0fc8081984e30d46128c1f184230742a7821905f203ac1f283db040a30c4615875f0f061df42ea8c2c806700ac7058007048a118c2cd820f04da148c2d480330c7607e46138c35184a307c34e854f0432022c532916308861c0c996828d183900ce0fc8c368057406c7058415006a028404080871c3e4dac8eb8fcb000e4adc019918f1f12261426781f1005602441558295127d00ae7e58007082a00cc01a80a10102387c95b91d7130a3e3c0fa918f26d63e2426781f126f200aa164c32506460052087c065021e34941d5425f8632097a03ac70100e906c636b82c8834f06c40d34135826a04f2188c49f07ed0b2637082c8851f0a3c09c43099b660102183c3071bbe36e42188dd0860f4b9421f923c842b0854057809b11310c1684692c686074b0470b42fba64a4ca2061c2c1073a030c032854500e6333a177c0071f810aee82b8acd0d890ab603186ac80a70fec24289ad098212fc02982028553071c0e189508547025c608429f8e0a4fc2149c09d0a7613c20f7c59b0b2e16640f792828523004400b8dd522090a1e1048aed1c1602160428d1284f3105403c42698dee1bd451b42678de6215c9b6425f829642b212ec4fb23d9095e0038862815f025c0574243813a01c405dc0bb28c1085665d8014841b02748d48070841312f40414207a4ba02720f6c5810c5608ac3cd41e78582493c347408381063a543888f891a2a079c1f48e788107020c8bb8c8283cf020c641871106d1008e011853d0c0612820ebd291271a4b620eac87f12e225348bc8962823717344088f770235009e203802681132024a2783d325a2022409d41bb937206de04e80028367505417a416182c206cc1e141a38826154c4464193a1463df40f68101278a4abca1640e58156032c810909880e301c47058d9281b30c240fa407181b2336403883dd1b2901c603880851b350366038901b1b3501c603880e5097a07d2038c3e919b203640c9807081cb039466c8e0b1b260f9c6cc40e5a036366c0728d9307ca36620c9c3bf1b2d03c60e5909e81cb47546cb40bd8bea1a3a05dc0bd01ca239a030c0f1141a056c0d184dd041a40d2015c1b705724adc2e6802b10c63f3423182ad12a62b34a1e402b9c160ae433882b9256e09140db82870056097c20a8ff9055a07a415c92b7048a166c0c980610b8e13e40eb406185724adc29d80bb1e6e018418840bb85724adc122859b017613742e782608177064c29d85cf027a120c7e1402b836e0974144828705724adc2e6853b006a382c7c482451fca13442cd80bb233a08f401582ad0556079c86e943d04f2021c51c8eb50b6e37cc18841b7857206dc20a80331f96463c14941b785723e1c95b85cd040e404401c8fb50352105470581bb036e50f40ea420785723e1c95b935103ab4afc23841b585b22c2a0cfc62b05850636093923083071ac435b813c82d7049c0e180650b3905a639b873b0e861c9c80b415da17a0684546406d8de2057441e806d0c7e214c36991da82bb1bc4412885121b1046e8e281f481f7167c2d190a5281613d420040eda7d6) (ReplayFast.packedGroup 6 0x16c9f081c3020a284404a85711f2642c455a80b3880e2ab202dc9f9020a2b12021c09d007e0d344a68003008627e46788ac48087000c49980d50662005201fc1d3069a253429d822d007e0ae4173805b008622740f291e91442031c092907680b700fc09b853b03a608b404e834d129a00043598573014633a49f0806304ae30d201fc1d306bd000601f89f500022b044b881bb003b0cbc0224001803a25c411d8ae1024a00045a982e1119e018c01f89f5037e41e47ae401d800225c400e9285162100fe4b8800100b600fc52b405b803a2c4201fc53b05de2b0400088cf01322d549ac833104461da43948001119e03ac4b84001882600045aa801916221bcc4b881c5007e2ca4020835900d21e943d08739107a1e441358b4b00b62d4c5958491028a4b4c3228ae1024206740f1861b056e2f1c57c8251019d016e594800116aa00fc00c8b1103a225c40e286f306b21e9439c826b16961e847d380410e0a103c2358b41250e49e40c98ae0807f0ae44b881e716220b8413e8b528003016c5948019162214ec4fa8971038a01041a186ff081e2d04059803f2576044c5a5812726e604a43ee8ae103d60002089c0410166164437f925d12e207141a1846b16a61bdc0898b4f0d0204f422a8635023e123457081491f35044e14e8a56807f01042078b41016616441a1822512e2125425684bd169e05341e390750bba2be4092812715c200fc5a5405b80322c4429d89f5158202742b2805a820702742b28070803b040c4fa88cf00c60b6c0e3853b16aa1bcc1ac87a90e5200740634103919e025c117401d919e091411f8b4105b6071c4fa853b16aa1bcc1ac87a50e720734049806315a62d3c1258315064e2be4560900f02aa05440818113003a0c849ca424b838e1bcc1ac87a90f3e127433b90cd07c643bc9ba4245812e233a11fc063038e28ba117c2db119e071c11f87270f4e41641a8822f06b22d54189832516a61bb457c8ac10c161a0c7fd813704ed08fe07588ce847708ec1128041226e093a11dc23b226e2c4211dc34d048907ae0a4814b24562be20f3c2db12e107968cc8904839346cc6578c45088611047008caf284631120d1c41511f9063634881e681ab0ccc06a417589661b120b4c09d27c201c20add109029f01a4033887e80ef053c03b8d2a82af384c10b8d0a829f01dc345414183d62392087c1cb01e212c47ef40db85ce3f02067c31521cd03168e387a30eca0ca481940a980c60cbc3c6810502d102968438f3480bf4fbc7374059800e029400784d8808b011402c824e808b011452e890b00b228dc2098a4505b602a40e44059818a4a1402f890b14ae041c0b1809d0032227c051828d015e0162062c90b14ae011452e8a610c3a017c0838163018a284c04e82d90be61a3c3dc93570582106c8148a5e818b242c52b804514ba190451b861d00be041c0de8127018a1ee40a0841b0e7a297c421925f14c63f04814801904950316170890a80bf005402f853b14c5017e00a805f14c2031451b93011426242c16a890b002a017c53080c5146e4c045098a57008a297409380cf148a11240e180da819f033c485801500be29840628a372602284c52b8109008a29742fa870708de104c6da889f14be070c33b841b00c6111a062d2011216071400a804514ba049c0878a630de603141ac87a50f521e8c3f5879f1066295c25180210206461c52f867708364c542228474825f19e4923410f8a760052062c5e91216071402f8a61002a011452e81270de60d643d287a90fe61e7c0628a57092a12bc2fa802114be284c081843b029e188c5168a2505ca4de2062c90b038a0d643d287f30e72017c5308015008a297409390eb14ae11bc0108a45087604bc226889f01530e0c2078a4e80bf011452e890b01520054062805e819f128c52b40c58e1a3b2202fc01500be030e257815680bf005429d8a6314be017c2f78a5680bf005402f870d2722289429d8a630dde011452e90d110861fdc3118a5680bf14ec53186ef008a2974485861d1426017c42187f7031a295a054ca370c82295a03ac4a90425011648580c50e1a02a423480c30c520114334929a808b01d4062870d14ae14ec53180c32602284c2fa80a908d24ef4203862904aa297c52783c707620f04022815b196d030e0628075015211a49de8a5f0e1a101c52783c70826227c52b853b14c629842f780c3144a18d49c8825505823c5a061c5ef0dde070c03180ce815301d4062870d0a7602a423580c301b7006444f40c394ae298c53085ef0dde29140e18065019e28949c88ba50185033e1668fb28153291403a80c50e1a07349de91a10032227c20b80db015202ac50492af019e014c8b08e0881b7031400c889f00ca070c52b8373021e032c29187250e721f1c1d3838121462894863929505723a0c53040cf818a006444f806500ea4ef43868a57039a4abc3638f7d0702289486187c90e7e3b2486340c5946e071403a853b14c6295c0628327062a284c51680cf14c20b7c2f791310c3e289412d942b271e4d92067c0750a76298c52b80c5064e284c18a8a2d241e1bcc0e286290e0a11ac87591a50b0236d45128a5f0fea0b141c083590f521f6c0678a450696014c9818f1501be227a067c4070826293c44f83c72369031603a853b14c61bcc0e283570f4a1e8c41e8833018a)))) (q (q (ReplayFast.packedGroup 6 0x19cc3d38af506260d4207dc10302c61734381866b006e010403985c9097a3de407d41638e064d2a092c041118e2cec575928d1645040e1a6862b13a218d4238808281b32c6c0ad93a8809f013c46440bd93ce055c591404f838e0d344b0819900c600ee9108359034241ba014c14f0191008e93b88c08043226c2ba88c8803b027406c4019803a2574011802900322794980803a803300640b1802080530064027802180423f04581402180422ce400089e5094e0114379804100522312027c01d00464c0458180211672011419580190b0217647384023808a008459c895d003a1c1400c8001155e042419880bd16060b44817810300e22cbc6ea8e8308d618a49e0802321d636d41378189009d03d60028e828043257400e8019000214ec4f2810701ea2c0c092860b06722cbc0939147166610140a6844f05b60082092c0f5160614ec4ae8019155e0b4408140f592ba14ec00e8019250a2abc16a810280770b6c581401d966e02f458186f7003a279400c800112ba27440838641020600840388b2f024a2b6c91f8f8715e603d4145831306aa00ec736843d1ce502f600c8fc0803b2cdc4ae82e1166e000400c895d0a762ce42f7808308e23f0458181c52262007430f8315064e2b6c579923f155d007600085ef12ba0d4c0e291310f461b3c41984a320010066003801d13ca000400c853b1672257455791391eb602f200cc01d13ca2abc000895d03920064581853b167202f425881c5000217d419381b6803307240008aaf12ba00744f281370032073487f90b502ea2ce42fa8019118a018c66241cd800202f40e841c9804a25740e68b03003201cc4628001155e04240e4801d13ca25740e68b0303960a440eb8019026e0dec14981dd2676012a0eecaaf16720cc402241d792ba0734581801900e623140318c92839b00045578109003a27940eb8003096207320ebc32703a314ec59c41cd838a17a400e89e5036f0004569853b16662ce424c8266803b2abc00e81b68393018c62541b780022abc0858163036d07060e08221041e0cb41f1908a8377010420b41b993a20a7c49a41b59d8206d425e8ec71c163aac1f38d26836b406c37380f31d99068e4a982c31fa64c9a0cec3bf0105064e20a82468283276c0a04185959e0bfa0abc097125d05460e08eb8829f02ac0568a72828b07d420a92b71fe504d645b82db10f50446020824c81c73c8c120908702322c1492140df830a328206cc0bb000502d610e8156811f0e740298caa8083010413c407d93a2020a00dcf1f0c5600148764017935a12141e988b1143204ec00b801b026901060e880e3016a104c047807d044a0064207804101b207d425e84c3051e11c428d883901be174408840df9ef23ed402d40d9803207c4047c0e30032023c0fa9193000e0024175408f8826174411280410e0a074405a807d08d604e425e808f01be038c2098019081e105406c8145131a4cfca2081ed09aa0a1c1768abb1269051606c846b01be104c207911517d61c14047807d01c6037c2098019081e10547b885fb050e18cca1a8935278e18ac29082611a7d0366112870503a202d403e846b027212f432f8f5b0611023e06f84130032103c2e8808f026e464c003800903b2076c175801109a20f545f5408f8826174407180df003207d425e808f14720212047c0df01c607d425e84130ba2006420a808f010a03640f68a1a811f103c00c841301be038c0fa84c3097a174403e8415109a22ec7b88a1b0bf618ac319866b0826037c0718005097a023c07dc0851cc603460fc808a811f105432f8ba51cc501f607180df0826006420784150dca023c2d1859f00fa08ac37086db09fa0774068800f040503462e8919309fa077414c8f43002212f40a892831a2501f620985d1028a12f407180df0826023c1128019081e053c1848d9d00fa034407d804082a33d644e840fb8392274468b40d188260064071813701a101f6112830903a202d411a82390dc2105499e80fb0d7a01040b7842d039201f418681b90601053e209808f029e3d6c852414f882a053c2c081a3040d053e00c841301be038c0478145029e12f4207815113a2122c7ac4151897a037c45d414f84720a0c17a414581c6104c047801903ea001c17540d181a20bd207dc13701f5010e02182b0825b0b4c4b44129836a0152090cb75025a098a042c085117502f608480bc823f00247e04113a6de039c089411b9e4600fa089c21104f6361202fc09d00bd03ae4b0895b04ce2522002c0050531033e10993ae812b001c32e405b83ae01c2021c11b056500fe1a6894d000200fc021930100b62b1446981c328b6018c04a8b2d0a5e07fc3aa882504e64a5a04ac46f080e4ef45a1828516a1016e02d80010de2010c01f858104e60254067846f080e4ef45258a5501ab40ac41590da819f4c04508834d129a28fc0328a3f00e6516c2978cc3190e199c6664095869a25340e1930101323e4c04a807302b642c455680c78662326204ad30108de101c9de8ab5167e0cc41118fa10d0d016e02193010e0e0004455889d0ae20cc48cb813700b623042378ec280b70e740a780731931010e942803f069a2534000804327c2016c3788095018e277c20389eb0b1a02b478740c7869a253402193e1000200fc02d81c30ade02bc858409580020d344a6803f0086) (q (ReplayFast.packedGroup 6 0x19d436f80230c1614ec37d809d0442091c001824b048a0bf41288033049a06a404a804283530004120865f098e06a40f4862e849b270c49c4241836a1b7c94d852f048100ce30486fb0065008e011803e84430274110424b928604144e5403380421abc37086df082210341bb8032848f0c3c19289ca848b097c85989f282a326d40a88a9282af06fc0ab40878bd2021a052c0a519a1090e09b82088113155c0444113859a4352060c139018209c2077c0ef022606d41d2803684832564168824283db07b40b4423f840a08f609b8fc0847718f404141e983d2044211cc137227a4a6410242378c520dba11ac23d022108be04e81f1031908b6031817484573eec81b42259cce12d208ed17f0a76446c25686ff1ff6499c775818702ce19fc7cb84bd225641ec88d811d1e460894572892903ba01949a44225803a277c556831915dd08868d48aa70005053e00d82f08237053c8c08b4c81e703cc79840418082046a10fc04105f500fe020803e82d301040b4421580824b7a060c0410181084e020821483ab01040ea420f80820c720adc04102b504560208114803f010400f400b8082002a103c041130900b6020802c840b01049b44203808248320ffc041043d07c602093e083db010493e41eb808221fa0f3c04111050796020886483bb010445541d7808222ca0e8c0411149073602088a68393010443941c1808222720dcc041114106de02088988367010443841a1808221da0c4c04110f905e6020888682eb01044644163808221ea0afc0411125053e02088d2828b01044684135808222e2097c041119904a602088d4824b01044544103808222ba07dc041111503d6020887481d7010444240e18082236a06cc0411129035e020886e819f010446c40cb808221e2063c041112d02f602088d681470104456409380822202048c489073501fe02a82d1025101ee0da81f9006d01ce07a833880a350241f5938a806f00dc6498051184a12f41f38c9480a301443738c8f07b600da028d01b1931013e020824e806f382c6454033830601ec426402f8b9200cc6ae8cff0369008e7e091930b92388c37e8415004600dc8a580910b7a013c02881f5005e3fc47c0918b20da05f2028c007006d013e2e48028806f172436284bd1c16008c12085c91c46008437e803724ce50a433e867f0ac214dc11b82f100fe0cdc0ec801302ce2b946338a10806f172436240238b92008c014c4bd0d89008e7ad8144804314ec70f401b8082103400d82411f820b8c1738021117e2c8c5558957029e070c03180cb0e4a1ce48138b1a8043006c7e082e705c60084492895f0046103412080411f820ae45e6802903ee00dc2e681b4806f0cc419789610a760142014c04110f60264489900d0ee21dd43b7883d0e5220cc01481bf00a214ec4b085751329008600d8fc105c6010403985c9006e0084453889b009e232429d80a31782223c1978c24809f15d406340219f820b9c46382e3114e17245e6804f0a76232401083310be2464c768404f9f820b8c4538bcd01ae014201bc01b1f820b8c03180239f820104039840d0b920764705802503b600448ee8ee68037010400d8073081a2bf445b894900c6008c5838a330b9202642ba802b1869008e4a4853b13a6172457f8107062240a4580401b869a010401b801f00360ae42068023009e024c39387a706a244b407082e501f5024e02080cf00a228bc4ee404f804610341a68041006e007c00d82b9009e18ac1728093017a0d443d48729019f040c7ae40bd8b92057c5484093869a010400f85c900a227744d88a2f0e4e1e9c1a8815f1bcd013e011840d006e006c15c8041009e279c0288346809f006c15c840d00461724814804f093e256c58f82ad1669013e2e4801b069a0bd48148023008200dc00f82b9012e013c067831312822bbc0318af11f8d013e20685c9288e4a748508f79097a09649f94023869a010401b801f003617244478023009e231c37b902911860a7444d404f90f60ae41a6862b05ca229c19283510f521d1c2df81b30ce61a0445a88c3093e0bca011c87b111e1c24464905909521ea40e087471186008c31582e5114e0bcc45a85bf1d2d008e44788c910f6008c463403780360d340f8801b0572024c31582e5006e071c29d834d009e25844928959064e17d42518ad301d5013e0e3853b081a013c3798b2515662cb40318109248a28ba027c40d017a013c02082fb27522aaa05ec04101b1013e020853b009e0c9c20684a30bea31ec33a9353029e4882049c53b081a006c15c804110f623240e286f306b21e943c2809301f60b9445388c1064e17d42518109025e31ec13f88b50cea09448f040938c72006c1a681f080370d342e48041003618e437b89d1017a064c29d804f024a21ec0e2912d0f461d942e6889b00420cac74e82050126088a092c1250dee0d3431c89d1208a01040bc8099179904961a6863913a2071c89687a50e7210340d080ad26e2255a05ec01b069a18e44e880bd097a010405185d10109040e0ab806312ad02f600d834d0c7201f200dc103069a010400d88c7026a049200dc0bd02060d342e48709081a14ec07d8037024a17340dc801b1ef22fac5698254824b00dc38485cd003619ac25e8f79010903ee1a689d1024902f60e38103069a03ec4e889e7081a02f409285bf0e4e) (ReplayFast.packedGroup 6 0xbe35b800b1a860612015c6b709823b840b28185003a4c6200dc033005e006c01585c9001a2faa019c02f003600ac2e4800d1e2900be00d802f04121724015805500a23a62017c02f03f21724019801b00ca0a5c1db80f280cb00ac2e480648067006c01585c90ba200cc032c5cd241100ce0fc802f8326006c01585c91dce174400d85c90056064c77383b700561724019401b881a006c00394328037382c03981f5058e3dc400d802b0b9212f47e080f700561724511401b805e1c0c00d8e0b00de118c03281ef25f2046456680ec80df407c1df85cd202619ba032c01b00dd00be032807b003601fc01582870b921734017901f077e319a017c02b005e02640ff407f80ca00ac00d828700f6172470581db10c604640ec87ad09a207d400887d907aa50d420489d0803701ec032802b0b92382c12b80070012076c0ec84d100220f5420483fb07fe50d400d92f9040d01ee032802b0b921c2c2df85cd1f820d6c0918e0b04ae001c8c981db03b21344008801307aa10241fd9435029e319c385802b0b92194c0f981a51722038c0ad808a80e74edc268817107a901be032802b050e173401585c9005e01ec10b821d18da07e471e4065881a3dc202fc17d05c6059a02dc6e31ef9015624a805128120f84744404980fe0154096894a8087407c01a403d806a067480f4035806a382c63e4035841200f401a87f1190d00f61b88085006a08e4643403586e231f41f48c2318fa1b9c1ed8c7e806732c461783e3198500c64338caa8047067c8764021924600c40118aa503a218043a2802103a2008c5528031124602b41fc4031953a00c42038a9b00462a94297892303a22a6c0328023154a0074554856f0b6620943e391df153d00c64a98a9d080e1d140118aa503a22a6c49180298a561bd4014882d108a4c2c95540298e561cfc0ae402383a2248c0e1870908222a6c032840d0b7e173454e816b145e2a8439087230ff61d0c011801d267a01cc314846b155205940fd8029135e025c74584a902ee1a3454740298e1236d49788616804707444918411153601940e1840d153a28bc39188330e421fec392873902d62a842df87090e8a4a545448635027a008c29d8aa9153e0b041b9924f094617449bf40238cea26bc0118aa30d021a3455480b927b22a7a011c49f20e50086554801d801608fc0a9867f0cfa0074a2c8537023e013a00ec00b047e00a2005c0050c12182c0ef860b20ae1bec0058603002600f401c8035003a197c02480210d861a04217805b01a20c1a00ec00b047e1f9a005c6030c12182c358800b1fee07ec0d690f703e9002e00e846f003a008c00583c12312429a005c01d0d621aec37d800b1d7a382c0b0400b8c0618240118fdb0dca002c35d86fb04c200c404a8111201214646fc800d03c23482018c005214d008e35881fb0429007635881bb266204fc7bc800b035a182c29d801d203e4a2a005c6030c12008c7fb91a70376008c305853b013a002c010803102121aec3048603234e12b496886e5000a4a6c00681e119bd00c600586030c12008c8d3853b0062035c1928319019606840c4860b0a7607c404e84ad1f8230fc049865f059d00c6005860b0a76027430186090046469c01084ad00660c94085809700623f0432f802519c500ce30186091fb6469c37284950042182c29d88df11d223bc83a909b078e238c3ea92d70b5e01bc3fe820103c603f47f08149035e11dc15a841b0cbe3df4476400b8c0618240118fdb234e182c29d800b11c2244449381c9095a24ac0ab90212135002e301860900463f6c8d3860b0a7600cc07d899f1366070c25689b7078e002c07240338c1614ec04e86030c12008c8d38021020e00cc09284ad25a2028c1e384bd1b8500ce0de8021020e180c30480231fb6469c24a860b095a00cc0558043156e053404b8fe302e5010e30586090c06008c8d38fdb0042041c25680331fee010c35884950622055c39087231f4e1d0c7df8173040205240a5830b1529010e55c8311159500ce535831114cd00c64a580cb0622253a011c6b103f63f0430586b10df604fc0d681fb0346020a010c0a70c16008c0198043035a081437d81fb264e008429d82c9026644f40b494311a1e00c404b805f11d5029e01986fb008607ec99380230c1614ec15e820c8087182c82b80330df64b2c05380430046180c3048fdb1fee000408b91a7016604d458481bf01560544064905f0e42052c0a687d315ce2c3c82084ad0219054601180b3026a025c05340b38086182c29d80b3013a07c400140b3814e010c30186091fee00048a7904c814f010c01186030c123fdc00091a70a76057c4ea89eb0406071c37c8357032e1ea43ed83e32081010e30186091fee00048d38021004614ec021815f13aa27ac07f82d111d5010e01186030c123fdc000860b234e415c0108325161204d48148043161d0086011860b0a7626d454f802106522842021c1fd02ad0086305853b136a008c0108a9f000241343d487291252077404b8f5d041e019405940218c1624a429d809d03ba26d401986030c1200847fb81fb035a064c10540338046182c29d86830d02010c4da81dd15262a7c01980010df205443d48747157e0c4c0a590f28087010c3c887a10d06008c305853b0066007c1108001048e412a021c609014e19fc34086830d62))) (q (q (ReplayFast.packedGroup 6 0x493c3a286ef05821c3487290871a224d7c0318661199e01f423480b88027008c01080110006004a014c023004200443a28017155a0004013c2e10051008e1a68032802f005c0088021039202249a387a7104e0b6c0e2800303ae15bc3029297024a101c0e64017804e1d14044800303ae00b401080170042512c3a280890a5a009c00181d700461a6c7a0402d8a5a12548d08fc102f60ae40da86a10d3e49d481b40278112000c0eb8027005a3f0409b81b70ae249ca016c745011214b401387450112000c0eb856f1f820ae42d98825104620f441986951e5217bc0ee40278112000c0eb8021036e15c41958305002f071400b40238042022400181d70de2063a00ec61f059614b4a0d401b8a5e019c0da91c5006d004e04e8012802f071c0e4401381da063403940119f8200441748fca8023004423780170776004a00bc011254a11bc1748017005a004a00bc011254a11bc20381d30e1a006c00b847d008209240b880128037004423780228027004c1748acc8027004420381d30e1a131c08f803f05d21fa499e90890c4e18940098e0b14760f0c04f8faf0181004e31390ff1c16455a008c02505d200fc09b870d00224684235865300264b746ea809d109a030c13740138006468489c804f03a61c3400983fd07fe04e47058a3a802704dc705884c8023004c7058010802712f406d82e9023e04dc0e992dd21fe375404e80c302fe004c99e801b0301004e06192dd000613c40254011897a013c06d82e9023e04dc3868003002213c43268f1507fa467c09e84830449004601f901f05d204dc0e9870d1476037c99e9089032a04e410f83ff1a91000e70580130006044425e801d0022037478a401d80063ed4088800325ba1bfc25680130a761eec06e84bd0b7a09bc78a40138006044425e84ad098214ec09b82430d7608f482b80b1003a037441c846503fe050400982a2804704dc78a4003821a000a00dca191e29004e0808f8702de19ec214400b8002241447580c51299000e08886ff011e004c01380230bd2002c358801b0092000a011c0310026009c03880230222023c14b84bd20ae1bfc51d866d039e337c08884bd20ae12b429d911b1f823fec2158bd5057d00c601180130222023c14b9057095a130437f853b0dbe1b940238a3b044e061c50c911b19bd009e0118111011e0a5c25686ff012a28ec01386e51f3a0a02013c111095a023c14b8023012a28ec25e905709821bfc14b86bf24ce19f40d881a7092e0ec4201816c8047004c088808f052e415c29d8031012a0074011926710ce009c89e8cde804702542de40138026008c018c0311f82044425e823b010643b431582bc806300140474023811e0a5c01180051475008e08884bd011e004c04180311f82008c4a9403180161082009c031080e14ec0768111011e0a5c29184bd20ae0ae404a801300a64fe42b988f880a707c407680e5007e042c30080531569004e0478095057200c41d884070a7607c40768111052e148c25e84ad09821bfc00f91a9207a03fc2c3858f0432004c51d8ab512c6014e08289ea802704041408227030e099405b8013046d00c60889057023a14ec088808f238a0a5c25e90571e2a014c05d801d0061023e70581150a76045c05d8111097a415c08e808f20ae3c52047c111097a407c0474117822212f482b8115023a174432340498a763f040f68407022212b408b8745021601c416b8049064a0c4458b41178a763f040f68407022212b408b807105ae0124188811900420b644a7411985a60b7c49541178a763f0400f80ed0c8646a208ace0b003a415c29d8011227a415c66f920901da14b40854011822200446a185bd004d044615d810d85de00ca085d1ab0e890426160924f1e75040e12b80fd9f8200ca042c0850ae2031a078c8f50ae201ea026c1790ae202b2021c03b0ae2006201dc961007606649a2803b845a010c0268af7045a04dc01d80fd203e040c0aa80c3021212c4078931720f612f49a441098186074c3088fdf25ba0a44773916117224322081c22d007603f480f8037156627a41978a48809b08b4026803b01fa407c08140fd80320ba44c480fc82072cb4559804d007608b400c810902861cd43c3810305ce051c59d410395660bdc1168adf04a6424c14d8b31167611ac0908c7481fb05d40e1801905d20b8c59d8adf0a5a48b201dc22d02ea006458386f90075013611680428077071401d401b89de013200cc01b0031010600d8040807f006c01f40018036000207dc01b219d011600d804481e7006c15440ed80361592072c01b03a9038e00d819a81b3006c08a40d180364b0a067c01b1655033600d8ba48193006c18140b98036518a059c01b0cad02b600d81e68157006c57d40a78036259a051c01b12fd025e00d81288113006c08140858036036203fc01b125901f600d8ac680f7006c47840798036033a039c01b15a101be00d897880cb006c4a84057803627ea02ac01b13fd014600d89fc809f006c0dd402b80362602008c011097a001c01540119f82006c6a18011095a28648b08234805f006c03c40118036002c01786bb1a86060c8a68f27097a00442038f79000e407c7e0808f00f9004600d84bd098212b4005802f0d76350c0c1914d1e4e1adc3588fed019a06ec1e9808900220abc02b8f511fde0f0a019c01b009d) (ReplayFast.packedGroup 6 0xa9c09d8039034e001c28e800a801f0044098400180023d6c01980112326002400e801f005e0024136803306b60bc400683c3003a076c0ec8013099e003ca348090803f020400f80e7042209ec06992ea803f00dc0fb8def1bf5007600e84bd001209b404e800904da01645668ae4803b0004011800904da3f2c97d8532802708cc0464007801a3c8a002c03305de0e7480f800310ce004c00280070a62007401b827b04ea313c2a88c76800f00141ce901f000e00d4001802714ca0e7480f803705ea004c199831b003e14bc06880ab021e00b406785f501d1007e1ce800320ae407c4338ccd0d3a00761608cce800f0ae47e08952800b019c0348004800300041df846908de007c26283bd097a0edc20380030fe201140148fc10016398c045801d0042128c00381088053000c4268a231ee203dc1e8944f07a6135c268819100c100860dc8063121d002e022815914b2294c8c081c0800300040134009800e004a000c033001211a41df8021001600a419a80010ae21bbc1ce852d05c201b401b85ed0bde17ac031805d025e07948c887f90b1a16242c5838a80031bbc0de8001020e17bc1708037221a018c04b402980160084001802b00f20b8405480630052004a015c00b0042000c23486f5037a14b4170811b020e00ac88580bd0152018c00982e3007900ae170852d0dea06f4089910b15c50086005801100060084015814501c20bbc117402b81520bbc009400988d200841df800300224d147e0802b00a228042b88008805700440158003007e00c447a80f1001100fe0428009018d00c60018063038600c402b80550c3a049c377924a8063070c031801100064b342969181028e48b40099137138900ae4fb88eb02be00048c089f08053001c01e402185de007c00dc013039608fc56681db25f61344269801b0356062c07c802100ed009e019901f1f820d741ad8029004e08fc7058f5b004a001c8c981db03b200bca178013099e003c0778397237202fc150401b80361842013c1030066004401580030086219c013402b800600ec0218103001100a608f8032801308fc0118009000e004c1988df8804f08fc0118c5b1631008e019823d0066074c38681230462007c7e0919300b2001c03b80130043021c01080b51c92086c7084021810e340c13d8cd6803f006c019401d8a5a03ea00dc0251f81002e002800b008a026400187f1005615d400d807b227a425a00dc00b0042028c0228003005615d400280990036030c037849d0cee05642f78f2910aa1f3c9248019080e48a4053401b801600840518045000600ac2ba800501e6019486f832b0f4620cc90c80008017001400d801d0016008c00f802711ca00a4001895480531bc4254833500ea20ac42a9048804f002c011801f003a006c89e8005015e000c00887f111e6425c013401f91fe0044486400b803a008c005401d8ade15cc001890e8017002c00187f1000a006c057913d02b2007447a84a51ab100760ac80030fe2001400d80af227a128c6ac400b80360014472800312aa1b4403a88550d56002a00dc0330036007c2b98005013200a40018031128e40dc412882d0ed620f401f8013226e007449e403f862e088a018c01f0ae6006c31c80290062000c061897d0e1a1fc40e5800501320a240178495206e217c0ac882b12d61f3c95783ef097a3c82018c70d232e001c016c003058100a6061801b003e15cc014849d0cee05642f7822b1e5100a6014801b0dea007c2b9896521b6209441181590a5a20f441984a30bde486479493450d2900a6386801f0396006c31c8f9f0572101c0649397104a20f490581588037007c2b98005006600bc0e580290d221fc4010870d1f3e030c4bd801b063e25140aa802d12d202fc09d840708be0324433895f00ce3332016c6f10ae6035200dc00500363ef44af858d080e25a2014c011004f000c4c1401f803e2434010c0110065007e001890f0ade40dc411883300661bc4061802d121219dc35185ef12090016002800302f2008406b84a90366013419a801f0159001600181790042035c89e81b3009a1fc404d81eb015a004407585ef1ac200142968d5c803f032c00f83048043009c01980110006008416081eb002605e407585f1015a1fc42b784a31e7612bc04993bf080e0622013c0330022000c010801302f203ac2f88027015a058c29590070365009e00181790cee024c0618032804302b40d98573000605e40199301226e3f0407580f50572187c2fe85ef03d5005e19981b48027005c20380230042004400980d91251005e009802300522532009c023004200443a280170006004c0188027080e00fc4de8abd02ae1ca44159024807f004c2b780230042004492780030fe200c41608213227a3582018c0130046008400887450006009c3f8840701c600c44989251124e128c9df8109095e24aa018c0030046008401380e3080e1fc4009801105821d1400b80630c0202942f78abc804f00c401180210022000c1609057004e42bc021821f0149009e00190570062004c011802100220b043a2852b004e24c405992511e6a344479e40278026008c01080110e8a009c00b403180460084008800304ba285c16087f101c64eb2009c023004200440018073249e0b0400984bd20ae038c79a4013802e004c03f81c300460084008800300e6)) (q (ReplayFast.packedGroup 2 0x15bc79a400b800600cc0088001007600240138015019a005a003d2fb00d500060818001001209b400392fb004a01aa003c02500660004004919304da0d6c00692fb00360f0c148800706ba0d6c13686111e36007c02f826300b64f24844800a800f00341ae835b04da4be46e68fad0a3e02840958229054a) (ReplayFast.packedGroup 1 0xc07e813727960002001c00901f90006019800100220012000c0030066004401980090002002c012826d000e00ec00c800f215e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26041 : (runProg 6 (evenMask 217) (s26041,get4 s26041 0) p26041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨(R u104 Z2009 104),Z6627,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2991,(R Z7357 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z221 65),(R Z4746 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1316 82),(R Z5491 u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2328,Z6823,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7651,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4942 u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z5712,Z1490,Z1490⟩,⟨Z2594,Z6945,Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z7766,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z706,(R Z5055 u76 76),Z706,Z706⟩,⟨Z1765,Z6071,Z1765,Z1765⟩,⟨(R (R Z2803 u86 86) u102 102),Z7080,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5345 u86 86) u106 106),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2107,Z6718,Z2107,Z2107⟩,⟨(R u63 Z3036 63),(R Z7441 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4798 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1370,Z5536,Z1370,Z1370⟩,⟨Z2358,(R Z6843 u44 44),Z2358,Z2358⟩,⟨Z3197,(R Z7688 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z512,(R Z4966 u76 76),Z512,Z512⟩,⟨Z1510,Z5765,Z1510,Z1510⟩,⟨Z2645,(R Z6984 u94 94),Z2645,Z2645⟩,⟨Z3392,(R Z7835 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z5090,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R u127 Z2849 127),(R Z7120 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1217 88),(R Z5376 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2155,(R Z6737 u94 94),Z2155,Z2155⟩,⟨(R Z3094 u44 44),(R Z7578 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z349,(R Z4861 u106 106),Z349,Z349⟩,⟨Z1398,(R Z5569 u106 106),Z1398,Z1398⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6875 u44 44),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R Z3226 u94 94),(R (R Z7724 u44 44) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4992 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2696 u84 84),(R Z7011 u44 44),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3451⟩,⟨⟨(R u15 Z761 15),Z5117,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1863 104),(R Z6330 u44 44),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2897 104),Z7142,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3885,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1268,(R Z5415 u86 86),Z1268,Z1268⟩,⟨(R Z2237 u111 111),Z6784,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3114,(R Z7623 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u104 Z397 104),(R Z4907 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u20 Z1414 20),(R Z5635 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2542 49),Z6895,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),Z7744,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z5020 u76 76),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z7036,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5151,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u38 Z1933 38),Z6535,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2953 113),Z7168,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,(R Z5324 u86 86),Z1048,Z1048⟩,⟨(R u104 Z2062 104),(R Z6675 u44 44),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3002,(R Z7365 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z232 65),(R Z4752 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1323 82),Z5510,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2339,Z6828,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z7665,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z475,(R (R Z4947 u76 76) u86 86),Z475,Z475⟩,⟨(R Z1496 u94 94),(R Z5725 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),Z6967,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7789 u44 44),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z715,(R Z5075 u86 86),Z715,Z715⟩,⟨Z1787,Z6087,Z1787,Z1787⟩,⟨(R u63 Z2808 63),(R Z7102 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1150 u24 24),(R Z5352 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),Z6722,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z7447,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4818,Z300,Z300⟩,⟨Z1377,Z5541,Z1377,Z1377⟩,⟨(R u38 Z2368 38),Z6847,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3201,(R Z7693 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4972 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,(R Z5771 u106 106),Z1514,Z1514⟩,⟨(R u20 Z2656 20),(R Z6990 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3397,Z7841,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),Z5099,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6246,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2859,(R Z7125 u94 94),Z2859,Z2859⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5381 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2162 u44 44),Z6742,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3099,(R Z7586 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4867,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1402 20),Z5575,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2511 49),Z6879,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R Z7728 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R Z5002 u76 76),Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5831,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z7015,Z2700,Z2700⟩,Z3458⟩,⟨⟨(R u79 Z786 79),Z5128,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1875 38),Z6435,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7150,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3660⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4311 u86 86),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1286 u81 81),(R Z5424 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u112 Z2273 112),Z6789,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3118,Z7628,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z411 1),(R Z4913 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1433,Z5660,Z1433,Z1433⟩,⟨(R u49 Z2547 49),Z6899,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R Z7754 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,(R Z5034 u76 76),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6019,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2756 38),Z7058,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3533⟩,⟨⟨Z961,Z5156,Z961,Z961⟩,⟨(R u38 Z1943 38),Z6555,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2965,Z7172,Z2965,Z2965⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5333 u86 86) u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6686 u44 44),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R Z3012 u106 106),(R Z7412 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1334 82),Z5522,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R Z2344 u111 111),(R Z6833 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3177,(R Z7678 u44 44),Z3177,Z3177⟩⟩,⟨⟨Z491,(R Z4952 u76 76),Z491,Z491⟩,⟨Z1502,(R Z5735 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2622 113),Z6972,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,Z7795,Z3318,Z3318⟩⟩,⟨⟨(R Z721 u94 94),(R Z5080 u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1799,Z6106,Z1799,Z1799⟩,⟨(R u63 Z2826 63),(R Z7107 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3845,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1156 88),(R Z5362 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,Z6727,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z7451,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4824,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,Z5549,Z1389,Z1389⟩,⟨Z2384,(R Z6858 u44 44),Z2384,Z2384⟩,⟨Z3209,(R (R Z7700 u44 44) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R Z4978 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1518,Z5778,Z1518,Z1518⟩,⟨(R u20 Z2667 20),Z6995,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3418,(R Z7846 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),Z5105,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1850 104),(R Z6275 u44 44),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2881 u24 24),Z7129,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z5395 u86 86),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6746,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z7593,Z3106,Z3106⟩⟩,⟨⟨(R u104 Z383 104),(R Z4887 u106 106),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1406,Z5585,Z1406,Z1406⟩,⟨(R u113 Z2526 113),Z6883,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R Z7732 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5009 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R Z5846 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2719 49),(R Z7028 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3467⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5137,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1918 u102 102),(R Z6499 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),Z7160,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3679⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4735 u76 76) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1292,(R Z5457 u106 106),Z1292,Z1292⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6807 u94 94),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3122,(R Z7641 u94 94),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z434 65),(R Z4918 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5667,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2570 113),(R Z6927 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),Z7758,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,(R (R Z5039 u76 76) u106 106),Z692,Z692⟩,⟨Z1712,Z6027,Z1712,Z1712⟩,⟨Z2768,Z7065,Z2768,Z2768⟩,Z3539⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5172 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1977,Z6567,Z1977,Z1977⟩,⟨Z2978,(R Z7338 u44 44),Z2978,Z2978⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1085,(R Z5340 u86 86),Z1085,Z1085⟩,⟨Z2083,Z6710,Z2083,Z2083⟩,⟨(R Z3017 u106 106),(R Z7429 u44 44),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4785 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1363,Z5531,Z1363,Z1363⟩,⟨Z2354,(R Z6837 u94 94),Z2354,Z2354⟩,⟨Z3190,Z7683,Z3190,Z3190⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4961 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨(R u113 Z2633 113),Z6979,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7812,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z5085 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,Z6139,Z1815,Z1815⟩,⟨(R u127 Z2840 127),Z7114,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3598⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3854,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 Z1162 88),(R Z5371 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,Z6732,Z2145,Z2145⟩,⟨Z3071,(R Z7481 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4852 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,Z5563,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6869 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,(R Z7710 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z576,(R (R Z4984 u76 76) u106 106),Z576,Z576⟩,⟨Z1522,Z5787,Z1522,Z1522⟩,⟨Z2687,Z6999,Z2687,Z2687⟩,⟨Z3434,Z7850,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),Z5112,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1856 104),Z6290,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7134,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,(R (R Z5401 u86 86) u106 106),Z1260,Z1260⟩,⟨Z2224,(R Z6774 u44 44),Z2224,Z2224⟩,⟨Z3110,(R Z7607 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R u104 Z392 104),Z4902,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1410,Z5606,Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6889,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z7737,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5014 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),Z5955,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2733 113),Z7032,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3515⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5146,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u38 Z1929 38),(R Z6519 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2943 113),(R Z7164 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4740 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1300,Z5471,Z1300,Z1300⟩,⟨Z2318,Z6816,Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z7647 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4938 u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R Z5690 u106 106),Z1452,Z1452⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6934,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3273 63),(R Z7762 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,(R Z5048 u76 76),Z696,Z696⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6059 u94 94),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2781,Z7072,Z2781,Z2781⟩,Z3553⟩,⟨⟨(R u20 Z990 20),(R Z5177 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2002 u40 40),Z6607,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2987,(R Z7351 u94 94),Z2987,Z2987⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R Z5317 u86 86),Z1025,Z1025⟩,⟨(R u104 Z2010 104),(R Z6655 u44 44),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,Z7358,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),(R Z4748 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1317,(R Z5492 u106 106),Z1317,Z1317⟩,⟨Z2329,(R Z6824 u44 44),Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R Z7655 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R (R Z4944 u76 76) u86 86),Z459,Z459⟩,⟨Z1492,Z5714,Z1492,Z1492⟩,⟨(R u49 Z2595 49),(R Z6960 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),Z7767,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z708,(R Z5056 u76 76),Z708,Z708⟩,⟨Z1770,Z6079,Z1770,Z1770⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7096 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5346 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2108,Z6719,Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7443 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4806 u106 106),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1371,Z5537,Z1371,Z1371⟩,⟨(R u38 Z2365 38),Z6844,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3198,(R Z7689 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z513 15),(R Z4968 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1511,Z5766,Z1511,Z1511⟩,⟨Z2647,(R (R Z6987 u44 44) u94 94),Z2647,Z2647⟩,⟨Z3393,(R Z7836 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),Z5092,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1828,Z6163,Z1828,Z1828⟩,⟨(R u127 Z2850 127),(R Z7122 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R Z5377 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2156,Z6738,Z2156,Z2156⟩,⟨(R Z3095 u44 44),(R (R Z7583 u44 44) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z353,Z4863,Z353,Z353⟩,⟨(R u20 Z1399 20),(R Z5570 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z6876 u44 44),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R Z3227 u94 94),(R (R Z7725 u44 44) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4995 u76 76) u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2697 u84 84),Z7012,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3452⟩,⟨⟨(R u15 Z763 15),(R Z5120 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1868,(R Z6331 u44 44),Z1868,Z1868⟩,⟨(R u88 Z2898 88),(R Z7147 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3651⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1282 u81 81),(R Z5416 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2238 u111 111),Z6785,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3115,(R Z7624 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4909 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1421,Z5642,Z1421,Z1421⟩,⟨(R u49 Z2543 49),(R Z6896 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),Z7745,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R (R Z5029 u76 76) u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5991,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z7053,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3527⟩,⟨⟨Z917,Z5152,Z917,Z917⟩,⟨(R u38 Z1934 38),Z6539,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2955 113),Z7169,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1064,(R Z5325 u86 86),Z1064,Z1064⟩,⟨(R u104 Z2063 104),(R Z6679 u44 44),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3004,Z7387,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z233 65),Z4754,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,(R Z5514 u106 106),Z1324,Z1324⟩,⟨Z2340,(R Z6829 u94 94),Z2340,Z2340⟩,⟨(R u127 Z3165 127),(R Z7673 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z478,(R (R Z4949 u76 76) u86 86),Z478,Z478⟩,⟨(R Z1497 u94 94),Z5730,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2607 49),Z6969,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3299 127),(R Z7790 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z5076 u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1788,Z6091,Z1788,Z1788⟩,⟨(R u63 Z2811 63),Z7104,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1151 u24 24),(R Z5353 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),Z6723,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7448 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4819 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨(R Z2371 u48 48),(R Z6851 u44 44),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3202,(R Z7694 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z550 79),(R Z4974 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1515,(R Z5772 u106 106),Z1515,Z1515⟩,⟨Z2664,(R Z6991 u94 94),Z2664,Z2664⟩,⟨Z3399,Z7842,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z744 79),Z5100,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6250 u94 94),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2860,(R Z7126 u94 94),Z2860,Z2860⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5390 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2189,(R Z6743 u44 44),Z2189,Z2189⟩,⟨Z3100,(R Z7587 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4877,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),Z5578,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2515 49),Z6880,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),(R Z7729 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5004 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R Z7022 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3463⟩,⟨⟨(R u79 Z787 79),(R Z5131 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1887,Z6455,Z1887,Z1887⟩,⟨(R u88 Z2903 88),Z7151,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3665⟩⟩,⟨⟨⟨Z163,Z4577,Z163,Z163⟩,⟨(R Z1287 u81 81),Z5426,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u112 Z2274 112),Z6790,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3119,Z7632,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4914 u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5661,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2549 49),Z6900,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7755,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z689,(R Z5035 u76 76),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6023,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),Z7062,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3534⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5165 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1944 38),Z6558,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2966,Z7297,Z2966,Z2966⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5337 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6691,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R Z3014 u106 106),Z7421,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z247,(R Z4761 u106 106),Z247,Z247⟩,⟨(R Z1337 u94 94),(R Z5525 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2345 u111 111),(R (R Z6834 u44 44) u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3182,(R Z7679 u44 44),Z3182,Z3182⟩⟩,⟨⟨Z502,(R Z4956 u76 76),Z502,Z502⟩,⟨Z1503,(R Z5736 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2623 113),Z6974,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3319,(R Z7809 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5081 u86 86) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1812,Z6110,Z1812,Z1812⟩,⟨Z2829,Z7108,Z2829,Z2829⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1158 88),(R Z5363 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,Z6728,Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z7458,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4825,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z5550,Z1390,Z1390⟩,⟨(R u112 Z2390 112),Z6860,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3211,(R Z7702 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),(R Z4980 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,Z5780,Z1519,Z1519⟩,⟨Z2678,(R Z6996 u44 44),Z2678,Z2678⟩,⟨Z3420,(R Z7847 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z749 79),Z5107,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1851 104),Z6279,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7131,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,(R (R Z5397 u86 86) u106 106),Z1236,Z1236⟩,⟨Z2217,Z6747,Z2217,Z2217⟩,⟨Z3107,Z7594,Z3107,Z3107⟩⟩,⟨⟨(R u104 Z386 104),(R Z4888 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1407,Z5586,Z1407,Z1407⟩,⟨(R u113 Z2527 113),Z6885,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z7733,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5010 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R Z5850 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2727 113),(R Z7029 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3508⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5138,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1919 u102 102),(R Z6503 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z7161,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4737 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1294,Z5465,Z1294,Z1294⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,⟨Z3123,(R Z7642 u94 94),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z437 65),(R Z4919 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5669,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6928,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3268 63),(R Z7759 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R (R Z5040 u76 76) u106 106),Z693,Z693⟩,⟨(R u38 Z1723 38),Z6031,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u38 Z2769 38),Z7066,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3540⟩,⟨⟨(R u20 Z978 20),(R Z5173 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1998 u40 40),(R Z6583 u44 44),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2981,Z7341,Z2981,Z2981⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R Z5341 u86 86),Z1086,Z1086⟩,⟨Z2084,Z6711,Z2084,Z2084⟩,⟨Z3018,Z7432,Z3018,Z3018⟩⟩,⟨⟨(R u38 Z267 38),(R Z4789 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1364,Z5532,Z1364,Z1364⟩,⟨Z2355,(R Z6838 u94 94),Z2355,Z2355⟩,⟨Z3194,Z7684,Z3194,Z3194⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4963 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1507,(R Z5761 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6980,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7813,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z5086 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z6150 u44 44),Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z7116,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,(R Z5372 u86 86),Z1168,Z1168⟩,⟨Z2146,Z6733,Z2146,Z2146⟩,⟨Z3086,(R Z7482 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4857,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,Z5564,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6870,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,(R Z7711 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z579,(R Z4989 u76 76),Z579,Z579⟩,⟨Z1525,Z5788,Z1525,Z1525⟩,⟨Z2690,Z7000,Z2690,Z2690⟩,⟨Z3436,Z7851,Z3436,Z3436⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5113,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u104 Z1857 104),(R Z6307 u94 94),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2886,Z7135,Z2886,Z2886⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1262,(R (R Z5402 u86 86) u106 106),Z1262,Z1262⟩,⟨Z2229,Z6777,Z2229,Z2229⟩,⟨Z3111,Z7608,Z3111,Z3111⟩⟩,⟨⟨(R u88 Z393 88),Z4903,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u20 Z1411 20),Z5614,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2534 113),(R Z6890 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z7739,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5016 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),Z5970,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2738 113),Z7033,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3517⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5147,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u38 Z1930 38),(R Z6525 u94 94),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2946 113),(R Z7165 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4741 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,(R Z5481 u106 106),Z1307,Z1307⟩,⟨Z2319,Z6817,Z2319,Z2319⟩,⟨(R u63 Z3140 63),Z7648,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4939 u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1454,Z5705,Z1454,Z1454⟩,⟨(R u113 Z2575 113),Z6936,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z7763,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,(R Z5049 u76 76),Z697,Z697⟩,⟨(R Z1761 u102 102),Z6061,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2800 u102 102),Z7074,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3557⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5180,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 Z2004 104),(R Z6611 u44 44),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2988,(R Z7352 u94 94),Z2988,Z2988⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1045,(R Z5319 u86 86),Z1045,Z1045⟩,⟨(R Z2029 u111 111),Z6659,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2995,Z7360,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z226 65),(R Z4749 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,(R Z5493 u106 106),Z1318,Z1318⟩,⟨Z2330,Z6826,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R Z7662 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,(R (R (R Z4945 u76 76) u86 86) u106 106),Z471,Z471⟩,⟨(R Z1494 u94 94),Z5715,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2596 49),Z6961,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7768,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z710,(R Z5073 u86 86),Z710,Z710⟩,⟨Z1773,(R Z6082 u44 44),Z1773,Z1773⟩,⟨(R (R Z2805 u86 86) u102 102),Z7097,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5349 u86 86),Z1129,Z1129⟩,⟨Z2121,(R Z6720 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z7444,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4815,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1375,Z5539,Z1375,Z1375⟩,⟨(R u38 Z2366 38),Z6845,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3199,(R Z7691 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z518 15),(R Z4969 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1512,Z5767,Z1512,Z1512⟩,⟨Z2652,(R Z6988 u94 94),Z2652,Z2652⟩,⟨Z3394,Z7837,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z741 15),Z5094,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,Z6234,Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R (R Z7123 u44 44) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5379 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2157 u44 44),Z6739,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3096 u44 44),(R Z7584 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4865,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1400,(R Z5571 u106 106),Z1400,Z1400⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6877 u44 44),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R Z3228 u94 94),(R (R Z7726 u44 44) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z590 u44 44),(R Z5000 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5823,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2698 u84 84),Z7013,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3455⟩,⟨⟨(R u15 Z764 15),Z5121,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z6419,Z1871,Z1871⟩,⟨(R u104 Z2899 104),Z7148,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3652⟩⟩,⟨⟨⟨Z159,(R Z4021 u106 106),Z159,Z159⟩,⟨(R Z1283 u81 81),(R Z5417 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2240 u111 111),Z6787,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3116,(R Z7625 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4910 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1424,Z5653,Z1424,Z1424⟩,⟨(R u49 Z2544 49),Z6897,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z7746,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z677,(R Z5031 u76 76),Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6011 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z7055,Z2750,Z2750⟩,Z3528⟩,⟨⟨(R u20 Z922 20),Z5154,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1941 38),Z6547,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),Z7170,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1069,(R Z5329 u86 86),Z1069,Z1069⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6682 u44 44),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z3006,(R Z7389 u44 44),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z237 65),Z4757,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1328 82),Z5519,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2342 u111 111),(R Z6830 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3166 127),Z7674,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z483,(R (R Z4950 u76 76) u86 86),Z483,Z483⟩,⟨Z1499,(R Z5732 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6970,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7792,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z719,(R Z5077 u86 86),Z719,Z719⟩,⟨Z1789,Z6095,Z1789,Z1789⟩,⟨(R u63 Z2814 63),Z7105,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R Z5360 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),Z6725,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z7449,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4821,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R Z5544 u106 106),Z1382,Z1382⟩,⟨(R u112 Z2377 112),Z6854,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3203,(R Z7695 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),(R Z4976 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R Z5773 u106 106),Z1516,Z1516⟩,⟨(R u20 Z2665 20),Z6992,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3412,(R Z7844 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),Z5103,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1845 104),Z6254,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2870,(R Z7127 u94 94),Z2870,Z2870⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5392 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2211 u44 44),Z6744,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3101,Z7589,Z3101,Z3101⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4883 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1404,Z5579,Z1404,Z1404⟩,⟨(R u49 Z2524 49),Z6881,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R Z7730 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5005 u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R Z5842 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z7026,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3464⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5135,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1897,(R Z6474 u44 44),Z1897,Z1897⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7158 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4579,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1288,Z5429,Z1288,Z1288⟩,⟨Z2276,Z6791,Z2276,Z2276⟩,⟨Z3120,(R Z7633 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z415 1),(R Z4915 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1442 u84 84),Z5662,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2568 113),Z6922,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,Z7756,Z3264,Z3264⟩⟩,⟨⟨Z690,(R (R Z5036 u76 76) u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6025,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2763 38),(R Z7063 u44 44),(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3536⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5166,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6559,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2976,Z7305,Z2976,Z2976⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5338 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6695,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R Z3015 u106 106),Z7422,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z261,Z4765,Z261,Z261⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨Z2348,(R Z6835 u94 94),Z2348,Z2348⟩,⟨Z3184,(R Z7680 u44 44),Z3184,Z3184⟩⟩,⟨⟨(R Z506 u76 76),(R Z4958 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1504,(R Z5737 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2624 113),(R Z6977 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3320,(R Z7810 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R Z723 u94 94),(R Z5082 u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1813,(R Z6126 u94 94),Z1813,Z1813⟩,⟨(R u127 Z2834 127),Z7110,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3848,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 Z1159 88),(R (R Z5366 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,Z6729,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7459,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4839,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,(R Z5559 u106 106),Z1392,Z1392⟩,⟨(R (R Z2399 u102 102) u106 106),Z6861,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3214,(R Z7708 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R Z562 u76 76),(R Z4981 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1520,Z5781,Z1520,Z1520⟩,⟨Z2681,Z6997,Z2681,Z2681⟩,⟨Z3432,(R Z7848 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z751 79),(R Z5108 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1852,Z6282,Z1852,Z1852⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7132 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1257,(R (R Z5398 u86 86) u106 106),Z1257,Z1257⟩,⟨Z2218,Z6767,Z2218,Z2218⟩,⟨Z3108,Z7595,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4891,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1408 20),Z5598,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2528 113),Z6886,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z7735,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5011 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R Z5851 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2731 113),(R Z7030 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R (R Z6514 u44 44) u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),Z7162,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4738 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1295,(R Z5466 u106 106),Z1295,Z1295⟩,⟨Z2316,(R Z6813 u44 44),Z2316,Z2316⟩,⟨Z3124,Z7644,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4920 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5670,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2572 113),Z6929,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),(R Z7760 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R Z5041 u76 76) u106 106),Z694,Z694⟩,⟨Z1736,Z6038,Z1736,Z1736⟩,⟨(R u38 Z2773 38),Z7067,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3542⟩,⟨⟨(R u20 Z979 20),(R Z5175 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1999 u40 40),Z6587,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2984,(R Z7343 u94 94),Z2984,Z2984⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3820,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1096,(R Z5342 u86 86),Z1096,Z1096⟩,⟨Z2104,Z6713,Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7434 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4792 u86 86) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1366,Z5534,Z1366,Z1366⟩,⟨(R u38 Z2356 38),Z6840,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,Z7685,Z3195,Z3195⟩⟩,⟨⟨(R Z510 u106 106),(R Z4964 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1508,Z5762,Z1508,Z1508⟩,⟨(R u113 Z2635 113),(R Z6982 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z7815,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),(R Z5087 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R Z6151 u44 44),Z1818,Z1818⟩,⟨(R u127 Z2846 127),Z7117,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3604⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3860,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1181,(R Z5374 u86 86),Z1181,Z1181⟩,⟨Z2153,Z6735,Z2153,Z2153⟩,⟨(R Z3092 u44 44),Z7486,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1396 20),Z5565,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6872,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3224,(R Z7722 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z586,(R Z4990 u76 76),Z586,Z586⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2694,(R Z7004 u44 44),Z2694,Z2694⟩,⟨Z3437,Z7852,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),Z5114,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1861 104),Z6311,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u88 Z2892 88),Z7136,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3645⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3882,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1264,(R Z5405 u86 86),Z1264,Z1264⟩,⟨Z2235,(R Z6782 u94 94),Z2235,Z2235⟩,⟨Z3112,Z7610,Z3112,Z3112⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4905 u76 76) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u20 Z1412 20),Z5615,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6891,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3252 127),Z7740,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5018 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),(R Z5986 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2739 113),Z7034,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3521⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5149,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u38 Z1931 38),(R Z6527 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2947 113),(R Z7166 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4743 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1310 u18 18),(R Z5488 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2326,Z6819,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z7649,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4940 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z5709,Z1470,Z1470⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6941 u44 44),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3292 127),Z7764,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,(R Z5050 u76 76),Z702,Z702⟩,⟨(R Z1762 u106 106),Z6063,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2801 u86 86),Z7078,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3559⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5190,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2006 104),Z6615,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2989,Z7354,Z2989,Z2989⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3747,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,(R (R Z5320 u86 86) u106 106),Z1046,Z1046⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6667,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z2998,Z7361,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z227 65),(R Z4750 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1322 82),Z5506,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2338,Z6827,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z7663,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z472,(R (R Z4946 u76 76) u86 86),Z472,Z472⟩,⟨(R Z1495 u94 94),Z5716,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),(R Z6966 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z7788 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z712,(R Z5074 u86 86),Z712,Z712⟩,⟨Z1786,(R Z6083 u44 44),Z1786,Z1786⟩,⟨Z2806,Z7099,Z2806,Z2806⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R Z5350 u86 86),Z1148,Z1148⟩,⟨Z2125,Z6721,Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7445,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4816,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1376,Z5540,Z1376,Z1376⟩,⟨Z2367,Z6846,Z2367,Z2367⟩,⟨Z3200,(R (R Z7692 u44 44) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z519 15),(R Z4971 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,(R Z5769 u106 106),Z1513,Z1513⟩,⟨(R u20 Z2654 20),(R Z6989 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3395,Z7839,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),(R Z5095 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6242,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2855,(R Z7124 u94 94),Z2855,Z2855⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5380 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2159 u44 44),Z6740,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3097 u44 44),(R Z7585 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4866,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1401,Z5574,Z1401,Z1401⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6878,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R Z3229 u94 94),(R Z7727 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5001 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5829,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2699 u84 84),Z7014,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3456⟩,⟨⟨(R u15 Z766 15),Z5127,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1873 38),(R Z6430 u44 44),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u88 Z2900 88),Z7149,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3654⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4096 u76 76) u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1285 u81 81),Z5423,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2241 u111 111),(R Z6788 u44 44),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3117,(R Z7626 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z406,(R Z4911 u76 76),Z406,Z406⟩,⟨Z1427,(R Z5656 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2546 49),Z6898,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z7747,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,(R Z5033 u76 76),Z683,Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6015,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R Z7057 u94 94),Z2753,Z2753⟩,Z3530⟩,⟨⟨Z960,Z5155,Z960,Z960⟩,⟨(R u38 Z1942 38),(R Z6551 u44 44),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2958 113),Z7171,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5332 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6683 u44 44),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3009,Z7395,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z238 65),Z4758,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1329 82),Z5521,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2343 u111 111),(R Z6831 u94 94),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3175,Z7677,Z3175,Z3175⟩⟩,⟨⟨Z484,(R (R Z4951 u76 76) u86 86),Z484,Z484⟩,⟨Z1501,(R Z5733 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2621 113),(R Z6971 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,Z7794,Z3317,Z3317⟩⟩,⟨⟨(R Z720 u94 94),(R Z5078 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1791,Z6099,Z1791,Z1791⟩,⟨(R u63 Z2815 63),Z7106,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3842,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1154 u24 24),(R Z5361 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6726 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z7450,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4823,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1387,Z5548,Z1387,Z1387⟩,⟨(R u112 Z2378 112),Z6855,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,(R Z7696 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R Z4977 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1517,Z5776,Z1517,Z1517⟩,⟨(R u20 Z2666 20),Z6993,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3417,(R Z7845 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),Z5104,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1849 104),Z6255,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2880 u40 40),Z7128,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5394 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2212 u44 44),Z6745,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3105,(R Z7592 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u88 Z382 88),(R Z4886 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1405 20),Z5584,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2525 113),Z6882,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R Z7731 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5007 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1618,(R Z5844 u106 106),Z1618,Z1618⟩,⟨(R u49 Z2707 49),(R Z7027 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3465⟩,⟨⟨(R u79 Z792 79),Z5136,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R Z6495 u94 94),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7159,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3677⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4733 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1291,(R Z5436 u106 106),Z1291,Z1291⟩,⟨(R u112 Z2285 112),Z6792,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,(R (R Z7638 u44 44) u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z426 1),(R Z4916 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1443 u76 76),(R Z5665 u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2569 113),Z6924,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),Z7757,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,(R (R Z5037 u76 76) u106 106),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6026,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2767 38),Z7064,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3538⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5167,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6563,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2977,(R Z7321 u94 94),Z2977,Z2977⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1084,(R Z5339 u86 86),Z1084,Z1084⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6703,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3016 u106 106),(R Z7423 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u38 Z262 38),Z4767,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1343,Z5530,Z1343,Z1343⟩,⟨(R u38 Z2353 38),(R Z6836 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3188,(R Z7681 u44 44),Z3188,Z3188⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4959 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1505,Z5745,Z1505,Z1505⟩,⟨(R u113 Z2632 113),Z6978,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R Z7811 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),(R Z5083 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,Z6131,Z1814,Z1814⟩,⟨(R u127 Z2837 127),(R Z7113 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1161 88),(R Z5370 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,Z6730,Z2144,Z2144⟩,⟨Z3068,(R Z7480 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4849,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,Z5561,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6862,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,(R Z7709 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z567,(R Z4983 u76 76),Z567,Z567⟩,⟨Z1521,Z5786,Z1521,Z1521⟩,⟨Z2684,Z6998,Z2684,Z2684⟩,⟨Z3433,Z7849,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z752 79),Z5110,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1855 104),Z6286,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7133,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z5400 u86 86) u106 106),Z1259,Z1259⟩,⟨Z2219,Z6769,Z2219,Z2219⟩,⟨Z3109,Z7596,Z3109,Z3109⟩⟩,⟨⟨(R u88 Z391 88),Z4893,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1409 20),(R Z5601 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2530 113),Z6888,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),(R Z7736 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5013 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),Z5872,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2732 113),Z7031,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5145,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R (R Z6515 u44 44) u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),(R Z7163 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3683⟩⟩,⟨⟨⟨Z194,(R Z4739 u76 76),Z194,Z194⟩,⟨Z1298,Z5470,Z1298,Z1298⟩,⟨Z2317,Z6815,Z2317,Z2317⟩,⟨(R u63 Z3127 63),Z7646,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4937 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z5671,Z1447,Z1447⟩,⟨(R u113 Z2573 113),Z6930,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),(R Z7761 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z5045 u76 76),Z695,Z695⟩,⟨(R (R Z1759 u102 102) u106 106),Z6055,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2775,(R Z7071 u94 94),Z2775,Z2775⟩,Z3543⟩,⟨⟨(R u20 Z980 20),(R Z5176 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2001 u40 40),Z6595,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2986,(R Z7344 u94 94),Z2986,Z2986⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5344 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2105,Z6716,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R (R Z7439 u44 44) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4796 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1369,(R Z5535 u106 106),Z1369,Z1369⟩,⟨(R u38 Z2357 38),Z6842,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,Z7687,Z3196,Z3196⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4965 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1509,Z5763,Z1509,Z1509⟩,⟨(R u113 Z2636 113),(R Z6983 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3355,Z7817,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z732 15),Z5088,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,Z6155,Z1821,Z1821⟩,⟨(R u127 Z2847 127),(R Z7118 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u88 Z1216 88),(R (R Z5375 u86 86) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2154,Z6736,Z2154,Z2154⟩,⟨Z3093,Z7488,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z346 79),Z4860,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,(R Z5567 u106 106),Z1397,Z1397⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6873,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨(R Z3225 u94 94),(R (R Z7723 u44 44) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4991 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2695 u84 84),Z7006,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3439⟩,⟨⟨(R u15 Z760 15),Z5115,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1862 104),Z6319,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7140 u44 44),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3647⟩⟩,⟨⟨⟨Z150,Z3883,Z150,Z150⟩,⟨Z1265,(R Z5409 u86 86),Z1265,Z1265⟩,⟨(R Z2236 u111 111),Z6783,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3113,Z7611,Z3113,Z3113⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4906 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1413,Z5616,Z1413,Z1413⟩,⟨Z2541,Z6893,Z2541,Z2541⟩,⟨(R u127 Z3253 127),(R Z7743 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5019 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u94 94),(R Z5987 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),Z7035,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3522⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5150 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u38 Z1932 38),(R Z6530 u94 94),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2952 113),Z7167,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4744 u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1311,(R Z5489 u106 106),Z1311,Z1311⟩,⟨Z2327,Z6821,Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z7650,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4941 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R Z5710 u106 106),Z1471,Z1471⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6943,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7765,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z704,(R Z5054 u76 76),Z704,Z704⟩,⟨(R (R Z1763 u102 102) u106 106),Z6067,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7079,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3560⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5191,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 Z2007 104),Z6623,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2990,Z7356,Z2990,Z2990⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26041 ok26041)
