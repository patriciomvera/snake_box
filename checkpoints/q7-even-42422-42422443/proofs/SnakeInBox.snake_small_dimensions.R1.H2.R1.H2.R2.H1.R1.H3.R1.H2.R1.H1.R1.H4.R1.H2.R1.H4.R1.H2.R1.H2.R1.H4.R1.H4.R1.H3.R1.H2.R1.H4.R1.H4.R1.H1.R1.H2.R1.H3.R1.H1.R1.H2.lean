import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s20632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138550545711171) (lf 90117) (lf 90117)) (node (lf 1400973) (lf 963856087936139292) (lf 1400973) (lf 1400973)) (node (lf 1585337444088922204) (lf 122606687322150) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3440913)) (node (node (lf 10403029131) (lf 1117010368419266646) (lf 10403029131) (lf 10403029131)) (node (lf 33539064487979) (lf 138552156323886) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196222757368004680) (lf 630578718649188360) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211591)) (node (node (lf 5838675991) (lf 109955995140112) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 918836590779252790) (lf 1646665) (lf 1646665)) (node (lf 13724936103172250681444) (lf 76973599326220) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251)) (node (node (lf 221199) (lf 837753101091291160) (lf 221199) (lf 221199)) (node (lf 123159329751240) (lf 1135030259721961536) (lf 123159329751240) (lf 123159329751240)) (node (lf 114852675792889672658419772) (lf 127550328700988) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1116999920173121560))) (node (node (node (lf 1335435) (lf 900827140340645946) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 1117004868243882012) (lf 102816619602099) (lf 102816619602099)) (node (lf 1925349) (lf 12818350140) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 1206980094371930116) (lf 83565970915344) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35738222026781) (lf 900819993112412214) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040960235) (lf 801715506637062152) (lf 16040960235) (lf 16040960235)) (lf 3277139)) (node (node (lf 10330428900450345598984) (lf 138546787516432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1663051) (lf 1008918478931623990) (lf 1663051) (lf 1663051)) (node (lf 16577880247) (lf 114360618287146) (lf 16577880247) (lf 16577880247)) (lf 89620398407696)) (node (node (lf 2214830105) (lf 9298059816646293913624) (lf 2214830105) (lf 2214830105)) (node (lf 1108007568553853078) (lf 9150593976835685220424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 114362497417284) (lf 2105583) (lf 2105583)) (lf 981891931620196380))) (node (node (node (lf 4764803079) (lf 119859854393408) (lf 4764803079) (lf 4764803079)) (node (lf 31339772698647) (lf 123157382692910) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315693637) (lf 6376095812) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 9346855575561) (lf 112160655245328) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806492703664705601592) (lf 119858847760448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676941) (lf 74772965261320) (lf 15906676941) (lf 15906676941)) (lf 3375457)) (node (node (lf 6107144219) (lf 83567179055128) (lf 6107144219) (lf 6107144219)) (node (lf 114912724082829) (lf 918844287629197370) (lf 114912724082829) (lf 114912724082829)) (node (lf 13872528070710125199416) (lf 114361155223602) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 117658683621392)) (node (node (lf 2392068) (lf 837755296490569756) (lf 2392068) (lf 2392068)) (node (lf 16711950537) (lf 9298276025712291807322) (lf 16711950537) (lf 16711950537)) (node (lf 8658067521) (lf 127550328897604) (lf 8658067521) (lf 8658067521)) (lf 117660831105070))) (node (node (node (lf 13745036271621) (lf 109964249923656) (lf 13745036271621) (lf 13745036271621)) (node (lf 1515577) (lf 113254932676654) (lf 1515577) (lf 1515577)) (node (lf 15638257863) (lf 122608835002438) (lf 15638257863) (lf 15638257863)) (lf 3178813)) (node (node (lf 1286291) (lf 12080119824) (lf 1286291) (lf 1286291)) (node (lf 1630279) (lf 138552156782716) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242088) (lf 1044909887320719368) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3178861)) (node (node (lf 1286173) (lf 981883685014552600) (lf 1286173) (lf 1286173)) (node (lf 131405666967755) (lf 117661435084864) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980598971) (lf 1044936275599589432) (lf 16980598971) (lf 16980598971)) (lf 878304192119652376)) (node (node (lf 1368201) (lf 1008905283047260188) (lf 1368201) (lf 1368201)) (node (lf 68725987057755) (lf 1044940126038065160) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 13959594076) (lf 3260675) (lf 3260675)) (lf 13087703104)))) (node (node (node (node (lf 155659) (lf 100066497396790) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 1116978477548437532) (lf 25841409253391) (lf 25841409253391)) (node (lf 1585337444088922144) (lf 93464864260138) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375385)) (node (node (lf 11476885643) (lf 1117012567442522202) (lf 11476885643) (lf 11476885643)) (node (lf 32439015923739) (lf 117655261069358) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241481) (lf 8559919828922833928200) (lf 15638241481) (lf 15638241481)) (lf 3375433)) (node (node (lf 12282175639) (lf 138546787123216) (lf 12282175639) (lf 12282175639)) (node (lf 57729259970569) (lf 927841584031465526) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 91264028999718) (lf 2023543) (lf 2023543)) (lf 3219847)) (node (node (lf 1319067) (lf 112160387104792) (lf 1319067) (lf 1319067)) (node (lf 63227757748243) (lf 927853686846767176) (lf 63227757748243) (lf 63227757748243)) (node (lf 140754468946156) (lf 1044943972181000252) (lf 140754468946156) (lf 140754468946156)) (lf 98966986522652))) (node (node (node (lf 872488965) (lf 1116994973108994106) (lf 872488965) (lf 872488965)) (node (lf 102816619585683) (lf 9150566931048665137180) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990887) (lf 127556167467068) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 10537246853) (lf 83567178874896) (lf 10537246853) (lf 10537246853)) (node (lf 1423172670715281436) (lf 1116992775226589238) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16846250187) (lf 74771354583048) (lf 16846250187) (lf 16846250187)) (lf 3424599)) (node (node (lf 101715094462601) (lf 6715317487938654404632) (lf 101715094462601) (lf 101715094462601)) (node (lf 12175328519691862294538) (lf 8265123229802647207990) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9150697582724241866934) (lf 93464662933546) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13086605328)) (node (node (lf 2214797329) (lf 1135019266484961304) (lf 2214797329) (lf 2214797329)) (node (lf 1761433) (lf 9298276015816687157320) (lf 1761433) (lf 1761433)) (node (lf 2056431) (lf 114362765885508) (lf 2056431) (lf 2056431)) (lf 12080930862))) (node (node (node (lf 11208302727) (lf 13087146048) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 100059853537326) (lf 65424633258023) (lf 65424633258023)) (node (lf 827461) (lf 129755190755396) (lf 827461) (lf 827461)) (lf 3506479)) (node (node (lf 1224996691971784712) (lf 12079972368) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1597507) (lf 138550545711168) (lf 1597507) (lf 1597507)) (node (lf 7584211051) (lf 936857583271591944) (lf 7584211051) (lf 7584211051)) (lf 3490145)) (node (node (lf 6107127819) (lf 981868287690653720) (lf 6107127819) (lf 6107127819)) (node (lf 114362968260748) (lf 1117004870257147962) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712016057) (lf 114361155338290) (lf 16712016057) (lf 16712016057)) (lf 10939662352)) (node (node (lf 19596607492) (lf 927827290380156956) (lf 19596607492) (lf 19596607492)) (node (lf 1794139) (lf 1135043453861691504) (lf 1794139) (lf 1794139)) (node (lf 8657969249) (lf 127551134302276) (lf 8657969249) (lf 8657969249)) (lf 123158389325870))) (node (node (node (lf 9740205143286557491204) (lf 117661435977814) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524816023577) (lf 136347495432238) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781959) (lf 14966980700) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 1286297) (lf 119858847760400) (lf 1286297) (lf 1286297)) (node (lf 98530627489893313900199942) (lf 117659824685142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657395039200706664) (lf 114358605021196) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3375473)) (node (node (lf 51131384569869) (lf 1135006072345427992) (lf 51131384569869) (lf 51131384569869)) (node (lf 8781650092566125297862) (lf 138552156323904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250171) (lf 8560199078488010473528) (lf 16846250171) (lf 16846250171)) (lf 900827138058944536)) (node (node (lf 1908921) (lf 819740898383806492) (lf 1908921) (lf 1908921)) (node (lf 1567320846489067610) (lf 76972189843468) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3350935) (lf 117659825102934)))) (node (node (node (node (lf 1204357) (lf 981891933365026870) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 8265042150715703230492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 843877) (lf 122607492431922) (lf 843877) (lf 843877)) (lf 3522841)) (node (node (lf 1155085) (lf 1117015865977405536) (lf 1155085) (lf 1155085)) (node (lf 102816351084699) (lf 123152819290158) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255283307) (lf 747672312719130632) (lf 8255283307) (lf 8255283307)) (lf 3260747)) (node (node (lf 14429642887) (lf 117661435084816) (lf 14429642887) (lf 14429642887)) (node (lf 14027399367) (lf 100063074844726) (lf 14027399367) (lf 14027399367)) (node (lf 7986896983) (lf 1044926379994939430) (lf 7986896983) (lf 7986896983)) (lf 3359103)) (node (node (lf 1826977) (lf 1008889885857677336) (lf 1826977) (lf 1826977)) (node (lf 1761367) (lf 1135019269706186824) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 13959397436) (lf 1056879) (lf 1056879)) (lf 89620667170844))) (node (node (node (lf 4630618117) (lf 109964249595968) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 1116978477548830748) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990851) (lf 111063492804676) (lf 1990851) (lf 1990851)) (lf 3211559)) (node (node (lf 3154255887) (lf 1008889885857349648) (lf 3154255887) (lf 3154255887)) (node (lf 1564735) (lf 1008908583192756282) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 74772965195784) (lf 68727060930661) (lf 68727060930661)) (lf 3359067)) (node (node (lf 1253513) (lf 918820096091324440) (lf 1253513) (lf 1253513)) (node (lf 113813212455051) (lf 1135007169977909302) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528440295481) (lf 891806190211219498) (lf 66528440295481) (lf 66528440295481)) (lf 107214597963792)) (node (node (lf 6509830161) (lf 9298140881439586730008) (lf 6509830161) (lf 6509830161)) (node (lf 14430052505) (lf 136353133035632) (lf 14430052505) (lf 14430052505)) (node (lf 2023615) (lf 13959315524) (lf 2023615) (lf 2023615)) (lf 102265520603182))) (node (node (node (lf 11208417415) (lf 138551552344128) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 102258876825646) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449944167) (lf 7785406532) (lf 7449944167) (lf 7449944167)) (lf 3277107)) (node (node (lf 5570453523) (lf 13690585104) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 1008916279774150728) (lf 680003) (lf 680003)) (node (lf 7449960527) (lf 936859782294880264) (lf 7449960527) (lf 7449960527)) (lf 3195235)) (node (node (lf 10537361547) (lf 1134990677302951960) (lf 10537361547) (lf 10537361547)) (node (lf 129756332400780) (lf 9298276008120105762874) (lf 129756332400780) (lf 129756332400780)) (node (lf 8389615723) (lf 1044936275599523896) (lf 8389615723) (lf 8389615723)) (lf 138549404860432)) (node (node (lf 1324114368627269638) (lf 1134992876326207516) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 67626072694811) (lf 1004379691844468744) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050849) (lf 1044949476047650886) (lf 17249050849) (lf 17249050849)) (lf 138549404860462))) (node (node (node (lf 1138699) (lf 963883583041880142) (lf 1138699) (lf 1138699)) (node (lf 101717107974297) (lf 963880277192015918) (lf 101717107974297) (lf 101717107974297)) (node (lf 1908841) (lf 129749620613202) (lf 1908841) (lf 1908841)) (lf 3522881)) (node (node (lf 1286277) (lf 138550545711120) (lf 1286277) (lf 1286277)) (node (lf 113812943986823) (lf 1135026964945403994) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986896947) (lf 76971317428236) (lf 7986896947) (lf 7986896947)) (lf 3506545)) (node (node (lf 85837127663781805736280076) (lf 918834389742698520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8781650092016033906830) (lf 981902372551442496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727732084845) (lf 101162855137336) (lf 68727732084845) (lf 68727732084845)) (lf 963859940656201752)) (node (node (lf 32438747488267) (lf 918836589034422300) (lf 32438747488267) (lf 32438747488267)) (node (lf 778331) (lf 114358605307916) (lf 778331) (lf 778331)) (lf 3293449) (lf 123157382692931)))) (node (node (node (node (lf 1204359) (lf 1116999922186387510) (lf 1204359) (lf 1204359)) (node (lf 63225878437907) (lf 963882480913006620) (lf 63225878437907) (lf 63225878437907)) (node (lf 942183) (lf 891817741928415288) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 9887580933094851559428) (lf 138549404860528) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1126004372998078634) (lf 138546787516462) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449960491) (lf 936842190108573704) (lf 7449960491) (lf 7449960491)) (lf 3440975)) (node (node (lf 31338296188937) (lf 138552156323856) (lf 31338296188937) (lf 31338296188937)) (node (lf 14027399305) (lf 8265042165009354391606) (lf 14027399305) (lf 14027399305)) (node (lf 16712130803) (lf 828755794488393770) (lf 16712130803) (lf 16712130803)) (lf 3506559)) (node (node (lf 1826971) (lf 918844285347495960) (lf 1826971) (lf 1826971)) (node (lf 12618104422856248672278) (lf 8265123239698251857992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 909407) (lf 127550328815676) (lf 909407) (lf 909407)) (lf 112160655564828))) (node (node (node (lf 1155205) (lf 113262784528448) (lf 1155205) (lf 1155205)) (node (lf 12416622771) (lf 102266661453870) (lf 12416622771) (lf 12416622771)) (node (lf 7852597349) (lf 14966980676) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 5301985295) (lf 85764994203664) (lf 5301985295) (lf 5301985295)) (node (lf 516143) (lf 109963242963008) (lf 516143) (lf 516143)) (node (lf 1639378441600868452) (lf 891787497708224520) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277149)) (node (node (lf 1269787) (lf 9297861658262689251352) (lf 1269787) (lf 1269787)) (node (lf 8634004080183119200394) (lf 927843783054721082) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872528070710259515496) (lf 828760191998033970) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13086752784)) (node (node (lf 123156108116120) (lf 1134990677303492632) (lf 123156108116120) (lf 123156108116120)) (node (lf 1843353) (lf 8265123242996786741326) (lf 1843353) (lf 1843353)) (node (lf 2105473) (lf 13959594052) (lf 2105473) (lf 2105473)) (lf 109964249595950))) (node (node (node (lf 1122313) (lf 981894683016511560) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 1116994970222805038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986798631) (lf 122608834805830) (lf 7986798631) (lf 7986798631)) (lf 3178809)) (node (node (lf 12013723795) (lf 136347495284752) (lf 12013723795) (lf 12013723795)) (node (lf 1459205866317692932) (lf 119860459110490) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407344877774) (lf 1044949471886901256) (lf 131407344877774) (lf 131407344877774)) (lf 3178857)) (node (node (lf 12550627467) (lf 900818891721736216) (lf 12550627467) (lf 12550627467)) (node (lf 61028197523471) (lf 1008916274136809536) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255135803) (lf 909828284765208632) (lf 8255135803) (lf 8255135803)) (lf 107212584632344)) (node (node (lf 15503515783) (lf 112162266906652) (lf 15503515783) (lf 15503515783)) (node (lf 137453853434058) (lf 891817738707189768) (lf 137453853434058) (lf 137453853434058)) (node (lf 3187075) (lf 1044943972986585158) (lf 3187075) (lf 3187075)) (lf 102266662314042))) (node (node (node (lf 5033271307) (lf 981902379597906006) (lf 5033271307) (lf 5033271307)) (node (lf 16711622837) (lf 1135017065582231598) (lf 16711622837) (lf 16711622837)) (node (lf 66528037642341) (lf 127551134302303) (lf 66528037642341) (lf 66528037642341)) (lf 3260741)) (node (node (lf 1237015) (lf 112162668757008) (lf 1237015) (lf 1237015)) (node (lf 7896134315035445444742) (lf 136351522422896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315699) (lf 76973599129612) (lf 16846315699) (lf 16846315699)) (lf 3342709)) (node (node (lf 270363) (lf 819738702581776408) (lf 270363) (lf 270363)) (node (lf 123709085556937) (lf 1117012562409111616) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329366109) (lf 111055641018428) (lf 68727329366109) (lf 68727329366109)) (lf 1008913529116033048)) (node (node (lf 1342130966965346314) (lf 9150422815860589019164) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1827035) (lf 76973599350796) (lf 1827035) (lf 1827035)) (lf 3244301) (lf 136351522775160))))) (node (node (node (node (node (lf 155653) (lf 138551552802940) (lf 155653) (lf 155653)) (node (lf 1941675) (lf 981870486714056732) (lf 1941675) (lf 1941675)) (node (lf 1585320401457348640) (lf 122606687518758) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457297)) (node (node (lf 11476770955) (lf 1135024766928781398) (lf 11476770955) (lf 11476770955)) (node (lf 33539064422427) (lf 963883575726948398) (lf 33539064422427) (lf 33539064422427)) (node (lf 16712016103) (lf 630578719186059272) (lf 16712016103) (lf 16712016103)) (lf 3260743)) (node (node (lf 3691175955) (lf 13690732560) (lf 3691175955) (lf 3691175955)) (node (lf 57729259987013) (lf 9150422830154240180278) (lf 57729259987013) (lf 57729259987013)) (node (lf 1675405039932162148) (lf 1044912087149379596) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3506553)) (node (node (lf 778267) (lf 9150422813661565763608) (lf 778267) (lf 778267)) (node (lf 123159329734856) (lf 136347495825472) (lf 123159329734856) (lf 123159329734856)) (node (lf 114852675792889672121417788) (lf 129749620391996) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1135014318682636312))) (node (node (node (lf 1597579) (lf 112162669617210) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 1135019266753396764) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990885) (lf 6375899196) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 10537246859) (lf 98966247243792) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311931) (lf 112162401321014) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846266603) (lf 828737102790721544) (lf 16846266603) (lf 16846266603)) (lf 3293523)) (node (node (lf 1261038684137005064) (lf 1135043453861691408) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12175328519692063694914) (lf 1117004869988712502) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781975) (lf 891806189405896746) (lf 16577781975) (lf 16577781975)) (lf 83567380201488)) (node (node (lf 2214830097) (lf 1008918476918358040) (lf 2214830097) (lf 2214830097)) (node (lf 1843415) (lf 9298167929425630068808) (lf 1843415) (lf 1843415)) (node (lf 2105567) (lf 108857154650180) (lf 2105567) (lf 2105567)) (lf 1008913529384468508))) (node (node (node (lf 4765048839) (lf 123156241842240) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 12080513070) (lf 65424767508519) (lf 65424767508519)) (node (lf 893029) (lf 14966030404) (lf 893029) (lf 893029)) (lf 3408175)) (node (node (lf 18143082815497) (lf 981870486713761808) (lf 18143082815497) (lf 18143082815497)) (node (lf 96718788228421268288241696) (lf 123157382692928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484301) (lf 1062924286098440200) (lf 16980484301) (lf 16980484301)) (lf 3408225)) (node (node (lf 3959644179) (lf 900803493190025240) (lf 3959644179) (lf 3959644179)) (node (lf 130305886871693) (lf 9298059835337991585850) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130793) (lf 97862709444658) (lf 16712130793) (lf 16712130793)) (lf 117660831105040)) (node (node (lf 2392164) (lf 85766202310684) (lf 2392164) (lf 2392164)) (node (lf 15101141145) (lf 1117015860944175200) (lf 15101141145) (lf 15101141145)) (node (lf 8658034801) (lf 129749620588612) (lf 8658034801) (lf 8658034801)) (lf 119857706909742))) (node (node (node (lf 40133852209157) (lf 1117002671837872200) (lf 40133852209157) (lf 40133852209157)) (node (lf 35737953558553) (lf 117653516058670) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638257831) (lf 122609103241290) (lf 15638257831) (lf 15638257831)) (lf 3277117)) (node (node (lf 1482899) (lf 109963242962960) (lf 1482899) (lf 1482899)) (node (lf 47834058006599) (lf 113261778174030) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657386792662171752) (lf 1044909888126124040) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244397)) (node (node (lf 33537051025421) (lf 1008905282778824728) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912858300559) (lf 123158993305664) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315739) (lf 1062950674377506872) (lf 16846315739) (lf 16846315739)) (lf 89620398735384)) (node (node (lf 1908903) (lf 98966516400156) (lf 1908903) (lf 1908903)) (node (lf 53332555816989) (lf 74774576095240) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 127557308416104) (lf 3285391) (lf 3285391)) (lf 109963242963011)))) (node (node (node (node (lf 9518817189505810874372) (lf 107214598045750) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 61026049810471) (lf 1134992876326354972) (lf 61026049810471) (lf 61026049810471)) (node (lf 17248821457) (lf 114360618573866) (lf 17248821457) (lf 17248821457)) (lf 3424537)) (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 67623924883483) (lf 1008926169741606958) (lf 67623924883483) (lf 67623924883483)) (node (lf 16712016073) (lf 630578722407284744) (lf 16712016073) (lf 16712016073)) (lf 3457353)) (node (node (lf 12282159251) (lf 112163608395792) (lf 12282159251) (lf 12282159251)) (node (lf 1477237857281687620) (lf 963870381587300406) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8121147507) (lf 891803990382575654) (lf 8121147507) (lf 8121147507)) (lf 3391869)) (node (node (lf 1319063) (lf 927825091357048856) (lf 1319063) (lf 1319063)) (node (lf 12470512453668972421186) (lf 1008918480139583560) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980590828) (lf 108859436351548) (lf 16980590828) (lf 16980590828)) (lf 98966516031516))) (node (node (node (lf 73733) (lf 1116999922454822970) (lf 73733) (lf 73733)) (node (lf 133603213631667) (lf 1008892085954936860) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892547) (lf 14966227004) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 13758603405) (lf 112160386777104) (lf 13758603405) (lf 13758603405)) (node (lf 1423205656265465914) (lf 102266661503034) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15772246187) (lf 891787497708158984) (lf 15772246187) (lf 15772246187)) (lf 3473751)) (node (node (lf 10268893321) (lf 6862891440528599253016) (lf 10268893321) (lf 10268893321)) (node (lf 99740291233317385788735498) (lf 9150566945342316298294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 1044928579018194986) (lf 2039929) (lf 2039929)) (lf 12080930832)) (node (node (lf 4362346521) (lf 9150512885654113337368) (lf 4362346521) (lf 4362346521)) (node (lf 15101255881) (lf 1135026966556016730) (lf 15101255881) (lf 15101255881)) (node (lf 2056383) (lf 111056849027140) (lf 2056383) (lf 2056383)) (lf 13087703086))) (node (node (node (lf 13355786375) (lf 136350381572160) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 100063074762798) (lf 65424633159703) (lf 65424633159703)) (node (lf 15906709733) (lf 129749620613188) (lf 15906709733) (lf 15906709733)) (lf 3522863)) (node (node (lf 1224996691971768328) (lf 102258474074128) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 565315) (lf 112163609280584) (lf 565315) (lf 565315)) (node (lf 7584211047) (lf 891787498513547272) (lf 7584211047) (lf 7584211047)) (lf 3514795)) (node (node (lf 6107389979) (lf 1008889885857529880) (lf 6107389979) (lf 6107389979)) (node (lf 1062963875027697804) (lf 1135019268766662714) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153058410315186360) (lf 101159633649720) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 13087146000)) (node (node (lf 1368103) (lf 981870486713909276) (lf 1368103) (lf 1368103)) (node (lf 51133398278219) (lf 14965833791) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 129750157590596) (lf 8657969217) (lf 8657969217)) (lf 10939662382))) (node (node (node (lf 13490004103) (lf 123158993854560) (lf 13490004103) (lf 13490004103)) (node (lf 1405189058732695606) (lf 138546787123246) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16577781927) (lf 129756331606111) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 12147957893) (lf 123157382692880) (lf 12147957893) (lf 12147957893)) (node (lf 98531217785703672605851654) (lf 1135024765922148438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990771) (lf 1044912086343712780) (lf 1990771) (lf 1990771)) (lf 3441009)) (node (node (lf 10478020867438799962124) (lf 6863008534118911098904) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8191291231262545068174) (lf 1008919572671742016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846119099) (lf 114361558073400) (lf 16846119099) (lf 16846119099)) (lf 112161126023192)) (node (node (lf 1908873) (lf 918834390011133980) (lf 1908873) (lf 1908873)) (node (lf 12839492374438441861148) (lf 122604942295052) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178761) (lf 117660831875158)))) (node (node (node (node (lf 1335429) (lf 1008913531129298998) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 900805694897848348) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 876645) (lf 101161445589048) (lf 876645) (lf 876645)) (lf 3244315)) (node (node (lf 15944059559947) (lf 1135030264486920288) (lf 15944059559947) (lf 15944059559947)) (node (lf 138001260109995) (lf 1117015860944044078) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742795) (lf 765686707470549000) (lf 7315742795) (lf 7315742795)) (lf 3293515)) (node (node (lf 14429905047) (lf 119860458373136) (lf 14429905047) (lf 14429905047)) (node (lf 15638012103) (lf 1116992771199598646) (lf 15638012103) (lf 15638012103)) (node (lf 7986896951) (lf 91267250290726) (lf 7986896951) (lf 7986896951)) (lf 3383707)) (node (node (lf 1269911) (lf 83570400428056) (lf 1269911) (lf 1269911)) (node (lf 65426781003847) (lf 7896134315027861192776) (lf 65426781003847) (lf 65426781003847)) (node (lf 1007735) (lf 127557308317756) (lf 1007735) (lf 1007735)) (lf 107212853215260))) (node (node (node (lf 565253) (lf 13691543616) (lf 565253) (lf 565253)) (node (lf 8929043885775664726162) (lf 1134992876326748188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990819) (lf 111057050353732) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 5301739535) (lf 83570400100368) (lf 5301739535) (lf 5301739535)) (node (lf 532543) (lf 102266661896250) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 1044909887320457224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835)) (node (node (lf 1515673) (lf 8043483061248158040088) (lf 1515673) (lf 1515673)) (node (lf 120410282221707) (lf 9298276005921082507318) (lf 120410282221707) (lf 120410282221707)) (node (lf 70926621122665) (lf 8560181056392919564330) (lf 70926621122665) (lf 70926621122665)) (lf 102265520603152)) (node (node (lf 6510092321) (lf 9150593950447406153752) (lf 6510092321) (lf 6510092321)) (node (lf 16711868569) (lf 138552156323952) (lf 16711868569) (lf 16711868569)) (node (lf 1958111) (lf 13959397444) (lf 1958111) (lf 1958111)) (lf 107214866432046))) (node (node (node (lf 13355901063) (lf 112163609403464) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 900822184887795758) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986815079) (lf 14966227012) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 1237139) (lf 117653515911184) (lf 1237139) (lf 1237139)) (node (lf 1630403) (lf 109963243290696) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 909801897694150664) (lf 7449731119) (lf 7449731119)) (lf 3228003)) (node (node (lf 12550643867) (lf 819754098428919832) (lf 12550643867) (lf 12550643867)) (node (lf 1695823) (lf 112163608395840) (lf 1695823) (lf 1695823)) (node (lf 8389615707) (lf 1062950674377441336) (lf 8389615707) (lf 8389615707)) (lf 138551552344080)) (node (node (lf 1324114369164140550) (lf 837768497206870044) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 104576584825608357357961242) (lf 105012487749640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018081) (lf 114362497794118) (lf 17249018081) (lf 17249018081)) (lf 138551552344110))) (node (node (node (lf 1006739467) (lf 1008919579315667022) (lf 1006739467) (lf 1006739467)) (node (lf 12416639129) (lf 981894675969933358) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642343) (lf 127550328922204) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 1482909) (lf 100059853537296) (lf 1482909) (lf 1482909)) (node (lf 127008023109831) (lf 123157382824032) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332435) (lf 76971988516876) (lf 8255332435) (lf 8255332435)) (lf 3539313)) (node (node (lf 10537361549) (lf 7600878297068635340824) (lf 10537361549) (lf 10537361549)) (node (lf 114912858317001) (lf 1008923970718318656) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727732084829) (lf 8707908139066776682552) (lf 68727732084829) (lf 68727732084829)) (lf 963877532842246168)) (node (node (lf 58827831894059) (lf 7896044218846057807900) (lf 58827831894059) (lf 58827831894059)) (node (lf 778327) (lf 76972190040076) (lf 778327) (lf 778327)) (lf 3326217) (lf 123158390014048)))) (node (node (node (node (lf 1335431) (lf 1135014320695902262) (lf 1335431) (lf 1335431)) (node (lf 1378133375436873746) (lf 981896879422521372) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 942187) (lf 122607895281720) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 1206973497100812292) (lf 138551552344176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1126004372998078618) (lf 1135043453861691438) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255266891) (lf 765686709618032648) (lf 8255266891) (lf 8255266891)) (lf 3457359)) (node (node (lf 1261025489527685128) (lf 1008926169741606928) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 128107132035209) (lf 9150485880549023481910) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712130791) (lf 8560118005998136262698) (lf 16712130791) (lf 16712130791)) (lf 3539327)) (node (node (lf 1237135) (lf 8265042148516679974936) (lf 1237135) (lf 1237135)) (node (lf 12618104422856248573974) (lf 981894677446475848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 115457138689183988937637950) (lf 127550328897596) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 112163273539612))) (node (node (node (lf 1105927) (lf 117658683621440) (lf 1105927) (lf 1105927)) (node (lf 12349513906) (lf 12080119854) (lf 12349513906) (lf 12349513906)) (node (lf 7047258181) (lf 12818464836) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 13892706443) (lf 98966515712016) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 13691682880) (lf 1564859) (lf 1564859)) (node (lf 16980484331) (lf 909801896486141960) (lf 16980484331) (lf 16980484331)) (lf 3293533)) (node (node (lf 1946378259) (lf 98966247424024) (lf 1946378259) (lf 1946378259)) (node (lf 8634058123378647646346) (lf 1008908577555349562) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872528070710259515448) (lf 828760192534904882) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 109964249595920)) (node (node (lf 1368227) (lf 9298275989428408090648) (lf 1368227) (lf 1368227)) (node (lf 2040009) (lf 1008926170815397978) (lf 2040009) (lf 2040009)) (node (lf 8658067577) (lf 6174687300) (lf 8658067577) (lf 8658067577)) (lf 13691543598))) (node (node (node (lf 13745036271623) (lf 1008916280780783688) (lf 13745036271623) (lf 13745036271623)) (node (lf 9076653869361651925142) (lf 1135009369000722478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 1044943978019749958) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 12013756563) (lf 138546786975760) (lf 12013756563) (lf 12013756563)) (node (lf 11953940559313576148996) (lf 123158993993824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856946281) (lf 114358337044488) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 14698111115) (lf 112162266873880) (lf 14698111115) (lf 14698111115)) (node (lf 12322920488879339945998) (lf 109958679560256) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599027) (lf 114361557876792) (lf 16980599027) (lf 16980599027)) (lf 98966986489880)) (node (node (lf 127005875298439) (lf 927840489754443804) (lf 127005875298439) (lf 127005875298439)) (node (lf 122060489179290) (lf 122609506254856) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195139) (lf 1044949476316086346) (lf 3195139) (lf 3195139)) (lf 102266661527610))) (node (node (node (lf 2885902347) (lf 1008923977362178134) (lf 2885902347) (lf 2885902347)) (node (lf 16711622809) (lf 119860458373166) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227529) (lf 127558315049064) (lf 62129454227529) (lf 62129454227529)) (lf 3293509)) (node (node (lf 1677910035) (lf 1008908577555300368) (lf 1677910035) (lf 1677910035)) (node (lf 8486430125394151096454) (lf 138550545711216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 137455464243378) (lf 8560181039900245147660) (lf 137455464243378) (lf 137455464243378)) (lf 3252619)) (node (node (lf 270359) (lf 9297978751853001097240) (lf 270359) (lf 270359)) (node (lf 1008921229322191048) (lf 1135026961187029056) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329366077) (lf 13959200828) (lf 68727329366077) (lf 68727329366077)) (lf 89620399128600)) (node (node (lf 12550758539) (lf 900805692213428252) (lf 12550758539) (lf 12550758539)) (node (lf 1827031) (lf 91265840939046) (lf 1827031) (lf 1827031)) (lf 3293453) (lf 136351522422851))))) (node (node (node (node (node (lf 90119) (lf 837769597188259894) (lf 90119) (lf 90119)) (node (lf 1941645) (lf 1008892084880932892) (lf 1941645) (lf 1941645)) (node (lf 12987084341976450695200) (lf 93464864194602) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490065)) (node (node (lf 13624254603) (lf 1008926176385433690) (lf 13624254603) (lf 13624254603)) (node (lf 67624059232299) (lf 1008919572671741998) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257865) (lf 7305541231908302716936) (lf 15638257865) (lf 15638257865)) (lf 3293511)) (node (node (lf 5838659603) (lf 123151745286160) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 900819985864589366) (lf 40136939708425) (lf 40136939708425)) (node (lf 1675407238955417700) (lf 765703200681836582) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3539321)) (node (node (lf 188431) (lf 9297996766251510611992) (lf 188431) (lf 188431)) (node (lf 63228026216531) (lf 138546787516480) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754468946156) (lf 7785185340) (lf 140754468946156) (lf 140754468946156)) (lf 89620667023388))) (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 102816485367955) (lf 9298122869240100470812) (lf 102816485367955) (lf 102816485367955)) (node (lf 1876163) (lf 14965833788) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 112710479093899) (lf 819738698689216528) (lf 112710479093899) (lf 112710479093899)) (node (lf 68723570860061) (lf 1008906384169500726) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726091) (lf 7305739390291907379208) (lf 15906726091) (lf 15906726091)) (lf 3342675)) (node (node (lf 10268893321) (lf 702645107840745496) (lf 10268893321) (lf 10268893321)) (node (lf 12175256455500754599946) (lf 1135019268498227254) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781943) (lf 909820588183814186) (lf 16577781943) (lf 16577781943)) (lf 107212584452112)) (node (node (lf 4362346525) (lf 112160387498008) (lf 4362346525) (lf 4362346525)) (node (lf 1761481) (lf 1117002666804641864) (lf 1761481) (lf 1761481)) (node (lf 2105535) (lf 108857825738820) (lf 2105535) (lf 2105535)) (lf 1116999920441557020))) (node (node (node (lf 9597689991) (lf 123158389325888) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508503) (lf 136351522422830) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852564549) (lf 127556167467076) (lf 7852564549) (lf 7852564549)) (lf 3440943)) (node (node (lf 1224988445433233416) (lf 1008892084880637968) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11806492703664705601568) (lf 12080513088) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135037413930598604) (lf 74774575874056) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3440993)) (node (node (lf 6107127827) (lf 112160386957336) (lf 6107127827) (lf 6107127827)) (node (lf 130306155323533) (lf 1008918479200059450) (lf 130306155323533) (lf 130306155323533)) (node (lf 17249018089) (lf 1062947375842623538) (lf 17249018089) (lf 17249018089)) (lf 119859854393360)) (node (node (lf 19596607492) (lf 900805692213280796) (lf 19596607492) (lf 19596607492)) (node (lf 16711950489) (lf 1135030259722092640) (lf 16711950489) (lf 16711950489)) (node (lf 8658034785) (lf 7785381956) (lf 8658034785) (lf 8658034785)) (lf 119859854393390))) (node (node (node (lf 40133852274697) (lf 1135017065582231619) (lf 40133852274697) (lf 40133852274697)) (node (lf 66524816023607) (lf 123151745286190) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911047) (lf 111058459811914) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 10537345157) (lf 13691682832) (lf 10537345157) (lf 10537345157)) (node (lf 56630687899719) (lf 1117005969366122574) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657395039200723052) (lf 828739301813977100) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342701)) (node (node (lf 33537319477261) (lf 98966247964696) (lf 33537319477261) (lf 33537319477261)) (node (lf 131405666967751) (lf 13691125824) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315707) (lf 101162854940728) (lf 16846315707) (lf 16846315707)) (lf 83567380529176)) (node (node (lf 12416508041) (lf 1116991674104348700) (lf 12416508041) (lf 12416508041)) (node (lf 68725718605853) (lf 76972189777932) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 129756331671660) (lf 3293443) (lf 3293443)) (lf 109964250480712)))) (node (node (node (node (lf 1106053) (lf 900827140072210486) (lf 1106053) (lf 1106053)) (node (lf 11142112669538808283150) (lf 918844285615931420) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101206689) (lf 97862910705714) (lf 15101206689) (lf 15101206689)) (lf 3473689)) (node (node (lf 13624500363) (lf 123156241973344) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665754) (lf 1117012562409111598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117020816129425608) (lf 747672309497905160) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490121)) (node (node (lf 14429642899) (lf 109958679560208) (lf 14429642899) (lf 14429642899)) (node (lf 1477237857281687560) (lf 981884780365217846) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8121147479) (lf 114360349917222) (lf 8121147479) (lf 8121147479)) (lf 3416479)) (node (node (lf 1319055) (lf 963853888912883736) (lf 1319055) (lf 1319055)) (node (lf 12470512451469747699730) (lf 112163608723528) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17181941996) (lf 1044946171204288572) (lf 17181941996) (lf 17181941996)) (lf 107214464581660))) (node (node (node (lf 4630585349) (lf 1135014320964337722) (lf 4630585349) (lf 4630585349)) (node (lf 133602945163411) (lf 9150593952646429409308) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990891) (lf 108864469516356) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 918820095354028164) (lf 927825091356721168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1423205656064114716) (lf 900822192135667770) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1941613) (lf 114358336585736) (lf 1941613) (lf 1941613)) (lf 3490135)) (node (node (lf 10805780617) (lf 702645109048705048) (lf 10805780617) (lf 10805780617)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528440393833) (lf 1062942977796112426) (lf 66528440393833) (lf 66528440393833)) (lf 13087703056)) (node (node (lf 6509830169) (lf 8265123213309972791320) (lf 6509830169) (lf 6509830169)) (node (lf 16711950551) (lf 123158993436768) (lf 16711950551) (lf 16711950551)) (node (lf 2023663) (lf 1062960569982206020) (lf 2023663) (lf 2023663)) (lf 100066497314862))) (node (node (node (lf 11208351879) (lf 136352529055808) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 1116992771199516718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15839592677) (lf 129757338239044) (lf 15839592677) (lf 15839592677)) (lf 3162419)) (node (node (lf 3422773267) (lf 4295344144) (lf 3422773267) (lf 3422773267)) (node (lf 581699) (lf 927851486481334344) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 891787499184635912) (lf 7584211023) (lf 7584211023)) (lf 3539297)) (node (node (lf 85232590957988797898440714) (lf 83570400280600) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1062963875027697804) (lf 9298167921729048674362) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056315) (lf 114361557811256) (lf 2056315) (lf 2056315)) (lf 136350381572112)) (node (node (lf 30239724199943) (lf 1008892084880785436) (lf 30239724199943) (lf 30239724199943)) (node (lf 67626206978123) (lf 12818571332) (lf 67626206978123) (lf 67626206978123)) (node (lf 8657838145) (lf 8560199086184591867974) (lf 8657838145) (lf 8657838145)) (lf 136350381572142))) (node (node (node (lf 13490004101) (lf 13691543664) (lf 13490004101) (lf 13490004101)) (node (lf 1405189058262908952) (lf 112163608395822) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15503777959) (lf 13959594079) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 1253509) (lf 12080513040) (lf 1253509) (lf 1253509)) (node (lf 98531217821732469624815622) (lf 1008926175378800730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679251) (lf 891789696731480076) (lf 7852679251) (lf 7852679251)) (lf 3457393)) (node (node (lf 10478164982626875817996) (lf 819738699360550936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8781650092566125297806) (lf 1117005965339246656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298289549712696230074) (lf 114361558270008) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 112163273506840)) (node (node (lf 127555698213000) (lf 9150404801462079504412) (lf 127555698213000) (lf 127555698213000)) (node (lf 1826911) (lf 891789698409218060) (lf 1826911) (lf 1826911)) (lf 3211529) (lf 119859855130714)))) (node (node (node (node (lf 1597573) (lf 100066497790006) (lf 1597573) (lf 1597573)) (node (lf 91277957943849737030778894) (lf 9150485866255372320796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 942181) (lf 105015709040696) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 15944059559941) (lf 136350381572208) (lf 15944059559941) (lf 15944059559941)) (node (lf 138001260109979) (lf 1135030259721961518) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315742763) (lf 765686708007419912) (lf 7315742763) (lf 7315742763)) (lf 3342667)) (node (node (lf 1253401) (lf 13691125776) (lf 1253401) (lf 1253401)) (node (lf 13490512009) (lf 1135007169977516086) (lf 13490512009) (lf 13490512009)) (node (lf 7986798679) (lf 891803991187963942) (lf 7986798679) (lf 7986798679)) (lf 3441023)) (node (node (lf 1269903) (lf 1116976278525181976) (lf 1269903) (lf 1269903)) (node (lf 47834326425623) (lf 963880278936961096) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007727) (lf 129756331606076) (lf 1007727) (lf 1007727)) (lf 900827138327379996))) (node (node (node (lf 9463472261) (lf 13690757184) (lf 9463472261) (lf 9463472261)) (node (lf 8929061900174174208146) (lf 9298275991627431346204) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929278100447367282850) (lf 122609103093828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 3154239499) (lf 1116976278524854288) (lf 3154239499) (lf 3154239499)) (node (lf 516155) (lf 1116994974249844794) (lf 516155) (lf 516155)) (node (lf 1639378441600868458) (lf 1062924286098374664) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3490139)) (node (node (lf 101715631349897) (lf 8264843990133075312664) (lf 101715631349897) (lf 101715631349897)) (node (lf 120410416439435) (lf 900822184887844922) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926621122617) (lf 891806192492920874) (lf 70926621122617) (lf 70926621122617)) (lf 107214866432016)) (node (node (lf 10805813401) (lf 9298167903037351002136) (lf 10805813401) (lf 10805813401)) (node (lf 1843401) (lf 1135043459230433400) (lf 1843401) (lf 1843401)) (node (lf 1958079) (lf 127557308317764) (lf 1958079) (lf 1958079)) (lf 10939269166))) (node (node (node (lf 13356032135) (lf 927851487487967304) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 112162668757038) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 122609506762822) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 1269907) (lf 123151745138704) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 1117002670831239240) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 8560199052099731406856) (lf 16040943823) (lf 16040943823)) (lf 3309923)) (node (node (lf 14698127515) (lf 837768496938434584) (lf 14698127515) (lf 14698127515)) (node (lf 61028197556295) (lf 963880277192015936) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615675) (lf 101162854875192) (lf 8389615675) (lf 8389615675)) (lf 878287699444989976)) (node (node (lf 12282290311) (lf 98966516006940) (lf 12282290311) (lf 12282290311)) (node (lf 104576584825608357357895706) (lf 105012487815176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304157634784) (lf 1044943972181098566) (lf 141304157634784) (lf 141304157634784)) (lf 100067639058486))) (node (node (node (lf 1812045835) (lf 1117005970372755534) (lf 1812045835) (lf 1812045835)) (node (lf 16711622839) (lf 1008916274136809518) (lf 16711622839) (lf 16711622839)) (node (lf 62129454243913) (lf 14966227036) (lf 62129454243913) (lf 62129454243913)) (lf 3178821)) (node (node (lf 1482885) (lf 1116992771199516688) (lf 1482885) (lf 1482885)) (node (lf 118211393151111) (lf 1117015864970772576) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 1044912086343778316) (lf 7718199347) (lf 7718199347)) (lf 3195253)) (node (node (lf 10805813389) (lf 8043600154838469885976) (lf 10805813389) (lf 10805813389)) (node (lf 123709085573325) (lf 1117010363385823296) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926889558109) (lf 1062950674914705464) (lf 70926889558109) (lf 70926889558109)) (lf 981891931351760920)) (node (node (lf 1342104577880973322) (lf 8264979100320919928860) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 778319) (lf 1044912086343999500) (lf 778319) (lf 778319)) (lf 3178765) (lf 12080930928)))) (node (node (node (node (lf 1597575) (lf 102265520652346) (lf 1597575) (lf 1597575)) (node (lf 1378164162030911539) (lf 1008918477186793500) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 13060808272824844976194) (lf 1044940129259290680) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3473695)) (node (node (lf 1206980094371930122) (lf 1135043458626453624) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1126004372998013082) (lf 837769598329110582) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8255266859) (lf 8560054936911655288840) (lf 8255266859) (lf 8255266859)) (lf 3490127)) (node (node (lf 1261038684137005078) (lf 1135026961187029008) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 15638012041) (lf 9298059833138968330294) (lf 15638012041) (lf 15638012041)) (node (lf 16712130743) (lf 93463052255274) (lf 16712130743) (lf 16712130743)) (lf 10939293712)) (node (node (lf 8191210140627507527822) (lf 900803495874592792) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16577650887) (lf 9298140907827865796680) (lf 16577650887) (lf 16577650887)) (node (lf 2105595) (lf 1062977062656868412) (lf 2105595) (lf 2105595)) (lf 927848736091652124))) (node (node (node (lf 1543577607) (lf 117660831105088) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 109963242962990) (lf 1499191) (lf 1499191)) (node (lf 860261) (lf 6376013892) (lf 860261) (lf 860261)) (lf 3244331)) (node (node (lf 13892706439) (lf 837755296490422288) (lf 13892706439) (lf 13892706439)) (node (lf 1564855) (lf 113261777895488) (lf 1564855) (lf 1564855)) (node (lf 15906726093) (lf 114358336651272) (lf 15906726093) (lf 15906726093)) (lf 3342685)) (node (node (lf 1946378251) (lf 819738698689396760) (lf 1946378251) (lf 1946378251)) (node (lf 8634058124478159274122) (lf 102262098100282) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13872496543863466164280) (lf 97861098766386) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13691543568)) (node (node (lf 1400995) (lf 98966515859484) (lf 1400995) (lf 1400995)) (node (lf 1646745) (lf 9150593986731289870426) (lf 1646745) (lf 1646745)) (node (lf 8658067569) (lf 129749620506692) (lf 8658067569) (lf 8658067569)) (lf 113260637044782))) (node (node (node (lf 40133315338247) (lf 109962102440008) (lf 40133315338247) (lf 40133315338247)) (node (lf 9076653869361651826838) (lf 109955995140142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 108864469893190) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 10537345171) (lf 100067638165520) (lf 10537345171) (lf 10537345171)) (node (lf 11953940559313576148996) (lf 13691682928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70926084186217) (lf 74772965376008) (lf 70926084186217) (lf 70926084186217)) (lf 3260777)) (node (node (lf 14698373275) (lf 927840489486008344) (lf 14698373275) (lf 14698373275)) (node (lf 12322920488879339913230) (lf 1117002666804314176) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980599019) (lf 101160573239352) (lf 16980599019) (lf 16980599019)) (lf 107214464548888)) (node (node (lf 1035927981061849222) (lf 963869286773473308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 137453853434010) (lf 74773166784520) (lf 137453853434010) (lf 137453853434010)) (node (lf 3219847) (lf 127557308317788) (lf 3219847) (lf 3219847)) (lf 107214867431482))) (node (node (node (lf 5033517067) (lf 117658683834454) (lf 5033517067) (lf 5033517067)) (node (lf 1116994424628740248) (lf 123158993305646) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66528037642313) (lf 129750157590623) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 1677910023) (lf 102262098051088) (lf 1677910023) (lf 1677910023)) (node (lf 8486466154191170060422) (lf 1135043457619820664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727597867123) (lf 1044949472155336716) (lf 68727597867123) (lf 68727597867123)) (lf 3375481)) (node (node (lf 270351) (lf 837753097870065688) (lf 270351) (lf 270351)) (node (lf 114912791199944) (lf 123152819290176) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727329235005) (lf 5503483964) (lf 68727329235005) (lf 68727329235005)) (lf 107212585173016)) (node (node (lf 15772115115) (lf 112160655540252) (lf 15772115115) (lf 15772115115)) (node (lf 1827023) (lf 105014501081126) (lf 1827023) (lf 1827023)) (lf 3326221) (lf 136352529547384))))) (node (node (node (node (node (lf 155655) (lf 878304194132918326) (lf 155655) (lf 155655)) (node (lf 15839084684) (lf 85769423683612) (lf 15839084684) (lf 15839084684)) (node (lf 12987084341976450695200) (lf 105014769516586) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833)) (node (node (lf 11476787339) (lf 119859854573658) (lf 11476787339) (lf 11476787339)) (node (lf 67624059232283) (lf 1117005965339246638) (lf 67624059232283) (lf 67624059232283)) (node (lf 16712016101) (lf 936825697433911304) (lf 16712016101) (lf 16712016101)) (lf 3342663)) (node (node (lf 5838921751) (lf 136347495432208) (lf 5838921751) (lf 5838921751)) (node (lf 57729259986953) (lf 112162400370742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1675407239156768868) (lf 7305676356389798494246) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 900803493190172696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618214931) (lf 1135043453861691456) (lf 50033618214931) (lf 50033618214931)) (node (lf 17181942010) (lf 114362497417276) (lf 17181942010) (lf 17181942010)) (lf 107212853067804))) (node (node (node (lf 7158066364012550996100) (lf 102265521045562) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133603213615283) (lf 981870488190664732) (lf 133603213615283) (lf 133603213615283)) (node (lf 1925351) (lf 13959422012) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 13758472331) (lf 837753097467133968) (lf 13758472331) (lf 13758472331)) (node (lf 68723839311901) (lf 100067638640694) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 1253527) (lf 810733705034432536) (lf 1253527) (lf 1253527)) (node (lf 12175328513094792527882) (lf 9150512902146787754038) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577650871) (lf 114360618352682) (lf 16577650871) (lf 16577650871)) (lf 107212852920336)) (node (node (lf 6509830173) (lf 1117004867975446552) (lf 6509830173) (lf 6509830173)) (node (lf 2040023) (lf 1135017065582559304) (lf 2040023) (lf 2040023)) (node (lf 2056439) (lf 108859436351556) (lf 2056439) (lf 2056439)) (lf 1135014318951071772))) (node (node (node (lf 10134560903) (lf 10939662400) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 138550545711150) (lf 30239992635415) (lf 30239992635415)) (node (lf 958565) (lf 127558314950724) (lf 958565) (lf 958565)) (lf 3457327)) (node (node (lf 1224996691971784716) (lf 1134992876326060048) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11806492703664705568800) (lf 136351522422848) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 3959644171) (lf 927825091356901400) (lf 3959644171) (lf 3959644171)) (node (lf 129756332400842) (lf 112162669199418) (lf 129756332400842) (lf 129756332400842)) (node (lf 17249018041) (lf 97864320057394) (lf 17249018041) (lf 17249018041)) (lf 123158389325840)) (node (node (lf 19596607492) (lf 112160655392796) (lf 19596607492) (lf 19596607492)) (node (lf 1117015867253129368) (lf 9298276029010826690656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8658034753) (lf 1062977062656868420) (lf 8658034753) (lf 8658034753)) (lf 123156241842222))) (node (node (node (lf 9740205138888510980100) (lf 1135017070347386952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279136281) (lf 7516717102) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 13959422044) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 12147990681) (lf 117659824472080) (lf 12147990681) (lf 12147990681)) (node (lf 98531217821735768226848834) (lf 1135020367875637326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1657395039200723048) (lf 76970377838604) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3285391)) (node (node (lf 51129505521677) (lf 1116991673835913240) (lf 51129505521677) (lf 51129505521677)) (node (lf 131405532717255) (lf 136353133035584) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250203) (lf 8560181064089500958776) (lf 16846250203) (lf 16846250203)) (lf 107212584779800)) (node (node (lf 1515657) (lf 1135006072613863452) (lf 1515657) (lf 1515657)) (node (lf 68725987057693) (lf 105012756250636) (lf 68725987057693) (lf 68725987057693)) (lf 3318163) (lf 113262785364046)))) (node (node (node (node (lf 1138821) (lf 963877534855512118) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852390) (lf 8043681221830785957916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1153045214564843680) (lf 105015306387506) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490073)) (node (node (lf 7453250302387237781643) (lf 123158389456992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550600218) (lf 1135026961187029038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449976939) (lf 747672310437429256) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 12282159239) (lf 1135017065582231568) (lf 12282159239) (lf 12282159239)) (node (lf 1477237857281671176) (lf 1008906378532094006) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8121147447) (lf 91264968589350) (lf 8121147447) (lf 8121147447)) (lf 3539325)) (node (node (lf 1564833) (lf 981868287690801176) (lf 1564833) (lf 1564833)) (node (lf 12470512453668770955282) (lf 1117004871196672072) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1056887) (lf 13959315516) (lf 1056887) (lf 1056887)) (lf 878301993364799516))) (node (node (node (lf 106501) (lf 109962102112320) (lf 106501) (lf 106501)) (node (lf 6863008549520194945170) (lf 9298167905236374257692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1925315) (lf 122608834625604) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 1171471) (lf 981868287690473488) (lf 1171471) (lf 1171471)) (node (lf 1423205656265465884) (lf 112162669756474) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68727060930667) (lf 74772294107144) (lf 68727060930667) (lf 68727060930667)) (lf 3539287)) (node (node (lf 1319065) (lf 7379400274593406222360) (lf 1319065) (lf 1319065)) (node (lf 129206509478091) (lf 1116992771199991862) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528440393785) (lf 93466273546282) (lf 66528440393785) (lf 66528440393785)) (lf 100066497314832)) (node (node (lf 4362346513) (lf 9150566928849641881624) (lf 4362346513) (lf 4362346513)) (node (lf 15101255833) (lf 1117015866581385312) (lf 15101255833) (lf 15101255833)) (node (lf 2023647) (lf 111058459639876) (lf 2023647) (lf 2023647)) (lf 107214597963822))) (node (node (node (lf 13355835527) (lf 138549404860480) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 1135007169977434158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892455) (lf 12818743364) (lf 1892455) (lf 1892455)) (lf 3227955)) (node (node (lf 5570256915) (lf 109955994992656) (lf 5570256915) (lf 5570256915)) (node (lf 614467) (lf 981894682009878600) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 891787500795248648) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 10537361555) (lf 1116976278525034520) (lf 10537361555) (lf 10537361555)) (node (lf 129756131049612) (lf 1135009369001164858) (lf 129756131049612) (lf 129756131049612)) (node (lf 8389615731) (lf 101161244262456) (lf 8389615731) (lf 8389615731)) (lf 136352529055760)) (node (node (lf 56628540203047) (lf 1116978477548290076) (lf 56628540203047) (lf 56628540203047)) (node (lf 51133398212635) (lf 630578720997998600) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050873) (lf 114362497597510) (lf 17249050873) (lf 17249050873)) (lf 136352529055790))) (node (node (node (lf 900803497552822404) (lf 136353133650040) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416639157) (lf 927851479636181038) (lf 12416639157) (lf 12416639157)) (node (lf 9076870068535266164902) (lf 14966030418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497)) (node (node (lf 1482905) (lf 136351522422800) (lf 1482905) (lf 1482905)) (node (lf 127007486189767) (lf 1117012566435889242) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852679219) (lf 114358605086732) (lf 7852679219) (lf 7852679219)) (lf 3482023)) (node (node (lf 10478164998020239958042) (lf 7379517368183718068248) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8781650092566125265038) (lf 1135020364117164096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072701) (lf 1062950674377703480) (lf 2072701) (lf 2072701)) (lf 927848735823216664)) (node (node (lf 1400875) (lf 7379535384781250838556) (lf 1400875) (lf 1400875)) (node (lf 794719) (lf 1004411577950584844) (lf 794719) (lf 794719)) (lf 3227913) (lf 123157383241824)))) (node (node (node (node (lf 1138823) (lf 107214598438966) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 9298059818845317169180) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 122607895085112) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 9887580933094851559428) (lf 136352529055856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855786745484361882) (lf 136347495825454) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449960523) (lf 7305676339897124077576) (lf 7449960523) (lf 7449960523)) (lf 3359055)) (node (node (lf 31337759301641) (lf 136353133035536) (lf 31337759301641) (lf 31337759301641)) (node (lf 15638077641) (lf 918844287360761910) (lf 15638077641) (lf 15638077641)) (node (lf 7986667575) (lf 891803993469665318) (lf 7986667575) (lf 7986667575)) (lf 3473791)) (node (node (lf 1564827) (lf 1134990677303099416) (lf 1564827) (lf 1564827)) (node (lf 65426781003799) (lf 9298122893429356281928) (lf 65426781003799) (lf 65426781003799)) (node (lf 974959) (lf 13959594044) (lf 974959) (lf 974959)) (lf 112161126055964))) (node (node (node (lf 1122437) (lf 13691805760) (lf 1122437) (lf 1122437)) (node (lf 8929061901273685835922) (lf 100067638165550) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315726437) (lf 13959422020) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 3154239495) (lf 1134990677302771728) (lf 3154239495) (lf 3154239495)) (node (lf 516151) (lf 1135009372759359546) (lf 516151) (lf 516151)) (node (lf 1639378441399517284) (lf 74774575808520) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178845)) (node (node (lf 10805780617) (lf 9150287705672744402968) (lf 10805780617) (lf 10805780617)) (node (lf 8634058124478226456770) (lf 112162668806202) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528306077753) (lf 1044949474168602666) (lf 66528306077753) (lf 66528306077753)) (lf 10939269136)) (node (node (lf 15100813469) (lf 1116976278525575192) (lf 15100813469) (lf 15100813469)) (node (lf 2040033) (lf 8265105228598277226574) (lf 2040033) (lf 2040033)) (node (lf 9445859000902036996286) (lf 129756331606084) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 13086752814))) (node (node (node (lf 7305658333200028598407) (lf 963880284506996808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 1008908577555300398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274535) (lf 108858027245638) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 1466515) (lf 7516569616) (lf 1466515) (lf 1466515)) (node (lf 1459221259681833026) (lf 1135017069340753992) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911055) (lf 114358336847880) (lf 16040911055) (lf 16040911055)) (lf 3342691)) (node (node (lf 14698111123) (lf 98966247571480) (lf 14698111123) (lf 14698111123)) (node (lf 43435743043599) (lf 981894675969933376) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332411) (lf 891813885987291192) (lf 8255332411) (lf 8255332411)) (lf 89620398587928)) (node (node (lf 15503646887) (lf 900818891990171676) (lf 15503646887) (lf 15503646887)) (node (lf 138003407790235) (lf 122604673859592) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 1044943972181180486) (lf 3162371) (lf 3162371)) (lf 107214598996022))) (node (node (node (lf 2885787659) (lf 1135020368882270286) (lf 2885787659) (lf 2885787659)) (node (lf 12416622745) (lf 1117002666804314158) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755017) (lf 127556167565416) (lf 66527500755017) (lf 66527500755017)) (lf 3195205)) (node (node (lf 810733705035399300) (lf 102258876825616) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8486466157489772093634) (lf 1135030263480287328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577880243) (lf 1062926485121695756) (lf 16577880243) (lf 16577880243)) (lf 3277173)) (node (node (lf 87971467575436) (lf 8264961083723387158552) (lf 87971467575436) (lf 87971467575436)) (node (lf 123709085573321) (lf 1008926169741606976) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926889558077) (lf 108856349327420) (lf 70926889558077) (lf 70926889558077)) (lf 1008895936929988632)) (node (node (lf 1342130966160039946) (lf 837755300114546716) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (lf 3195149) (lf 13087703152)))) (node (node (node (node (lf 1204363) (lf 107214866481210) (lf 1204363) (lf 1204363)) (node (lf 1378164162030886930) (lf 112160655933468) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1892581) (lf 122607895478328) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 1206980094170578948) (lf 702645106632753168) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227823600260169882) (lf 100067638247478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 801715504489578504) (lf 7181262891) (lf 7181262891)) (lf 3162451)) (node (node (lf 1261038683667218440) (lf 1135030259721961488) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1044949476249747592) (lf 963882482657837110) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880279) (lf 909820588183748650) (lf 16577880279) (lf 16577880279)) (lf 10939662403)) (node (node (lf 1318945) (lf 9150485864056349065240) (lf 1318945) (lf 1318945)) (node (lf 14430036119) (lf 1008916275210747976) (lf 14430036119) (lf 14430036119)) (node (lf 2105591) (lf 909835981346619460) (lf 2105591) (lf 2105591)) (lf 963877533110681628))) (node (node (node (lf 2617319431) (lf 119857706909760) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 13691682862) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 14965948484) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 113259295359110) (lf 85766202163216) (lf 113259295359110) (lf 113259295359110)) (node (lf 70922862567481) (lf 117659824472128) (lf 70922862567481) (lf 70922862567481)) (node (lf 16980484325) (lf 74772294172680) (lf 16980484325) (lf 16980484325)) (lf 3318163)) (node (node (lf 3959660571) (lf 837753097467314200) (lf 3959660571) (lf 3959660571)) (node (lf 130306155323595) (lf 1116994970222854202) (lf 130306155323595) (lf 130306155323595)) (node (lf 13872528070710259417144) (lf 1044932977064640562) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 113262784528400)) (node (node (lf 1466531) (lf 819740897712652316) (lf 1466531) (lf 1466531)) (node (lf 2039961) (lf 1135026961187209306) (lf 2039961) (lf 2039961)) (node (lf 8658067553) (lf 7785300036) (lf 8658067553) (lf 8658067553)) (lf 113262784528430))) (node (node (node (lf 40133852209159) (lf 109958679560259) (lf 40133852209159) (lf 40133852209159)) (node (lf 9076653868811560468630) (lf 13690732590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 108859436556358) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 12147957907) (lf 102266661453840) (lf 12147957907) (lf 12147957907)) (node (lf 1459221259480481796) (lf 136353133527160) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 1044909887320637448) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929)) (node (node (lf 8043618171440365453450) (lf 963869286505037848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912858300615) (lf 1135017065582231616) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980599003) (lf 101161244327992) (lf 16980599003) (lf 16980599003)) (lf 878301993096364056)) (node (node (lf 1515687) (lf 981883685282988060) (lf 1515687) (lf 1515687)) (node (lf 1126021967331803290) (lf 122604674056200) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227907) (lf 129756331606108) (lf 3227907) (lf 3227907)) (lf 12080930880))) (node (node (node (lf 9597722763) (lf 117660831318102) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 136353133035566) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040712) (lf 129757338304620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162439)) (node (node (lf 3691192343) (lf 1135009369000722448) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 837769590544482358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936103172250681444) (lf 1062926485121892364) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633)) (node (node (lf 221207) (lf 918836588765986840) (lf 221207) (lf 221207)) (node (lf 123159329751244) (lf 1117015860944044096) (lf 123159329751244) (lf 123159329751244)) (node (lf 68726792364093) (lf 6174572604) (lf 68726792364093) (lf 68726792364093)) (lf 1116982327987077144)) (node (node (lf 1053944578863022218) (lf 927827290380304412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843297) (lf 122606687125542) (lf 1843297) (lf 1843297)) (lf 3375377) (lf 138550546030716))))))
set_option maxRecDepth 524288 in
private def p20632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c0ce4de78016187238dc1870da91c6606384e50e2f181c379471581660322389c5bf0e230f9c202470d820218da385c6ed09c9144e15d8512845b0af4116463787de18da384c1a71c611c1e01587088e03111c70b46fb887e381a369c02d0da518f603e863c8ddf0ae472046cb856638ea16dc2cb05b51afe1668e04858f0acc163421185720842195c2cf06551ad60d78df485cf0b3417342ed859a0bb2127c2b7049d084e15c8212841b0ae41064327859e0c9a10ac2b90429083e15c820e8ce70acc6f342c385660b0a160c2b305810e36168838c85d30b3417442eb859a0baa1c5c2d107150f561f883d486b70fd41ad46138ce6184a338c6730ce1195e33986568c9719cc32546118ce61842303c6730c0d061e36581868c2f1b2c30b469d8d961a72346c6cb0d69181636586048ccb1b2c346460f8d96183a316c6650c5917f633285fc8be719942f9400b8d7e002a35dc6bf0d7517ee35f85fa8d471afc35146ed8dde1bb234dc6ef0d351a2e377868a8c8f1bbc32346a98e021aa237bc70d0e151ace38686b28cbf1c3432f46cf8e261b3a2f2c7130bc91ac638986b08d4f1c4c35346978e261a5a32ec7130cb9194e38986528dcf1b9c37b46b98dce1ae2331c6e70cc5196e373865a829b1bec0a645f98df617e2310c7070c41175e38385d68d3f1c1c34f459b8e2e166a36bc71b0b351b5638c859a8da31c542cd46cf8e22166a20ec6d108391886367841c8c3f1b5c20e461d8daa10720c3c61f030d186e30e81868c2718840c345e58c36061a0a6c6130299002e2f2800a8bc3178400545df8bbe002a2edc5db0015175e2eb800a9cc310fc0e4428d856a0a32147c2b5051d0f4e1f883d287330fcc1cc439b87e60e6a1aec3f506b90c96167832486530b3c1944323859e0c8a1c7c2d1071d10161f7840488030fbc200440387de100a2a1c3f90a85395e0d98e569c9b0aec7264e43837a390a704c2bb1c11397e0d884069c4b17347124441893e110272ec4431c35388e15a8e2286e30ff41b843d987f20f6219ec2d506790cde16a83369be706fc6f9436b87fa0daa1b4c3fd06d10dbe1fe836e84b30af412c425d857a097212fc2bd04bd0a7e15d829e85330aec14c429785760a5a0eec1bb03b908be0df822e846706fc11942fd85a60bf21d0c3fb0741095e15e825684b70af412d4237837e08da118c1bf046108d60df823483ff06f40ff42fb85a60bea17bc2d305ed0be616982f886730b5419c433b85aa0cea1eec3f907b90f6e1fc83da87bf0fe41ef440f87ee103a17fc2d305fd384e15e8e129cb7047472cc6c50c171c0430546ad8d961ab232ac7010ca9150e0ad854285ff015423682fe85bb0b2c16e4e5787de17342024deb82b237aa72ac1a50542394e09f816e9ca3069c366816f0c3319cc30c4e4f83663912726c561053110261f784089c970af408482569c931b1437fc7010dfd391e2cf85a70b0920ae41587a49c8b0fbc2e684051c4e0b12415c84d054220aa721c2d5095610d214dc2bb053511ae23584670b6d38262b0829a96932d9c51082a1169117c635f85f08c8338243204e418162084a71fc45909e2092420e81d30bd21b5a14ec2bb0539380e15d856105392aa60a9817692cf10ec240495380ee07e2369c30908760b7233dc67b0da62a7c1348aa88da7098c1338ac68cf7259c4a9826512ad18f6167849f1c06110216fc03105bd110603e81f885bf110416f46038d7e19ea289c1b10b920fbc26782b9016209fc36086c70e261bbc30d86410e22180c3768e3d0426031c06484e509ce07bc22b803f00ee00a424a843703f218fc31e86bf0df617943698633001610740e981030a26061c2cd81390a9a0a7271ec4cf057202c41084e3b8b820b0a203c3ef0b92101a70ec43f1c3938e671785cf0b6d1936383864c9c6f111c2218dca849b0adc1264e358bda19da712c2b31c490b6e01682da845b009c085822d04b538ce38986409c630fbc203816d0d86185638686149c5f15742ad84349c5b129c26c4e2b8abe1622714c4cf09cd389e33786c98d961b22712c1b3058d388e2ac814b0519071e21e81c68e13071403386250bdb1c242f64e21806a02b270fc6e30c4d0b5e16582d69c3b15ec25b4e1b805e072270cc2cb05bd1b8e37d86e29c2f15ec28245e78cf6179c70ac62b0389178e2f186f70a09384e293811304b51a3e34787070c45384601884490389383e22381c88c6f069c0c384050c361c4c360458d8a7e183c36587028a87157c1ee44b98a8615142db44b58972104c25a40d5892612da069c0d501a606722c5c58b0b3a16321b6c3fd06d917a62f486369c1b18d4342c6bf0d09382e2cd84e70e22382638986e88cff1c1c34745d98bb219fa31cc7070c71381e2bc84b68dc312543704d25892a124c69246a18bc61a82702c45505d51b6e24085dd8bba1b6a328c5e30ca11a062ee86808dc31b8425b4e03864e1a4c31f4e01896e37fe34787070dc137f62de84e68c631c2431846938bce1a4a317c7070c5d196631787070cb1193e3278dfb8df618f26fcc6c71bef1bbc301410d821a0444013410b821e042c0134df581620322162c2b3058937ce11c80d7046537c60c5819302ed37be0c6819502ed37b60dd8429045607726f5c5a50b3a07ec14e4de9809a01440ce42d985960b626f3c1b30585) (ReplayFast.packedGroup 6 0xc140988be0983b0af433d827d18393dae2d285b103be152a7b4c5a50b6231146278f6917aa079460a854b0a6e053a7b4c455057a00ac1838041039218ac31285f10bba01a424081150a5619ec13e8c149e4f04547934f678a6e077c60a4f6180663d827b2c0d7046d3d7e7af8c2d060e3d8a7afcf4906060c247af4f5d988a07845f08f4918b60c140198f5d03893d8e0f08bd49ec30c0c7854f5f83c22f627aec62b0c060b6a2f3c5e70da53d6e15d86a3895602340ff438d8d460e327accec108fd3d5e24a86209eab127c1934f53934e3d46591826304ce2d9a761c43d1d86071a7a7c02b038d3d361fa80b9030d22964528265115131de2238c768d471a8c3154f4b801618aa7a4c2bd1e8f11b402a81dc97fb3c8c5fe4f4580de005c0564f4388923c7a7a0ca4502dd3cfe03c8f3d8c563cee2fd809e85cf11541734f3980960bf279bc07d093e0ca279ac6290dce1402799ca4904ce2502798c4a5098912ce37184b29e5f000400181f90c9e087a5c1cb8304ce2c4255bc2a1156d3cb603b809e9e570a04794c49512a5274e4ea89d30546279a793c52b04f93c96183845500820bb2791c4491e4300cc78fc1c90c56180c70c42d980660b6278ec46105f925864b083e112d13c6e550895904c62ae278cc6e70c513c5e2818f158df218b40e44f13899e1392788c2b50aaa1b3a787cab905462ab274ac5cb035e3a52786c0331e17179c16b4ec789f23b1a2c1c5550b053c2628685389d9302e47644e31836202cc71884089e0f04042e28f05835a3c0e08e860b0d8a1022780c15d0ad60f72769c1ad00ca3b4a73dce7b058d3bfe292825e9dfb173477dc1b108113be6080850d07313bde316861e8caf195c3664ef582260e82779c3e112712c7e07f8101163d3bc615d815303393bbe0a9829c9d9f01947674eed82a23a0605d8e809dd70a3c162865f0cd139e60d98e789dd3054c7044ee7835e38f42e58e330cce0b1a772c55f1dc70cb41ec4eb58d9e3ad2770cdf9018d186e30d80c69c0b0fbc0808e0508113b7601f81d29d9b01940904eb78aa6160a751c03700dd38c61ad8e238d361b1a6f3c0ab1551363e06b822e99d30b541ed4afd803203da30cc32d0c312be675b869895eb041c28b871a95df016406446198b3a16841ef819506d905c630c817095bf06541ef4ad586ba0d6c22a8ebf065117de34085f6958f050c146409b813617f433e4ab583f200fc005863e93cb177433b48ef9d460b1a0fec56903fa0a723fec0371bea009a3fdce3108091fe6305866b058d1bde0aa81768b03174420744c983f63b720a7c9e5029e02ac56f414f829e3b6456f414f95fa2be456388ef035e27947668af515be06dc2e08ad50ffa1fe43fd8177155204e40aa814f02a22ad457782a30aaa0b1467486670cd219b432e86f70dda388c14780f11dc201dc013858109ca35ec6c7803b088a13bc26484cb006203446f34ebd858a05c4522c6170cdd279656f89e51db22bf24f2cac713ca3af40488a4515f13af647781a31d1a19bc3028ebc948b17041538ad515be3b847498a449dc312b41a84edf8ba23a2a76ec229004d3b6e0a78151004d3b3e07f812095ab2b5456f461b9bee186a75ac6e909c92b564778eb515aa2be2758cea901912b567678eb101563b6457e8ad5158d3b66261858a9daf054c7014ed3881239640914ecf9d9e2bd457c88ef1d62291456385c90362058476984089dab07bc1034ed3899e1b043638e331bee1bb471e8ebb0d6a13942738077092a00a421b809f096e17f43724ed183fe081a767caf51d9b2be42e488ef03621fec5228ac708121b342898671156a0a8c73c4ecb8a3e16da764c4d306b53b1e27b85b69d8b134c1084ec389023b062ee86249d7f1a4c30e4ad58b963ac40db88ef15aa0b1455482a315691c6605884cf0e313a361538e8c9d633ac456f4ebd818e02c45224ebb8162031a758c9e511de3ac45638af90346172c56a8e7d05420a9c55a8afd0b13130c2b085d10b113ac64778af5158e068c3fd8af91d3a2bf475882a11d762ad274ec2a71d393aee52280b10a26397c0b483e3018e2bbc2ff815d1c66380c0f78e3c9d6323bc57c8af50b9a068c75840e58b061bdc33440dd81ca03740134eb98da23ade354839a9d6b06bc5634eb380ca032256ac66d0dda19bc34e860515a939b673684e49d633aac73e4eaf895a0d3a734c1b100ca102472c812095ab2b547344ead86420d6a755c66f0d921022754c60b0c013a9e71985fe9d4b0b0c751ce6b02413a86085825c9d3f02e41ae4e9d834a0f9c7224e778212096a572c4cd1ced2b561bc837515aa2b942668e9b81660d7418384e69d3302c474a4e97807202b274ac2c51cf6031a749c4cf1cfe1c3e73784e48c3318643874e9182120972747c10102413a362e082c49d1706dc2074e8988da0bf2743c14107ca0f562a983d49d0b110c741ce5d1c3f387c25b4e818662023a2c8c32d09d305742b583de89c713a42c884e29cff069473ec5cb058939ee302866e9cf317341624e7781660d6a73acdf7019139ce37684e69ce31334171835c9cdf19c43794e6d9cca1022735c60f0cdd0c36171830c9cd303240598ae506ea2b7a733c4051ccb1b243784e638e2e0322720c4d3042538ee35086789c631bdc3614e179cbe381e6fc80c89c0b17943604df5808a)) (q (ReplayFast.packedGroup 6 0x186618483051ba117f666c8303199117ce0cc81970bc33b1c11a4575835604722b9c3e3080914ce3b88773086914b60d281af0356227a27fc2a113c1135626680b30cde19b4302869d0dda3a6c064449b89aa10d20c6c32d0c32103c0c4818d07be16a41b6449781623b8472f4477816613341ae4453834e05ba228c26504c626ca208c6cd0ce238921bdc6a70df9030e061845508ae1044019837b1e16104420c84771e2d001e102800717a22faa1f6c3fb07fa3e6a1e6c4371ead0e3e63f8c750afe30aa0e3c1c714650d5e4f2896685db13b428142cf803e03da00cc03f0e0d001e00380191f5e07960488206838f2efc1f18bc48033001c5f7833f005e311c21e81c70cfa00640f241c7805e071c62341e587f2001c1fe84a5067a01c40178c47087a310c70a802f013e05a461241919eb207120b3c5fd1c31041622b803f03a1006616e83090606315400c8bda813306cc2e682c71c4e395a00cc3fb07fa3e9a003c2ed000e00c4623843b1ebe3862003cc4707ee0fec61a8c53187e10e427680190a5614dc60b8133078e02640618007059e3afc7ae40c387f60ff422b845517fe0bfc6174099863230e2003cbcb188e14b4299802f09da2f5c00381c70d49001e24b83ed09361b5435686c906020f2c03c83f707f20ff41c5838f000e0414067839b013210241ab8bb88133059c0618f1f013100666298c3f09da311c21c8bcb07da00640c8841703ca1b6c37a41e589fe15f46124191879613b421c82cf1eba1a4434986e70d42187427f838b071e114422984550ae615d40828eb8803330fc62380790b4616bc18083cd0a960064617830717ae07945ff80430322304401783ce832300dc09980910322066406b85e0803304cc61f807901220fec0c8819907fa0be4006803b0032012c5eb8029079e30442f0c23902ee03da1e7c2cf1ef203442f043cd86020fdc1fd83c701de053a1cac3cf079a1c6a1bdc3fb07fa300c17f8c6086ab035c11a42ed98de0bb41dd809107ee0ff41aa838106910d561fb83fd06f631a2176cc4718ea3edc62184391c3219dc2ee83f707f63eec29b8c1b02660f1c176831918d10bb61fb83fb188e31d47db8c430872386433b85dd1f7614dc60d8133078e14cc7dc82ed062231a2176cc4718ea10e46008c631886386433b85dd08fe2f7c33e85f30cea17640488c59063e01047c382ed06aa0e5434280691f52030c08e834f0c1a12b43854fbb988e310c7dc8c01087212027dcc3f707f60c0418483c702622f7a7dbc031188530061fd83fd08ae115460082ff18b13ed673284e49ef30f2c7bc4fb382d2027a2fec67d0bfa027a7d8c03500dd3e8e37f86d09e3f3e8c0334c7b8086116c1754c4798f6311a2f0c6a10bc131ee0198c7a9c93392429f4c7b98f6111478f4faf87f20ff4255c08d09560cf21c9c62d1cb90d5e1ca839306ae0d5438d4fad88863c824dac25b04ba088c4d8c1d7086924ce49989b5135a0f9c4d849b587c60f944da4fab81c208d27d4c3f707fa0dfa762c0b91d893e9e18a8f9a9f4b39cc2024fa38bf217ba7d0c5cb099a06bc7cfcbf7058d3e762e48e5f1ce739942734bf79ce619b25e8cbf700662f4421d8f0a97df0fe41fe8337894a0cda5e8c3fb07fa0c04184830317a22fbc7cdc04b05f13e6628681010b8e09a4163866b0c161aa437f81211f2f0e6c183853e9f2b15ac0ae829c9de70a9c152897c9d130154744493392663bcc49a4f9384e609727c8c04303a13e3e22181c49c2b17ec70a4f8d88c20bea7c5c55f07b10ce625283389f1312ac19d407585a2033c03a85d6871b13b4068838d1e9d0fa62bc83e89f0f1154183804105d5187e22b8edc8bd317a430f4ef588aa0c1c2404e018a4e3bd2193c079092638041934f83805e00ac6414f7d83f6056414b465181a2087c7be81c8882b194420a81c31e5f188c31c864d1f05194610e8f2f0ca218a40e04e3b9c7638627c2c6310c493e0e10e821b083600240fc4f8188923dfe01981c89efb19343114f7b9d1a17943334ebd834a3af27bcc0d109ea0e3a7a6cf4d0da93dde33887048a77171c29d87051eeb19c41634f738b8e0b1a580c9eb160e0a845804f6b9ed611242238c4e9ee310a4211848c9e8b00d47a24f6f889612327b6c495096e0a942204f6b983a13ac7908be7038618a43738c21189e08143808c489ed30a8c280493d84ca09a449e4f6786120b6a7b1c5370a050046008801900dd3d7e33e81c78c5a071a7aec07907960ca27adc45508fd3d265ea8307185938d631f85fb1e592ff61408c0680932ff40f1804898ef2c141338b5c98bb10b40ff4c5b80ee01e46038f5b18611a1601682dd1c6a019a341c6850c39178e2f1868297b30c0c1848bd880930124369c43d18ed01265fe80491eb9179e21384c480932ff42f38c5d18b60b2c01981c90c56180c36985e7057a012401981c90c56180c7a48bd906060b7262dcbfd1ebe316c0e44f5f8c4a17745fe8f49185a115415e8f5f09020c1c5ea8049809207940ee84291ec3307411d4f5f9ece2ff262ecbfd1e923d7c7868c4e98b700ac7b14c1d85760af47b24c19806e04c418c806e97c33c4c32086ee8bcf3d242d285b117c2316c6168c5d059600cc60c854b03ca179c5ec4c199e920af40a78537183204cc13e4be19ed23d847b58c1d00660724315860305ba) (q (ReplayFast.packedGroup 6 0x33262938cc8872b0fc41ca4c61809631826e6c1ad1b992d1e5b28b470542287a283cf190a0d3ed60ac829c880317247da8400968b0a845a244e189c23f32733c5c91cce13927d2cfa51f993dd67e585cb03563dd43794fd7844239327eac41b0a013f4e232836509b1138673784e099133e9473e4c85990a0c0c6444dd986120c146ec4f9983563e627d2ce6f1f953d5603e8f548a87150c19c4dc7887a110c2248dc69ebf13bc2824e2d89da141269bc5c91f49326669b8c989b3b32b46c983091af525ce132897286cf0d9c7164cb5996a36746c18f59805a3d7c37a4935926a3d627e8c26913452fde2e58bf71cfd2d4618b81ec9613099c584492992522d427c1c1ab04d23f327accf831eb114f62e3853d058d24a613489289f9f374423e8e72965b11f42734977836606ac3bb445188a22cb413489769d4b06ac0d2892e90333a9440c445382820f8c2294fcd8b960b1a7d4c4491e1925c6132826912e13a967d482691d493f2e2e584e49ccb100473284e29d573aac7124cfb860a33ea7e4c5c91cd939e60d98b4d8b9a10247138e7889c3172c27049b58b4216b42a549b19cde39f22a0c26f1d1a26d2089c26f1d1a044c6648541136124d67c181ab034a24d24facb4d05460a9c4fa4b4d969a0a845174b5193da098c49b4b2d88a22cb24c1c98304c62c0a40cc8190f0127e65a882a3054e27e25a8ca3505422d427e3c9bb04c62cca7bbc8bd121114f67bb853c9f8b05045ec4fc38086074a388c5bb0e210c36032847d0a1a040418648f787e6143438d48bd917a22fc15288f69f4f171c7d348bd85460a9c45e4fc18356068445f4a0387c2280a7dfc1b3081108560f782149f7b12fc21a4ebb829e238413488a2920f099451b48dd91c2053c13288dc91eb16a42d688b584423aec14d48a5916a2294134826711e522d648388b504c623d260dc5c718353eee47882a711753ee60c4840e9f6f0bd402b4faf85e2015a494c92d04ca24a24b5c97d04ca25aa7d4cea504ca1d7a7d3c5bb1701206642682631031160e1f385829f4708847be4f9b844608ea7cbca0516760a945c04f939f26288c4f8c2a313e13e4e33982a1169527be15189ee9f2318bc30f45b58b6a2b125c1c5c50b8e2df24bcc97904ca264a597cb2f17053e1e5ad8ba504d226727c1c1b3034e06b44964f6795ae2b441f08ace9d270fcc7494f63958a0a9c57d4f5d8036005c00681d50216015a59ecb85140e0a9459e4b7b94160f8c5bd422d821e08b23f0c7e1029e09a43ae4f59932206845024f5784d225627a4c5c70b962e9278fcafb054e278a75fc9bd054e291a2dac9e305422aca2d9c5b50b5216cc2d08ebe9e1711f46708dd79bae0c146e04ecf810201fc0ce4d718a1a0b8c6b8839a9d7f11ac0ee40df81be009a704c2211c123aee0c9825a98ab06f40df883f18aa2072365c2690d953ae60a0818695b30f8456c463787c6050431b4eb79e02222a356c6ad0cdd3a963b3826710153a6e34e866e97b711945ed4e9985c610247118e9e98c710a421684d88d97040428681ab0b8e0a9c3658c630cd61aa437f8f969d2714347884e8d837606fc12c445d88ba123224dc4d709353966113829a9b9b396408d40a188fa02822c7c5a10b5a09e42a545418446096a050c265014114f62a0858f0a79331e6638dcd0612367a608c1a7117d2be62e28c10880706b407f8402820f02e40838af88ff7040463145838ff6160a57cc2e30a2e2be272dc101023539462e284088807396c2014d379a6e0c246934e498226097a67ece510809321e6438cfd061233ba57ccaf906b92cbe1348263165d19ce1f382a70ce5137e0d684de9c8b0c6476f461d8c3a36e270ac19304bd17b607f824c80cf019c2edc5ed0bb538161718dd38a1a0e6a6e8c5c9081110062e484009b4311f426f42ff85fe0c7a6b8c18506b9338e0198e1889bf172426f840899b315fc2bd8d708ae315c43674cc982260972332c6650de131fe1828d32896712cc3134c7588b63e42359c2a70d9519a6359866898df00bc70a809c82e305040b88eb682471a3c194411f824605ec08f447f80ca11fa631c1ab1d49318602383a097df17145f74c5582ba0a7a2c6c50f0b1a2ee22efcccf19c60c0c662414d829a177a1cfc053073e0bf261ac50f01fe1c6a617c5c5185706b42044bdb86ca015417d4689801e2f6a186c2e3061a0e6c3538688983706cc5f74c11834e2fba601c2e3073530060d98c0081ef035c11940d381a603da339ce571c4e19ca600c5cd1d5619ca5ffc3b707760e025f7ce4908110286287853e813b0284000809c97d73e8c29f4be18dfe1baa26fc6c70dda137a5edc01700dd194627a865097b306b4702422d886208b25e8c4391ec52f2e03b8fb2977f133c5f04bb983523b3a4f2c5cb1d25259e0d78e988cef117433b45f381b617ca2b9c1a70ae5125e0d884968ee700c470c477197b23d22389c1af1d7518660d88e44821f043c30c470b82123e4a383c0331f051bf60d28e8c8def06dc37b42df834e1c4a165c2cb05bd19ce2e68672831b0dd40c646f588763d9a36dc45d08be16da126c50f04990f760aa83dc8d4b10ac212848c8d23014c17c46778942112c21a404f809e067230cc1d504b917f633b85fd0c320c1c6da45fd8bfa32f233bc6770bfa32e233bc6191b4118766e983031bc5) (ReplayFast.packedGroup 6 0x11a42938f388fb7069c1f18cfc8edb128425185b68ed7130425e84348da72cf436989f7054e2d3a369c2a11f2d196e0598e710c9b388c7f745a5836239422bbc5271c910d5e18483570de912de71a8f2886b713b478b43298166069415983f51f9a3e843378eb90cda1bb4337869d0c0a172c0d78ff3099a02cc21b835b018e124c04984b71bfe0ca2277c50d1f9d12761508e7e8933098c7d2417187ca05c2246c0791f6511fe22584c488472edc0e2442198d23caa20ac66f0d3a13340598ead016619bc33686050dda031c7f98091095a0d32209c3fb1d950c76763823682fb108c26240cb965e26da062c0c502fa032a168c5c30cd619b437f86ed1fd614fa15fc2b701fe184a14dc19305350ac62e0814107ca3af2155c0b31d290aa62b28e5884d70554715820502ed087626785c91ce63fba10dc8371066009a0fbc76d0ed6009a0fac14f04d2256a08fc11f03561fe20e8c43d0385073e252833a839b120c243843482cb06f410340cd86923f9c1a84097889210f46b04075884e108424640098a3a096a001cc210576000c60386a3040608046188c4917ce124c2218e830af6313a001cc4f03de000c1408c0f1ed60244103802f18761b4c02484471c1e13b431186290c5e1b9c32d8239183a3054214800900ea14ac29b8c451ede0c741898bd5185a116c76e40759ed209aa004c0030502303c7b58c3b005e383c02486230c5e18e4276844705a2316c0048621039e07da004c049082e07cc0e88c75007600fc616900517a9000e3698003181e08e40018c0f18763dac0178c5b00922f341588c150382188c31586290c7217ec33181f503f2082c1048417093a00240e68243048201d4627809702ca061c36a82bf0aee0aaa04bc2ad012e0aa42bb81af0e3500267b5802f009230540e086230c5e0aec2d282bd0b623b745ea81eb16063112001c0490006002460a823f0386104c20a4009800607040158c5880070124311864d0006002460a4003847e2fdc001821a8013188c004841301990026326863903f20024277821e819b188c32686390092105c20d8499093a125410f821d0012033412481f50412313c624820517ce18942ee86290cc61b4c5e682bb056207a413b827903ce31145ea847f0fb60aa41558b3f12fa05942bb8c3488ff23f423f89808fb7172c75a46d380922f3415d82b1057a310c5fe8a39153a2aac3ed823f0492091c0e68c1503d2079c3698bd511be2acc0e1802b035e02c47e684cf1dce172c311866f0cce061c367849d1a5531a631c86231cb92ff66218bfd17ce00bc6344bfd84022ff2634cc43057630841408c070d46080c1008c3118922f9c24984431cba316c741862b054a3cea62cc1e717a9310e15d82bd1b1e303a581cc4f0a9614dc5814bfd97fa30825efc2a5166d13be2778c4e87fb06ac0d788b087db1714801410789a6041a18dc495096d0b7662182dd1e1a2f7a16ec44900660c6c62381c50c56180c16e830106060fb462c431b87ee0ff4634831b07010b6e0178f428137026c16d4f0d88923c3418083fb07fa0c241828c47161a316277ac4471e2a38b2760c43d1e9e3b0477a4e279fde389c7e64b0d88c20bda0abc15b02ad25d6586826904ca25d2586c98f04ce2c3256fc32d068d16360ae856b0535055e0ab80268587099c2c640e581ca0b0a522ca450585159e1b4836b0b522b7a2b1c5630ace10d2806c4470afa38b2805c4450ee5117622e848d08c20dba804c5d10b0d3e260178e0e86570fd41f8807d093e0caa191c3231f12401a802c3151bd300dc8024bb7892a387a5c9c3f507e60fbc5c983b5176d0c961fa83f1064900d601a8de8871713b41f883f30715401e1f883ef07d14016098806e86470fd41f8849306450b9e1fa83f305cd0c9603c83249f1319fc35b4bf9840a2fe2797c1eb18f137a604280ac9a5718e403d81f90286175a194c49306512fde11f8f2f0381058e0d284cf0b9602c471486f117ee18140c381630e2502360468f8880ab015480241dd9bd2077263fc30918fd348e6918d2b060e3252802c46d05f53c5e2238f169dc7158c7714e4181723902229c2a708a5197e2e6865ea00719bc3648efaa00311f47ffcb2d0b2e14fa28cc51b0a3210d27fec5cb0d6a1c5c7144ffb858e06143358ff98c163b327fbc1af04c61fe45dc4ff5899e1bba7dec4bb1f793fce26684e49cf706bc73d4ff18a1a14fa73dce7b0191374e0808dd29d9b06a47664e6b9cd63f327f7c5c91df53fb62e785848a73170c77d86c50d8e1bfc37685391fd7165c2734fe984d238927f3c4a506793f9623485b69fc71b6c2464fe1899e2cb27a5c1af05893c2623e84cf1e963c22320c4cf042619045964fdf899e13943208212965b170c5964d71899a170c23e84e70dd61bc43548d709b3339ec0634caf9afa36641848cae9ae31a746b84fcf88fa14fa7a5cbe109cd3bae2e18fce9d57171c32fc1b31d55190e2e584cf0c8608440be81811dd5190e3218e330cbe199c14781791cf91c3e7628ec90d3a1922160c5cb0e1e0b025b7c03f1e96070259cc9ff16720a945b74f97854628ca4fac9f51f2d3f762e485bf17092dde5028b8107ca2dda7edcbbb178a0f945154fd997462d641538a109f6b07ec7da4fa78b8a3e9a7e0c1a91f812e0e2e18b828bdb099c2f64e9f89a63a7a1eec56307b9)))) (q (q (ReplayFast.packedGroup 6 0x9a42dd83b507461f943f5879d0c1e1c0c27787f68f3b0e8c3ce87ea8f3f395c1f086730fda2a743c6479d820215d23cdc5ad06e1086e0d88e0682e3134c74c406781de019c10d8171070f03cc3d1421b876a05c400e801505a61a9403783a3070e03cc3aa87950e4e1e7c10d85fd0f3a0dd43cd438782e20e1a3e4c74f01621f3a3c1c3f307e221e2161c47d05850c3616987830f4e0b8c18687c9105a01943a5881b0e9d20b616987810efa206e23e8f0b079637523e4c2d3199a0f2c665430d8e8a221c3ba830d11111e9e2188425085e10ac169853311021d0c43f887900ca11f45818f0a8f0710c4212842f08560b542b382e30a6622043a1887f00ca11f466a456785a60b54663421b80ca02cc0d481011c0a39d4355417180ce05c44498783034222743c1889b0ea6086c0bd82691f9a0ed43358ff910cd05c603381710ef222443a383590ace20c444745678b760684603883905a60b542b3888519d20f6409c81930b4e15341d088f710f5159e2dd81a1180e20e416983f10aa605040c38c350daa204c2868bfc86b302c43e4417185aa0ed41d181710ace0d241a78375095a05ec0d282a706b21e9c42088970efa1b2c43f47a7908221822b3c025003a008c00a886f03ee214c43486cb02f505c60b08023002a02b404883a3076a1a940b8837502f60a9c1ac85670f4e206c365886105561cea40dc77d05561c923d3c74f0556225a2b3c743055621fa1acc76f10e22154365887482e3007400a806f02c20b4c16a83470bfa05ec2568ea510c21cec2e082a702e20aac42c856710a9019e03387a706b11f4e1528e528f4f0f9c2df81a7080a1b34338883c8f430b4c5fb435986b203cc3aa435986b20e1e07987a486b30d6430586c5185d0d6616983591c02214407981ad0f3e040408e4359903206b4079811d01fe1e3a05ac80d00ca1cc2033c783043622742e281ad07fe0fbc16482d301e61e9c61786c50d86182c354861512fa0d640b687a1023a046c133802910361f4c70082b911060f1c31b8ef9060202d405880b7070e019a10dc2d3020203fc10d47a192fa0b4c16a888b1d6e33a41ec882d032606542d3854d0b520ad41d08371110621dc42687d286b31e9c4be8c2f0d8a1aa436085c507fe0fbc16982d507c61e8475b8ce907b220b40c981950b4e15342d482b507420dc444188770a1a374c5ec83590d9d25f609c814119d2222a428c26902f52136080850d1093134c7a648459f52357a420c4cd191113d62e685c111250ac615382b081a313d4068483d8dfa05ea41cc2b90f9120de2e584e69063133c3e44507805e111c2838e0e903f3d047a5416f834a05040b7480b80f2127c0fc47d785721eaa0ccc1990b6d1ede3eb8e010fd5193e01984490c9d1e4e1db87f28c9f38ec7bc421f8a3a0962068c0d10502087c32784408ecf054c14b4739930225f2386c01d002a01ba358cf8503810a6e110825904ae169c14d468d899e1f3a1cac45b1f85086e40d8e01110505ee0bd821b108a1a34424801d05a60ee41db83b51f6221343528f0b106105ee0bd8851043621145ea88410d1a1edc42484cf0e7202c415c801d05aa0edc1da83b90746213435288310ece3ec441e8bb70b8611f403281a902020e5466a421b82f621445ea88410d1a024442487b70e72009400e8023002a125c1f1821b01561e4a346cc0f02f62144261883687a702c41cbc1b1018d05ee1e98397108a05ec3c983e1167918f604880c687a70f4c2568397108a16fc3db8c0f012218f439c43d387a6212231ec0b107ab06c4770840487a70e5c422817b0f262a7442083e10f6e133c39c81b11ccd0e5e0bd87930f6e0b541cb883707722f9c3b388490b7a0f4c25680ab06921ce478986f106f21814759883087a705ec3c988370156303a1cbc3b90ece06a439c417b82f6068c39c417b8f6e0ae41cb884d176e16ec386883707a61ac442283d50dae05ec09f863c87ab0fc41fa8841031a20e20bdc6b1108a1a340d0876702f60ebc41e417b8d1a05ec1ea8397109a16ec1e987b705721c345db82d5103e13a442083f10da21aa435888451c0a0ed4418468d8e1a0b5440f84e9108205041cb884d0b762edc3db82b907a60fc436b86b1108a18f65f386130c7a20f408083b90ecd18f61698e01075e202c07f876687ab0b5440f84e910820f940a0870d072e21342dd8bb70f6e0ae41e983f10daa1a341ea859b0c8e212439c863d1c791c3616a8555156d1ac61e98397109a16ec5db87b705720b541f781a707ce101436086c90daa3c4455b43d3982a1eda1cbcbe7076e21142df83e70e1a21042a98141074e20f40d383ef0f6e0ae420286370d821ac41e983970d9e3056267884897cf1edc05887388e1b0e9c41e83b7108a0f9c2df87b705720b4c16a84e9103e0f64674813f0b5206541b8883901720efc38687668f431e845f387a6981f0b541a78836980f0b4c07f810110262ff6700887a97ef1cc4700874297cf224c1f1888a97ab0b547c54bcd899a3f223d0c7a107ca0f9c44247a18f460f843d04bb785a6143c286880b1c0220f25a7c22104752cf654e884096070f2c66f4ab7903e154c2748840953b055467449f7860e36924dbc23704751c462d483708caf088400445ed835a1c4432b85ec93030a9c4e9497d956e274a47ecf231ab50ce61af83388ff3) (ReplayFast.packedGroup 6 0x454037821500ca008c0a2842f03fe1d2c267823d0f420fcc39a805f00c6045c08c82b504c20b24169835b03e607c40f1817b0b9607043118d2b0bae02bc2738fcb060e0c2423a83cd0712368a057c06705a60b543788187015e18244da8370870f16a42c3435b83c60b4c63f8d2285cb0c2469942158292072c08b811905a602d47008145056a208439d885707e6218405884cf042619240c38209829604fc42c8a9d0f290526033801d002a04540378261029201943dc81ed08e2218410e83b710b505260a28261016a045c08c823d004610bc0ff82b5003a005408a806f05921cd43d0873b0e52018c02f81ed02f611c43a58209029207cc10a830505ca343c68981c109da111c77b421580ce14ac1698d1506b6345a104c3f3059208540f88209070e1ac476e851507361abc3388613050639f21c3c4cf072a18d441b800b0de2050c0c34215842a0e54182862f1a5e188c707421580ce14ac1698d3106b634d20a4c2d31a0a0c1468340b582f6051415a8263100e02d439887af08221ad40d580670bfe37dc3638efd10260eb440783f3020217940a5813f10222a743c7414582f6098c0a287310f5e052440985cd041a02d477d8df90d6908361dd8066828b0514396814500ce0b5413082d30cae066c10688f506e21cfa106c06704c205ec2a88145076e0b54274874500ce088410f81cb0cae064c28e8e090ea61ca43a383e109a6395c3608e33042a0a5a0a2c20d0aa205ec130814500ce088410f81cb0cae03e428e8e0903560acc16a84e9029213d41c38efb0d8238cc72087c50c6e03cc3c3438780ce1474704865701f20b5427482d31c021e0c44288930ace0e1a0a4c3b700cd05163d5865300ce0b5427482d31c021e0c3f581010fda183c0a281490cb63b1432486c90bb5196e13f80670cb61b1c2ed465b89a60b246fb869b0cb61fcc71884410d6a18fc02d80610015196e03383c10fca39c43fb460f83560acc03385e50d82176e77d879286ef072c109420d8aa205ec13082d509d20b4c700878303560acc10687ab0fd61f9c08086530bb604e40ca85e506d61b042ff83768bb7194c1698e010fd6040416a84e90f06019c2ed819b080a072c30746538b961fda307c2d509d21fb40d582b305a6183c32486c90c0a061c0a0878d06ee0da42d087f71fde3a2c3f9460f8f6e084a2edc2d305aa0dc426385a90bb6192410881ef0539176e3fb85cb05aa0b4c1b586c90c0a0dde7df86b50fe601941bb87e4841b019c16982d50cae066c2ed81ab0419159e15981411ef50836033851d1c1221dc2e087bf0442087c0e586570326159c20486c11c6608340f782968aa305ec13182610822154405782d305aa02c405987ab0bb61efa304c72901721cfa2edc8f506e1159e1db88728aa3104413080670a3a02bc16982d50e521cb405c873f0e2222d2208c7af01621cc2202c51d04b90ea62a8854f08390c362d38586849b176c03441f78b860b0a0b6c1ab1f9902866608ccd06063382033c17b0142019c448874f0f9e05b47f7889682db02843a78067112205b40fb82c90a26225a033c06702da07dc050858910dd05b6050816d0f021d3c0d487cf049a22441da889710c639f4032866f0c0a1ad2126c0a10f920acc050816d0f02019c5ea888905a6173460088190fc2380407988811f8a1e920fbc0a1105603cc0a7416d82f602843a78067077222441de88630b9a3efc36386ed1bee06cc1d488810ade225c352868d0cb63f2c27387c908f60324063832700b20c1c2b340a181420ea40b680ef0fd502860bd840505a60c34700824d03ee20641698e010b8a3efc36286ff08221d7c3be80a10ed110460d982d31c02171478180f901fe0e842088509183510161d2830d849a07dc0b68431084a10bc21582d30a6621fc18683c7080a0c7c23887c1043a1d0a202c87f035a171461786c71bee1bb443482d506e61d0c43880b3018e3fcc0488eae861b09341868319078d0c360b6806710d20b542618346849b10bc215816d0772109421883a30a660ed442b887f08fa1c3403383b9076a0e8c42b86a517aa0b543a187a700ca33520fbc16d00ce21ec1d4877905a63804409826701fe2f544428747035207dc3048bb9074a216a0fbc74706b20fc441c86530bca1c0c126814b042e3ba4412416d861a05b40fb830107720b4c3528383026217f2186ced900cd07de03381f71db2214a0fbc3bd02db019c3078405061a1de45ea87750eaa1e8c3618615034e0f8c0a0816d004a0074011801505aa02443ce81f6861b0e44202830c8f4717142b947038f4620e43a3814106b21792202c60f0e06182c335840502f6171c13482c68e0704040bd82690ae90ad615a82b90f65178e21c85e30d7d183e079875d0fc204040798f070fe60ed43f2860f1d9a1cb2307c7e50c1a183c37687030fee170c800430d80ce009400e8023002a0ed418681f68f3f133c3ac430d8ed22f5400e801505a601bc352830d0bfa0dd43b7479d89860d3a393c5c31e1110160d081a90e4d019e202806710051046406847d102d1016033814f08221eac1d487eb07e60ee43f9879f0f3a16ec3eb80e90f1a0f9c0d384050d821b3c3dbc4cf0fed1046033875d082205ea3cfc2d50aaa154c3ee84e90fd91e76169850d0a1e1eda208c067029e09a43ce87f308221e7a3cec067029e)) (q (ReplayFast.packedGroup 6 0x6ac39082770e55050e11f85c102f209840df81bd058e050c2a685950aaa0a6441381e50e65050e11f85c102f20984163814304ee05fc0a3872a82ff057426787f4828f07943fa4143847e17040bc8261058e199c0ae8143028e05fc267826103070794163417f848e20520a3c15d037e06ec3a4872f099e15dc1d6835b0e821ccc749874c828708fc2e0817904c20b1c0a1866b0cde051c0bf82c90e4105fe16381e502ba02c4163866f05721dec07f818707de0fcc446887d1cf60eac032885c828f057415c8599099e1d243bd80b101fe061a0a1c66b0caa08fc0bc81e704c205740df81bd02fe04e414b81830b2e133c413871f0546050c0a38247102a093c10584111925091e13787f4830706fc0de8139052e060c0c086671c6608fc2e0817903d2079c0ae82b9042608443678459048e092428b850d051e0b0c1448c9f1dba3e1412542c3900a0d6c414428f85460c9c1378804849700ac0e042498e82079443e42478cce38cc0c0815d042201ec10981bf037a04e414b82470e3a1ccc15181430512104464f4247837e06ec2bb86671c6606040ae8213057217040c186cf08b206f409c829703ca2054413877b0a1e09241518c9f1a7e00ac0328ec283cb19b4376866f0c0a05740de8fcb03ca1c4a11fc17902ba06fc0de8847099e16f4123823f02720a5c40e813f02961e4441f828f040e1bdc2568e6d108508fe0bc8247108e16f40ae84cf0e6e02c411f82b9037e06ec12588090aee0d6c139883b10961d8c1f9850d02021c6a125c179048e211c2de815d099e1cdc058823f05721f7c13b82790ec6212c61a83ef07e6210c41d83ab058620ba123c73703521d8c13b87de82f310940bc87de847f15342a9855518a905e611f8179084a05740df81bb037a1704193872b0fd21fd40d78f4b07e6133c33786671c66091c09c8359052e09641c487d8848f057439580b1057206fc0dd82470736061a11fc4250ffd05e621287ff037e10940dd8577085608fc12581790b820c9c162866706b338cc0df81bd02720a5c0ae82b90e561f543fa87d91c7a133c2aa82890d9e1bbc1218d38847f06fc0dd87ff064e30345fd8c13047e1f52125c4250ffe10ac0df81bb0aee1094193824b034a1bf433786671c66091e0ae82b9037e1cac3ea87f50162133c0c38213048e090469c424b884a10ac19385c1037e06ec2bb815d0e561f543fa87891e96133c1ac866704963c443ec442b8fbe10960df823a8497199c719866f057202c40d786ef0496061a20ccf231a950a3e055883283e70a340f9828e882300ac5b74327864e0d64153878886b706fc0dd835a879b25dc42181ad0ec50eb60df81bb037a0a6414b85a71c29079625681e483e707cc71f439b81f2095a143c2870d9d0e262848f1086f71b1c02c8e7486ef02cc73d436b8366399a1aec1af1f990c9e3ef87ff05461f620b2c1af108105760ae858b09861eea0aec7a90fa21ed41b58785054e06943e5835d0d6619bc33686170dda0c9c3e381650f6205743e1816b87ca05ba0b2c7b5054e06942e5813f1caa05ac1f280910f761f0c0b2818d095a3fcc3de435d8f6a06fc0dd826101de1d5c134826306ba1f321b5c0f30f510d7610f87ac86b709d410f4359837e06f43b3435788860c6a0ffc4c3015605920aec15d03fd0c9e1f381a7037a1ed4359866f0c2e1f4c22987b11f2a1f0a171c2a113c90b562e38e7a85a70b8c34b86a706ba165c60142c981fe182c08e42b59fe20dec6e9429f810a3a5a10acba314220f945cc420d8a3611ba104c2a5159107fe0df81bd0ad60a7a0f8c5cb1f3d05ee0bd8ca9060e36020bdc305060632ca033c0651cf500960d58e6b0ae9005603383b700ce009410683bf0ef2301c42d80150e8e0d6403281a91d623b320a4c5cb1fed0096012817a82330c1c6ab40af83ce17f2012c0150cbd008e6528303194d007618283091acd005603383bf015e0c0400e801500de05ec011877d0b96052423887590e4a087471480250ef21bc408c876e829302bc16981490bf9009601187590efa1e7c0bd85cb04c2019c218802505a60b5427386e91c661c943778e3d039607bc0a4836906d616a40ca819b053a10144db875c829305ec011877d0b9602bc18082610eb21c94267814907021dbc08c86490de2390427381cb08e207b20a4c06706a60edc0bd80230e4a06bc3be8759099e172c05780670a560b2416982d50ef22d347df821d1f921b1c23a847b0a2637dc3b086b50e260a8c1ab8307064e367a0a2c34f06f904660598067075a02bc0118431084a10bc215869d1ce20f1429940b586e20e02057c023041a1da41df80668047019c1dd802280bf133c1bb40438b9e152a011c14505a60ad405a8e0100be008c410873b0f72215c10481a901620fcc08085e50bfe0322011c05f05a602d411e8023028a10bc0ff801d002a045403782c905aa02bc0f18119191a32fc65c8cbb192a3314021845b03a613b424f84470bd104661698119199e32440a483948233019c29582d3088a0464281841909da323c665804303a605267c28f8082331be43168f7e815f045402f8067016a14740118145085e07fc13082d3003a005403785fd00ce0b542ef854b088e174c1c0835303863c8c3118cbb192a19fc7aa40638d6a3a9c377405f80be1ca403287b880bf052405a801d002a) (q (ReplayFast.packedGroup 6 0xe62353c6a7190a0c2467d427184e239da358cfa919dd1a9e6768cf5060e320a352c4a30aca0792209c4130a46079231ec63d170d19f6587867d16fd1a6e0d688a88ad715ac1338b068d1b149429081e4895312a41cc46839b9a30aa2e2c5c30b8a2e7a1a2cceb068a339a33ec267132119de5268263129d196e29b8d848caf000c5e9830918510b96691865705ca325a32bc303060a3272304c2c30a9505ee0bd86091aed195623781fe80873fb42d380428ca714742a5463d962a099c4cb42558396012424082550a82079231bc3a71d1118962d3859d0a95183e11280268c1336241848caa868b0c24640420b8586082a09bc227047504d61a2837c825304d4094819c825704ac09b819c8bd3035c013458583fe16122f0c2bb044a144401345db84ca053a2ebc08f004d16de19383d88b5f3cf40e040cb965e25e406545a396da098c59345998afe15f46f245959e021a8a091c4930245160e2408232896b15fc25a415782ae0ccc047412d87ce0f8450740dd80720494096851101ba02b40b983fa8aeb022c19d456b84c609a4591456781760e0206ec0130a2200e406e80ac8ac71124671455981e204322a9c089033915460ce82d501a5013e22181c2800f001c027435b800e0d6a069c00701a51506003876c8973001c25c431d800e0c72299c0070bc1146e0038fe28a23001c76741dd800e0772281c0070db512060038ec688d7001c778422d800e08b21fdc0071be90fde003846a8417001c1054399800e16da0cec00703390e160d282a1148a395217dc00702e6034a16ec007009e0bea003c00705b90b5e1c285110731030e0a087da8067003457e40078066001c08a83f70a360fec1e383010a06311c21e80c31e42314c61f853709da12042818c47087a1b7c36e86030dce0b5c5e88c5287f32b0456183e11591001e2818c47006616bc00385a30a9610f41fb83f91e42314c29b814f01de03cc49b89af07c626ca019c503188e10f40038c17183e00cc671867d0c5a383a28dc503000e168c2d7854a8a33072c0f6450383d614647918bd718a630fc27683f707f600ac22381c90c521b9c281852b078e0c5c61c45199e462f5c6298c3f07ee0fe407480ef00563bd421ac43507ce0f844ef4517887a145601f83fc871f111c7af400783d2311c21e80071e423092003c007071e14547908c528a2b3c8462684f5838618a431386e70dc6141420d8e1c89df231c46183e11189116e22d8a16871f15f41c741f583ea2aea269c1011e0913262648a2307c2286a264c3e307ce2eaa229c45315c1126e21a8af688f70aec1fb85d10ac20d6a22dc9ef13f51166779892b054624b2229cad915b510d64f083e515d910ce2fa8f2c87fb3d3c01586230c56189431785f10bba187c11e83fc886302444b3442f86e62b7a1d6c0b1075910ae2738437084b3cdc33f86e0882319bc3648fee87fb1204793806880a70de420a404f80a6013a1e6c0bd004d0eb60d88e1685d71a0c175439b94762ae455e8a9f020e2afa1c4c9c313d227fc0838a0086f706a40328e6316590d6e2328fe4802b00543b54359802a3ef20e6c01503990c9e00a856282af00540ab42d5802a3b6a161c0150a310a2600a8ea084d700542a04113802a044a127c0150991092e00a8f5c81bf005406f4247802a126a11fc0150ced037600a80dc845b00543fe420b802a38e20ffc0151c5d042e00a810a821b00540864027802a009a0f2c015086906660cb819881cf069c07341bd835e0b1a0bfc4cf106d05e62e184ee82bb06cc713406f886601ba0a5c5cd1f7d051e0d983fc828717347ee40e78b7e160a037c5210459006e05e8fae8027006c39e801b02fe21b40d78013048d006e0a381ff0285004e00d806f002605740df81bb0e561fd40d784cf03ca3f3413080e70faa0d6c725814f1f061d6a073c26304ca1d6c1e2814e8037004c3f7872b00361fd2037c0130fbd006e0d8815d099e02c40de8fef1f921b1c2568df70c7a081a009c147037e06f40a18e4d02ba0ae400d81bb0026092c105881d0e6e211c05884cf01ce0a240bc8763109606dc2e881a90b8609ac41f83f10296156461a880904de01ba105c1bf02ba082c07382890efe1d3444a81a9099e07947e682610475082e12581bf01ce0b0c1058721035609a47e6866b059208fc397420b8586039c0a381bd028606bc105824f1c4e21ac05584c3040d093e073820b035e09a412787768417051c0a1801b0376004c105826100df07b4722806e841706bc105815c8587039c2e3815d03761d243bd80b1035e09a4163866b05920b5440a805904de07b2127c24f0e420a3e134865e849f057426781bb01620794712826103da0dec7f741798512039c1e681bf037a050c7268843103a1cdc3b1884b02f20a1c1278808851306fc13c823a850f30bc13382c90d89093e421815d01620fbc26782b9037e06ec2bb835b10763fbc4258bd90a1a0a1c36040e781ce051a125c1e90849091e1238e7c84931744715424782ba133c0f2423f84de08ea105c4cf03ca3f320a3c17f028e06fc0de81431c9a082c10384c30f2e0a84411420b8286060e102858a82ff050c76c883282f317342e48846828f050c0a384c3095a20cc3cb815d13ca21b20a3c58b028705740bc82610286213c44c8751099e172c0d78182828705e411f8143035e) (ReplayFast.packedGroup 6 0x13fc32f8fc9099e28ea401c803040608e47264803900620362ad830d047213ea401c4c3095a20341da80f3100620465c68b53141a2794536480390062d4a406c013101a0d62407c91512062794468480d89860e0c18681e90622077c32a85a108dd0c362cf830c8a8714b47d243378a860cda398c2f30e61201651e8ad311c6201455c47fb8ff61d9a3e5c7d71f521f2a073c0e716691dd653b8ba5099e1dd2404c99513760a9c49b48079bb60c2466840d19b7e36bc6a380d11a5d20160d787d8900728343ffc2a116811fb63f68cf28be7102c7e985f28ffb004c25f81ff0b0d1fee6c78df30fef13e477747f595862a94520896309322bca32ac013097e19523f9c7e70fc31f843c783090fbd100e5be899308062c4211ac19d052a08d232ac5870b5219523f7c299052e16747dc47ed99ce33e48068cf08f7b1124223843d1b9105263de8b8713762f24599814912451ef623e8b31170a26e43de89208fd72d7c53c8ba7163a12644d047d79f5235ea3eac7d517023f245c247d58cbe1f521c2c7d7070a02642e0891e8fd328345108931143e23040fb89ea870b1f5c04c838511f51f5e48287d71151193e6c68d3f0c9e36023f3ccb11afe0c246cd46ad8d5a374a3f2cfa91afd1f8666e8ca11962326c0688cd28fbf350c6948dbb01a236aa3a0c74116bd1f363e68fcc8fbb25544b482a312ad1f6e5948bbb135a126454547d9899e3e923ebc40311e505560aa83da8fab3e945e240b5867e02d23e8caa906a91f3e2e48bbe8f9b39bc27145f79f5236046738d1d1aee00bc79685f70d7d0e5670683948f97349c6a08da901a236c22d8cf2d013e01e468f44138b4e16b42d884128aeb12942ba47c9844209c42d382988f8f2d8c5a28a1c8f8b053c4ae826915791f0e1518e788bbf177c6ec8da7060e37223e0c90907ce22fa16ec14f158609945524007800e067416e80bb004d1efe58b8b5304ca2e3a2a9c68d1d21021e043855285fb053c55082651571057e06b85328233099c57f402385fa1b7400b815e803b046400e8022823f019408f47bd8b8e3fda3ddcdf105ab05dc6f782d48f7301940d88e0718550a7e1a0829e8f6b33646ba857d1add044608887b48217066c07a810a8e4b1c9439447b795723d5c0a747b5817a3eda3d9cfbb11c11ec649489e9125a099c50441199ac2046465147af925e27ec508828f14291eb65b18fd1175d1eae0a78ac304d2258a3d4c0e102e6001c01347a787ca2ef2307cfb50c1e0a62112cfb50532089414e80270326065402b45118152028c14440ad8a2202b2394cf650475116622c8729132e0a844c2477f93f21dfa234c05508d11e9606c82328f473ea46a547a18732140c26c479f9f523582348c68d04b911a666482f70d2211a412e435b87320d6c294470381ea1c0a3cec3e512351e5e2678fc8846b036411a4369848e0da23cacfcd058e2e0c5e1479395620a8c57b477f8efe2cfc1528b868f232e445a982a714190ad6394877f056a27cc51282a314011e3e7918dc08f1b2d2c5b482a114451e265af8b5907c22d5a3c3cf95039d1e167878ad6832310f422b81908e5b3ea46d9445388a61cb23c1c4cf099a27223c0cabb13b20a9c570477f93f228223bec2ef065e079211bceef046d1d1e11a8c630a65036606c87468ef7360c6c285791afd12a6568865f1571129e25384a88ef33ea4686477784d2053a2f3c41f0bcd18262e786088eeb2e944cf8f7516b91dbe2e785868d670af4359476d9b723bd46d842918522317411b476b96b6197c5cf47698d46163425543cf80ee0f3a3b1c2a716691d86123836e8ebf169c2d4846e8ebb287c5b28bad0ce62eca399c5c70e651d6e34682888eb32ed45b382a7144110b650f8bb3054e2d920bec42d02f9071e1ff81c68dc304c4370473384d21fea24cc1ab0931044e2938112844f1594113406d89f21cca035c06d00d6004c0134049839601223abc3f315e9026e0d1881e805b00b404d41638566058a24cc4cf09310dae266836a849f06fc12747559502271c1528a548ea72bdc56182a713c11cde5c08b7f0b7624d44c88b7314ca2dfc59d8b6b140a2e04286810105721cda3a8cfa91ab51d3e12b825d037e1a32144ce8d05111d365d489a104d22d7a3a5cabd1d9228ea33ec26904ca25ea228c4510cf91d2658c899b04c62d623a3c0db03391d163a289f4844f089c14c47459f261cfa27fcac309fe2ac2072cb591fb22e8c09685c101c91cde2aa87368413082455547438d460aa4721474185422d0a39fcb3713fa0a945b4473d93ae2ae41538ad68827104c1cc40e7854a039a39dce01078d1cde09f88488e6b040447744b39f5232a21fbc0eb01bd085625981c8809301241fb412d842a04b450b83e31739042e0c9808f02151cce14a80db046d09c611082708e63148c237472f808200fc685472d95b6026455d472b95a2393c55c472988b224e216ac05705a91c86390899f12de09944c3472589f208ea390cc7704c609a458d471f93122d9c6e98b608e3b2d4c32f8b8a8ad73d4c2b58971131115ae2b58f508e231a3473b470d8e0e3bd229fc5c30a7d041e5218aa715c6041c57441c7838e0f9c1f08a268ad315942b481cc8e07038c01346f99ab614dc6dc46e180663062095c12b0d111b7e1f38a028dbb001c17e46db87760ef413e46b38d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x80c160814307720e8c1db84ad04c208e414c82970a9a04e43c8837504de1dd43f585c305de0a9c10442ef94ba24045828b55130e0ae405884cf03521d5a160c45b0e821d8c13f82a508b5050e5ad8ba7054e284a072c7d703d2079c02b87e507720ed41db8203040a12b40ef85b501ca08f413e80f30472204419f84b31e4604ce0148d091a3a34f46bc8d7d007e0f3a072c7070f7a0e3a02bc1e7040608140f480e50266015c1dd827504f2006c10182c10fae039602b827b04ea09e400d84ad04c203943fa81430cbe2384769895681cb015c13a827903d2077c00d81e7040609841dd8bff0ed60e0c07282c18e7a1fec3c240e5802612b413087e501ca113c265801505823b8c3c442098f06150a072cfa91b02342428b8ca881a7364c6568ec11b0d033639c820913a5015e0f38203040a098402b80d303d203940798277019a04ce6ce812d99321c1c79181c10c5617ec64380e7979636ca066c4ad0fae24d43d786b102d20332072c05703d2039c13e80e901a6006c0f38203040a09840728d9d19321d4c38387bd038a18ac64385fb0c062f2c70c814f013236d423e8ac481cf077c11e80d303ce081438387bd038a188c315862f0c0638646da8d0d0c3e32f2072c73d0fad03360728a5d16b603345ac40e581322e7c3ec8a7481a70bcc02b83810266034c079833f0982006c0f38013040612b40ef81e904ee039400a82470e620f1a072c261044e3b8c11c83c70722147c27d854d01ca1fcc49982ef13ea1dfc0a1828f1da61f02072c9350f5e1dac09680e50fd60e140ae80e685e709bc09942ef995e3c8c3278d851a7a0e346544287878e0bd41d041338036175406984bd0982015c0098381026609f434681df03d20a1c26b846f05e60f1a143c013002a0f1c15e85771c020d9424040d380ae0e0a066c4cf0801030e0b480d280af030c10282ef01e613040f38057074a0ef4180801b040609840f4826f063e1f5c11c82870692004c1138f951efa0332143c9350efe11644fa8b83050e197c2698b0a819b1df406642ef85de030a164c2c9058d0c4626786d485df006c1de84ad04c2114a069c2ef1271030e02b81e703d2077c18087790f7a3ea46da8cbd08ae145202bc3010036079c101820504c2077c0f480d3067e0dcc1de83a50622015c13780f31726130400984ad01ea0cd400a875f126a004c1ec822501850cd649a80130852089c2db80c3818627d419a87370fca12cc3ca87db0b821cbc33683e50bee1bb47f98a2a818724d40a1865f081213ac40b86c707c6030c37684031fe62ce202bc2050406004c0f381df01a60cfc36d84bd09820c441de81e9060213fc6f88def031e03c407080570312175a27fc4ad04c224d427f84c70a0a205456145058cbe3f2456244ff80261a3400d85d503ce12b4359846f0d4a204a275c65f140e1e0c7e442c9859219aa069c01b095a09841de80d308a703cc1fec93510321d741fe865f099e29f21fec9351032150c3ae40d3840a080c0f3801b03d205f40ef826101a60d547ca8452866b1f5454a84cf1789034e1bf86db057a0c441de8301002609841fe83630496034c07880e1004e0cd422940d3895a06e4069800f0f0e204a1fec3fd0f0237c46f7879b04bd0f3656d865f15750e1e7d385bf0b922f22177ca35144a3c1c51742318ada3df40e7422b81760f320c7c0f10f75057e2a08fd30731006e00d83b703d2130c0af8383003614ac2b781e7040a098438e8c870a0e16820afc3bb003505662fe8aca8037006c26181e7040608140ef81e902b23b7c1da85810772174418682e30312062c0c78e0302be09bc1158d9d04622d1c3c7847d169108c640187e884571f5c5a987ff0fd1057e13e815f04bd0566118815904ee07a400d856f03ce081407982ef0b421c1c1158ef504723522177c7af0fae1ac40b4872c846307a400d81e7063e056410183010986004c11c87cb101a0bbc19b415983d2077c00d81e70406081413084ff061a130c2b784ad0e3a367464387070f7a0714311862b0c5218e430186e702b21684115850509d60e1c11887731a810e1e38583c7070e3eac2bb45a19bc636e41848cda82b33264261827f1f2a380c0ac880b039e201c6d444ff8036079c10283010ade1c1c7d4876c871f07147d486231b0234247c88ca8870f24d427f42ef85de0d62171c5a1070d08ae383844703923c641c7401b8456102c2c385a90b56158400d815f04560814206840b0b0e16ac26183b9003609f42b087fd095a076c55d8aaf13b22b741718a3e803708ac20585870ac216a43fe830d0772006c18081e9098615bc0f38203040a12b4079823903be09bc237837d06be1fa43f98803068a32bc40780951e463bd46c2480396922d1c32ac16908fa09467918cf48457006c18084c30705006e26184bf0406200c00d8f951c9a380c2b0819502b2073c115840b0b0d08ae009838306fe0ef4188827d06e208ac12341db802637c46f780f11dfe076c2a8401b900612b4130801b076a201200dc30d100607a426181e7002608142568261026609f415e81df07060dfc18886550b3a1684237835909f6094400d88131bde03c42a8819f102a20665b28a5f0f2e2d8a40bcb7109a6263a40ac65f15e61f64520481384c224d427f83fd9f5234246c08ca90f7a115c39783fc8b6b3ea467344ff8b6a) (ReplayFast.packedGroup 6 0x38da1c8cb5b071f39e45cf433b87ae0cea0ffc01303fe1dba1c4ca111cf227ea104c25d0741036606c8208870f176c55342098f4a318c10443859d1207b2168c47d05a106760ce80d901110cc626d8570828f051c1984355828e0d540d4890486ab051c1988990868b1b7c5bd433981e63a5a19bcd7d079635e2198c1b10d35082610485828133238404c88ea85f714b449642f992e6262a12fc25f0aa50a666f782988337066c56142f185f2053a12fc1890e2108a6114825e81870eec06142919b9e335c7608ddc81cb03942d14149832e0522099c57b026502260448290814b029477642eb87fe0e1a170c33f067109ae0df85e883e7164c0f94255859a0baa128c1bf0bc106260df82548293062417d4133887e13d2061c3bd0185042e0998a2d146a0f8451440c3876a030a072c2691611038e33b8a688187081400d80c301ca09ac11d83a5066e0c0400980e3090a005411186b10fae1d4439681690f61038e1a480e30602004c085814903da01ac03886b10fae1cb410bc1690689042e07180f5066208ac381806b05e2092c17740c381ca0cfc1b983a5066e09ac18084ad0026130c25e84c1003608ec19a82170406072c085825106aa1e8c422819301860b821aacb83126a1ec41c28451071e250453585ed1491094649a8301095a0d5412883850efe1e8a085c10b079d09462568355126a0c041108f01070a21140998250870b11443cb80ca86ab2a5c46c894f150e2a4c0d48bcc868b00bc2d7433781e609aa19ac31916a10b3e00782ce85330a64013c0f101c2009a099c13307ce0f8c5e0426b876a006c07284c3060212b40a78fa7066a1d4418b826a866b053c3d58ebb057a0bcc0d88796862b19ec05442ff8cb636020cfc0590a31064e7d48ce4829307840f182fe81cb052407980e48293006c07280e9076a053c0fa819302fa03942568fa7033e0d540a48e13057505260a480a9028e06c4561419f840a12b40a98177033e02a2170cfa91ac90af619a814e84d70c640f681cb0152051c51d8ac5177e2382054c815147602a456141938036064a12ec59f0825064e1da80e501d2064a129c15102ed064e10280e5095a064c1868df10709064e07282031dae081425683551b1e13dc08782bd002603c46f78df10aa209740cf81cb079a053c5c187ab1d760bcc0c98bbf051e28ea0cdc1b111c1064e4b287971275056e0d88c1081cb0ed40ad84ad077a24d4072415b876a006c180823b01ae064c0be8f61033608841de80f5074a0c540ad831904d61d143d1415b860207b40e581d504a6056c18f82e107221f5a0adc013004e06e4256837f045606740ad83fd0f5a0e242648230862b0c0418b840104d70e243eb419b876a064c1de84ad0ad60ff20c9c01b0476035c00984bb097e080c10284031f361a341ac826b068a064c0cd8315063201ac0478761066d100e102801b06020ef42b5840306321d42201c3010ade3ea46ae870d1ac9100618083170ea10f3e346826a87230b6c3bf84590da61d5405884cf0426191471986a90cce3e0c38f438987121dfa1c7c8a501962efc49e438d83c633221c4c45904d21cfa1c2c25b05750d1624281d703d90cd651d826912750be64ea8269124d0bce562826912c90bbe18f8f4703d90b6e7bb88bd11fe0a8446342bb92b62a8c55d8a3f09322b7215ac91911820f94489429982a2023a12fcdeb004d094651887830a862822118cf231afd082615d822e836f3cd40e1415f9b0a362c1828cb6829323ac45184d311cd04e60ba87a8818715f406141338f4e2f1a096c4cf1481039656d8add0f2e28fa068c1b71bcd02a63cb8ac480af028c05480268037081402b813907720edc10181e7003607a4072813302be09bc09680f307720e8c1db84ad067e0dd413082390fc203441288169071214b40a489371462273c24c89ec8293171c29e82c70afa0b4451940d1829215f479180d082bf36741a28f230fce0cfc6c08d1d1af21c1c0e086230c5619fc2fd826f1e6e16c41f281488267081410181e70036015c0f480e50272077c137813302fa0e8c1db85e70a5203cc1dc82610472057c252825f0efe1b4c104847d0b8617f417082b504a205a43c74209894a097c180840b06fa0d7c1b086a70bbe0824118425f9f2a3df419d42318da6116478582d102d215f40b68a0a841312940be877108fa0e643698f950461057e3f083010fd210b432a8758826705f41d183b70bce14a41808d9d02f6195c205840d06fa1b740af835f00da04ca09cc13900ae06dc10281771bde0ee40098df1076e09f415e80f10aa211ac0b083a30406079c00d81e901ca09840ef824b0412130425e868d04be17cc64c87070f7a3c8c0e4862b0c5217ec3738f2d0fd908266f881b7095a05f43e8825f0a12053c1048ac512ca3e64574420988fa138c5f0853e82670d143f382db026632a209cc057076e0ee41d181e7003607a4072820505320bcc0a782ef041204e412842ef93aa0bbc4ee42f387720e8c1808d9d02f60dd401982f885330edc0a7878105310bbe7cc892685330d1416d8d8108fa2b72104c1690f1e04e623e8f6281cb039402b801b040a0ed409c80f3036e082209cc13900ae0ed4072801b04060b0439e82390fdd04e602b83b501ca006c102840d027203cc104cdef1be211ac3c2413981ca015c1da801b0e7a)) (q (ReplayFast.packedGroup 6 0x2fe41928c6505b22f8c62882e118be082c173868685c30b645f1832b05d231f463682e106be005c7c68f5918f10c9662883250d2a0b9e3168e1085b30cac16c804b1bd10b667978c5f18a20c0c17385d90cea0b62195c2e9018631f218bc68f06550ba67d68c5084170fd41f98041060a0ba20cec065094e3aa408d405180a207540ce41cf9f52328a045c44b067e1294798831707060d8c1b085d10116082c0e7855f096511de1ae8e9b08ed134e0d78d98838b110c70f81c4851b04fc146412991c62b3455c8fa115a5000e00181288257000c095408b8006022a043c003010d082e001820a81b3000c06c419d80060672056c003015904e600181388047000c01140078006001a1adc00306b5132e00187468973000c25c431d80060c72264c0030a6512fe001851a83bb000c0ee44b38006140a116c00304590e6600183988957030c10344a783523aca216c0030a8a10b2250cfa91b050ff6775847d07f912661d58b168927068c0d2890287ef3e8c1fb447b84f22d3a237cebf147511ae1b9835080030a04221857f092a0ab433086630c7218a40fc800103910c464b482a7124d05be1f2866f0c2e05ba17dc03906a10be615c831081cb039417c89aa834306847e082fa8597071431586030595059e03b8166856f0adc2878bea86b333fc2bd8d0086ab06947b94213899e084a0abc6e70e0105267518f4501e60522010c02102ad01e622180788293000c0a440dd800603720a3c4c306b1036e1aa83ff028d022606d808882b706cc0ad418f8026063a112c0130449116e7128794827300e409c443b8026183a0abc01702ad0e561ca8c7a86db0adc2dd850f0b3506860d081a3034a22a21b5cded03ca075c119425d84ba0b0c1e3435981862b2c0798b53171a242c2e584ad08760d647a5866d0dda3c4c536435994da080c00d8013097e12b4506804302d2089c7018f951fae0d640ca857506d6091c1b6436b962e2d4c5c6837d17121d441b584990f7e2e2c1e2899886db0db41b8847b070510ee5a98b8d121606bc2e584ad0e3229b2212c4a109b10fee2e28ba10b9a2d721e7c3cf0b9617045d943cf96ca16f45b443cb87ee3a8a002c30908760012091c3cb084901e603c8e5d0246124c22d83e51d090d1648b88ab12063e6448841899c2606246644209821a08220e3c1c71fb50c6e1f3879c862f0c5c1be42ff8f6a35546a785791aa508662ab8219158d0bce0eb855282cf00c40b342c988a21ec41f1897484970bfc6a541f79a9a364c29b8d9682130d145bb404387f608d408482a1008603bc4c44109808625fc08483bf169104260848b4100860ef44bf4109966e010c4bf8b4707f6092c3c681f702122c020fbcb47008625fc23e8b37046a143c1328af907721f1a084c277060214ac47c810914aa067e23e80b11ffa067c32041098212004c03a83cf0896391c0f1870a8087010c13081f7046a06841fd827916920bcc13782c9160107de02183fb04de07dc5a34043822a010c18d846b018611b60ed8b5288d70c6c5a38043169209a4012824b0f1a12ec25f83fb002603e407f83cf16010bce2e18b468087092c3c6804305e608d4150846f14a908d646089fd168e092c3c683fb046a2d24235846d143912061da8a0c846b09e40ffc04304f2004c25f84bb03fe1822021c235008511be0d5824b0f1a0fec00984ad097e12ec5a38609099e11c4270826316023e6c0e6446d876a283422383b9126111ae5a488c108d6283423e821d138d11ae23583bd126111ae134840182ba23021fdcabb13b20a8455741f7960207dc18dc24b0b161e320fbc2f31692240c06181f716a50bce125878d0ede092c3c6855b0aba2aec009827905ab073431242bb81223b52125c24b13e227f2125c2a717bd06d613f86a2805b00b431586030ac6351a016cf811a8d00163428005005905260198045001a05240ba83fa835b01dc6fd85f90dc63ca404f82a50635022e045812a82b314742888df1080902a62c580f30152078406186890986006c25d84bf095a004c01b875b057502a600981b5097e12ec261801b03da18240e5817701860e0c25681590b7203cc0a781ad01523aec15e8bbf05e505660da801b04063b5c0f684c30ffa10a40eb846d0e5205620dac1b50b1508d600985cf0906121c2c241b581e206d425f81ff890607fa0dac0f3040a130c061801b1ede118423184bb097e12b40098df10d2207ac16a81b505750856221821483b7240c52f8b6716ca04844c44197849609f20c1c08d06ea12aa0bbc1830b1603a42618edf081a05dc0cb8def1be203cc2e883a320121ff42ad823503b62aec4ad8add08022c7c012445b805e3cfc70d445384560a242d687f906e11126168835c87a31b1c0c28e74829b06ac28682690a75048605884cf06f5033e13485c30a1a133c05881a9057204041f98f831dce19ac33786670c161aa40c386cf02423be403d83d1019e0a2c02d80610299111e0d480650b8e09a47fd8e7a85a702cc38a82d30bfd0fb61f68fe8885b129c3d04413892a07e2204c9b102fd06de22381b680073c8c00144039e46357a200c26315450e1678e83848417112c1058f6e835b06b44b181ab15850ff62cb8bee86cf11941b341ad835a06cc4ab430b88fa2cb4332830a8677115c0e9419986e2022c19d819887af15847f643cd8892) (q (ReplayFast.packedGroup 6 0xacc7f88dd3029a143421c8f5b08aa13f436c85dd0bb218841d486bf09a20b2a195ca5d0cbe29d216ac58b0036004c3b7855d0ab60b5218fcf670e550bde7b8827d06d10bb612380b50ec10b4e1b7834106e10b3e0d586ad1ee50b2605881a30dfa0a9c15dc66f07e6181457742979c660aec1084035877200d2148c4cd0b9238c2057cf230c3a1ef40e186290dce36c46da82ed015e1be213ec4611edd065e22f8f6e82eb2e941348b5a82e707a41c641398dfa19a474340d38dde2ad410840a385a6365a02bc29102ea03840098173014608b409c8057015603cc07480d307060dfc1dd819681a705d4070801302e6028c116813901a607a418f40d3815609f407480d3078d0a460ba80e1002605cc051822d01560edc1da829706fa0804148427d8146004c07483a701e604e4700827c8523006c0f48175081e16740b9829d0b16028c06e801301e604e42fe87850fad034e0ba8547081e152429580dd00260984051801b0b1604e414885fd01a616645d182c7921e2d7c0ae8ba6852f03a407980270272065e05e819684eb2d7c73c8ba284e72b141518ab280430d7c1a7400f801e0082138c5cb04e1095e23282f684a709cc13a41539dde054c27c8296837706ec1b5422f8a560b220ccc1950331088626e832a83ff094c16740a9858e1c9425c408b845e0e2c08740838442095a040c32101220d3203fc035134601fc040898913523a740bc408181e6256a038c50b047d00d603888ab131206bc03f89a9134a020c04083b7134e07d42b5847d128a10240588641054600d2041c26101030edc45589a5131211244d3407f80fe256c0ff8083134e02a40bc8989134a022c4bf80810939022e04585612011022e4d3895b00fe02a40bc8493131226944d1808307fa39e42b58b4f0085020e0a3858a810319b437689a51fc2251203fc01b0b1501c61da8998806b072c14d897e800700d40f582050006388404181e71b8e35a46b98d611a363e040bc86230c4e18e43718f6d1aa1000e001830101163882001ce2100e2020c03f80810802081400183f88803388434480c3010601c40f383f99f521e8c68c8d631a4a010c13f81f90c72188c0e843f58162017e10e8fef08e2017c36043f3816206bc2e58f4b0812199c238805f9c66017c0f643f1958a1ddc4b24387870e2b121f7c20709563dba1f5ca3b120e053a1e1cedd1a1104962e98652808f049402343c183ce07ac4da42898a3a0a221d8c14f12ca2b143998ae88293012c0a4439f87ce0eb2189c46106250e7605a836e8727119c212438b8b3e169c2d68eef09910c4e189839e86db2b444758a4115ee2bcc4b180b11bfa1c5c25342f386ca0bcc3d9846f0ea6087478f42f39cf20bcc4f081a311d50d964708ac51476087456142f39cf229042048af284e3171c2e08bc88467128c25c422f845e1fdc1194119823209c2169cd950af23642163c569097109d6009841f084e0bca0c4ccc903ae062208cc96b04d20462138c983167d08d66ef857b1bc1038e071893d1e65087e08081a900ca0b4a0bcc27113fa05e450e8401143d05e613889fd043e171c13a8931118206bc163866b0dfe08d450c8a1f02f20f0c5064275843e08d450c8f99090109c64fe8261043e099413489eb126227641388a1d0786283450f88c1043e271c23e81af0162190420481cb0536010a138c8c1143e39e47f780430d821f2471981ef1c7a271a11ac21f13fa09c41348235126109c610f8271143a3aac4fe427193fa087c1d7893104ea09c45064275843e23041d58a1d13fa0ec4498826902ba287a10fc9fd043e287c46087991dfa39e41b28042843f28745108a1f1182087c1e08a0c843f0f14498806513fa06ac2e58ff713d609d44ec89c7099e1ad40318df7039619b410f8e7d0442010a138c447118108d61d98a21075e099450e89eb13b2149c13882351cf10d9628989c686c7126c73c83f8829301141b840dd81ba052218dc5790afe3612028c4ef063624741f1891e809b01340284361863200421adc40d037108a61ce835a837f06fc11442f99bf23fba17bc36505ed0a660098298806300c417c433180620db215bc031056d0cae0188330864b00c438d432380623ad218bc0311c150afe01882be82c700c40b1430580623c42181c0310c350ba601886d0830f00c40c342e780621792170c0310c250b66018859a859700c436b423f80621b3a11bc091069d011e0238ea284171e143b3873c82cf152c312851d046d04ae009823e811701fc040812a80cf098c03340319e46059c018808b05b20fc41f78be9189631042bc83231866082c35b83eb02c20a7a105c2d90d3e0e2c61e416785b2022c6358c67186e401c35c86790ac500c610582d902ce00c421f82ca8417059c16c8c41200e0e4c35e41678116312c16c808b18e20e2c35086792015022e10282d905ce081416c808b04060b82045c2030186004c10282d905d20df41af816717e6310462b8f890c4617641058bdd1f520c0c0458c7282cf080c061801302ce0c5c0b48be917da3ea4181830517ea022c5e743179e46308a0b3c31718462f94602844502cd0c5e1f883ef0afa0fac35e862d1f123e045f442e784060b9c174cbf11816309c0178f890c5617ec5e58c6685cf080c19f82e185c23c8c5f442e1805e3c8c6048c33062e383a16cc2e918fa) (ReplayFast.packedGroup 6 0x36c00d808f03da072c006808b095a053c7d381f70ea611bc3d980b11fbe2bec4f18e9d1589003602a817d098212f410182050116175406d803300360cfc00b808f03da003c006801317b616cc076873a8027036c00d81ed0396004c7a380d9025d023e02a847105e5003e0078130802f03a46f8825d050e0a62007c05502fa0cfc26084bd0406081404585d5003602fc2148f7103ae072c06c806f01fa004c2b3808f001e005c5ed815100aa036c066817b063d036625683eb070e23743e782dc817f01540be84c1097a022c2ea8033095a08b400983eb070e19ec17e82dd099e03a40a7815b1b41015605f808b006601541ba85e71ede0ee409a40bf87720e8c045803300aa0dd4565834500fe0f3c08f846c80ab02fc1dc808b029e00cc00d8ebb0f6e0fc40cf82bd024201540f5895706220a5a05fc08b003635b40a780bf15ae2bec4788449159102fe00d8d4d0afa35aa045c3b7017e022c06d8425009e0fdc20740bf80360edc0be808b0066036c21289b5040a02fc6f783f7073902fe00d83b701b605f40458033084a0cfc31289b504060fdc1b8819507be0a7406680e681170efc1db817d097a07342388203095a0db417983650296054c73c86c70dda138c1398afa80ab112c22e82f700ea13141a18dee806708141b480c300aa035c00d820300661b840458de880670154061838106fa13045ff83b9081a07fc1d184bd0816035c00d84cb01a200cc0d080bf037603640f6874f08e212fc07c854d02620fc43db8ebb057a0bc415c84cf0162058c0ce8175062e0dfa02ac2a9077201540c780c30416006c33d87b708d202bc7b7819708c60962105c01b11f9063e1db82a880ab030c1548bff077201540f58131026b067c3db4131803604a6791838c820f3c8c6b040558552030c083801b08160df425e84c309820ee45ff813503da01541018393025204c4290825b05ae15946f880cd02f61edc20c4129803619ec11a801d0415041e00d82a9081a030c1dc8bff074604d42568471161a065c0f1818f04b206841cd867b02521f3408342a9818608ce1c083688417051c105419f829e006c15e8ebb07e2067c090895683af006c06d8f6f03d904c60eb801481b7036c6f440e786c608c206dc0db078207ac0be8045009602d420780e681b704c4344817d078e036c1aa8c610a3e148c00a40db8262078400d83c71992036a10dc47d1cc907f610d8fee8313130c0bec0c307060622095c17d0bce11fc1f7812b0465062679180e683031c240c083d481b712b406d83148027006c0098189078d007e06f8960802f005c00f81ba83cb0aa40fe81e485c30794116838a84a70ae405882e0837b133c0de40138026094a07ec01301f9021e009808685ef004c17b42ed80260bb2054c01301510976009825c86ab004c1e5420980260822193c01308a5009e00980268457004c11542e580261c0a003c013000d0b5e00986b2858b004c2db42c38026156200ac0130029073600981cc8493004c193424780260b0a116c013048d087e009822c821b004c08641e5802607920d2c595030505d64ca8b6d043e2dd20a1cf23195101065c68ed9058a0b9448683b7174a05d45098b5b00820ee47c383550cd61bfc354860b0cce26740d28143173605047a482b307462e54080814d059e3a3c16b8ff105ce016c05985e280832d6c0ba8041077226720bac3b7174a2d6c1dc899d1f0e05dc5d3885f072206ac1af8f7282872e340a1824902ea2e9a124c143098609220bac3b902ea2d6c020899c82eb05d40a1435f8cd619c41af417581561bda0a1cb5b071e05d40a182c581e62b4a0baced9171901060d585c10ade050c162866f0d92284c02082df173d01062b781ab0b82050c162866b0dfe1aa4305867110be0e8c5ca83b7174a05d4020439187462e52172c1430721085e17286a7014201dc10b4425803607b21fbc3bb0c6d0d36351834c824f06bc09340a39e46360203cc0790145085604883d482af398410a86290836055a192cf2319dd0aee0d780b105760b1214dc29b03aa004c1fb42fd8e4203bc17e42cb81620b2c192864b04821bba050c0a11bae0c244fb425f9f0207040e8802f19e9094e00d825304bd107e1d18b9680ab006c02a827d03d903f67098711078d03ee47888eb07c223a2005c0fb01fa002a10ac57b0429103e0578fa886d33c8c027423582f63c6c3d1412f803a12a2093c9b109c5023e2b3808e81bf01941b44087824e04bc043804d01bd01e62cc8234809f013c693820100f236a4351827f081e33bc212841f1af510960738db7009e349c1008cef1cba18a433182ad1af5103e073840f1b6d01e60738db7009e349c1008cef00f236ca149c2930475039e02782031a4d013e6bd804f1b6e039c1028cee81cf36e47c4862b0bf600bc073441f82d236ca207cd7b0afe36ca027c04f0c521b9c6bd8db91b6640346d843178a5e14d429b8316880318d476e43f995ca388c72f43d18b7a18f21c6c20519ca080c68c8d4b071a3e246b2438d8c5617ec0178bcb1abd0db6579812d06d90e2e197837086ff25044ca898d0e4e264a14bc957114624ec1f98964830f061c3248212837b02c40de84d3052e199a1b7c2c10fad0a9615282a10c790dae26785c309cd0d7e30586a90dfe01061678e8f00820d7a1b4c1b118560f44341435f8b82)))) (q (q (ReplayFast.packedGroup 6 0x3941088ec903de11047ca863f015e1a4c0a08f36815f133c05882b90606031c2ff86051c661bc41098b2d04822cac58982b11665027e1808fa90632013a04bc3b700090216134807e80f701ec5d1808507722682042c085022a01ec5d183b70e990216042890f035201ec5d1804116be172c39a841e810b2d7c53c890f00b6219402085cb06ba19ac35486ff010a2ea404b8b97029a02bc08080cf1df23fc427683290bc5025e03d83a31745021603d83b7174501ee4878041058e098403d805907ea29e203dc041121e07f40588a7880e70efc034c06905fa29e45d480410b92243c0d883ff10ca133c0588b5f08b639ec0f8828f09a63e94773866708e611e4719865d01b6084a034c23d121e01045d485a50d8e1bb46fb86c11c6606c453c80b104260f4c1b580c9007e187c01486350be22d7c1f68068807b17242b986c70dda37dc360865d1c661b340a083e303620ae426780b104a6084c71e83d3075a3c4c7ce803d08ae01dc04a843701ce00ca035c269004b0404012402f9a8a19446de40038af21bec20d81b6800300040f5807a800301ec04b804f071a358c0008161000633946af81691a95000e10080031a32352c1a08d591abe15fc0918d5c800301ec027802f19ca352c1008d19071a358c04b8d611abe000469d80730682021406b806b01b901ce6a58d631abe15fc6ac80d50dca18b40e8402f9abe352c1c68d630afe00bc04b8d611c3631bc31586290c4e17ec33186e3013e12d403984dd1cf60aba03dcf2319450186030801300f603bc2364061876a018203dc3b700c3297c5b2890316c620d403d807f0047133c05882b9036237440fe8797043a008c36086cd00b601847198e3d0dde125403b80e701db34ac05e843281cf0afc173861f001618d205ec0b1017901ee5b284cf120602c45b181b1106a04546e881fd0f2e0874011807b0d8210dc1c18e330cba0c0471e86ef08ae036e01f8032817b04fc09d80d280f72d9452f84cf120602c408a81b1106a37440fe8797043a008c36084371c66197471e86ef08ae00fc0198309009d00ce24a8077005201a412685eb0bde18e431081ad0432104a009c01306a600cc55d807b017a01ec5618013158a2384190829081b30fe41908215069d02f606c834e80f7238403d89d503462b1400980b307462afc1da8ab91ce21a6405e860b029e0f144ab80bf80ca396a05ec013158a2ae46b88abe80f72aec03d83b715862384009835300662b141488321017901ee074895700262b1426688e10166053c05f83b500f502fe4708ac500262b0c148832106a600cc55d80bd81560d3a03dc37b1571004e00983bb158a2ae416a807b01d20f1405e407b876e238455c895700ca02fa009c0131572053c56288e11476133c090895701d227540d18eeb07722b0a009c013158a053c2e188e106020ef44ab81a904ce039c56183ab157e143451d82b90162133c07c8f1306d611e423980ed0192016c03d80db0c8a191c35482d91df2374c24884f304a901ee05882b9020214340d483950c3e374c31986ab0d5e1aa46fd864704a60ba4108807b09220a2c0fc40ed8c0203b42ff40f98dd61ba4076c6a91c6603b2073c14f00260ef44ab82670cf60c041308c2f0d8a1b043548e3301ce2afc076cdd3072a036e56280db11c1039e56288e11992072c06dcff51475004e009814f01b6255c0738ac3147630bc3608e330d8a1aa44708ac50b86133c37780ed01fe3c12076c301072a374c1d28abe81cf0ed400940db877a004e0a78ac511c22ae406d801312ad036e23e85c301b61bcc3828ffe81b7181c30884a7030a3b32009c14f15720ee456280131585036656280ab13aa024456185c90336238451d8719092e133c1e983e707c617fc3028ac90c9a2b0471986f11dca1d2c2158e3c817f2b0c56281fd016228ea05eca3b13aa2b0c4708ac905be1b1c3768df707ce02c41d68fe1094e01640a7895704f6017a05dc5cb037902d603084b6815f09a416740a58036081a047c04b2009009e153816e802f08a41cc401383360ff2007c2b9048609140c34005802e0014013800f074e09f2007c017074e006c0028189004e005c22581e31992003c7b887290026175425f829502fa12f4102820301ea08247408232800b005c1d280a501b608140078425039605f426084bd002e006c2568113011e0fec02082fd071a064c3cf81cf000a2efc19540a5874e005a047c205084a130425e820302263d1c10b817a804f0e9400b400f82fa130c00740178312005c007402385f20e5a00bc0270312004c06b817d097a030c101801701e603bc0dc808f04fa118401182270399023e01381890026035c0be80c301ea03cc154822b01de11c42608203002e12b4176839d044e131c04782310212071c0938050811f12b436989f509be1162013c0c301b6006c0f68e89004e030c1c0808b815e01567d4804e804f009c05d80bd05c9009e061801b01b607b4744817d073a163c07783c6802f05f400d8203040a030c26180db002e07b4744802707b60f640ca817d0b5202d41a44027801a3e540be833f015e03cc1b7401782fa12f42608017048e120c12482c5065a10b200bc0c3078e05f426180c301de0032009c01b0476003e061800d811600cc02a817d040612f4260800d014a03a41e3825d004e0b0c143400d80aa) (q (ReplayFast.packedGroup 6 0x25a2006c01f0b96003c0148f4b0cda1bb400684471fc2008c49d400d80120ee4004808f001a00c4565818d06ea0204567403192b21f8c00f85cb001e00a47a5866d0dda199c32e8e330cde18140188aad0aaa28f4267836b1e261ad44b386430dde0c1423c84af00b6036c0f9403192b2007c007802904fe28f42e58f4b0cda1bb43338e330cde181478986b512ce02d471e40298012023c153802913ae1e140688aca8053003c004844707720a9c004808f124e1f740688034803f003c004808f15f6010400f814f00462594032802915d20ec436589e30012023c57d827301a22b72014c3a30011008e1dc8008801f003c00fc3b70011003e00483b91d76228c009814f11da05b416888e300170ed4004c01f00620024033800b05aa23c4464800f002639e42bf8796801f00a4004800f00ce232426782d511e2002c018809d0bea18bc31c84071cce34dc36084af077e0eec71980991146238c009826308ea008c4a980b28063002c0d98012801f004c00581a70012019c018814f051e003c45140318012002c74e82d511e100a6004800b005222ec00980670062053c14788a3034e003e46484cf001d00c6004802911760b54478800b1d3a004a014c009003e0b54478800b000a00a400988e501560c9401880fb0b222ffa018c3591c9d00a6004801f11be004c011c00905aa23c43e1800a803f053c004801f1146002c1478012803f019c00488c9099e053c00580130366003e77583bd11c5002605e8013001606c4033800500123a745238801099e2b84007814f1dd601a401e801f15e210bc0318ae6801f003c033800b0026002474e8a4715c205840d885c9016e0f8c57883b315d6007c039817115ce39e42c880cc803f019c005801300123a741f18af1148e2b8432681610b9200142178ae71d920c84274834f019a10c2007c0670016004c0048e9d148e200401189688013003c0748008801f004c00581b100ce17244de89e708223d2c1ae8781019a003c2bf84351e2613a4378869d0051002600480130cbe002a004c0090062249a004c009002639e4005400984c2004c00f82bd148e24ec1518263147e28e451b80ab0a3a05646f880f101c2043c0048ded049e06fc0f18166803f002c0d88067001e02c4009800b00ce172400f87dd0eee1ee41dd8784803f002c03385c9003e07d41dd80ce803f004c00580670b9200cc4b0801f07761dda019c0f104c20f742c881550b1a3e54190833301ee09ac0f7870f03aa05643e2403180ce002c3c58023137900a6190832d0065003e20386c11c661b2436684cf1cce34dc2e48497075a38f43778029096e0a0c14282530062003c08b853104da196430f40b78016069c033840702c2004c7278e9d05aa1ecc40085130e7102ce108820f016e074a033c01300ce259400580bd15f63a7407489e280cf002c033814f0b9a23b452180b10f7201de1dd804080cf0a3c00540638166172406c403f864208da00fc00b003e3d9a019c8bb13c62b944ed400b80160984019896300c60eec3d54033877e053c00582dd077a23ac52080b115e60014568847d0c82072c38580e91c8e0bca005ca4101a623ac579801306ba19b437686670cba38cc3378605035e0acc03383010fe2133c05886b51dce05fc3778713005201dc24a843708ae00fc01980db05ce03fc005840081b71bbc01f8077005203b2069c8eb15e6004c1ae866d0dda172c7898a4080cf019c57988eb0026172c0698e7a80cf2b4406d8af311d601944b1827b029e004c23e81af00cd036e57988eb01b629042678013035e0d740f8866708e238cc28c86ee81b7027c06d83bf00c6258a06dc09f15a22bcc0a7847d03d6041a033c12d03e1018e4758ad100262bcc2e58063154a019c069c0b11481018e52088eb15a22bcc0098447029e0b5403281a9099e1ad406980631bee072c33684051cfa062c3a98de70f2503561db814e81030ac4040813881a7004c2e583bf019f02c403f83b715961ee456d40c99e460002047c17706d20ee476c858b0ba2161c2b080c306fa0c3417183a30976023c0cc835b05aa030c03f814700860d14032814306c21a2410f408f8b16030c1d182d51d1209f40478424818f3dcc7e68bb0817b00142c5405f8196133c45280b10572017c2ff86051c661bc410984e7047e090c2988b1280bf22940d480b10196098425380c905fa016402f84510ad602bc1bc80ce801f133c05882b9001e0b2a04ac7b10342032c26788a501620ae413082c9132a25b43b280d30a1e0cc409e83231bee191c25780c70192025405e40d38196133c45282b9132a25b428782ca819f04640698ed9019d034e06180ab069a12aa067c7b1054a0c043eb40af876a0172049c63d0cfa3f1a02ec05d01a215aa02ec2fd0196038c26788a5016209840d087b10ad61624049821103de3e5402e8091015e05044ba8b7917820a9c74a40938342133c05886491c66181437484a701922cb402c880907e6265202ec8a50f62033c04980950ad616240d082fd0cf609fc06580e3099e02c415c8227040e12b41b4801506ea113c07280d50de21ba4302869d1c661c5474f8ec90422084c02e82cd093e110405e863b01a60b9c318810303a5035606584cf09ca3f2c1e840cf8ad616243d881a105fa09fc06580e3099e229405880c7064a17fc1ba8e330d2e) (ReplayFast.packedGroup 6 0x11e0478001076a0e8c01f83850286028c37a804584963b046bb403d800a00245a7800d007a162c008403d800a1ef40e186290dce18ac30180010286028c37a877b1b0a38b46be403b811e017403d857f1ac50076180808f001a05ec00e805d00790096002800d00223c04084810b00a2071c11780ba8023000436982db07ea27d2000c00901de027c0f38059019200040f581e700220edc07980dd04be188c317800d008e023c0f08025047a020c01d40378706013a008c09f000207ac751838300a5000604f81e70002004401b80f300b200940644037802200040478ea3008e1a2400681e103ce07ac01b823d021e01bc0418525002a371c0e186230c5e03cc01dcea300763c8c01f80a306763422008c3b7000307ac02b868900223a8c022804b01e600340f380591db23c8c000809301962294228839f0f61012e1c08005008e07840f38037064e020c1a0832f1da101161c08005009601140f081e703d6163c0a4820d05a6113419782e1026e3b4202bcea300a7012c0454041810a0182012c00d011e0bf402e803d004900fe160803d8efe0b6c369812108b100960658093023222942de8555057600f200fc9b50ba6049418e400f88d61da2006c00d001e009400f83a314c5007e0068a67119a007c52e800f1282019401f860d0d160edc534847d1e460c3a01fc1a9017d00961dc800e803f0ed4007c00f003e015c01285bf001a23344a080df07762972012c00f003e0efc02b401f801a017c535400f94ca003600480ef001e003403180671295003e00680090772003c0798924801f00341dc83b5128600341dc800f0082023c4a886fd003e01fc15381af0b9611f426a8127128e12b41ba8078803f003403183b9129d0036006801f011e236c0318a9b088e0ed453c401f80c6003405e805a801b018c0338041003e01c446a8f83088e19bc53a86170d3a29f400689cd054e00940b58a8a804b2354002803f0081007e02085cb00e6007c01282a707ca050404d402580e600240318025088e01f2012c00900c601f40208269004a014c00683ab1389014e1da8a70803f010403981ab003e02041348f83088e01a4035802500a501ae00f800901e605e2034c00901e6272a00fc04100e606ac03185cb0dfa007c5468a7b088e01a200fc07300821bf40d580630b9601ac180844709aa007c03b406b80d60ed4536406b835601cc02086fd011a09a433586ff0cce0a9c2e582b3031a014c286814d1fe208840b2806a811b010403185cb14fe29dc0c68379082a2a1a040c00900c601f607989ce80e7018c46c800d117201cc36583b5119d01de0318a7f088e29b2034ca7306f2105403440538082172c0c683a314e2014c541407180ce2a4a02dc05b1529019e02f805a80c7003403383ff000a018c1eb807100ee0f841f189d080ef018c03b8f01139501de03383ff000a018c1eb8e9d1e022a3a038c06707fe001403183d700e2236c74e88b880e3019c0d98041080e1b3433883ff000a018c1eb861906ba11bc23d8071137e098c1df892480e3018c23d806707fe00141eb8e9d149e098c1df895080c7019c02f806280cf00341db89cd00ce0efc4a5406780ee01c437e866f0c0a19ac30583bb14ea06bc03284a700ce031203bc3b711a901ce1d188d280e30b541db8a94807f10bc54282ab007e2b92020c04100be2a62020c041152215bc031805700e2292c23d800880e3015c039894d0b82235c07f82631cd201da020c071008201ce2b783bf00b60ee45484071876e2a5a020c94d076a0e8c0208f99151101a61dc8069128e111c035c3b514dd01a61dc818d1292111c1da8a7280c701a40318a6b00d600344e8406b854239e2031c00d02b601a43e189c307ce0b7c36186150fa5016e02d806280d301a4035893e80d3017c0348a5900b60ee452b406b9196017c528806914b2016c52b8447076a294a034c2d514b60edc52b800d13823a745284067830a030408d406380ae2a6a02fc08f0179016e02d805714d62a64147895102ba39e413082650012293c02f80e913a1017e150829b14b5016e02b88db07fe02f202bc05711b2233402d800f04d219cc00688b880b7015c02d80e91171016e02b8e9d1199015e00480f300ae273c4e1828f124a03bc004405780ae3a74533405787ce3a74534805708fa086c29c857b0461015e74e83e700c20ffc0028a5d0e5a0dcc0318a60807b017c04a40359f4e09c41758b7e806702340c1835080630d3c0d282068053057c0a1802b1e4635f43bd8ef4804f340c645830919f100861c180210701008e11d8008803f063454340139376023c4d9400f80fe003c76c88b6801f22a4006800f115e227c01386fc801f22cc00788b70b7a228426783c9001a227c3918013116222a40d082a70dfa2794204866f0cce12c4257869d1c66197403f818d115a02e47628ec903de01f47ca8ad5114e153c18284f10519004e00788b7001a227c74e88a8801f3b6403f400d81e60022005c05704750026009800b0012035400483b9001e00340118acd003e13343f180290a56172c0d782b30f6e25641ae837703e211dc7d2866708f211cc257806b1e4a1a041d480710839008e006800f003e0024223802312ba35c41d1895e80530034007801f0012023c03d8ae7088e35c44b483af15d500360078009011e003403d84470772))) (q (ReplayFast.packedGroup 5 0x77c00880071b92003468840078012006c2c5804f00563e3c31386e30c521b9c221827704f2001c0ab857b1c3a11f47ea4007860e0c0400080271b8a177c00383ff00410046180800102f600c4010400d888600ac70e81570af6105c20d848f09223b7428085c3056d001e21e84b502d215fc26d8c6f00f60c2c0328012800b3b9c1574003801208e400480f3001203bc00e80150006001c00280c31ee21ca40578128800f000c00e81e3002a0f340e186290dce00341008007076a010402e80110831001e2c581b90baa001c180833500a9001e01c80d700023dc41e38729000e08942d383a1006e0432003c0751ee20c4c230800704a201b417a84d9002d003600e8015040e0224006848509120794023400d801a0074103801500063dc4394805d011e3c0417f8033069e100c592807b03b601fc15a83cf1fed004679184031aba40346b2400d802a007410380890006078c0068301090a0cd4244874303ca0d2c7d480430ad6352a006c0011ee201d41e3872901ea0a4c7da8f0104d6044419e814506d1000e04b801d002a02a42d482d50916078c0068001000600e410083b7074e06e400f8225002200943d187e5071209d41f38748804b0004014401f86260d9c12b83470159000e00e84870906005410380890e860794001401d8012005400f80ef0002030c00281ed1e8e0edc00e82fd1f520e3200fc015000207b47a3801f007a0804077858b000207b47a3800d004a0edc1da801d007e0bf47d4803b1abd00962c58091000207b47a3800d00220114012803501422114452845103021ec2022c2270072113400081ed0c4a3ed414e843b067206540ec82e117fe022a01ec00103da081c01e80eb010d00f600a8207011200040f68f47003e113401e808f076e007402281e5052607ec0ec804904d6102c17782fb0f21011604783b5058100f600a8207011200040f681b903ba0134214872903f60b9200fc00102f63ea402240158012007c11180ef007a023c5a781e3047a003400080410186081410187070256070400a8623089e120c317803f02863c8c1e14041811e0ffc00683cd038618ac35d804704020edc1da803f00823c8c1188d851b060cdc1f440418002050c01583cd053e348479180411b05011e10386a30007000c1a78042807b03bc00283cd169e05cc0f1800d000203d42c58011028600ac0018201007a0f1c1808fa909423474020c77b084500f62458289006f029c791803680070f340e186270dc6081c351834f08323c8c11880411b0a000c6c1401f8012003401e80ef00122d3c06b801f0f7a00040f681c30c56180c0ea8046808b028c00080450285) (q (ReplayFast.packedGroup 3 0x34b4140802e800f006c0008005198607a40158dc7039218a4331862b0bf633dc65a80a51b96370c0b4848d0afa36b40da82ac800b3c8c0008005028604cc66240059e4607a4027802b000a0024001800b053e000c00d82011a4a071418d87df0ef50016004800500c20984137827700fe09e40d580c70cd6182c00381ab0cbe047407f8b1f09322c82003c065122a0b4448b4005800e00ac7c786270dc618a433186230c5e110c00d82610006077c0068133005a344c6e28cf90842006418d81691b9204140028190801b0d3c2c580030ef60d5c03d800f1a39001e027802b1f1e189c37186290dce188c317801b04c2) (ReplayFast.packedGroup 1 0x2000c01140019e46006c0008005198607a40158dc7000635140038201196a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20632 : (runProg 6 (evenMask 217) (s20632,get4 s20632 0) p20632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h74 h82 h84 h86 h88 h94 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u122 := (R u108 (R u106 (R u74 Z2178 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s20632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4419 u26 26),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5142 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6280 u110 110),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3394⟩,⟨⟨(R u65 Z225 65),Z4688,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1452,(R (R Z5480 u38 38) u87 87),Z1452,Z1452⟩,⟨(R Z2671 u20 20),(R Z6720 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3644⟩,⟨⟨(R u15 Z519 15),(R (R Z4849 u72 72) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1818,(R Z5589 u38 38),Z1818,Z1818⟩,⟨(R Z2987 u26 26),(R (R Z7033 u110 110) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3861⟩,⟨⟨(R u15 Z732 15),(R Z4999 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5749 u96 96),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3199,(R (R Z7694 u94 94) u98 98),Z3199,Z3199⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4476,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1262,(R Z5163 u38 38),Z1262,Z1262⟩,⟨(R u113 Z2526 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3467⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4736 u72 72) u87 87),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1503,(R Z5511 u26 26),Z1503,Z1503⟩,⟨(R u113 Z2727 113),(R Z6814 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3703⟩,⟨⟨(R Z590 u44 44),(R (R Z4902 u72 72) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1871,(R Z5621 u38 38),Z1871,Z1871⟩,⟨(R u127 Z3057 127),(R (R Z7437 u40 40) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3974 u72 72)⟩,⟨⟨(R u15 Z759 15),Z5020,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2241 u105 105),Z5784,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3250 127),(R (R Z7734 u40 40) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4536 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1349,(R (R Z5427 u26 26) u87 87),Z1349,Z1349⟩,⟨(R u49 Z2547 49),(R (R Z6555 u98 98) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨Z354,(R (R Z4759 u38 38) u72 72),Z354,Z354⟩,⟨(R Z1628 u24 24),(R (R Z5537 u26 26) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u86 Z2798 86),(R (R Z6844 u98 98) u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3758⟩,⟨⟨(R u15 Z622 15),(R (R Z4955 u87 87) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1954,(R Z5663 u38 38),Z1954,Z1954⟩,⟨(R Z3097 u44 44),(R (R Z7590 u40 40) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4026 u72 72)⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z5090 u87 87),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u108 Z2285 108),Z5868,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3268 63),(R (R Z7763 u98 98) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4348 u87 87)⟩⟩,⟨⟨⟨Z152,(R Z4580 u120 120),Z152,Z152⟩,⟨Z1394,(R (R Z5456 u87 87) u96 96),Z1394,Z1394⟩,⟨(R u113 Z2623 113),(R Z6600 u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3598⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1765,(R (R Z5558 u26 26) u38 38),Z1765,Z1765⟩,⟨(R Z2881 u24 24),(R Z6878 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3810⟩,⟨⟨Z671,(R Z4974 u26 26),Z671,Z671⟩,⟨Z2006,(R (R Z5719 u38 38) u96 96),Z2006,Z2006⟩,⟨(R u127 Z3154 127),(R Z7649 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4076⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5111 u26 26),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2351,Z6018,Z2351,Z2351⟩,⟨Z3323,(R (R (R Z7829 u40 40) u110 110) u122 122),Z3323,Z3323⟩,(R (R Z4380 u26 26) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4426 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1141,(R Z5146 u96 96),Z1141,Z1141⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6311 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3432⟩,⟨⟨(R u65 Z237 65),Z4704,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1464,(R (R Z5496 u87 87) u120 120),Z1464,Z1464⟩,⟨(R u84 Z2689 84),Z6728,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3652⟩,⟨⟨(R u79 Z544 79),(R (R Z4858 u72 72) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1834,(R Z5600 u96 96),Z1834,Z1834⟩,⟨Z3018,(R (R Z7343 u94 94) u98 98),Z3018,Z3018⟩,Z3868⟩,⟨⟨(R u79 Z742 79),(R (R Z5003 u38 38) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2099,(R Z5753 u38 38),Z2099,Z2099⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7702 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩,(R Z4134 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1273,Z5185,Z1273,Z1273⟩,⟨(R u113 Z2531 113),(R Z6522 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨(R u86 Z290 86),(R (R Z4740 u72 72) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5519 u26 26),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2743 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩,⟨⟨Z599,Z4908,Z599,Z599⟩,⟨(R Z1896 u38 38),Z5643,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3068,(R (R Z7449 u98 98) u110 110),Z3068,Z3068⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u15 Z763 15),(R Z5028 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5788,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3254 127),(R (R Z7741 u40 40) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4314 u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4544 u96 96) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R (R Z5432 u87 87) u96 96),Z1356,Z1356⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6562 u98 98),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3542⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4799 u26 26) u72 72) u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1659,(R (R Z5541 u26 26) u96 96),Z1659,Z1659⟩,⟨(R u63 Z2808 63),(R Z6849 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3762⟩,⟨⟨(R u15 Z633 15),(R Z4961 u87 87),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5678 u38 38),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u108 Z3117 108),(R (R Z7612 u40 40) u105 105),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5094 u87 87),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2295,(R Z5872 u120 120),Z2295,Z2295⟩,⟨(R u63 Z3272 63),(R (R Z7767 u98 98) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4356 u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4600 u38 38),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1413,(R (R Z5462 u87 87) u96 96),Z1413,Z1413⟩,⟨(R u113 Z2634 113),(R (R Z6640 u40 40) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3615⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R (R Z4821 u26 26) u72 72),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1787,(R (R Z5574 u26 26) u120 120),Z1787,Z1787⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6985 u40 40) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3826⟩,⟨⟨Z691,(R Z4978 u26 26),Z691,Z691⟩,⟨Z2024,(R (R Z5724 u38 38) u96 96),Z2024,Z2024⟩,⟨(R u127 Z3165 127),Z7664,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4084⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5116 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6063 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3328,(R Z4398 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),Z5153,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2509 49),(R Z6412 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3439⟩,⟨⟨Z247,Z4716,Z247,Z247⟩,⟨Z1490,(R (R Z5503 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2705 49),(R Z6778 u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3666⟩,⟨⟨(R u79 Z556 79),(R (R Z4870 u38 38) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u108 Z1849 108),(R (R Z5605 u96 96) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u63 Z3030 63),(R Z7359 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3880⟩,⟨⟨(R u79 Z746 79),(R Z5008 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2189,(R Z5760 u38 38),Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R (R (R Z7714 u40 40) u94 94) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4516 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R Z5190 u120 120),Z1283,Z1283⟩,⟨(R u113 Z2537 113),(R Z6538 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3500⟩,⟨⟨(R u15 Z308 15),(R Z4747 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1553,(R Z5528 u26 26),Z1553,Z1553⟩,⟨Z2764,(R (R Z6835 u94 94) u110 110),Z2764,Z2764⟩,Z3733⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4912 u38 38),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1901,(R Z5651 u120 120),Z1901,Z1901⟩,⟨Z3080,(R Z7455 u105 105),Z3080,Z3080⟩,(R Z4000 u72 72)⟩,⟨⟨(R u15 Z767 15),Z5050,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2277 108),(R (R Z5814 u38 38) u120 120),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3259 127),(R (R (R Z7748 u40 40) u98 98) u105 105),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4552 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R (R Z5443 u87 87) u96 96),Z1370,Z1370⟩,⟨(R u49 Z2595 49),(R (R Z6567 u98 98) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3559⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5547 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2820 63),(R Z6856 u40 40),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3767⟩,⟨⟨(R u79 Z646 79),(R Z4965 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1976 u98 98) u110 110),Z5707,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u63 Z3126 63),(R Z7640 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4046 u72 72)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z5101 u87 87),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2314,Z5956,Z2314,Z2314⟩,⟨(R u127 Z3293 127),(R Z7779 u40 40),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z4366 u87 87)⟩⟩,⟨⟨⟨Z194,Z4628,Z194,Z194⟩,⟨Z1423,(R Z5467 u87 87),Z1423,Z1423⟩,⟨Z2647,(R Z6667 u105 105),Z2647,Z2647⟩,Z3619⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R (R Z4825 u26 26) u72 72),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1798,(R Z5580 u26 26),Z1798,Z1798⟩,⟨(R u49 Z2927 49),(R (R Z6995 u98 98) u105 105),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3831⟩,⟨⟨Z695,(R Z4982 u38 38),Z695,Z695⟩,⟨Z2029,(R Z5738 u96 96),Z2029,Z2029⟩,⟨Z3182,(R (R Z7684 u110 110) u122 122),Z3182,Z3182⟩,Z4098⟩,⟨⟨Z1037,(R Z5129 u38 38),Z1037,Z1037⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6075 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357,(R Z4407 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R Z5159 u38 38),Z1254,Z1254⟩,⟨(R u49 Z2515 49),Z6458,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R Z269 u38 38),(R Z4726 u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1495 u94 94),(R (R Z5507 u87 87) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2713 49),(R Z6786 u40 40),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3683⟩,⟨⟨Z582,(R (R Z4875 u38 38) u72 72),Z582,Z582⟩,⟨(R u108 Z1862 108),Z5613,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z3045 127),(R Z7424 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩,⟨⟨(R u79 Z750 79),(R Z5012 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2212 u44 44),Z5779,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3244 63),(R (R Z7720 u94 94) u105 105),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4155 u38 38)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4524 u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z1317 74),(R (R Z5419 u26 26) u87 87),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u49 Z2543 49),(R (R Z6544 u40 40) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨(R u15 Z320 15),(R (R Z4753 u72 72) u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5532 u26 26) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6839 u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3746⟩,⟨⟨Z618,Z4920,Z618,Z618⟩,⟨Z1920,(R Z5655 u96 96),Z1920,Z1920⟩,⟨(R Z3092 u44 44),(R Z7567 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5055 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5828,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3264,(R (R (R Z7753 u40 40) u98 98) u122 122),Z3264,Z3264⟩,(R Z4332 u87 87)⟩⟩,⟨⟨⟨Z141,Z4572,Z141,Z141⟩,⟨Z1389,(R Z5452 u87 87),Z1389,Z1389⟩,⟨(R u49 Z2609 49),(R Z6588 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3581⟩,⟨⟨(R u65 Z446 65),(R (R Z4811 u72 72) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5554 u26 26) u38 38),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6866 u40 40),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3793⟩,⟨⟨(R u79 Z658 79),(R Z4969 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1996,(R Z5713 u96 96),Z1996,Z1996⟩,⟨(R u63 Z3140 63),(R Z7644 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4064 u87 87)⟩,⟨⟨(R u84 Z953 84),(R (R Z5106 u26 26) u38 38),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R Z2342 u105 105) u110 110),Z5994,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3318,(R Z7795 u122 122),Z3318,Z3318⟩,(R Z4374 u26 26)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4676,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1435 84),(R Z5472 u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2658,(R Z6707 u122 122),Z2658,Z2658⟩,Z3637⟩,⟨⟨Z512,(R (R Z4840 u38 38) u72 72),Z512,Z512⟩,⟨Z1813,(R (R Z5584 u26 26) u120 120),Z1813,Z1813⟩,⟨(R u113 Z2956 113),(R (R Z7000 u98 98) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3849⟩,⟨⟨(R u15 Z726 15),(R Z4988 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2067,(R Z5745 u96 96),Z2067,Z2067⟩,⟨Z3194,(R (R Z7689 u94 94) u98 98),Z3194,Z3194⟩,Z4108⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5136,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6099 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3375,(R Z4414 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4420 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5143 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6292 u122 122),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3395⟩,⟨⟨(R u65 Z226 65),Z4692,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1455,(R Z5482 u87 87),Z1455,Z1455⟩,⟨(R u84 Z2682 84),(R Z6721 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3647⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7035 u122 122),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3863⟩,⟨⟨(R u15 Z734 15),Z5000,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5750 u96 96) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3201,(R (R Z7695 u94 94) u98 98),Z3201,Z3201⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4478 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1265,(R Z5164 u38 38),Z1265,Z1265⟩,⟨(R u113 Z2527 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3488⟩,⟨⟨(R u86 Z281 86),(R (R Z4737 u26 26) u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1504,(R (R Z5512 u26 26) u38 38),Z1504,Z1504⟩,⟨(R u113 Z2731 113),(R Z6819 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3704⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4903 u72 72),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1892 u38 38),(R Z5623 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3061 127),(R Z7444 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3975 u72 72)⟩,⟨⟨(R u15 Z760 15),(R Z5025 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5785,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3251 127),(R (R Z7735 u98 98) u105 105),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4538 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1350,Z1350⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6556 u98 98) u110 110),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3538⟩,⟨⟨Z364,(R Z4763 u72 72),Z364,Z364⟩,⟨Z1629,(R (R Z5538 u26 26) u96 96),Z1629,Z1629⟩,⟨(R u86 Z2799 86),(R Z6846 u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3759⟩,⟨⟨(R u15 Z630 15),(R Z4956 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1960,Z5671,Z1960,Z1960⟩,⟨(R u108 Z3105 108),(R (R Z7593 u98 98) u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R Z4028 u72 72)⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5091 u87 87) u96 96),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u108 Z2286 108),(R Z5869 u120 120),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3269 63),(R (R Z7764 u98 98) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4350 u87 87)⟩⟩,⟨⟨⟨Z156,Z4584,Z156,Z156⟩,⟨Z1400,(R (R Z5458 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u113 Z2624 113),(R Z6616 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3602⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z4816 u26 26) u72 72),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1770,(R (R Z5563 u26 26) u120 120),Z1770,Z1770⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6882 u122 122),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3813⟩,⟨⟨Z679,(R Z4975 u26 26),Z679,Z679⟩,⟨Z2007,(R (R Z5721 u38 38) u96 96),Z2007,Z2007⟩,⟨(R u127 Z3162 127),(R Z7650 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4078 u96 96)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5112 u26 26) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2352,(R Z6027 u122 122),Z2352,Z2352⟩,⟨Z3324,(R (R Z7831 u40 40) u122 122),Z3324,Z3324⟩,(R Z4383 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4428 u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1142,(R Z5147 u96 96),Z1142,Z1142⟩,⟨(R u108 Z2497 108),(R Z6323 u40 40),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3434⟩,⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1467,(R Z5499 u87 87),Z1467,Z1467⟩,⟨(R u84 Z2693 84),(R Z6730 u122 122),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3656⟩,⟨⟨(R u79 Z550 79),(R (R Z4859 u38 38) u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5602 u96 96),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z3019 63),(R Z7344 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3874⟩,⟨⟨(R u79 Z743 79),(R Z5004 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2104 u42 42),(R Z5757 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u122 122),(R (R Z7704 u94 94) u122 122),(R (R (R Z3228 u94 94) u110 110) u122 122),(R (R (R Z3228 u94 94) u110 110) u122 122)⟩,(R Z4135 u26 26)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4508,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1274,(R Z5187 u120 120),Z1274,Z1274⟩,⟨(R u113 Z2532 113),(R (R Z6532 u94 94) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R u86 Z293 86),(R (R Z4742 u38 38) u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5521 u26 26) u96 96),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2745 113),(R Z6830 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3721⟩,⟨⟨(R u108 Z600 108),Z4909,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1897,Z5645,Z1897,Z1897⟩,⟨Z3071,(R Z7450 u98 98),Z3071,Z3071⟩,(R (R Z3994 u26 26) u72 72)⟩,⟨⟨(R u15 Z764 15),Z5034,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z2273 108),(R Z5810 u38 38),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3256 127),(R (R Z7744 u98 98) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4316 u26 26) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4546 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,(R (R Z5440 u87 87) u120 120),Z1361,Z1361⟩,⟨(R u113 Z2568 113),(R Z6563 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3543⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4801 u72 72) u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5542 u26 26) u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2811 63),(R Z6850 u105 105),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3763⟩,⟨⟨(R u15 Z634 15),(R Z4962 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1973 u98 98),(R Z5679 u38 38),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z3119 u122 122),(R (R Z7633 u94 94) u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z917,(R Z5097 u87 87),Z917,Z917⟩,⟨Z2300,(R Z5914 u98 98),Z2300,Z2300⟩,⟨(R u63 Z3273 63),(R (R Z7768 u98 98) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4606 u38 38),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5463 u87 87) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2635 113),(R Z6647 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3616⟩,⟨⟨(R u74 Z499 74),(R (R Z4822 u26 26) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1788,(R Z5576 u26 26),Z1788,Z1788⟩,⟨Z2912,(R Z6989 u94 94),Z2912,Z2912⟩,Z3828⟩,⟨⟨(R Z692 u10 10),Z4979,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z2025,(R Z5728 u96 96),Z2025,Z2025⟩,⟨(R u127 Z3166 127),(R (R Z7669 u40 40) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4086 u38 38)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z5118 u38 38),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2371 u42 42),(R Z6064 u98 98),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3351,(R Z4400 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),(R Z5154 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6451 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3445⟩,⟨⟨Z249,Z4720,Z249,Z249⟩,⟨Z1491,(R Z5504 u87 87),Z1491,Z1491⟩,⟨(R u49 Z2706 49),(R Z6782 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩,⟨⟨(R u79 Z557 79),(R (R Z4871 u38 38) u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 Z1852 108),(R Z5606 u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 Z3031 63),(R (R Z7361 u98 98) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3881⟩,⟨⟨(R u79 Z747 79),(R (R Z5009 u96 96) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2203,Z5762,Z2203,Z2203⟩,⟨(R u63 Z3237 63),(R (R Z7715 u40 40) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4518 u38 38) u96 96),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1285,(R Z5191 u120 120),Z1285,Z1285⟩,⟨(R u113 Z2538 113),(R Z6539 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3501⟩,⟨⟨(R u15 Z309 15),(R (R Z4748 u72 72) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5529 u26 26) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2775 u22 22),(R Z6836 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3735⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4916,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1906,Z5652,Z1906,Z1906⟩,⟨Z3082,Z7458,Z3082,Z3082⟩,(R Z4002 u72 72)⟩,⟨⟨(R u15 Z768 15),Z5052,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z2278 108),(R (R Z5815 u38 38) u120 120),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3260 127),(R (R (R Z7750 u40 40) u98 98) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4324 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4556 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,(R Z5444 u87 87),Z1381,Z1381⟩,⟨(R u49 Z2596 49),(R (R Z6568 u98 98) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3572⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4807 u72 72) u87 87),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5548 u26 26) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6859 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3769⟩,⟨⟨(R u79 Z647 79),(R Z4966 u26 26),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1977,(R (R Z5708 u38 38) u96 96),Z1977,Z1977⟩,⟨(R u63 Z3127 63),(R Z7641 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4048 u72 72)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5103 u26 26),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2318,(R Z5986 u94 94),Z2318,Z2318⟩,⟨(R u127 Z3296 127),(R (R Z7781 u40 40) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R Z4368 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4636,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1428 84),(R Z5468 u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2652,(R Z6691 u110 110),Z2652,Z2652⟩,Z3620⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z4827 u72 72) u96 96),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1808,(R (R Z5581 u26 26) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2929 49),(R (R Z6997 u98 98) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3832⟩,⟨⟨(R u74 Z702 74),Z4983,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z2057,(R Z5739 u96 96),Z2057,Z2057⟩,⟨Z3183,Z7685,Z3183,Z3183⟩,Z4100⟩,⟨⟨Z1038,Z5132,Z1038,Z1038⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6087 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3359,(R Z4408 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4468,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5160 u38 38),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6480 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4728 u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1496 u94 94),(R Z5508 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2717 49),(R Z6789 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3684⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4894 u72 72),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1863,Z5615,Z1863,Z1863⟩,⟨(R u127 Z3049 127),Z7431,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩,⟨⟨(R u79 Z751 79),Z5017,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2214 u44 44),(R Z5780 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z7727 u94 94) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨Z88,(R Z4530 u96 96),Z88,Z88⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z5420 u26 26) u87 87) u96 96),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u49 Z2544 49),(R (R Z6546 u98 98) u105 105),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3519⟩,⟨⟨(R u79 Z341 79),(R (R Z4754 u26 26) u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5533 u26 26) u38 38) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2788 86),(R Z6840 u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3747⟩,⟨⟨(R u15 Z619 15),(R (R Z4952 u26 26) u87 87),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1922,(R Z5659 u96 96),Z1922,Z1922⟩,⟨(R Z3094 u44 44),(R Z7568 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5056,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5863 u120 120),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3265 63),(R (R (R Z7755 u98 98) u105 105) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4334 u38 38) u87 87)⟩⟩,⟨⟨⟨Z146,Z4576,Z146,Z146⟩,⟨Z1390,(R Z5453 u87 87),Z1390,Z1390⟩,⟨(R u49 Z2610 49),Z6590,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3585⟩,⟨⟨(R u65 Z449 65),(R (R Z4812 u72 72) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1735 u38 38),(R (R Z5555 u26 26) u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2860,(R (R Z6868 u40 40) u122 122),Z2860,Z2860⟩,Z3794⟩,⟨⟨(R u79 Z659 79),(R (R Z4970 u26 26) u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2001 u40 40),(R (R Z5714 u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3151 127),(R (R Z7645 u40 40) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4066 u26 26)⟩,⟨⟨Z963,(R Z5107 u26 26),Z963,Z963⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z6004 u40 40),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3319,(R Z7800 u40 40),Z3319,Z3319⟩,(R Z4375 u26 26)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4680,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1440 84),(R (R Z5476 u38 38) u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2659,(R Z6708 u122 122),Z2659,Z2659⟩,Z3639⟩,⟨⟨(R u15 Z513 15),(R Z4845 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1814,(R (R Z5585 u26 26) u120 120),Z1814,Z1814⟩,⟨(R (R Z2961 u105 105) u122 122),Z7006,(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩,Z3854⟩,⟨⟨(R u15 Z727 15),Z4990,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2078 u72 72),(R Z5746 u96 96),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨Z3195,(R (R (R Z7690 u40 40) u94 94) u98 98),Z3195,Z3195⟩,(R Z4110 u120 120)⟩,⟨⟨(R u86 Z1057 86),(R Z5138 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6251 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3378,(R Z4415 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4422,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5144 u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2477 u44 44),(R Z6307 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3397⟩,⟨⟨(R u65 Z227 65),Z4696,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1456,(R Z5484 u87 87),Z1456,Z1456⟩,⟨(R u84 Z2683 84),Z6722,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3649⟩,⟨⟨(R u15 Z525 15),(R (R Z4855 u72 72) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1822,(R Z5598 u96 96),Z1822,Z1822⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7297 u98 98),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3864⟩,⟨⟨(R u15 Z735 15),Z5001,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2095,(R (R Z5751 u96 96) u120 120),Z2095,Z2095⟩,⟨(R (R Z3224 u110 110) u122 122),(R (R (R Z7696 u94 94) u98 98) u122 122),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1267,Z5182,Z1267,Z1267⟩,⟨(R u113 Z2528 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3489⟩,⟨⟨Z282,(R Z4738 u72 72),Z282,Z282⟩,⟨Z1510,(R Z5517 u26 26),Z1510,Z1510⟩,⟨(R u113 Z2732 113),Z6820,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3706⟩,⟨⟨(R u74 Z593 74),(R Z4906 u87 87),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1893 u38 38),(R Z5624 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3062 127),(R Z7445 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u15 Z761 15),(R (R Z5026 u38 38) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5786 u120 120),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3252 127),(R (R Z7737 u98 98) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4540 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1351,(R (R Z5429 u26 26) u87 87),Z1351,Z1351⟩,⟨(R u49 Z2549 49),(R Z6558 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3539⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4764 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1630 u24 24),(R (R (R Z5539 u26 26) u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2800 u120 120),(R (R Z6847 u98 98) u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3760⟩,⟨⟨(R u15 Z631 15),(R (R Z4957 u38 38) u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1966,(R Z5676 u38 38),Z1966,Z1966⟩,⟨(R u108 Z3114 108),(R Z7595 u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R Z4032 u72 72)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z5092 u87 87),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u108 Z2287 108),(R Z5870 u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3270 63),(R (R (R Z7765 u98 98) u110 110) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4352 u87 87)⟩⟩,⟨⟨⟨Z159,Z4587,Z159,Z159⟩,⟨Z1401,(R (R Z5460 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2632 113),(R Z6627 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩,⟨⟨(R u74 Z496 74),(R (R (R Z4817 u26 26) u38 38) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1773,(R Z5564 u26 26),Z1773,Z1773⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6972 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3817⟩,⟨⟨Z685,(R (R Z4976 u26 26) u120 120),Z685,Z685⟩,⟨Z2009,(R (R (R Z5722 u38 38) u96 96) u120 120),Z2009,Z2009⟩,⟨(R u127 Z3163 127),(R (R Z7651 u98 98) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4079 u96 96)⟩,⟨⟨(R u84 Z1004 84),(R Z5113 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2358,(R Z6059 u94 94),Z2358,Z2358⟩,⟨Z3325,(R (R Z7832 u40 40) u122 122),Z3325,Z3325⟩,(R Z4384 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1150 u24 24),(R Z5148 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2498 108),(R Z6407 u94 94),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3436⟩,⟨⟨(R u65 Z239 65),(R Z4710 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1470,(R Z5501 u87 87),Z1470,Z1470⟩,⟨(R Z2694 u120 120),(R Z6769 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3658⟩,⟨⟨(R u79 Z551 79),(R (R Z4865 u72 72) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5603 u96 96),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z7355 u40 40) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩,⟨⟨(R u79 Z744 79),(R Z5006 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2107 u42 42),(R (R Z5758 u38 38) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u122 122),(R Z7709 u94 94),(R (R (R Z3229 u94 94) u110 110) u122 122),(R (R (R Z3229 u94 94) u110 110) u122 122)⟩,(R Z4136 u26 26)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4512,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1277,Z5188,Z1277,Z1277⟩,⟨(R u113 Z2534 113),(R Z6534 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3496⟩,⟨⟨(R Z295 u72 72),(R Z4743 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5522 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2753,(R (R Z6832 u40 40) u94 94),Z2753,Z2753⟩,Z3722⟩,⟨⟨(R u74 Z602 74),(R Z4910 u96 96),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1899,Z5648,Z1899,Z1899⟩,⟨Z3073,(R Z7451 u98 98),Z3073,Z3073⟩,(R (R Z3996 u26 26) u72 72)⟩,⟨⟨(R u15 Z765 15),Z5047,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2274 108),(R (R Z5811 u38 38) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3257 127),(R Z7746 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4318 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4548 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,(R Z5441 u87 87),Z1364,Z1364⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z6564 u98 98),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,Z3553⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5543 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6852 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩,⟨⟨Z643,(R (R Z4963 u87 87) u120 120),Z643,Z643⟩,⟨(R Z1974 u110 110),Z5704,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3124,(R (R Z7636 u40 40) u94 94),Z3124,Z3124⟩,(R Z4042 u72 72)⟩,⟨⟨Z934,(R Z5098 u87 87),Z934,Z934⟩,⟨Z2303,(R Z5915 u98 98),Z2303,Z2303⟩,⟨(R u63 Z3274 63),Z7773,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4362 u87 87)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4610 u38 38) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5464 u38 38) u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2636 113),(R (R Z6651 u40 40) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3617⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1789,(R Z5577 u26 26),Z1789,Z1789⟩,⟨(R u49 Z2920 49),(R Z6992 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩,⟨⟨(R Z693 u10 10),(R Z4980 u96 96),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z2027,(R Z5730 u96 96),Z2027,Z2027⟩,⟨Z3175,(R (R Z7672 u40 40) u122 122),Z3175,Z3175⟩,(R Z4088 u38 38)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z5125,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2401,Z6067,Z2401,Z2401⟩,Z3352,(R Z4404 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4458 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5155,Z1155,Z1155⟩,⟨(R u49 Z2511 49),(R Z6454 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨Z258,(R Z4722 u120 120),Z258,Z258⟩,⟨Z1492,(R Z5505 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2707 49),(R Z6783 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩,⟨⟨Z565,(R (R (R Z4873 u38 38) u72 72) u120 120),Z565,Z565⟩,⟨(R u108 Z1853 108),(R Z5607 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 Z3035 63),(R Z7364 u105 105),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3883⟩,⟨⟨(R u79 Z748 79),(R Z5010 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2204,(R Z5776 u120 120),Z2204,Z2204⟩,⟨(R u63 Z3238 63),(R (R Z7716 u40 40) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4519 u38 38) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1286,Z5192,Z1286,Z1286⟩,⟨(R u113 Z2540 113),(R Z6540 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3505⟩,⟨⟨(R u15 Z314 15),(R Z4749 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5530 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6837 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3739⟩,⟨⟨Z608,Z4917,Z608,Z608⟩,⟨Z1912,(R Z5653 u96 96),Z1912,Z1912⟩,⟨Z3084,(R Z7460 u122 122),Z3084,Z3084⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z785 79),Z5053,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5816 u38 38),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3261 127),(R (R Z7751 u40 40) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,(R (R Z5445 u38 38) u87 87),Z1382,Z1382⟩,⟨(R u49 Z2597 49),(R Z6576 u40 40),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4809 u72 72) u87 87),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5549 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),Z6860,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩,⟨⟨(R u79 Z648 79),(R Z4967 u26 26),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1989,(R Z5711 u96 96),Z1989,Z1989⟩,⟨(R u63 Z3128 63),(R (R Z7642 u94 94) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4052⟩,⟨⟨(R u84 Z951 84),(R (R Z5104 u26 26) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2319,(R Z5990 u98 98),Z2319,Z2319⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7784 u105 105),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩,(R Z4370 u26 26)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4644,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1429 84),(R Z5469 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2653,(R (R Z6700 u110 110) u122 122),Z2653,Z2653⟩,Z3632⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R Z4836 u72 72),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1809,(R Z5582 u26 26),Z1809,Z1809⟩,⟨(R u49 Z2932 49),(R Z6998 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3843⟩,⟨⟨(R u74 Z708 74),Z4986,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z2058,(R Z5741 u96 96),Z2058,Z2058⟩,⟨Z3189,(R Z7687 u122 122),Z3189,Z3189⟩,Z4104⟩,⟨⟨(R (R Z1044 u17 17) u22 22),Z5134,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6091,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3372,(R (R Z4410 u26 26) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4470 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5161 u38 38),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6482,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3464⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4732,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1497 u94 94),(R Z5509 u26 26),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2718 49),Z6790,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3686⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4897 u72 72),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u108 Z1864 108),Z5616,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u127 Z3051 127),(R (R Z7434 u94 94) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3895 u72 72)⟩,⟨⟨(R u79 Z757 79),(R Z5018 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 Z2223 108),Z5782,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3248 127),(R Z7730 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4532 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R (R Z5421 u26 26) u87 87),Z1341,Z1341⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6547 u98 98) u105 105),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3521⟩,⟨⟨(R u79 Z344 79),(R Z4756 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5534 u26 26) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2789 86),(R (R Z6841 u40 40) u98 98),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3749⟩,⟨⟨(R u15 Z620 15),(R Z4953 u87 87),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1923,(R (R Z5660 u96 96) u120 120),Z1923,Z1923⟩,⟨(R Z3095 u44 44),(R (R Z7578 u94 94) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4014 u38 38) u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5088 u26 26) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5864,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3266 63),(R (R Z7757 u98 98) u105 105),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4338 u87 87)⟩⟩,⟨⟨⟨Z148,(R Z4578 u120 120),Z148,Z148⟩,⟨Z1392,(R (R Z5454 u87 87) u96 96),Z1392,Z1392⟩,⟨(R u113 Z2621 113),(R Z6598 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3589⟩,⟨⟨(R u74 Z486 74),(R (R Z4813 u26 26) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1736 u42 42),(R (R (R Z5556 u26 26) u38 38) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2870,(R (R Z6870 u105 105) u110 110),Z2870,Z2870⟩,Z3797⟩,⟨⟨(R u79 Z660 79),(R Z4971 u26 26),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2002 u40 40),(R Z5715 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3152 127),(R (R Z7646 u98 98) u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4068 u26 26)⟩,⟨⟨(R Z969 u87 87),(R Z5109 u26 26),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6015 u110 110),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3320,(R (R Z7827 u40 40) u110 110),Z3320,Z3320⟩,(R Z4376 u26 26)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4682 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1443 u96 96),(R (R Z5477 u38 38) u87 87),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2664,(R Z6711 u122 122),Z2664,Z2664⟩,Z3641⟩,⟨⟨(R u15 Z517 15),(R (R Z4846 u72 72) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1815,(R Z5586 u26 26),Z1815,Z1815⟩,⟨Z2966,(R Z7019 u40 40),Z2966,Z2966⟩,Z3858⟩,⟨⟨(R u15 Z728 15),(R Z4991 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5747 u96 96) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3196,(R (R (R Z7691 u94 94) u98 98) u105 105),Z3196,Z3196⟩,(R Z4112 u120 120)⟩,⟨⟨(R u86 Z1058 86),(R (R Z5139 u38 38) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6254 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3380,(R Z4416 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4424,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5145 u96 96) u120 120),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2478 u40 40),(R Z6310 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3399⟩,⟨⟨(R u65 Z232 65),(R Z4700 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1457,(R Z5486 u87 87),Z1457,Z1457⟩,⟨(R u84 Z2688 84),(R Z6724 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3651⟩,⟨⟨(R u15 Z531 15),(R (R Z4857 u72 72) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1828,(R (R Z5599 u38 38) u96 96),Z1828,Z1828⟩,⟨(R (R Z2991 u26 26) u42 42),Z7298,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3866⟩,⟨⟨(R u15 Z741 15),(R Z5002 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2096,(R Z5752 u96 96),Z2096,Z2096⟩,⟨(R (R (R Z3226 u94 94) u110 110) u122 122),(R (R Z7698 u40 40) u94 94),(R (R (R Z3226 u94 94) u110 110) u122 122),(R (R (R Z3226 u94 94) u110 110) u122 122)⟩,(R Z4132 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4502 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1268,(R Z5184 u120 120),Z1268,Z1268⟩,⟨(R u113 Z2530 113),(R (R Z6507 u40 40) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u86 Z283 86),(R Z4739 u72 72),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1516,(R (R Z5518 u26 26) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2738 113),Z6826,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3716⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4907 u26 26),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1894 u38 38),Z5630,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3063 127),(R (R Z7446 u40 40) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u15 Z762 15),(R Z5027 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5787 u120 120),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3253 127),(R (R Z7740 u98 98) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4542 u96 96) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R (R Z5430 u26 26) u87 87),Z1355,Z1355⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6560 u98 98),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3540⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4767 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1631 u24 24),(R (R Z5540 u26 26) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2806,Z6848,Z2806,Z2806⟩,Z3761⟩,⟨⟨(R u15 Z632 15),(R Z4958 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5677 u38 38) u120 120),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u108 Z3116 108),(R (R Z7596 u98 98) u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4036 u72 72)⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z5093 u38 38) u87 87),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R u108 Z2293 108),Z5871,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3271 63),(R Z7766 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4354 u87 87)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4588,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1404,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1404,Z1404⟩,⟨(R u113 Z2633 113),(R (R Z6639 u40 40) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3614⟩,⟨⟨(R u74 Z497 74),(R (R Z4820 u26 26) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1786,(R Z5565 u26 26),Z1786,Z1786⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6982 u94 94) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3823⟩,⟨⟨Z686,(R Z4977 u26 26),Z686,Z686⟩,⟨Z2015,(R (R Z5723 u38 38) u96 96),Z2015,Z2015⟩,⟨(R u127 Z3164 127),Z7657,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4080 u96 96)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z5114 u26 26),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2364,(R Z6062 u98 98),Z2364,Z2364⟩,Z3326,(R Z4392 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4448,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1151 u24 24),Z5152,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2504 u110 110),(R Z6410 u98 98),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3437⟩,⟨⟨Z244,(R Z4712 u120 120),Z244,Z244⟩,⟨Z1471,(R Z5502 u87 87),Z1471,Z1471⟩,⟨(R u49 Z2701 49),(R Z6773 u105 105),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3661⟩,⟨⟨(R u79 Z555 79),(R Z4867 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5604 u96 96),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7356 u98 98) u105 105),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3879⟩,⟨⟨(R u79 Z745 79),(R Z5007 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2108 u42 42),(R Z5759 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3233 63),(R (R (R Z7712 u40 40) u94 94) u105 105),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4514 u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1282,Z5189,Z1282,Z1282⟩,⟨(R u113 Z2535 113),(R Z6536 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3498⟩,⟨⟨Z300,(R Z4746 u72 72),Z300,Z300⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5523 u26 26) u38 38),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2755,(R (R Z6833 u94 94) u105 105),Z2755,Z2755⟩,Z3724⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4911,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1900,(R Z5650 u120 120),Z1900,Z1900⟩,⟨Z3075,(R (R Z7452 u98 98) u122 122),Z3075,Z3075⟩,(R Z3998 u72 72)⟩,⟨⟨(R u15 Z766 15),Z5049,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z2275 108),(R Z5812 u38 38),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3258 127),(R (R Z7747 u98 98) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4320 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4550 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1366,(R Z5442 u87 87),Z1366,Z1366⟩,⟨Z2594,(R (R Z6566 u98 98) u122 122),Z2594,Z2594⟩,Z3557⟩,⟨⟨(R u1 Z424 1),(R (R Z4803 u72 72) u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5546 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6855 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨(R u79 Z645 79),(R Z4964 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5706 u120 120),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z7639 u94 94) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4044 u72 72)⟩,⟨⟨Z935,(R Z5100 u87 87),Z935,Z935⟩,⟨Z2304,Z5955,Z2304,Z2304⟩,⟨(R u127 Z3291 127),(R (R Z7778 u40 40) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4364 u87 87)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4616 u38 38),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1422 84),(R Z5465 u87 87),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2645,(R (R Z6660 u105 105) u110 110),Z2645,Z2645⟩,Z3618⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R (R Z4824 u26 26) u72 72),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1797,(R Z5579 u26 26),Z1797,Z1797⟩,⟨(R u49 Z2921 49),(R (R Z6994 u40 40) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩,⟨⟨(R Z694 u10 10),Z4981,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2028,(R Z5731 u96 96),Z2028,Z2028⟩,⟨Z3177,(R Z7683 u110 110),Z3177,Z3177⟩,Z4092⟩,⟨⟨Z1023,Z5128,Z1023,Z1023⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6068,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3353,(R Z4406 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4460 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨(R u49 Z2514 49),(R Z6456 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R Z268 u22 22),(R Z4724 u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1494 u94 94),(R (R Z5506 u87 87) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2712 49),Z6784,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3680⟩,⟨⟨Z573,(R (R Z4874 u38 38) u72 72),Z573,Z573⟩,⟨(R u108 Z1861 108),(R Z5608 u38 38),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u63 Z3037 63),(R Z7369 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3884⟩,⟨⟨(R u79 Z749 79),(R Z5011 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2205,Z5778,Z2205,Z2205⟩,⟨(R u63 Z3241 63),(R (R (R Z7717 u40 40) u94 94) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4520 u38 38) u96 96),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1287,(R (R Z5418 u26 26) u87 87),Z1287,Z1287⟩,⟨(R u49 Z2542 49),(R (R Z6543 u40 40) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨(R u15 Z317 15),(R Z4750 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5531 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6838 u94 94) u122 122),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3742⟩,⟨⟨(R u108 Z609 108),Z4919,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1918,(R (R Z5654 u38 38) u96 96),Z1918,Z1918⟩,⟨Z3086,(R Z7471 u40 40),Z3086,Z3086⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z5054 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5824,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3263 127),(R (R Z7752 u40 40) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4328 u87 87) u96 96)⟩⟩,⟨⟨⟨Z139,Z4568,Z139,Z139⟩,⟨Z1388,(R Z5450 u87 87),Z1388,Z1388⟩,⟨(R u49 Z2598 49),(R Z6587 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5550 u26 26),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R (R Z6865 u40 40) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3774⟩,⟨⟨(R u79 Z657 79),(R (R Z4968 u26 26) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1990,(R Z5712 u96 96),Z1990,Z1990⟩,⟨(R u63 Z3137 63),(R Z7643 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4062 u87 87)⟩,⟨⟨(R u84 Z952 84),(R Z5105 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2341,(R Z5992 u98 98),Z2341,Z2341⟩,⟨Z3317,(R Z7791 u110 110),Z3317,Z3317⟩,(R Z4372 u26 26)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4648,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1434 84),(R Z5471 u87 87),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2655,(R Z6706 u122 122),Z2655,Z2655⟩,Z3633⟩,⟨⟨(R u74 Z506 74),(R (R Z4838 u72 72) u96 96),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1812,(R Z5583 u26 26),Z1812,Z1812⟩,⟨(R u113 Z2953 113),(R Z6999 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4987,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2061,(R Z5743 u96 96),Z2061,Z2061⟩,⟨Z3190,(R (R Z7688 u94 94) u98 98),Z3190,Z3190⟩,Z4106⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z5135 u120 120),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6092,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3373,(R (R Z4412 u26 26) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4472 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5162 u38 38) u120 120),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6492 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4733 u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1499,(R (R Z5510 u26 26) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R Z6807 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4900 u72 72),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1867 u98 98),(R Z5619 u38 38),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u127 Z3056 127),(R Z7436 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z3963 u120 120)⟩,⟨⟨Z758,Z5019,Z758,Z758⟩,⟨(R u108 Z2224 108),(R Z5783 u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3249 127),(R Z7733 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4534 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R (R (R Z5422 u26 26) u38 38) u87 87),Z1343,Z1343⟩,⟨(R u49 Z2546 49),(R (R Z6548 u98 98) u105 105),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3524⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4757 u72 72) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1619,(R (R Z5536 u26 26) u96 96),Z1619,Z1619⟩,⟨(R u86 Z2797 86),(R (R Z6842 u98 98) u105 105),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3756⟩,⟨⟨(R u15 Z621 15),(R Z4954 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1953,(R Z5661 u96 96),Z1953,Z1953⟩,⟨(R Z3096 u44 44),(R Z7585 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5089 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5867 u120 120),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3267 63),(R (R (R Z7758 u98 98) u105 105) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4340 u87 87)⟩⟩,⟨⟨⟨Z150,(R Z4579 u120 120),Z150,Z150⟩,⟨Z1393,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1393,Z1393⟩,⟨(R u113 Z2622 113),(R Z6599 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3591⟩,⟨⟨(R u74 Z488 74),(R (R Z4814 u26 26) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5557 u26 26) u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2880 u40 40),(R Z6871 u105 105),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3799⟩,⟨⟨Z669,(R Z4973 u26 26),Z669,Z669⟩,⟨Z2004,(R Z5716 u96 96),Z2004,Z2004⟩,⟨(R u127 Z3153 127),(R (R Z7648 u98 98) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4072⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5110 u26 26),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2345 u110 110),(R Z6016 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3321,(R (R Z7828 u40 40) u110 110),Z3321,Z3321⟩,(R (R Z4378 u26 26) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4684 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R (R Z5479 u38 38) u87 87),Z1447,Z1447⟩,⟨(R Z2670 u20 20),(R Z6712 u122 122),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3642⟩,⟨⟨(R u15 Z518 15),(R Z4848 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,(R Z5587 u96 96),Z1817,Z1817⟩,⟨(R Z2986 u42 42),(R Z7032 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3860⟩,⟨⟨(R u15 Z731 15),(R Z4993 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5748 u96 96),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3197,(R (R (R Z7693 u94 94) u98 98) u110 110),Z3197,Z3197⟩,Z4114⟩,⟨⟨(R Z1075 u87 87),(R Z5140 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2454,(R Z6256 u98 98),Z2454,Z2454⟩,Z3392,(R Z4418 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20632 ok20632)
