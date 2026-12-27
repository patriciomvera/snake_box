import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s32712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1098986069003108408) (lf 57349)) (node (lf 1237135) (lf 9150548910053085855760) (lf 1237135) (lf 1237135)) (node (lf 15772246155) (lf 1117002666804412488) (lf 15772246155) (lf 15772246155)) (node (lf 7584211047) (lf 882780298319003656) (lf 7584211047) (lf 7584211047))) (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 7315169293) (lf 963853888913047576) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045651) (lf 105012755988492) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 8560054939110678544396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187981) (lf 1080953531236483100) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 981880382318608430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 111063492804644) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 1062930883168108564) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3825410057) (lf 1080981569252753494) (lf 3825410057) (lf 3825410057)) (node (lf 581699) (lf 1080983764853276724) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 127558314950712) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 1098993765584617508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3227975) (lf 8707755023276515573828) (lf 1335443)) (node (lf 12953329821) (lf 9297861658262689251352) (lf 12953329821) (lf 12953329821)) (node (lf 15906611397) (lf 9150666037728258162766) (lf 15906611397) (lf 15906611397)) (node (lf 70926084186217) (lf 9002812823478508863496) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8855220867485170778140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151175) (lf 945860934504169484) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 7748515293456293724172) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 113260637044788) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 9150485876150976970798) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 122606687027238) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 8707908119275567382548) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 8855121781696298680336) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 9150485880549023481910) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1004413780866187334) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 8707908129171172032550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 9003074072938827055186) (lf 10000375941)) (node (lf 56628540203047) (lf 1116976278525083672) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532717255) (lf 9298276023513268551766) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974505) (lf 666609713080860684) (lf 1974505) (lf 1974505))) (node (node (lf 10537279629) (lf 734172510832263184) (lf 10537279629) (lf 10537279629)) (node (lf 92484965266054652776169490) (lf 7379535384781250838556) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5839167561) (lf 860285395295158292) (lf 5839167561) (lf 5839167561)) (node (lf 136905775554793) (lf 765693303332306964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321931657363) (lf 102265520816186) (lf 86321931657363) (lf 86321931657363)) (node (lf 16845856947) (lf 1116992771199516724) (lf 16845856947) (lf 16845856947)) (node (lf 1876131) (lf 122606955462698) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 1044928579017981988) (lf 1958079) (lf 1958079))) (node (node (lf 10478164982626875817996) (lf 900799095143563280) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4899528773) (lf 963872580610719802) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 1062964973599031378) (lf 16712016073) (lf 16712016073)) (node (lf 3309861) (lf 8707746001783609655338) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 860280996443275272) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 945832893064970252) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 864780748853870616) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 981870486714220572) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 1062954525352886292) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8707628896098669903892) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 1117002666804314179) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 109956800512052) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 909832140035276850) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 127550328602660) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 864770298930003984) (lf 270363) (lf 270363)) (node (lf 15638012101) (lf 9298086860234290741312) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 7305541231908302716936) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 1098976173398360114) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 1098987168514752568) (lf 548869)) (node (lf 2214830105) (lf 9298275985030361579536) (lf 2214830105) (lf 2214830105)) (node (lf 1810635) (lf 9150548940839411433544) (lf 1810635) (lf 1810635)) (node (lf 7449927727) (lf 990866690986508296) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268844169) (lf 3506545) (lf 10268844169) (lf 10268844169)) (node (lf 164933992218636) (lf 1134990677303263256) (lf 164933992218636) (lf 164933992218636)) (node (lf 64327135158293) (lf 1004396184787566604) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 8560090967907697573900) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 900815593925050414) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 7084369475098456277038) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 120959097602084) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599021) (lf 8117450179329202356244) (lf 16980599021) (lf 16980599021))) (node (node (lf 720660063086346376) (lf 1135039058432458864) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1630403) (lf 1135039055815114804) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 134155384815672) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 1099005860212703268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 9002956971651933814852) (lf 1409359877)) (node (lf 1335331) (lf 7600842268271616311320) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1117010363385823316) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 1098953083654176776) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 864776894657495068) (lf 12953444497) (lf 12953444497)) (node (lf 5839052823) (lf 1044940126306500620) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 8560181039900245147660) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 138549404860468) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511056563710617616408) (lf 981880382318870574) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 193522637176864) (lf 1004411579695415334) (lf 193522637176864) (lf 193522637176864)) (node (lf 2105591) (lf 801731996492808228) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 7084252365015470014480) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 1080963973643927606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 1044943978019749958) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 8707664936990316838954) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 9003074085033454960744) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 7379517368183718068248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695889) (lf 122607492390962) (lf 1695889) (lf 1695889)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 864780748316999696) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 8043645193033766928412) (lf 133603213631667) (lf 133603213631667)) (node (lf 712729) (lf 122605479067668) (lf 712729) (lf 712729)) (node (lf 140754200477940) (lf 945837291111481364) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85772108734610) (lf 927847087293972544) (lf 85772108734610) (lf 85772108734610)) (node (lf 9224227823600260169882) (lf 981886979388424244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1004413778987139114) (lf 1892515) (lf 1892515)) (node (lf 1056893) (lf 891810587452260388) (lf 1056893) (lf 1056893))) (node (node (lf 10537361557) (lf 1080943082922737680) (lf 10537361557) (lf 10537361557)) (node (lf 4899528713) (lf 1135009369000935482) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 1062970471157170268) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 8560199070791429079082) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 8855301930079440338968) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 882810539452432392) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415253) (lf 1098955282677268492) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035172900632860393480) (lf 963877532842246168) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 8043744272225569259548) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626072694859) (lf 105014500835364) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 7305712375291212873748) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1117005968225271886) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 1135017065582231604) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1044940128856637490) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 909834881834975268) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 900799095949033488) (lf 188431) (lf 188431)) (node (lf 1044945627757707400) (lf 1116998268757901376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194667) (lf 8559919828922833928200) (lf 7584194667) (lf 7584194667)) (node (lf 3326259) (lf 8707755013380910923826) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1062964968028782648) (lf 1106053)) (node (lf 2214797329) (lf 7084252369413516525592) (lf 2214797329) (lf 2214797329)) (node (lf 13624713357) (lf 9150666034429723279432) (lf 13624713357) (lf 13624713357)) (node (lf 16040943823) (lf 765686707202113544) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379382255801213173892) (lf 3277173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567594852366) (lf 8855419023669752184856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433477) (lf 105012756152332) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 891789696731381772) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 963865988708352046) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220062870) (lf 9150422825756193669166) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369885) (lf 129755190755364) (lf 8389369885) (lf 8389369885)) (node (lf 17249050861) (lf 8560181044298291658772) (lf 17249050861) (lf 17249050861))) (node (node (lf 87971199090824) (lf 6715299469142098378768) (lf 87971199090824) (lf 87971199090824)) (node (lf 11953940565910847266882) (lf 7379562420672666271798) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257863) (lf 945863686705791044) (lf 15638257863) (lf 15638257863)) (node (lf 3326221) (lf 801731996895559718) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 417827) (lf 9297942723055982067736) (lf 417827) (lf 417827)) (node (lf 1504262753983479822) (lf 1135026961187029076) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194349) (lf 9002893888271801679880) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 1974417) (lf 981870486713958428) (lf 1974417) (lf 1974417)) (node (lf 118211661586583) (lf 1098983321835044876) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122617) (lf 8560235083095773691916) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 29139004465157) (lf 900819991971561526) (lf 29139004465157) (lf 29139004465157)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 990896932522786854) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 1062940778772611108) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 783705503489703952) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 9150548930943806783542) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 1004418179181199434) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 909820588183715882) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3244381) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 8855256894083166552088) (lf 12282290311) (lf 12282290311)) (node (lf 1646737) (lf 127558314950719) (lf 1646737) (lf 1646737)) (node (lf 8255332403) (lf 8707529812508821061644) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 963859940119330832) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 900805693018800156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 991317) (lf 1004411578487455764) (lf 991317) (lf 991317)) (node (lf 2056315) (lf 1098959680723779604) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 1237015) (lf 1237015)) (node (lf 16980123805) (lf 900825483422728244) (lf 16980123805) (lf 16980123805)) (node (lf 1990851) (lf 1044957720505810986) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 1044932977064558628) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813397) (lf 7379517363785671557136) (lf 10805813397) (lf 10805813397)) (node (lf 57729259970569) (lf 900825484228100160) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1062977070374420584) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 9003056036550084984874) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133315338245) (lf 3178857) (lf 40133315338245) (lf 40133315338245)) (node (lf 837765199679471754) (lf 900803493995544600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089988771729391762) (lf 1004413776705437704) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305913909) (lf 7305658327697637818380) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224996691971768328) (lf 89620667072540) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 105015306240036) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 8707664924895688933396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 117653516222531) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 1117005965339246644) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1098983324385181746) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 1062957271447273508) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 9298059812248247402512) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 9150666030031676768320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389501029) (lf 6272559592575707807752) (lf 8389501029) (lf 8389501029)) (node (lf 3178809) (lf 8707908135768241799218) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1098999263142838328) (lf 1138823)) (node (lf 270353) (lf 7895909108658213191704) (lf 270353) (lf 270353)) (node (lf 1613965) (lf 981897974504915022) (lf 1613965) (lf 1613965)) (node (lf 16040714415) (lf 8707628889501600137224) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 3277175) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 9298275989428408090648) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 891817738975625228) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 1044912086343680012) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 9150449847353957941294) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766813) (lf 1004396186532397094) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 8707809040083765051412) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107127827) (lf 7600743184681767469072) (lf 6107127827) (lf 6107127827)) (node (lf 11953940565910645915652) (lf 9150449851752004452406) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1044957722250641476) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 1062940778772758566) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 8707908148962381332554) (lf 4630814725)) (node (lf 3557072901) (lf 927825091356950552) (lf 3557072901) (lf 3557072901)) (node (lf 13893197967) (lf 9150566962934502342742) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 8707854069482969071624) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140957189) (lf 3539327) (lf 1140957189) (lf 1140957189)) (node (lf 63225610018867) (lf 7084369465202851627036) (lf 63225610018867) (lf 63225610018867)) (node (lf 1108007568553951382) (lf 860278798225293332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034793) (lf 9003001976861882023948) (lf 8658034793) (lf 8658034793))) (node (node (lf 83418980840616371656237074) (lf 1080963977066709046) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11585104751532957909018) (lf 900819985864507444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 1062972118746890278) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 882798990016725028) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 9150368766067990708240) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 864793388674187322) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1062972121162809418) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 1062942977796014122) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 1908903) (lf 7379535382582227583000) (lf 1908903) (lf 1908903)) (node (lf 63228026200147) (lf 105012487553032) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 76969572335628) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 9150485866255372320796) (lf 31339638579237) (lf 31339638579237)) (node (lf 598041) (lf 1004418175557320724) (lf 598041) (lf 598041)) (node (lf 8255135803) (lf 6567806583544469602324) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 109956800512067) (lf 5838921751) (lf 5838921751)) (node (lf 138551351525532) (lf 1080969471201902644) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315726437) (lf 122607492333618) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 108856349229092) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 7379535378184181071888) (lf 121506572181645) (lf 121506572181645)) (node (lf 110514274869385) (lf 9150485886046581620800) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 630578717038575624) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 945853783786061874) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143286557491204) (lf 3178861) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633913991695749628042) (lf 9298059816646293913624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 1044957718224109576) (lf 5704933445) (lf 5704933445)) (node (lf 112434528969722038816768052) (lf 7231889365801174908940) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88520417976457) (lf 900809546141335580) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258007) (lf 864786790262145070) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 107764957872164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 909808493555810324) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677893641) (lf 131952334995540) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705568800) (lf 131948912214068) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008067021611204) (lf 122609103093816) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3449251) (lf 1044946171204288548) (lf 3449251) (lf 3449251))) (node (node (lf 1269911) (lf 1080943082922999824) (lf 1269911) (lf 1269911)) (node (lf 15772278987) (lf 9150512912042392404040) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 9002677715489687502856) (lf 16980484325) (lf 16980484325)) (node (lf 3391803) (lf 945863679390810168) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 990900775847247928) (lf 90117)) (node (lf 1564823) (lf 9298122862643030704144) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1135017065582329928) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 891787497707962376) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 164929563033612) (lf 981868287690965016) (lf 164929563033612) (lf 164929563033612)) (node (lf 51132995624981) (lf 122604942032908) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 9002776796880513089548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187977) (lf 95668450787374) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 1080959575597154350) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 122609103093796) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245805) (lf 1098959680723943444) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122774184073) (lf 1117010368419266646) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 1117012562409111604) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 129755190755384) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 1062970465587003428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 6862972505321892069400) (lf 10805780625) (lf 10805780625)) (node (lf 14832672909) (lf 9298276019115222040654) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 882780298319167496) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 1581231) (lf 9150368772665060474908) (lf 1581231) (lf 1581231)) (node (lf 7986667603) (lf 1004418175020449804) (lf 7986667603) (lf 7986667603)) (node (lf 16577880247) (lf 8560172032700990390284) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 119857706909748) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 9298059828740921819182) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 882810541465698342) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 9003056024455457079316) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 9150269686876188377104) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 9150512902146787754038) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 1004418178912763974) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 9003074048749571244070) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 8707908158857985982556) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1134990677303001112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 6272559594774731063308) (lf 2105585) (lf 2105585))) (node (node (lf 10537246853) (lf 89619861766160) (lf 10537246853) (lf 10537246853)) (node (lf 92487031301390908245950482) (lf 837755298235498524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120885333) (lf 1004400583371014164) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 801722100888141844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657349) (lf 1080966176089964602) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550758555) (lf 900822184887795764) (lf 12550758555) (lf 12550758555)) (node (lf 1925351) (lf 882810541734133802) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 1098971775351734308) (lf 1827007) (lf 1827007))) (node (node (lf 10478164980977407000588) (lf 927820693310439440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 981886979388637242) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1062972121699680338) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326245) (lf 9002893906963499352106) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 3959808043) (lf 7600923333064909127704) (lf 3959808043) (lf 3959808043)) (node (lf 102158438002440724053245970) (lf 860285394489851912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 990868890009763852) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 927831143637172248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 1080949679992766492) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278171) (lf 1062972117538930708) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 9002776801278559600660) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 113260637093966) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 963880277192015924) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004413779524010034) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 129749620293668) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 270351) (lf 9150449830861283524624) (lf 270351) (lf 270351)) (node (lf 13490495625) (lf 963875879145603136) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 7453115184498247565320) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 7305793456577180106802) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 1044946171204288568) (lf 155655)) (node (lf 2214830097) (lf 6420169582758764707864) (lf 2214830097) (lf 2214830097)) (node (lf 1941707) (lf 9298122893429356281928) (lf 1941707) (lf 1941707)) (node (lf 7449731119) (lf 1044909887320260616) (lf 7449731119) (lf 7449731119))) (node (node (lf 110511187435657) (lf 3539313) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 8855401009271242670104) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 860285394758287372) (lf 6241820741) (lf 6241820741)) (node (lf 138554908754148) (lf 8707664920497642422284) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 95663149137955) (lf 5570207763) (lf 5570207763)) (node (lf 855784546461073558) (lf 819750795330633774) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718605853) (lf 122610311200804) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 8560172037099036901396) (lf 16980599005) (lf 16980599005))) (node (node (lf 87971199107220) (lf 5756068777307456864272) (lf 87971199107220) (lf 87971199107220)) (node (lf 1663171) (lf 1135043453861691444) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 891820491177246788) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 1099008059235991588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 9003002007648207601732) (lf 2483101701)) (node (lf 303139) (lf 783709903683698712) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 1135024762163740756) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 7305793433487435923464) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 16174817455) (lf 900805692213329948) (lf 16174817455) (lf 16174817455)) (node (lf 65426781003847) (lf 1044957718492545036) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 138546787147828) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 1080959575597416494) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 91263223513124) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 7379400270195359711248) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 1116992771199762486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 1044957722384859206) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473693) (lf 9002812842170206535722) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 12282355879) (lf 7600878297068635340824) (lf 12282355879) (lf 12282355879)) (node (lf 16174932169) (lf 122608834625599) (lf 16174932169) (lf 16174932169)) (node (lf 7986896979) (lf 7748299120674179547148) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973575) (lf 900809545336029200) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 8855301932278463594524) (lf 133602945163411) (lf 133602945163411)) (node (lf 5839069209) (lf 882810540257738772) (lf 5839069209) (lf 5839069209)) (node (lf 136905708437736) (lf 990873288056274964) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 83572884127876) (lf 105564055699520) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953542813) (lf 1080966172666970164) (lf 12953542813) (lf 12953542813)) (node (lf 1990891) (lf 1004418177033715754) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 909824986230177828) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361549) (lf 1116971880478572560) (lf 10537361549) (lf 10537361549)) (node (lf 57729259986953) (lf 9150566947541339553850) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960491) (lf 1062972122370768988) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 8707854088174666743850) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 9150449835259330035736) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 1004410478170505224) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329415221) (lf 6272640659568023879692) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224988445433233416) (lf 1080953530968047640) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 8855401011470265925660) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 122606686879780) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 7748434233061047418900) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1135020366734786638) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 113255335444532) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1044957721042681906) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 945863679390810148) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 7896107262643771342864) (lf 516111) (lf 516111)) (node (lf 1663051) (lf 1135012667535818816) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 8707493781512778776584) (lf 8389501035) (lf 8389501035)) (node (lf 3424565) (lf 9002902918560800620594) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1098993765584617528) (lf 1138821)) (node (lf 4362346521) (lf 7379400274593406222360) (lf 4362346521) (lf 4362346521)) (node (lf 15906463885) (lf 9298239987019668127816) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 7231889363602151653384) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 9298140881439586730008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704818709) (lf 122604942196748) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 909804095509299212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 981880387217866798) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7379562416274619760686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 129757338239012) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050845) (lf 8707754996888236507156) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959660571) (lf 6862873421732043227152) (lf 3959660571) (lf 3959660571)) (node (lf 11953868501719538221060) (lf 7600923349557583544374) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257831) (lf 1004418178778546244) (lf 15638257831) (lf 15638257831)) (node (lf 3375377) (lf 8707664934791293583398) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8707854103567829532742) (lf 4630618117)) (node (lf 1368227) (lf 819738698689445912) (lf 1368227) (lf 1368227)) (node (lf 1504262753983447054) (lf 1117024657037197396) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175194345) (lf 8560181037701221892104) (lf 16175194345) (lf 16175194345))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 1080949679992504348) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 1099000914021089292) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 9002956940865608237068) (lf 8121131113) (lf 8121131113))) (node (node (lf 46732801187861) (lf 927841589735833654) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949035) (lf 9150666020136072118318) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1004423674323501094) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 1098969576328445988) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069845) (lf 7379481334988652527632) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393151111) (lf 9298122883533751631926) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 1004423676739420234) (lf 16712016103) (lf 16712016103)) (node (lf 3473695) (lf 945849385739550762) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (node (lf 15503646887) (lf 9150404799263056248856) (lf 15503646887) (lf 15503646887)) (node (lf 131955221397648) (lf 860264503768612872) (lf 131955221397648) (lf 131955221397648)) (node (lf 7718199347) (lf 9002677717688710758412) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 981874338628845584) (lf 5301723143) (lf 5301723143)) (node (lf 1089971177395601554) (lf 7896107269240841109532) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 696345) (lf 909832138022010900) (lf 696345) (lf 696345)) (node (lf 8389615707) (lf 6567788569145960087572) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 1135012670153392192) (lf 3691192343) (lf 3691192343)) (node (lf 12886425756) (lf 927847081589604404) (lf 12886425756) (lf 12886425756)) (node (lf 1990819) (lf 1062954526829281322) (lf 1990819) (lf 1990819)) (node (lf 1056881) (lf 1062947375842476068) (lf 1056881) (lf 1056881))) (node (node (lf 10805813389) (lf 819734302656217104) (lf 10805813389) (lf 10805813389)) (node (lf 7047028745) (lf 7896107289032050409536) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1099005867393450088) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 9003074050948594499626) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064422562) (lf 7896107267041817853976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970752647314) (lf 1004418174752014344) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329169461) (lf 8707610877302113878028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956877) (lf 819744752848519196) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 9150666010240467468316) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 122607492284452) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 9002812830075578630164) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910025) (lf 117660831105108) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047669792) (lf 1135020364117164084) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443613413) (lf 1099000916571226162) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 1098986069003108388) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 9298239982621621616704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 666607515399782408) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277113) (lf 9003056040948131495986) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1062977062656868408) (lf 1204359)) (node (lf 532513) (lf 8043483061248158040088) (lf 532513) (lf 532513)) (node (lf 1941725) (lf 1080977167783460942) (lf 1941725) (lf 1941725)) (node (lf 8855513644349823500462) (lf 801715504221143048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 3449251) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 783712100559470620) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045589) (lf 1004411577950584844) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 1062926485121597452) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 100066497314868) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 7600959373956556062766) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 860285396503117862) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 9002956945263654748180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 684626313834856464) (lf 6107389979) (lf 6107389979)) (node (lf 15369576645) (lf 9298023804341949300790) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 1062957277017636932) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 1098969576328593446) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3539279) (lf 9003074068540780544074) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 83568521281560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714439) (lf 9298140915524447191126) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 8707908112678497615880) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946296333) (lf 89619861889040) (lf 1946296333) (lf 1946296333)) (node (lf 32439150206995) (lf 7379517370382741323804) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553853078) (lf 1004393986301149204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034745) (lf 8707908114877520871436) (lf 8658034745) (lf 8658034745))) (node (node (lf 83418980840614172431630340) (lf 1116992774085738550) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 100061195714612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 1098983323579875366) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 891806189405683748) (lf 2023647) (lf 2023647))) (node (node (lf 10477894764999764770828) (lf 819734300642934800) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466154191170060422) (lf 9298023806540972556346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 1099000918181838922) (lf 16712016101) (lf 16712016101)) (node (lf 3195173) (lf 1098971775351849002) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 15637733513) (lf 837753099212242968) (lf 15637733513) (lf 15637733513)) (node (lf 63228026216531) (lf 122604673597448) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 882782497342259212) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 783715955561054232) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 9298059818845317169180) (lf 31339638579221) (lf 31339638579221)) (node (lf 991257) (lf 990896931314827284) (lf 991257) (lf 991257)) (node (lf 16980599027) (lf 765693304271880212) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893331) (lf 109964249694280) (lf 10268893331) (lf 10268893331)) (node (lf 16912957596) (lf 1116998268757737524) (lf 16912957596) (lf 16912957596)) (node (lf 7852597349) (lf 882810542271004722) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 111055640920100) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345237) (lf 837748701165731856) (lf 14832345237) (lf 14832345237)) (node (lf 15638012103) (lf 9298059838636526469184) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 6272523563778688778248) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 990889780730855474) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143287027277828) (lf 3244397) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 2885984269) (lf 927825091759816728) (lf 2885984269) (lf 2885984269)) (node (lf 7852433491) (lf 1062954524547579912) (lf 7852433491) (lf 7852433491)) (node (lf 112434676543674628493180980) (lf 7305676342096147333132) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731940489) (lf 927831143905607708) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 900815587817979950) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 122608700391460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 945837291111645204) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3825410069) (lf 136347495596067) (lf 3825410069) (lf 3825410069)) (node (lf 1581217) (lf 136347495596084) (lf 1581217) (lf 1581217)) (node (lf 1892455) (lf 122609640030264) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 990907372917112868) (lf 3482023) (lf 3482023))) (node (node (lf 1269903) (lf 1116971880478834704) (lf 1269903) (lf 1269903)) (node (lf 13893197963) (lf 963880277192114248) (lf 13893197963) (lf 13893197963)) (node (lf 1135039063399416036) (lf 765686706262540296) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 990899676335603768) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1044943972181000248) (lf 155653)) (node (lf 1826967) (lf 9298140877041540218896) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 8043744296414825070664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 909801896485879816) (lf 7584210991) (lf 7584210991))) (node (node (lf 110511187370117) (lf 3457393) (lf 110511187370117) (lf 110511187370117)) (node (lf 164933992267812) (lf 1080947480969510936) (lf 164933992267812) (lf 164933992267812)) (node (lf 64327135158341) (lf 1004393985764278284) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 801717703244398604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1319057) (lf 819750800632234030) (lf 1319057) (lf 1319057)) (node (lf 135801968418983) (lf 1116988373152989230) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 115461539381284) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 7305793440084505690132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88520954912905) (lf 1117012565295038554) (lf 88520954912905) (lf 88520954912905)) (node (lf 680003) (lf 1135026961187029044) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 129757338239032) (lf 7449927719) (lf 7449927719)) (node (lf 3227913) (lf 1098999263142838308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8117513256112264724548) (lf 1089541)) (node (lf 12953329817) (lf 7084333434206809341976) (lf 12953329817) (lf 12953329817)) (node (lf 15906611341) (lf 981902372551442516) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 990866690986672136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 1433745) (lf 819740897712701468) (lf 1433745) (lf 1433745)) (node (lf 5839151127) (lf 990896930777956364) (lf 5839151127) (lf 5839151127)) (node (lf 16577781975) (lf 8707745985290935238668) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 131952334995508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 927837186387722286) (lf 66524279119897) (lf 66524279119897)) (node (lf 1056861) (lf 1004410480183771174) (lf 1056861) (lf 1056861)) (node (lf 14093889000144529899582) (lf 9003074038853966594068) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550627475) (lf 9297843639466133225488) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 963870381587464246) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 990900782491205702) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 801734195918815274) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 9003056064037875679324) (lf 13221666949)) (node (lf 10847144912193109418018) (lf 6863008534118911098904) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695945) (lf 9298276037806919712880) (lf 1695945) (lf 1695945)) (node (lf 1990771) (lf 6567707499954620760076) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 819744752043212816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 7379562406379015110684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 712777) (lf 81368088772628) (lf 712777) (lf 712777)) (node (lf 1153058410315284712) (lf 81367618846740) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 702645114753925252) (lf 1116994973108994106) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16845856939) (lf 927843783054671924) (lf 16845856939) (lf 16845856939)) (node (lf 1990887) (lf 891817740988891178) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 97860293378084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875768844) (lf 79170474770448) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 40136939708425) (lf 1080966172667183162) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1099000918718709842) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 8560181056392919564330) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 32438747488267) (lf 864774696976515096) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 105012487716872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 1044912086343516172) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 107212584943640) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1116978477548601372) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978123) (lf 1098983322371915796) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 801722101290909716) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 981897979403911246) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 1080973869248479284) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1004418177570586674) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 134148203675684) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 9298023783451228373008) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 981890277923520576) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 7748263089678137262088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 8707746006181656166450) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 1062960569982206008) (lf 155659)) (node (lf 4362346525) (lf 702645108243398680) (lf 4362346525) (lf 4362346525)) (node (lf 1663117) (lf 9150566955237920948296) (lf 1663117) (lf 1663117)) (node (lf 16175194347) (lf 1062924286098178056) (lf 16175194347) (lf 16175194347))) (node (node (lf 13490069641) (lf 3178869) (lf 13490069641) (lf 13490069641)) (node (lf 25841409253391) (lf 9150548914451132366872) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499029) (lf 1004400582834143244) (lf 7852499029) (lf 7852499029)) (node (lf 138555110105316) (lf 9002812825677532119052) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570224147) (lf 95668451049518) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220161190) (lf 9150404811357684154414) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369941) (lf 127556167467044) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 8707745989688981749780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84122707067016) (lf 6420151563962208682000) (lf 84122707067016) (lf 84122707067016)) (node (lf 1728707) (lf 837769591886659638) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 765703199876530214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 319523) (lf 8855220865286147522584) (lf 319523) (lf 319523)) (node (lf 43435743043599) (lf 1080983764853276756) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 8560172030501967134728) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1581201) (lf 927827290380206108) (lf 1581201) (lf 1581201)) (node (lf 47834326425623) (lf 1062954524816015372) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 8560199054298754662412) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511308769138242404376) (lf 1116988373153251374) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 876645) (lf 945860936248999974) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 882796790993436708) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 702640712344371216) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 1135007169977679926) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 1062972120894373958) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490077) (lf 882798990016839722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 2617319431) (lf 2617319431)) (node (lf 11745419399) (lf 819738700702728216) (lf 11745419399) (lf 11745419399)) (node (lf 13893181585) (lf 122609103093823) (lf 13893181585) (lf 13893181585)) (node (lf 7986896947) (lf 8117234002149041668108) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 9150449837458353291292) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885273) (lf 1004410478975811604) (lf 8120885273) (lf 8120885273)) (node (lf 140754200477928) (lf 1044916484390027284) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123835) (lf 1116994970222805044) (lf 16980123835) (lf 16980123835)) (node (lf 1925315) (lf 1004423674591936554) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 945853783786012708) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832345243) (lf 1134986279256490000) (lf 14832345243) (lf 14832345243)) (node (lf 7047028805) (lf 9150666026733141884986) (lf 7047028805) (lf 7047028805)) (node (lf 8255266891) (lf 1099000919389798492) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 9003001993354556440618) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361715851) (lf 9298023787849274884120) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970954113218) (lf 891817738707189768) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 6567788564747913576460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224996691971784716) (lf 1116999920173121560) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11363716797751741530132) (lf 9150548916650155622428) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12765696388745191374874) (lf 105014769303588) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9298289549712696230074) (lf 8117369114535909539860) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7896026202252887867526) (lf 117653516222499) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564855) (lf 981897974504865844) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 1062954527366152242) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 990899676335603748) (lf 3285391) (lf 3285391))) (node (node (lf 10551816850932691550222) (lf 8043681215233716191248) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 58829979639883) (lf 9150548936441364922432) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 9002641686692668473352) (lf 7584194661) (lf 7584194661)) (node (lf 3424567) (lf 8560199075189475590194) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1044956066809086008) (lf 1204357)) (node (lf 270361) (lf 7600761203478323494936) (lf 270361) (lf 270361)) (node (lf 1810629) (lf 9298276015816687157320) (lf 1810629) (lf 1810629)) (node (lf 16040911055) (lf 7305676339897124077576) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 11745452199) (lf 9150666008041444212760) (lf 11745452199) (lf 11745452199)) (node (lf 7852433429) (lf 882810539720867852) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 945832893065134092) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 1080959579020197934) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 864786791604420654) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353243) (lf 134153237332004) (lf 16980353243) (lf 16980353243)) (node (lf 16980549869) (lf 8560199058696801173524) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 7084234350616960499728) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 864791189650931766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 990899682979577924) (lf 16040911047) (lf 16040911047)) (node (lf 3408145) (lf 9002812839971183280166) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 8707908146763358076998) (lf 2483200005)) (node (lf 1400995) (lf 864774695634239512) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 1135039055815114836) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 8707754990291166740488) (lf 1974511) (lf 1974511))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1116978477548339228) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 105013292859412) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 8560280119092047478796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83417800140907063963435012) (lf 100066497560630) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11584834533905444192282) (lf 9298276001523035996206) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942187) (lf 1044940128051331110) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 801734195516096548) (lf 2056415) (lf 2056415))) (node (node (lf 51129237069837) (lf 783705505637187600) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489772093634) (lf 9150666024534118629430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257865) (lf 1044957722653294666) (lf 15638257865) (lf 15638257865)) (node (lf 3490079) (lf 990885382684344362) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9297978751853001097240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 1004379691844468744) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 747674506507878412) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 1080953530431176720) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 8043681221830785957916) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120868937) (lf 1004413777510744084) (lf 8120868937) (lf 8120868937)) (node (lf 8389615675) (lf 747678905762365460) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 109956800512035) (lf 5838675991) (lf 5838675991)) (node (lf 16913006778) (lf 105558753935412) (lf 16913006778) (lf 16913006778)) (node (lf 8929278100447367282850) (lf 1062972119015325738) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 1098976173398310948) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832378013) (lf 7896026197850478526480) (lf 14832378013) (lf 14832378013)) (node (lf 13490512069) (lf 8043681241621995257920) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 1099008066416705644) (lf 16846266603) (lf 16846266603)) (node (lf 3375405) (lf 882803388063350834) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 8855337958876459368472) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 1004423672310235144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 6567806579146423091212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956873) (lf 837759151358033948) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796951) (lf 9298275991627431346204) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407855771) (lf 12818251812) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 882786895388934164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825410071) (lf 119852807913507) (lf 3825410071) (lf 3825410071)) (node (lf 11806492703664705568800) (lf 117653516222516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 122608700391480) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 1044943972181000228) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 963849490866536464) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 9298276011418640646208) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 7231790284410349322248) (lf 16980484331) (lf 16980484331)) (node (lf 3326265) (lf 9003074055346641010738) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1099008059235991608) (lf 1204363)) (node (lf 10805813401) (lf 8855139800492854706200) (lf 10805813401) (lf 10805813401)) (node (lf 1810573) (lf 1117005965339295822) (lf 1810573) (lf 1810573)) (node (lf 1974385) (lf 7231925392399170682888) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 3539321) (lf 5033385995) (lf 5033385995)) (node (lf 16040452263) (lf 7379481341585722294300) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 909832137485139980) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 1098955282677432332) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 102265520603188) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 900815588623450158) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 1004400584578973734) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 8707854076080038838292) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 7895891089861657165840) (lf 10537361555) (lf 10537361555)) (node (lf 13490495621) (lf 900819986669961270) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 1098986074036666436) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 8560199068592405823526) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 8707854110164899299410) (lf 10000343173)) (node (lf 1368103) (lf 963853888912785432) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 9150666042126304673878) (lf 13893165199) (lf 13893165199)) (node (lf 1974509) (lf 9003056017858387312648) (lf 1974509) (lf 1974509))) (node (node (lf 9887580933094851559428) (lf 113260637044803) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 819740899725983772) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798001593970114710) (lf 860280997248581652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 9003056020057410568204) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980840616371454885892) (lf 864793393975787578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824107) (lf 963870381587218484) (lf 12550824107) (lf 12550824107)) (node (lf 1990885) (lf 1099000915765919782) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 945849385739436068) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 837748699420852240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 900822185693216826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 1004423677276291154) (lf 15638241481) (lf 15638241481)) (node (lf 3227941) (lf 7305793452179133595690) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 1908873) (lf 8855274908481676066840) (lf 1908873) (lf 1908873)) (node (lf 50033618214931) (lf 860278797419986952) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 891789696731217932) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 927827290783072284) (lf 64325255864371) (lf 64325255864371)) (node (lf 12691900401952093700120) (lf 1004423673115541524) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 16980599019) (lf 8117333085738890510356) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 963880284506996808) (lf 10268893319) (lf 10268893319)) (node (lf 16913006748) (lf 1135012667535654964) (lf 16913006748) (lf 16913006748)) (node (lf 7047258181) (lf 1004410480989077554) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 115454224302116) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832345229) (lf 9150422809263519252496) (lf 14832345229) (lf 14832345229)) (node (lf 13490512009) (lf 927847081992372288) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 630578718380752904) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 1044932977064607794) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10268778631) (lf 3342701) (lf 10268778631) (lf 10268778631)) (node (lf 7315218469) (lf 8043708241229526974488) (lf 7315218469) (lf 7315218469)) (node (lf 5704933397) (lf 860268902083624972) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187076642734132) (lf 7748398199865981878284) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731940489) (lf 89620667334684) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 927837185984856110) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 108864469516324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 990873288056438804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 2214797321) (lf 136352529055828) (lf 2214797321) (lf 2214797321)) (node (lf 2105537) (lf 138546787287092) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 120952453587000) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 1044950569250865188) (lf 3514795) (lf 3514795))) (node (node (lf 1564827) (lf 1134986279256752144) (lf 1564827) (lf 1564827)) (node (lf 15772377291) (lf 981894675970031688) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 801715503818375176) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 1044942872669356088) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 1062958370958917688) (lf 286725)) (node (lf 8191210140627507527822) (lf 9150666003643397701648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663173) (lf 8855401035659521736776) (lf 1663173) (lf 1663173)) (node (lf 7449960495) (lf 945830694041714696) (lf 7449960495) (lf 7449960495))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 164933992267788) (lf 1116976278525345816) (lf 164933992267788) (lf 164933992267788)) (node (lf 46734814781461) (lf 860280996711710732) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105330) (lf 7231925394598193938444) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1204243) (lf 837765199141748782) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 1135002771930906670) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869853) (lf 122609640030244) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 7748515297854340235284) (lf 16980599029) (lf 16980599029))) (node (node (lf 720660063086346376) (lf 1117024659922944112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1614019) (lf 1117024657037197364) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 134153237332024) (lf 7986798663) (lf 7986798663)) (node (lf 3260681) (lf 1062977062656868388) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8707809066472044118084) (lf 872488965)) (node (lf 864779649611399312) (lf 7379481339386699038744) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1062970471896088716) (lf 1080981565829988436) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657386792662171752) (lf 1062924286098341896) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 1974447) (lf 837755296490618908) (lf 1974447) (lf 1974447)) (node (lf 7986667591) (lf 1004423672578670604) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 9002893890470824935436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 138546787024931) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 963865983540953134) (lf 66524816023577) (lf 66524816023577)) (node (lf 761889) (lf 891817740720455718) (lf 761889) (lf 761889)) (node (lf 2105595) (lf 765703198936973348) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 702640710196887568) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 981884780365381686) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820872) (lf 1004423676470984774) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391773) (lf 8560090984400371990570) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9003074078436385194076) (lf 1105927)) (node (lf 10847144907794593103878) (lf 7084369463003828371480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974479) (lf 122606687084582) (lf 1974479) (lf 1974479)) (node (lf 7852679251) (lf 666609714423037964) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 864776895999770652) (lf 102816619585683) (lf 102816619585683)) (node (lf 991319) (lf 105013293023252) (lf 991319) (lf 991319)) (node (lf 1153058410315284712) (lf 882786895388770324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 702645114753925252) (lf 1135009371618508858) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 102816351084699) (lf 102260219002932) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 1004411579963850794) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 882803388063301668) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 981863889644191760) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047028807) (lf 1116994970223018042) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 1044957723861254236) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 8707755008982864412714) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 7896071238244798824472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 133605361377491) (lf 122604673761288) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 1062926485121433612) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 963859940656201752) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 1134992876326518812) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398212635) (lf 1099000914557960212) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 7231925398996240449556) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 1080977171206242382) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1117002666804314164) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1004423675128807474) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 891820483057057828) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 7600959357463881646096) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 1080969471202066496) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 8117197971152999383048) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 9002893911361545863218) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 990907372917112888) (lf 77978150488493595035746308)) (node (lf 270365) (lf 6715317487938654404632) (lf 270365) (lf 270365)) (node (lf 15906463941) (lf 9298140907827865796680) (lf 15906463941) (lf 15906463941)) (node (lf 16175194343) (lf 1098953083654012936) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490135177) (lf 3195253) (lf 13490135177) (lf 13490135177)) (node (lf 11142112669538808283150) (lf 9298122867041077215256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241820693) (lf 76970042261516) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 882782497342423052) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 95663149309998) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220161174) (lf 837765193840148526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820701) (lf 127558314950692) (lf 6241820701) (lf 6241820701)) (node (lf 17249050869) (lf 9002893894868871446548) (lf 17249050869) (lf 17249050869))) (node (node (lf 87971199107208) (lf 684626311687372816) (lf 87971199107208) (lf 87971199107208)) (node (lf 1613893) (lf 7896044233139708969014) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 8707628905994274553894) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 9003056050843736145988) (lf 1409392645)) (node (lf 352291) (lf 9150368770466037219352) (lf 352291) (lf 352291)) (node (lf 1504245711217672206) (lf 1117012562409111636) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507192107241) (lf 8707745983091911983112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 1974465) (lf 85767544537116) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1062972117002059788) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147497) (lf 8117513225325939146764) (lf 8121147497) (lf 8121147497))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511308769138242387992) (lf 1135002771931168814) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 942181) (lf 1004418176765280294) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1044926379994693668) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 9150287701274697891856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113812943986823) (lf 8855401025763917086774) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905372803303) (lf 1099000917913403462) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 891806189405798442) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3178845) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 7896026202248525037592) (lf 15503581351) (lf 15503581351)) (node (lf 1974473) (lf 122610311200831) (lf 1974473) (lf 1974473)) (node (lf 8255332435) (lf 8559955859918876213260) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 89619862028304) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 7600959364060951412764) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 696393) (lf 891817739512496148) (lf 696393) (lf 696393)) (node (lf 140754200461544) (lf 1062930883167944724) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 85772108734596) (lf 1080969474624847936) (lf 85772108734596) (lf 85772108734596)) (node (lf 16980074653) (lf 1135009369000722484) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 1044940128319766570) (lf 1925283) (lf 1925283)) (node (lf 1056889) (lf 990889780730806308) (lf 1056889) (lf 1056889))) (node (node (lf 88521223348365) (lf 7084369458605781860368) (lf 88521223348365) (lf 88521223348365)) (node (lf 4899512329) (lf 7600959383852160712768) (lf 4899512329) (lf 4899512329)) (node (lf 8255266859) (lf 1062977068226936936) (lf 8255266859) (lf 8255266859)) (node (lf 3195179) (lf 8707908131370195288106) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167022219) (lf 7600959361861928157208) (lf 129205167022219) (lf 129205167022219)) (node (lf 981902380672499858) (lf 1004411577682149384) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 747674507715854348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224996691971784712) (lf 783715955829489692) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11363716797751741415444) (lf 9150566931048665137180) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12765696388745191309338) (lf 122606955348004) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072701) (lf 8560090972305744085012) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 117658683621460) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 1080977167783411764) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1062972119552196658) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 1044942872669356068) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 9150485859658302554128) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 9150566950839874437184) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 666607514057605128) (lf 8389533805) (lf 8389533805)) (node (lf 3473719) (lf 9003001997752602951730) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1062970465587003448) (lf 1335429)) (node (lf 4362346513) (lf 702645110390882328) (lf 4362346513) (lf 4362346513)) (node (lf 1941701) (lf 963883575726997582) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 8560054936911655288840) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 9298239960631389061144) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045637) (lf 1004410478438940684) (lf 64327672045637) (lf 64327672045637)) (node (lf 113038991888536552793096246) (lf 990868890009927692) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8855301942174068244526) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 134155384815652) (lf 14832853149) (lf 14832853149)) (node (lf 16980549853) (lf 8117513229723985657876) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959644179) (lf 7379382255796850196496) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 8855301946572114755638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 990883183661088806) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 9003074066341757288518) (lf 4630683653)) (node (lf 1466531) (lf 900803493190074392) (lf 1466531) (lf 1466531)) (node (lf 16040714443) (lf 1135043453861691476) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 9002902895471056437256) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140957195) (lf 3506559) (lf 1140957195) (lf 1140957195)) (node (lf 32439284441139) (lf 1134992876326256668) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 122605478903828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 8707854071681992327180) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980732527781374738436) (lf 963870386754863158) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 864791188308672564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106994141370981130044981282) (lf 1044957720237375526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 93462246801444) (lf 2056383) (lf 2056383))) (node (node (lf 51129505521685) (lf 7895990169053459496976) (lf 51129505521685) (lf 51129505521685)) (node (lf 7896134315035445444742) (lf 9298276005921082507318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 1062960575552520266) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 1044928579018096682) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 1368201) (lf 7084387477402337886232) (lf 1368201) (lf 1368201)) (node (lf 47834460741651) (lf 1004384089891045384) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846332147) (lf 801717702841630732) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 8855337961075482624028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 991305) (lf 945860935041040404) (lf 991305) (lf 991305)) (node (lf 8255332411) (lf 9002758786880050085908) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659603) (lf 109962102210632) (lf 5838659603) (lf 5838659603)) (node (lf 138551351525532) (lf 963875879145439284) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876069) (lf 105015306289202) (lf 1876069) (lf 1876069)) (node (lf 1056833) (lf 107756703383588) (lf 1056833) (lf 1056833))) (node (node (lf 10537312397) (lf 9150404794865009737744) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147973) (lf 8855337980866691924032) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 5460866824533992112136) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 891810587452309554) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944578863022218) (lf 9150485864056349065240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820755) (lf 1044940126038065160) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582258228) (lf 765688906225369100) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1187983) (lf 864780749122306076) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 819750793317351470) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 14965735460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 891794094777892884) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759285257) (lf 119857706909780) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320480) (lf 119852807913524) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 122608834625592) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 1062958370958917668) (lf 3416479) (lf 3416479))) (node (node (lf 1826977) (lf 981863889644453904) (lf 1826977) (lf 1826977)) (node (lf 14698537163) (lf 927851480038883400) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 8707529810309797806088) (lf 16980517101) (lf 16980517101)) (node (lf 3359035) (lf 891820483057057848) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 8560181070686570725444) (lf 1335435)) (node (lf 10805813393) (lf 9150287705672744402968) (lf 10805813393) (lf 10805813393)) (node (lf 1941645) (lf 1135020364117213262) (lf 1941645) (lf 1941645)) (node (lf 62129856946281) (lf 7305712368694143107080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 783712102706954268) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1004413776973873164) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 7305793435686459179020) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 105564055535668) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 7896107279136445759534) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 105014500982822) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 9003001981259928535060) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 8043465042451602014224) (lf 10537361547) (lf 10537361547)) (node (lf 1026930679425286276) (lf 8855337975369133785142) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1099000917779185732) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 8707854085975643488294) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 9003002015344788996178) (lf 13221568645)) (node (lf 30239724199943) (lf 1080947480969248792) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714383) (lf 9298239994716249522262) (lf 16040714383) (lf 16040714383)) (node (lf 17248952553) (lf 9003074032256896827400) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537246859) (lf 734170311808974864) (lf 10537246859) (lf 10537246859)) (node (lf 63225878470707) (lf 9150404801462079504412) (lf 63225878470707) (lf 63225878470707)) (node (lf 712789) (lf 1004396185324437524) (lf 712789) (lf 712789)) (node (lf 113643749955258445950943288) (lf 9003074034455920082956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840616371656237060) (lf 927843788759089210) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550824091) (lf 1080963973643681844) (lf 12550824091) (lf 12550824091)) (node (lf 1876163) (lf 860285396771553322) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 990885382684229668) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875818004) (lf 864770297587728400) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1646665) (lf 927843783457488954) (lf 1646665) (lf 1646665)) (node (lf 16712081641) (lf 1044957723190165586) (lf 16712081641) (lf 16712081641)) (node (lf 3260709) (lf 8560172049193664806954) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 15570616456) (lf 9150422813661565763608) (lf 15570616456) (lf 15570616456)) (node (lf 63228026183699) (lf 1004393985495842824) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 909804095509135372) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 837759151089598488) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 963856087936303132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1044957719029415956) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8560054943508725055508) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282175639) (lf 1117002666804314147) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 927851479636181044) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1004411580500721714) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 120952453529636) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117288054694580748428) (lf 7379562399781945344016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595147913) (lf 9150512907644345892928) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250187) (lf 7231754255613330292744) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 1062947375842525234) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315218445) (lf 9150512885654113337368) (lf 7315218445) (lf 7315218445)) (node (lf 51132995625029) (lf 1004384090159480844) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 8117333081340843999244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715085) (lf 981874339434151964) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 95663149187118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 122608834625572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 1044916484390191124) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825475609) (lf 138546787287075) (lf 3825475609) (lf 3825475609)) (node (lf 565315) (lf 1135024762163740724) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 122610311200824) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 1062964968028782628) (lf 3383707) (lf 3383707))) (node (node (lf 1826971) (lf 8855401004873196158992) (lf 1826971) (lf 1826971)) (node (lf 14698504331) (lf 1080973869248577608) (lf 14698504331) (lf 14698504331)) (node (lf 7584211051) (lf 74770549080072) (lf 7584211051) (lf 7584211051)) (node (lf 3522875) (lf 1062957271447273528) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p32712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc82ac7bb0f0722843c14f69822e3cb602081d702991b3e37087448d971b3c39486ca9cbf1d6c38d487b8a7e14e41ee83b8906308940c54829843a062a40fc0c5038e073c10347d3912e21ea3e5c1d301f203123e3c21d044a0d4a3cfc6a902d60c3a3bdc829113e20423bcc1850306081a3bbc567006e12741cc47758cc61bac16a47718912042c09e476b8d5205ac25c46f18f7e1aee43f879e8b0b1b043618744829f1b7c27d4149829e00540a44557814a0312038c0a5052a09d2037c1150226081a000c00100de1064037802d00561dda037c02d0056009c35d40098b0241c43f3400180de033403880cf01ca031c2ab800108320022133c5230c32110a004c02d005600a40128009000633ec67c8ec7081a1bc42e383f3105620c43b587710f8e207c3e985850fce3cb47b382330712019c2ce905704ce071c0e780bf0ee9000620c802d00563dbc3e5802b005a3dbc0148ec7047a00047b383db0ef609840eb8778904b08dc82a47cb84b23cb23bdc02d005600a47638cf903ae2a74567861905411dd68348206800f1dd43e540018012001c000858b048e0ea43b3c7c90b97215c412455780e2033c016802b004e009400480030002172c72d83870aae39a42bb8f688aaf00ac013802d1cb6172c2ac800900061dec20384151cbe398c2e383f30dea20a43b3887110f222342ab85f30b4212343e250758e4a18ac45790739162220240ec89f10511dfe3b3881c8b0b001c0008583048d01be03784190b0901be2c2802d005601bc3bbc41f1ee101be015802d00de3cb42c2877f0362033403880cf01ca031c0048003081a1bc42e383f3105620c43b58771103e1f4c3f38f670712019c2ce905704cf00b401580291d8e33e467d8025000e000c0628777003a028c1338145066205841a9837b040d210600e814c8b0b00b401580271cb621042c25071904a16b43b88876908300ac013802d1cb60e1c3bf8071019e00940048003000221047b4c39f080e0f5472f8e5d0b8e0fcc2c083a910e71df4415477b8056009c0168e5b070e00940048003080e397c2e383f310561dac40f87e70ef63972420c77f0ab200ac013802d1cb600a40d88071019e009400480030aee39a420384151cbe398c2e383f30dea20a43b3887110f222342ab85f30a66168433a848120e11fd60b082068fe31dd43fa476d8eda21023f3c00900021f662c083a88f9f1dac43947c58b5a14cc33a477f80de172c016802b08323cb412c8f6e8efb1dac40f406f8362033403880cf01ca00b401580250012001c000806f0ef2160c12387c50f921d9c3b88871104a0ea43bb802d0056009c0128e5b1cba0e1c1ea839f0aaf155c2bb85ad0d6639a23bdc3d5073d1de6016802b004a172c3bbc0c5014a106479c46d7905a225c41f45cf870e0e7a2e5c02d0056009c0128f691cb63994177c38707c20e7a144c7470c5507ae45087c680df033403881eb000e000403782ef0b06091c3e287c70ece1dac43887cf10ce0a2429685c90b96173c2d585ad0e9a18a4440877f115e1abc3924289819a07ac0f381e30056009c0148009000e000c13381bb0f4a1eac3bf877b0fee1f6419c82890dae156429b42ef8362033406780e5005a00ac0128009000e000c00082ef048e1f1c3b5882b0eee031405386f10ba20fca3bbc02d0056009c00480031cb61aec2e4840707e6397a35dce5b0b0b105c73342ef8b0a14c4295806f0362033406780e503d6079c0f1802d0056009c01480250012001c00181bb0f4a1e9c3d5877f0eee1dec3fb88830fb20a2435d80c5014e0bba35dc02b004e00a40128e571c820cce08b814c86531dc441842ef8de20fcc41488310ece1dc443c87d304ce0ce438e86d50c5617ca037c2ef019a01bc0f381e3005a00ac0138029000e000419982470f8a1d9c3f881bb20e61eb4194877d10150cce066806f03d6079c0f1802d0056009c01485850b121de419981bb0f4a1dfc457872520e61aec3f350739cb210647ab432983d6078c17987e706521d441bb4f699cb615c473247e7800e0004179832b0f9a090a3e8c89f0f891f363e2889f0fe11de62998531000e001400182c504ce1f9c44b87d085df079c0f1802b004e00a40dd87ab0ef61f6414485c905de0004066800704861f1c3b5882b0056009c0d880cf01ca00b4012800900060fcc3bc8e5b080e397a3d4c5830b591de606280a70de310647b442ef8056009c01481e703c606ec3d5877b0fb20a242e487a90ef21fac3d3877711061e943bf88af019a001c001800105ee0bcc15b82ef04ce15843e687cf0ece1dac43c87c7048e160c2c286f10be61bce3a9862a8de307ac37986f10e4941c67208e6120df04640a6506d81e241ae42e8797910e1e5a834c16502d2008a833c16702c6008a832c15d02b6008a831c6df034613ea830c0cd01dd417e0f581e70daa0cec37e8b998fee22c44514a5386c20dda346c11705a51a1e346853d0d0d291e5298b99064a0c645234b9994a62e6418b8a6a94a70c8c18a832114a50a7e119829f04e1417626984d1097e2a3282dc9fb098e27d282cc47709163fe282bc3bb088a0ef282ac1170cb60b4a829c21d02be063a828c05f00c6081a61cc4d1097e30e2827c0410299413623c848b1e2d412e825904d004e00ac720504da09637bc0188dd6a09700a401780351bb1) (ReplayFast.packedGroup 6 0x63a889c6fd220321fc42d50f7a21e41ac07750f58182077a877c0cf16e1436e40c87b4a187134c5bd50bd80ae0164103476f8ede1ed2836d06d221d42ce0f6886ca16303b431490a38f36222a843c567220141ee4488536a0f314345bd5057875a12ea5a0c0cf01dd22e6091866505a922de3eb8284916b004400d814c837b082c0de481f8082207a1c5c38b21dd22ce1c58b408f8b156c3e242f7845a0bda458c3cb21b522be84490f4914f1d1c85948a586c2421a450c23321ed16261b38588913f0d84858489b86fe430a44bc37f2145221e01b90bc8fb30e043ec4861845641e23e5c03b0f95215e01b907a80e308d403842c184620b02148c3670521212e10b906087570e041d5430186ca0c02124c22d049109161168244848f08b41234243845a090a149c36705250a3e1b3828e87e70e0c1f942fd86ca0bf219bc363066d08ee115823a858b08c4162437586c20dd21b9c36106e5203e1c49056872b0dfc1ca439186fe0e421ccc37f0731118e1c2846287530e041d44461870a11823d8c80f0f612036407880c8fff203c3ff47e3901e1f8a3cdc80f0f3507b643081ec8f5b21843d6483990c220e2400c86110951e664308798801f200400747c390021f0a3c8c8010f211e2e400878a8fd320043f4476f90ae1dba442c887110920de44388368fbf221c3ef47eb91361faa43fc8a71149211e45388468ff3229c3fc47d7914e1f5a435c8b110d51dce4588772906b22c441a47f791621fda34bc87f0d2d224643f889090a721fc42947f390fe1fca428c89710a120b644b882c908b22844224865913e21923b2c89f0ec920f644f883c8e4b22d4392489991721c92437c8b30e4921b645b872490d722bc392469791321a5a29bc86b0a6d21a6434853690cf219c29b486590ca14da3dbc86f0a6d1ed6436853683db1ed40f647b38f6607b23d8c7b703d91dce3d881ec801f1dcc007476f8ede003a3b4c769001d1d963b2800ea22310d4202433586c60cd219cc36306710cee1b1833a87e30e0c1f843f587060fd2232c38508c94136249904ca1ff08d487f439f870e0e7a0a7c51f029d432e29090caa1d70e34875510f843242ba886c75706f1429e33290a68eef0dfc3bb487b80ba21ea3bac2370ee942061b19080a0ef0e0483b50638a32418a150c36f0541110e291844284e308d41384275846a09d2139c23504e513de28f84f6880b0e2c202468d846e1a32186c36d06190c461b6831086270db4189446d871a11b21a4c36b06910956119825484ef08d413b429f81520a7a167c237059d0b4e11b82d288eb0e3423a446f871a11ba1ddc389077512f629084bc8977148425d44b98a4212e2185c36d06150c3e1b6830e85af08dc16b42d1846e0b4216ac23705a909e611a8278877b0e241de43b987120ee21dac38907690ede1c483b688e70e3423944b58a4212d225bc521096d13fe28f84fe89f7147c27d44f98a3e13e227ec51f09f943ee1c490faa1cf0e3487350d9846a43623b5c5210ed541fe11b907e8f3f0db43cf510b83b60522884c037072d441e2a286848fdb226c3f6510580be081a881c8930cf1440633c83971127206444950ff852e02a413a50fd8b36164c363405b80b6019c1f450fb80ce16741de40dd81ba0364011439786fe0e5a86fc36d0d3e057c187508988f612542488f0688e30e3423847af841e218c0df880f0f5d06f605d908903793db686f8f6b1d8e120c7b6439f807e0e7a307c60f0c1a155287cc36d02be0c2a87bc29504e543d6787847d205143ce39487310e3543c61bf8037027642ec1cb44718cca048c23850ef87d210d41de50ed8082155a875c11908e543a668584771a0d439e28f852108d943962cd85970e890b0e11882c2a1c708740c350e1871a046423850dfa1be3b2423f8ecaa1bf12642438f7aa1bb0e3423850db8b02013c2d6807920e721dc3c4c8570f111f6e83987da8b13033414942f78b12193417b85370492001c43750d98bc602c413b50d78aba16b286ac6170c2615521c9c37f0725434e1f4843b0779434682b83e8a19f06040bc8e46968310dc2024b379c2205e476d4a33948e28cc8678b37064e2d02867c31b063e2d6a519ca47148228cc18e8a34a19b1cc439386cca197058425c50c986d6195c32d8348a18f00cc86150c583de07e40c450c38ac60e6240cc85710311e860f781f9031d18fe42b87a08c6718fc3198744a18315cc38a8684a17f1c5c34350bd86fe06e43bb907b2177206c3d1c8010f451bb62a185450dd942e609981bea16f18141b380cd052142d645288a711050dde3a4836104360dda859c6050bde18a2858c74b06e942be3a98528a15b1f943ce50aba11a1d643a250a98712148c29083bc8fcb227c3f24191832215a42b2903083233dc42b08f72831b06340f88190a14f048c23a42ff86ca0bfa852c78310250de61b08378a14700b41ca50a1897e1324544509f8a4241a4011819d040d4276401909b91621f6a84cc85b0f4f229c3d35097844a42560b0818ea1271d4c3018433212318ac847d0731069423636e86db0aa9422e2ed861aa113079c076508784360de4842c5291016217e430885e86f3086c1bc508382be08940c750818db2066c19c507f8cca048c169507d8caa155434d8688a0f70b8c24e8109027941e62af823aa0ef162c02a83aaa0e3)) (q (ReplayFast.packedGroup 6 0xdb41b482d1059e41fc8e8865b020e34b465c8d3b09120bac01a856904761f043df863f112204ec923816f0d5a28cc68f524d87ca4902925c6490cf1492638a8354a48f0dac1b682d10c8a196c33c8d3aa48b0dac1b6810702120b3c68d52438b9e49040228186a48315c41cf523f8cb243aa91ec6050c5148ee1b186d510d548e63aa918d842e45ba8c4c66323111bf636a86fca20303548c64b838a0a1b4c3a4820f22022e0a91bc07920ab415411d5235809a00b403c90a5072548ce0d686eb09f548c68a28374a45f1d242828528a45b20ec4068181221946a610c91a890df1fe4437522b8ad60e5a620c4db09923102914c6030c510c0618f81530d260c02913d22720361adc82452278d661af480e5219a4322a1c2678a76a443487c910522589b2135c50f521f89b2487a380c5ef0e0128862828a20a4471b4c8895221a442302426d8a72a443131c2648a76a43f135c2628a8ca43b048408e8206a43713642698c00a433135c2688a708427084c3a5832106e9485e0d183fd09f948563a985ef0da6141437e521384960a828a1c21b1006450a908c8930ce9451e0cf80db228d47260ac91c8a41f098c8b1520d8b86097a905c1d100dd4826022814aa40f086c13186d90336450c19d92058ff220128ddd1bb0729480e2ec8274a403427414851ff8436450a8fec7f7067543be28a90eea3f70c544eb51f98cb61a22284c1950a1242e28e0c6d92381465e4359196a3ef033c10591f5970641ae83580eca3e71db4232519ba33603b28f8c03b0189448689081baa3cb47940d382cea3df15cc34251e5a0fe479416851ed8bc209da8f5c12b041206fa8f4c20f1705479e36986fca3cb198c27d51e38e621dd418751e1807a02428efc163061547760669129114d476e41b885ca3b30c2c35182d4a3af0adc84051d5888a30728e9c8890c51474608b82cea39f05ac25d51cd82c212ea8e5c50d2261440688086fa9147098c45151138e92444a8e0c263216e470419d51c98d2a0bfa1ffc3ff238f06ac27e519f8c061e4c3cc88351112467a8e2c01b0289470e3d687fca3831fe43ee51318bde44c28dfc041018946f615a830ea2671f3c4334431886610c42c0913307e946ee2d691b98f9e204a8dbc03d217a008a8dac5990775453636f914ca3671e9c0e051b182be062a8d7c53b0a961a228b2c27504e2178c8b251ad8ade1a22423c84710b546ae52981c10f5a202a8d4c0cf01d9469e8c28396a34b217c29451a38fb618a28d0c19d033e008a8cfc433078e18aa8cec65921c1466e3cb87b2a33320d48cbc8810c51465621391938aee1a228b3c605019a20ec41a879b0fc622048b351918c0a033442c885d21361e5c4429167a16e459c076518f8d421d128c6c60b0861462632f8744a2f7182c148516784fe18a28a7c5ad22771f3c3dd513386521ed2858c0cd0c0a42c25c5d12701d92e1e06680ec970714445bdc7490a512dc60c986d506752d9e2ec827296b715dc2e747f58a421fd2582c87f10092ad60a181410045272e131833a8c5b18b4227914e8c5b18b4899845116cd18b65c38b05139618b455a835116b6086c84285010ea605bc5c58b7121de2e0c2818b7aa1df1b7c83cc1a322992e2e8a48809110a202c41c87990c06033c21986290c5645bc07785ed017222c2582cb8b170e2ad458282ad16b6086c83c85010a0a2e0c0d19149226e44ea83ccb5b169b086c8424b0597162e1c4e58219160a41e45ad4b05956a0d2c5a6905f05462c1255acab5041e43bc5c382af05620a9c5ad89cb160a02ec3ab9170a1df2ad4107917b21de272c15282ad06a62c145ad86e10c0a452c842880b0a02141c41c8b8322ce06b45b884fd01aa0fac21850ef956a1d4c8bd820f231214042838b830dbe46345ad80bb21dd46368bd8ab505460d345828b4d231702ec8c15189a1322ad2877c35322de459c8775187847646163e1881aa307033413180ed216e460684d8792a2ff419c188517d81aa10ca8bdcab517160d7415682a3055e272c5828b87041602ec06686050e8e45e62f790b0a2ef144484c51758dd613fa84cc20f0176443c84c885d03ce1e5c076513f8c0644fa8b9c0cf08660f2c3155171819a45be529914501d945b637281a5059a0d228b5d07f069145a689b8628a2cf0fdc8b2c1ad09f9458e0cd86d9067545860e0911f01d9457e163830aa2bb07cc1008188a2b7057c188515987ee13e2889d1130a51455e8a28a52a2ab068c27e51538c0610c28a8c59d0775453e8998b66a29b0fdc27e5099841e426283cd079210944ee5c5874706aa17bc375862909fa180c89d514787f602ca898c747228e443a82fc6d5114e1814131888121361fdc898829091471b5437e905f1146426c14850c387ee29060d686eb09f918b68618a408c4f18b438f8626a29708348a4514790b6217443f8885228d45263aa8a52a28f1bf43908628a28b1e6440551438eae294a8a0c0b507d6109a84cd10f21320702842c757210a294a89fc0cf086144f6442862aa2770fdc5b851398dbe13f21d1c603074610ca89bc80d111544d63b28810a267133c5bd513183ce0cea897c6030c5544b6294912b90be2222894d0a301dd449e41a8792a24b182c1495123a14618aa890c0f1223f1e5c3d5511d8eda205a88dc6d309d944663018622a22f42d437e51158402) (ReplayFast.packedGroup 6 0x33b41aa8d0519f232d4243873706d61d0c397836f06d20d4c0ee90631a121c6c2098d0109c22f0c1318b2899af0f6c2e14cc7856a331c2b585692549331e6c58d57198e124c01c8cd705d608ec3e088190eed335e01c927f06d60db417282d10cb6361a663d26506d60db46748cd700723394663848524fd4a2601c82e524fd49f62c88c689b2315b495f4d8b9aae499415a8d91199600d46c5927d0476191c244810b0f721f043df883d0c7e2244231813b099a19e293ec2b5254936a6026817700e9362e17592a49aaf0dac1b691d09a9f49f444a4cfd82ae08f412f4c698c82170a631c04d00f1317635a86788f7700e443087c110320f341cb435f802a006c929415798ba4aac0ab8c6918ba322c20f928c82af31a467e815706be4a7494c827b1a7d0d7e6348c5d255635820abccfd18d2055c94c82811ad9055e04b8383254233f4631802b00d631a46a7855f04563174944835f0bce355c43087b90f821eec3bf878910321f3c6d48d5b1b164b3496492650b020eac1d492b50eca01dc2d585ad1b22055c301842d0422043c3a681ed23a54a8667e8c69082e106494c8d6d0502322a94cd2ab18b9318e62e92ab18c5354e04b84e107e9318e6348c6318b935161e592b498d331a467e8c5d2576351494c827b0502105c6a9529998ba4aec67e8c8704fa105c6564d45883231a662e8c691a8a4a6462e92bb19fa09ec9514d4599fa31a462e92bb253e353c2af8d451b514a7e64a827b1a8531b635e85ac98d3317412b8c69258a317495d8cfd1a9e157c9448c6d072a3514630827d083e31ea6a2c81b0f86317495d8c6919fa353c2af9289254221846a28d5704fa4a7a962cc5d257633f46a1827d083e366a94cc25718a531a662e825719fa00ac018803918d210646294d4fa5324b146a7841f1b9d353e67e929918ba09f46a752c5a53232a467e929918ba09ec6a7d2bb1a9d4ae604b83f29b5333f40158da9072933f662e8257257233f462c802719014ae695c8cfd258a4b3a965d2cb005a009c64a52cb98d200cc6294cfda59633f4967c41919f13276643929d19394b2e9658c811a224b3c13f8ceca59f4aec62e52cd98d2013c6c552cb99fa105c67c52c998d20f2c6c54cfda53234342ae8c5d2512095c636839510261f3c67e8cf50d7a493a6d4d29918ba4a241e883c51b514b1e32c90dc998f0b9c1758cc6a30b08ec8c28394a58b00e40168c58a5872e4418f8bd8a5830b9c11d52bf8c6e170a95ec3ab093e4372636c3c307a231b295dc36b06da0dbc941c273250609c295cc25718b91f6e91e87db0b114ade3598c00a51f00e4947823aa56b013c03c52b38d6a18b291bc03502ee48da956c54b0d09355e9558d5719e233d41b5836905ba492468a4d579aae4ab416c913b1b0d4ac6008801b02954abe38a868aa55b4aac6b8913b86d60da49244d57a5560b841738d568b5344ec2d4528f8f761f3c92751a7a34e08ea946c36b06de4aac6788d6d251e150c13e928c98c7095c631528f86d60db41b78255003209f494752ab86d60db41b792a985a20b3c2a292a780360952952c36b06da36746748d5aa547095c63052a1805616041e5804f06de0da440d88130f161f3c03b85ab01ca1874159529f86d60da4430827b05be32b468d8ce0a53b0dac1b785e3016209e294dc4cd0b5944ce89985aca533096462e52978eca36963dc823a999f326466781b91b494a2e2ad82e32515208e3b68822a29f157c8a78860a52b280426489a2a52703540f6529193220c744ca528f84e234fa946c2731a7d348e08482df1a454a2e3249268a5130db41b792878b3a019c12a5285806a0b940bb8d22a507150c00c8254a5030404159527fa30e0e6293ec7c3047549ee0c08078a4f31284614527780ba0eea93ac09f0ba20fd2939c1dd06b149c62bb926f87c60e7a936c1dd06d60da4935c71706b149a635984950cf1499e32c8682a4cb0dac1b692638246199416b526197e20c7c5cb525186de0da4923c6410565490e1b5836f1a69347e1b5836f16cd346e0eb835299d3196c1684c5d99d2491c68d8c5d05b2347a827c3cd072934ee0ec904e9a6b02941384d2382761bc44304cb98796160402783aa98bb347c62e8cb91a46494431692431a6a097c35a808f1a76497e2bb839ea487080c0fa924324bb023c0c7525b806a04ec92bc6f10475494692c85c1248715c410181f5248532e662e820303ea32e40c5524f8786160486b4d3186de0da41594cb9807215ac11d87c1103232e462e4d2d8b220eea65ccd1f0e5e1cf465c8d3b0d921adc3164cb9840607d40c7807d0106023c68f8d310c5a1af469a856f0d12151432c8cb91a5a11e41cb52418ca604442314d31840607d40c7872f0e7a349e12e86cc9973080c39b81fd0e7a0f0469383bb077212e421a8659023243ac345814d0a3213f262ecd1f04060db439e83691466493c928925b0b8216cc92b8d311a4615ac1e783c10476317469387c100ba0eec31f84b9248232e401e92458232052a920d24502f6124c09d4d3186da0da451985c10ade49042e78c5d008a060465c8a3b091e1054698525b86da0da468f8a3324b31cbc39e86cca4af0db41b49255967228dc18d8b50a4a7040c04852518e5e1cf4012802b0072317469185770b9e0f94366524f86da0da468f8a330e5e1cf4364524786d6))) (q (q (ReplayFast.packedGroup 6 0x12ae02e83d9076d115e9728db5012e37446e984ab1b8e1c649698dbf08ae10846cc84850066159c1cc8d371021115e9698dbf12e2115c22e851f0e5a1cec3629093898e30ba69bc5230a4225c42508dab21f634dc11692e51b6a0e0c97a8765008e01341db808f18f11c666e98cdf005e4c346df87190d76205c3bb90928e33042c92b802f0a3e04dc0d887190a394c3692b85210a3e0e34853846f1ad6041c17184210276366435d88170eed495e24e909388423662255cdd1095600cc20b8d988957374c92b841725fe374c6cc84970ace0e64408883d103a4b946da80970c8e13846a983f108ca173408792e51b6a13846e98d99092e25c4628851f095613145fe44ab8a3e113c2288c2d13ee1d4c10c80cf0956424a92bccdf0372126c687856905d6495c09f4ce599ca206a985c51f15ce141c61853098a3e148c983c0b10bc61012977c3d525dd4c1608b93038cb60b52863c02f02160e1424392e7218d12b638b851c895712b4255842d085642ca980c01901894bd6396873b0d9a4bd297fd2d31b7d116e290851f08b619246df90a71ad5034e20a8d9881a303440698764a5fb224433a52f592e2148482e92f4a5f70cf41aa52f38a3e4bca97cc5210a3e4b3297bc33d06a54bd62638a86a2df045c0a54a938432033c8b74a1b9436141c2888a92a5e72a0c2838a16a5e3196c34552ef894236aa8bdc0d522f54b8e2fb845295d30b9c687497192e24b8c6e385210a3e140c2878ae925de10646cc92e103ae337a977c5211b8e140c28f850f15d207dc0ff81df25a611dc6df52e392e210549718d9892e34bbc4b88d99082a4bbe28f8521184a1cd439681f703fe371c974850718762b7c9728db509c236fc87392d30cb2077c975c41f0e354b96206840b19564b946e8497192e210246da49718a02147c2908c250a46305c4b883ef25d6309c301841b083a374465590c70066206c3c892d50ea602f4976c20f249f493c29452eb8a4214045a682af17c54b8e97192e119bd4b8e96992e2a5d3148428f85050a1a309261dc5210a3e30ac2818c3aa5cf42ec09b4845908a204a900c0d50c164802972c2811a1d4b8e23c8dbea5c312742438dd325bf4b446df52dd8eaa180c10b92d798aa0dd296ac753221e493e895862aa27b1b6443791d698ab44f44044b058a4601e403a83bf01ca114a44fc21b0eae1b4c282889f160a1bea43bccab25aa4b5c96e8cab18aa1574927887710320e4296ec47925a6328a96dc11908e94b5e96b8caaa5b318742fd52d798fe00dc62a855d09260e5c40987cf249e4b5635e8c92a5a7148428f92cea5a3196487352cf823211ba966c38d214d4b26175823aa58b326c87d8c8498ab148429183bf07a20f0c62a8c9b257f01741db524f8aba1484291924f193643ec64285830b5a0efc1e883b700ba315295dcae7255b141457051518ca21b541624a2180ce454250dca2114354aae3af86cc8d9f1d6c36745aba37216aa952c3cd0aba31b294ac4db252949a62ad9268a5470cc413b52a180aa091a70cc27b1c314a7629a8464a52f16441dc528185aa49b62a58276a4d70cf486c52498d6619d289dc46300160eaa6cec6df09ed365614a92029adb1acc2d3426584ca0b126b4c583009a091a6adc33d05a9350e04b85c707e534fe2c083cb0b5907ae0f5876899cb1e8c09d4cd3806200ac6ef4ccb8e6e07f46458ccb194a334c650923f09fa0fac64e913b04fa32b2669c48b0ad600e4669928d19b744741cc4cd3a27632b4270827d19390996132823a99970dac1b481db24d5330601c856b073132f63ab8528847f15ac01c823a812733b4049823e857f15a4324823b058609963f287b8847f32543a18d5b19960b7c1b7823f15fe490c6a1836b04c62d1a11fcccb06d60da424a848f1b3a32f46ca409399da1d0c1328c7d09261d0c645823f190e042416f856b00720dfc1b5836d06de2cec5a38aff057e08ec3dc87c3012508fe08482df0926055c1b5836d06de2cec5a3823f15fd0996132848b04ca124c66d926d0922339265ec1dd24d50996921856b0072099469f927f197909961328cd3198235a46b0c36f06d219049404cc1998235c41758d6c84cb334c6b08d8a847f099411f4d6d8ad61eea6b0c2e105be3392669c36b06d2334c6b0827d06aa1c546704d61813e055c1b7827d1ac20b7c0848d6d15fe08fe2b5803906fe08b411f92969adb0dac1b6836f171a098c5854d6186d60da49248d6c99a74a846b08cd305be042494e827d1b6d4a762b5803906d60da438a929ca54309f42098ce11ada15ac01c927f85be49fa94ec35903624a6692b813ca51b0444329846484f315cc345409382ae08b41b5836f048208fc3db87650b8a024c13c527382f201e26c5c56b1a2b00e493f489d901a2272676c74319f233b467a4cf18ea20dd2663ccc702790266116809900a2003a676cc8119e234541b583691b1632d424c8cec9b170dac1b481d706b1345668a8d0506d60da46c58d0903ba0d4a6c5c499196a01046c54d15890a11fc68a87171a1142b629d92ac9b17075c8374cf199e2158c2b38d111b0f44ec68a4d57a15a0b0a678cc8119e232d4680c36b06d2346a678ccf1021200dc16d817b0276331e35d881707311d0e6638743190133b69398d088e8749941b5836d06de0da416791d105a200742a5865b04f2) (ReplayFast.packedGroup 6 0x117e28f8c2e88b31cec068872d0d8a011c06984a50d6600cc2ae848b0732204c3e7845f08b1129606984a50b06160422e44a581a600cc2ae848b0732204c3e7873b0e5a1b1422c86bd1b11128e27084c71849117e019855d0a3e14cc2c1858108ba125c1cc8c2f102e141497e445d8a42148c69e90fb1b5d116622c8dbb09164b4c28f8dc509c230ba22cc0330aba147c24b8399102e224422c8c2f0a0a141c33a8c3715ca19143248647069e1e8c6b24459892e1574290851f071a429c08c84750c8a152c29e86750cf21bbc37a845d05c211646b7445d8aba344c22cc3cd25b2169a023c0d1008d115e63a84ab1b4d011e02380311a15011e6e692d31b7a191c069810d0ab636cc04b83830e5a148439d851f08ae372c2e386c508f61acc6148c2f12f6117425087b7008e003a22bc457082e365a22bc45725a636f4323810d0ab636cc04b8383040a1cec2428399102220f443285c50ba211646a6928d08ca359c083833d11420c441674459a5a636f41c185210a46128c1f68c16821b148429185830b0234cc87d8da681a3034c968884908b204346de8d9708f20342023c0471b4d034605a80d310921164068810d1b2e109c019855d25a236f404b83991022207441e845f07ea4a342e88d6718a2353222fc4570ae6034c2ae92d11b7a0e0c2908523094625cc60b896f07da1294088845f1ace219432d857b0d1617d42aa44a5907a4b446de872d0e76118c3298d670d9a47e2251c45d0eca011c2508da6808f011c290852321f60edc69983dd009a31d222bc22b1a150436086847725a20e9e2458d92821b02d421380d125a2043427085731a0e09ec6a587150c7a043e2ec85fa821b02d4213857301a2025c968810d1b26157401983991022205c40e885307ea171425185130dde115a086c0b5084e0344086851f0a4230944ba8523183215cc04b83830e2a33ec34580310a8a196c6ae883f0222210c0078047074e42a46c6410d8a46147c60c80b5084e15cc2f380d1012e199c2ae80330732204440d8817103a20f43c888531aa620fc29a85cd08ca043408784a30a2602f43778749019e086437c868b1156196c62481ec894702d421381b10a221c5498540d1a5a236c46d98d8f0aba00cc23f8399102220f42518db90ae603449468d630cb64aba068cdb325a236c423f8db9006615741cc881125a236c46d984e3070a313429085230a0a1c54615897f183e117406884a50942149c3d8883b085d128e05a85e7084d11660698577008a173c1df841707c60f54228844f08b21c646dc4459a5a2116432784770945193e6e18c731b461564013804f0b021ac4410864f07551ac641686b08c9f1e1443a929b1609128e290851f0a46138460c8c2513ee30b410c80cf0c061d4c2508c4b1b5a10cc2e384a5094620ec41b8d530f621c94417810f0c9e47ca22cc09707064b442908dbd1b9631d46d385590b8e009c027858109420eac41388210efa172c41683f508b225b43da845f001d11666de845910ce08ac8744857852a0952424d2d1016a07dc0ff851f19ba33540ef8cd909c2212423b8ae09093335466e92d119b2138428f88490a2230c438a884d99c60a0465b4849a5a211dc66c483f89c24a323ffc7cf0b4d1e8e08b82d48e330a0468146b18b8e354c22dc2811a0d115e31e85fa8413136c29084c91851034e0698dc708ae337c10486b11b3215dc02285cf25a236fc977820925a236fc23b86b11b32148428f8c2509c2116a22bc2090d6236642bb845702f249bc63c40d381a61ac610492d11b7e11e435843a980aa162c1d446b188ae1cb4290873b0992136c3668c2889db13245fd445b880e36d2161c5210a3e11bc873801b0a8a42a2104cdd30e5a1cec3628d810d6e2ba431640998c921e8c2b3837f05c6215c084867b0cf208240ca9151058a0b0c28584ed02a6212442687ed0ffe1ec4180809916e1115e9728db508ae171c38c8d9908b6371c3588dbf09c211fc41f89711ba6191c232800d000a0fd43bd889a92e325c4687483f8b8e20fc3b6882d102e0fd4001889a92e325c466f87191b32116c6e386b11b7e11fc9728db509c2115c2e380391136204440e883d07ea4a3404f8d6b1aa2314632d81171ab525c638c8d9908b6371c3588dbf08fe115c01b810b1136206c3d1813b1a1e0b946c046b188b6371c22b87191b32148428f838d214e35ac9698cdf006e1264084889b10361e8c09d82df1a1d1a4602e90a888b71c646cc851f08b6147434892e103b6337a348c51f08b614740d887191b321074655803308ae148444d881b0f46076c66f90c7026e36fc083846e88b71c646cc841d195600cc9728db5012e115c2b185c712e2314437787171ba634dc44d8811102e205440e88910fa60fd46a185f30c06360422d8dbf0c8e13a433a86910d6241d222dc7191b3234dc22b856312e2148428f838d214e4b4c22d8d6b19be0b8c33d4d37893a121497f8cde8e33105469b8dbf0e32374c22b85e725ca36d439a872d0a3e371c38d848109c236ae37a8c309a6f4b4c97a82050a4207dc28f846f21ce005429e85cf07c6062238cd2df0aee4bd44b8820503ee12846d584ab031201141ea85ce8957148429184aa88af115c655841f1ba1115e6e892e51b6a115c20d8dc7082e36649688dbf09c211fc28f89710e5a1cec26386cd185d)) (q (ReplayFast.packedGroup 6 0x167c1f48a8d078e29c262ecc5d16e91a1632d868498bf00d494c4c4d83ae43b2623c5730fff17643dd472585ca08ea325c57321821c542a585fa8a4f0a5413844e9867a0d6a215c4e1253a354a029c45d040a07dc2cf83c700a610ac69284e9024e2a346398c5f03121c92274c047191110ae22e83c7021a167c2ae842b09d20344675822b189a0e042508479072e20443bf883d0a4e219432386531a7a1ffc68e44e988561574029845d078e14845468397102e22442748d2f09d712845fd44e98a42147c274442b807233aa029cc7f1a4a157463c8d2b08ba0f1c290851f00a6321420e8d3309160e4440b8891085634bc25084e1184910ae290851f0b3e0e3485392d325a2347421580d080a731fc692855d08ba167c63c8d2b078e311c08685210a3e148c023802f209e2a3440888170efe20f444880531a5e13a61c690a725a23474215d28b1a79014e08584a1184a305c1d5846308a2113c27584e9085a10ac029864b13ea309c10c8753216531fe63f8c898832321263fc20503ee07fc2cf80b5008e049c54684151a66077c1f181b918be06240bc8a1698f34c2468c840d190a09ec6754c73807e2a3422e83c70e5a1cec2cf8b5b0d8a30043598d3c98bb0bac1728d8905ca49c46ba4a8d951a2ba65748493092a367a574c47d151a4b442498d92951b2a349688415091e11f46de4a8d891e125420a8dcc911b105c6e5445d88ba1732392c17914e1173629085230b99117622e859f008e2ba406885210a461c9444690fb1b5a09f40eb8d47020243b2446c59f08ba03440238ae9008234e413e8d190202075c2ab445d911a31cc1e9845d18e222562af82e5250a002c91b445d892a11f422e488d8c9e31e23ddc7150bf51a460eb91be8c9f0f7443b4535806a4b22295c7e50462219416285c5254508260eb8148821b15ec2c18581021a31cc3488a8d041231c2086c10d00d616042c182050e5a07dc39d859f18e2063c36681810d7a2a1a104c2090b02160c2cf804701a22ba432782d91ed2357a22ec45d25a231fa271c4c916e904362c085830a561174968810d18fe11e4271452b8b02160c2cf847b092a322463f410d8b02160c2cf92d118fe11f423b8047021a108c57442098b02160c2cf8a8d008e2ba46558c7f041211dc23c810d0846138a104c5830b0232ac63f8c710b3e2a3432780d1008e2ba402086bd0e761cb4366852b0a661eec27184110a6a082422e8c5d111a225441e87c30476001423284e108460432104c20503ee15dc2e7820924ba2a1a655c59f151a322696980d0951b08140fb8127031616042c18c7102f61cec2cf872d0d9a1af42908a8d097e2a1a63fc5210a4634bc87d8da298bb14ac2998c5c98f3095c6944c738a42148c63790fb18bd31c629085231aee43ec6904c4da5a634ba574c5210a464b124bfc039234d193e29085230c9d25ee052827492eb15cc95748778a42148c95f47ff840a1cec18888248b4f1e2c413445990ee325a068c04718fe034420f8ce281a3011c63f897f01a6169c06884591999169e65b822b15d21ffc673897501a6169c2af83830f6a20644bd8ccd189700e41ca497b808e106463f47ff808e31fc069897b0ffd312640c839496e300e48c2497b81a225ec2bb8ccc8fff2ba40698cb70abe08ac2d3804718fe1ffc29d8577199a0dfc01c83951022206c3e888650f8609f465f8071197608ec052827704ea0a2c19e8cc305720912582c51f0a46029c2024ae98b8e172466a9309197d25ee1df80d1199a010c2e747ff8ffe32dc0238c7f01a625ec20c8ccc92ff103466a497b8456157c2d3838500720e5440888650c8a204c3e790d70d5a1a224bac5210a3e191c3248cd9259a330a421c843072125c66449309193d25b610c906c90eb075c1ae486785a60d22426cdb909c2370a392c047083e21dc20b8c96808f011c20587248fff4b4466c47258ffe1c940239309109309fc6774843a372435a41bc3cd23751ffe3928d128f6f00740a240d181a20f0c6684725808e4c243928785850209ec6aa47258816011a28ec7ff102512ae1e88896808f1c9402384ab0a3a1ec43c28d128f63076c28f84ac8f0b3614069872d0e76375436386b505ce18b228ec047082a0a040698559008e12ac3c2851c8d632b9405d89fa8a3b4b4c069851f19f6341c0ed851d0dde1c5c68b86b10d66121432392108f0b105401887848f230a9c1394785806633ea392c41b008d1c662ec82768d63413c069464f8b0616042e6cceb21f633fa255c04708362132068c5210a460efc1e883b700ba315a023c0b503ee07fc068804719ba077c25545a78a42148c2c18581197643ec66844a3894630ba255cce701a61cb439d86c50d66123422fc45f0947141c572445987a60f1c62b84ab19a1011e068804708b2169c25192d30e5a1cec28f86c50b9a138423b8c2e8b9b1cd4396851f1b8a12346178505186e105c38d44a3808e034422c85a725a6148428f85cd1b8a11dc25145cd8d66034a2d3c0d31b76173435985a68b9b1cb439d86c48b4f36ec9698db10902034c9698db10b4e30041e983c718e212ac6d045a78a420f5493c8da08a6b148429185830b0234ac87d8da08a4f14d4298913a89c7148429185830b02349487d8d8c88b3011c06880d30e5a1cec36284591b1e367c359848d08be1384252d2d31b25) (q (ReplayFast.packedGroup 6 0x4c662838bee9a3b4c6468e52e994a20c745345261a5d249829aac06326a94df610d820f042a28429bdc5070a1e2ff29bccd6b24414dde2b78cdea4df49bc5ac53758b2a0ed29b3c53926cd4c669778133150d19c6338931915114c9e9979326a6e70c9c1918a36a6e30c8c5d050d3a1a616541f44b1f89ae131c58f536f89ae4db62638bd2a6d715b466f53698e821ccc39f872b1abe337c9b3c53b0c352f2e0ca819317954d962b1909ca6ab1d04399873f0e564d529b1c0a30142081a9b0c04301894d7e08f833f059d4d7603083b8a6b7177413a5359856e47229abc0ad040d4d568728254a6a7131c5405351856a42029a7c235046e25348f9893ca69b00641dc534b82a20c4a8b5d23322ca45aa9a4c5dd04e54d1e02c816ca68b0f346005343825604bc55e5341822e34ea99fc5450a96186a99ec3210c594cee189933983f20d221d6c3ad09694cde2e985faa66b08cc11b830c99bf16342e146158c2a337a786cf1908f23c32999c041028d4cae395873926554cc625c84b502d20ee2997c38d071212d2996c237071a19942aa532b8b821b32994cf75078a3dba993d06909754c9632c8688a647068c0ef532181c6081a4d4c20f13514c7e28a84fca5cb12ec97284b4a63b02a413a531b982a300c3388b68a63319b43378a3aa62f19cc316531587d64402989c1a30a2e13f2988c51922a94c3e19e8272a61b007400d80e2a60305ac18952ffa6024bfc5595301825604b45bc52ff825e2b8a89ec36522791ebe3d785288b4f013c65c85a700ed4bf61a682d4a5eb172c94c52ef82de04ac68e52e9864e0c6c5da52e582ca11ca3b4c7830ed14b8627e84f7034e437283dd07b0cf54b7e1e883cb1ecd415682a8074a5b3132461352c980720e62962c06f02d94abe0d681a508e54a960b58310a54715dc21352a18036024294ecebb1bd60f2c755529b9c7640b41e29034a533162c95051a7823e469a949d21d08e53c4e78983cb1e4140868108e35078238ba810c3cf079240820e2d1ab09f9070e0e181e103894a3e54a84c918794a364e78319137d2e7e5eb8b9f063629d2945d28b251a263c18c8990a51b0c7c19289baa517275c316831713454a1693c862d167e0c7c51f5279a4f20c9418c8a50a4f32ed418b8a94a4df29a41928bf0a4bb09a41aa51518146454292bcc7f0696155a91bc03f0121488e02c84bca437145438d521989b229a28e7d1cf152a134c619521794d6134c5f451f3835a0d2203dd0a500f5476e026909ca39f136c2688a84a35706b40d1835aa34f0cfc16a518589b2136c6084dc79b8e48628b9c011260145c61718f28a2a3072c06250c78082431a2e5c7c90b9641da8a6d14d1c020f04701514d87920f3c7b35079802641e289dc0291c0143a61a18276a1cf0f2c1e89020a18f075c0a290c1803a0312859c24b062142a6125915aa13b00b484e50a787be017494b509d80ee42168528896a0f30064048506d82360b4a459c05d077116ae2d58394906f157441b45db8bb622ca692c2171a49332e3a18cca857f0b8415f50638a0a488a691c0351a451f6e30287daa09f1574947502385ca48da380c7470e013f8e10b91709b0312446c04d3d8b1a34f2655c21919552a362838a8c9ed303ec8f84725806a1c923ddc5730f751b3e1b586ce9bab160c9524dd380660e6261dd2e9187537461b392929b8f136c90d4c4b84324212128c56b1895059e0b3825099a700e46694dbf8a2e485a6dcc515229936d628b90789b5f147c8314da186aa0d746ccc1a1069112ae2ae84aa9b1f0f3c24983969b03159c1e783969aeb01bc0a64d6b8d52473a6afc58d0b1e1d126aac69305fd354629491db0865352e0d184fa9a8f0b941748e0e88cf1b8c2334d4380ca0eda0f8c1f903e2077a233c1a308ce145c27d4d3d8ba615b42aa4d398b2a0ee269bc061040d094612883109a5734ac26784d9133534be26784d914f534ae4cb84d313d110be067842e9a5334a460184d314f134a626784d9151134961b9909d0b11091e2c182469a43408c1708fe29997332c64a48e9a3120b52473c8e711d2155268eca1f025e2b9268ccd191a3a2d540958a649a3b04cc0968a349a332844554812f158d0bb615b82ec9a1f180c067880b10121e6441c888522e603ba66fc6110aa932ae066906b221d324e1078757235522963ab88a4991317bc3a38628990b033c301843298ff029413b4c798e561ccc38d4c738eb21b1262ec60325a92a360ca8a8c837f083c0df4a8d841e070222ec2eb05c633ca029c05325a231e422e84151b79117663c8c7300a6167c22e8127008e1054653445d88ba014c25084150b3e0344546805318f20e3c2908c7f18ba342a63fc2050a4207dc0c48c7502f22a0263cc45d18e6014c2cf8c7f08ee1284280852103ee07fc6428adf03be049c0238c7909c2101c64f4c858a0e31e263fcc7325a2167c651804718fe05ec6bd4c7f98e607dc28081ff0b3e4b446518047024e077c546820503164bca63cc5210a3e128423b8c2498e710640294c0589424902029c45d0742167c639804701a24b4c0298c0504ae0fa2602c73b0b3e1cb436683c70a42147c63c86bd1af6324c250840d083a30146bc84e11afd31e62908c09097e3002639cc7304ae014a639ca8d08ba0f1c1d085210b3e0fa4276812703ee08140c4845d0742) (ReplayFast.packedGroup 6 0x2941328dbd1ace4ee43f2852b058a15ec44d83310a4e34ca9dcc2eb006a15a46d24dbd814a0bac01a93091b660e0ca24856904560cf413b82710b8a150c14a8d33113621946d2489b8a42148c086858b01a6369c1eb83b484cb02946e6889305d600d42b48d97093a09946b3833d0e32226a132c8931b9a12741758035288e51242b482651137372c8c3889a84cb0bac01a85690e320cc413248939b9a515406994530bb233742b4944b0dde107c65384171b2e515c44992d31b79224e2428dd311264ee2a2bc2e71afd353e2b48d4f2771514e66e8dcb0502514aa2accdd0b3e011ca29cca728a302940eb944f820246faa26cca7083e372aa25c56d0c7217eaa23c10b0212511aa24c6490c8e511e6b392f91b7948c63a585ef246204faa22c10b0912510e3238464a71b4e343fd5441819a466aa1fc69d096950f61b786170e8950ee2c883b4a86714541ff41ab835650caa13c03b284d438e0b090e2915b22b437c54398cae19646a548ad915a203452954378b2249da82bc69d20ad50d644e86bea867069c0115175835a45d2a18c6e30dce1552a17c0450b9d50b61578be48f6f004c3db542b8b1e1a842aa54298c621d12a13c0a7004503e605193630ef203e49485425903a213aa11c119004550862e383f4a83f009c03b52ed8c06143c976541d8cfe1a0430a532986da1a7c3a2505180ce507a7ded05104a9384e7de8fbf0796384a96fd41d25be4ca2a0fc59d077150767058e010786380aa0dc6a5097547b61a291eca63746241685317a6364c5c5b0866f18014c5e33693168cc3198432e8744897b1a843a2866109792e665cc86faa833195c32a87448383082c05d81c0a82f1b841a4512581aa4492a0ac56d0b85504e34d86990aa948c639086f88b73085c2dc512f8ea644ba2dcd23101dd16c62d885b887631b7c36d873118e61a0497283b12119504612e86ca8b7316e4846540f8eb21c6aa06c67f18e5502e25880650775502634e84ba88d711ac27f540790a2144aa02c5710b9d4dd61da9375280716643a254019abe170a9c0c53b0a964e029ffd0c503bd46762ba85ce9b5f36bc36f919d0e354ff60a1814106de0374103819f15694e0636e9380a7f708cc15053f9a1b20a829fbc21727254fd63028740a7e707c40c553f1842e294a687c2170eaa343c52947418e9a1d029f7c26322d14fb691880eca7d700d411d86f10269483611985490a8248329f4c65908d94f9e2a285c2a7cb180c9c953e3a2ae03c29f0c603027d4f7e06792388b6f14e42a185fa85ff17542fd41e5900e200c3f687f703ca0bfa2d7c5b70b5e42328b4d17b220220e43f0405380a6034a09fc75522d20de209cc13f000a04e29eecb7916aa271496e8b6aa5db1d4c97653c18ea61d245f94ac98a1e140c5644d8f8052363a6d4c0291b514eae2b593c0a6d7179c9d553118c5e4daa8bec60b22f936060168d80a54b1b7c98852238d524a926dfc6e71b7d43461c390d0a1a70e1c8694f399d323a441e18e8e981301749114bfb97f63ce425f8c08a73b0a0479b5353a0ba4e7426d93529e7313445fdcc01098e2fea73cce79050209fc79c4e799cf209f472d4fcf9f0e3f3c75d508980ba34e278dc58d0c3522be4579089092611e478d53db958e141c5f253d98aea0e7a428c851102913ce05784f3035d2dc62b58b70a7a74f4c6fd52d9a5b22a1425f8a8aa5b3134c96c512d8ea644b431453d79ec24f5613e8fb6a7a73cdc13f8e589bf73d8c74d827b1f71376e6ed827f050237ea9e8c5950876186a9c9d39322914f3e24b8398a79b37841e18de8a72744dc9c953cb88fa123c81f4f17892a123423d8f16a79301543b74f7b9ef63b2c2448f84a78f11e47c053c58216121c87853c38abe41229e0c5630aba3e1a9dfc55f0aca15ac81653bd9f3209f47c6467b8c9219ea9ddc811103a0fd29dcc6470cf5493e3a9924e9bb7376c13e8dd8a76f0c745254fcf84f63f3a70ccdeb1c3238329dac04d0aca41c6015907104754ece220908aa76341940c7407b912e00b403d53afa75e40c423d9026a75f11e42489040a10f00dc24e9086a71319949c44df5806a37d29d6c56504754eae2b181909c23384413e8dfea7433eb413e8f5698ab1d5462a914a97270c7c5c9538fa0360a047b05383a7064e3a90bd21709b64e82237d21d08dd4e0e1939382a527098c8bd47418b4a18aa39fc7410e7e4a4a0dfc1950a0e06fa8edc56b23b54ea63aa8374a74f12ec910512ba256189a9d2c3c51d514e8e119825ea7431344532539fa0ba2fa426d8a64a73b30a42648a86a737160c8a753998eaa18949cbd13722914e5626d84d126a54e4e3aa8628a723136c509438787120e1c1f4538f957e0c6c50f51c395320c6c5db4509a102470c284538d8fd60bb29c5c1f9040202cc83241e583ca0ce23f7c05504911f7e3ef87eea6ab21fc37b51058e821cfc9aa910504a903a688f80e8a70b4e145305389824611ca946d28d2712278c1928994a7130c8419189a2a51b18b44df8327131d2bde191831d15ed2c3618a8b0ca3f747ec94689e2a3f747ec191831d137547ee8fd862ca52300ec04849d793ae4a44193831f139d275e4f189a30636275a9c3c7491aa14a560b79294a70b0c945a8538394220c7450742fd82a60bf29c0c6890e354a3e94784db098e2a2a9bfc65b05a5))))) (q (q (q (ReplayFast.packedGroup 6 0x244e37f8917036215444838237003e08cc11a8017120643e44828319056e3d147d2827b1d0a0ab406246ff846e240c37f82eb05c60ba47a246ff920606c42a88907046e00841198017029a1bfc6de8905056e3b0c1738ee48dff154448381b10042005c46d8145046e08cca44890512060c5c15b812b1dc91546481834b11de06b448981950042005c1a689190a161b4ca4788db028a47ac09587ad115624644818553046e150411a890d0d1619cc2a88ed104fa1bfaa47c34d1232240c1a588ef0aa600842a08017121a1a2c0a681330ce608dc77982331dae43e448282f31e0506b60d6948ea93715042a9868a8c27184c1505499a93211e423e8ef4a9333bec2498ff898930e1c2d786328f930f142b3802d05e61fbc62487c8a92f086c30192d6a92b28fc2f78a42a927160c2af85aca5cf00dc973839692df133c262896ea04b124423d9024a053123424584772051523e11b82350dd60d22a39c3870402036c06f818f01e2062a96bc75525ad4d562b38396a65f08648584fc59d320f0c7484e119c22389a70cc44308a5376e6ed8e189e0f0f447e24ea78ec21d7c15949838d3e0c424bec02d210925ce1a682b292bb02ec75747698ed201e24adc12b037d15467608ed905c23b8a2a6c66f2915151e39c844287134d5442d438787120e1a29fd04d1e1211f481243878a9a14fc2a384bf098a0e1c4ad454d8aa21532473c4771e0d151e1c3854691cb07e40c54551897e131c4be454d92e613444c1454792e6133c4ae453f8aa214fc2a6854711ca25cc26988e6908b21141c94ea18b821b2a476c7550c550e261c4932f28e6523c4764387811e0e1a472c4bf0992239243bc8771d4211ec7535491832a5192a39c4d328e5523e26888e4a91b1a7c364548b9eca3eec13d8e9ca17742ec1c94cdb83fe1d1241fc0390ad6336c41f54898d3e0c32a43c10b27d503a60e1820b01d152160eb80c48a571a7c2955085a10a01e2a41c7310e4e1b22a40c4e124e91fbe2c587eea777027c2e893baa8ff0864076506b843241ac294547d8c0a44b288fd11f15193fbe7c282df1fdd51ee1a880c4871b3e147a782dd1ebd0e1e2e0838687130e241c6947982c212da997c69d265d51de1319475a35246048bd547389b61324a39897d0d3a25caa39c4c9265e25ca133c0e104cd4c8e10e9322a8e3135c2678be8a8df3dcc80082e51e1d51b626b84db146d51ae0af83110b321aa493b54698e1216daa33c77903bd519610785070f5d518e288820f222502be0578404a8c3166434e92768bab10a41f945d38ba617543a25321a6c64c82a2fc6590d15517697f8a1d026628faa2dc7590d99511e091876a94a32944a23831b062e2d62a2cc2e5092625faa2bc165253d515632c8472a8a702a405585e4a89b1ce439586cca77f4efc9d58f710ab23dbaa24c67f0d02155264ac7611929511e51f831514d1508e0b284b894a32cfc5288321172d4fee787848d1e110ef62cc869d07794f8e0eb9332a7933c2c24a902ea77315742c185aa9f2f160c7cb53579ec21acc7b24a65999629924bfc56b12fd4c0645c879ea58b058494fc69d097149ee10785070a51463e85a8624a3171aa49804c6d8b0631b28c3c04d24f510de21b908aa26b16743cf8254a25700640099252a04f02c42f182749f8319842394f0d8a7631a26e6c5450a7a170a6e5c5770d1504de00581369b7b1a7c8ad4db3842e02ec9f14da7a28a03aa6d2c53b0a961a2a6cdc4971ba5365e37783549aff09740c74d678a42463a699d18905ad0cd60c9833499f311fc0f14847a4c22a520f1c56b1ba503c601e942281d703ac0f180f089df14a442384ee9997332c156899b19f2285c1518a2b22ee2a2463a8d329a9b0ff49704d33869a296a68dccb708ba345a67cccf91995342e29c85450d1533e61a88a890696296c151905f14553376895910e99970abc5424ca784e202a49ab4c958d3e1b3263ac20b2315313e2d985bb0aa9226e6658c8091274b14103488d8ad6157c7fe487788f2124475947658a8614ec2e14637846a4fea295c5bf2555149e34f830e88af023c0c642659cf23f047b8827b1d4905c61328171012509961b5836902e2346c64a417199f202d4140929f1a3e366a07ecf0d092611f4813409b8136342a04ec22d2791026e115826508ae365c1bf80390ad6149c07e8c750c6e36cc04d8ca70a56011c04b9447112e21dc89a409b8c6e36cc07e8c750a4e115c6cb856b00720dfc132822b189e02d420f8dcb112e204440d878b10ee040403c936502de08448638cdd288e05c43b2809d0136466a43bc04d00a609646994637a612353413e827b1b96104c65340fd8a4603f46d3852107ba4afa07ec26501fa014c02a80d3021a149c22b8d970ad609445b8881110261f443e782490b5a0c646bf40fd87ce148c2958ca701fa1904229452b84ca15bc140827b1b96353438a8637021d149e22b8d97077e149c63a88771b4e0f0c12e80d28a4f0efc290852307a20f14069943b1b4d115e20c8ca705022232132c2651a9a09f413d944c84cb37342b493091b66224c01a82eb04ca329c14080971b96115c6cb849d230e374a22bc5d905d600d4a2394490ad208ac6d293091b660e0c3f287650a4e22846998055009a115a293c331067a0b146b342659b9a224c1759447261236cc1c194490ad2) (ReplayFast.packedGroup 6 0x209c410800f105a49d40cc8503121a252c49a491983d625244a9834f127a098c8b4917b07d61f7495287f9241e2532480c1eb0e9224048ff8b4d1fc6202c401850d0a0a1e6441c909b1096009c4b1877da20245f48bd9125079249d4419882b0f161df495a84c920ed240610c81eb1292240449e81ad129a48bc831885910ba426c3cb917b04fe46a2480c749043225dc0f5885921364a4a37dce8b120207ac4b3920113121d2448c894f0696250c49286d504c645ec3ee887f0df625e248cc967240224644c4520183d60d441a7894f128647fc13192009d1723544b394bd131251dc745894ea8ef07ac1a68943017651daa5ec0bb23ed52ee1e08ea8a9730abc1ae54b583d60d2c1a894b511b252de82f88c6a96b0d441a5821903d62e1c8c18799128e222445354b3a0ca062287ac517034643d2a58c56f0d1552be5b184bf16c152b62b685fa9a6f019469b54ab81764632a54d1a103bd43d610f90f4a71b4e348eb54a781be008a894c51f0a2a1614879874489df065410784eea1ef086487b46a1896a35ac35082d280d301a401147418e721cac3634073842201cc8948740a94b011492245cb8b961fba939c02924e5500e2ca9402a89309641504387870e5122078c38701e1313e1c38c4ea84f0e1ca135431870e50c2a15c387285506ae1c381aaa3430e1c8d045b1870e16c21d8c387076116be1c385aea8270e1ca0953fd870e4ff28bfc38722fd50761c3941ca7630e1c9d8538b870e4e2a30ac3870c2934f61c38d3c956b0e1c55a50d5870e43528dbc387236d183e1c3860ea1570e1c855509f870e427a83ec38720f942361c3908ca0cf0e1c8335065870e4192834c38720d1008e1c380228aab0e1c2aa5171846e08cc1759170a247008400b814a9f1f08dc1199123125d1bee339850d0df539ae13e82811cd53c9e0a6818c9cab395413f8f269927141c6494e739f1e09ec73953d3846a4f4aa51c69d2555336e0fe8cdaa04b1234812483f88fe20fa476c60511d90e4e0198392a26b019c89a531f8dbe4c7a6cdc5671b3552862af872488d7069c235540d8d3250329e0c7572781527e05291ec81bb0e1c14581eb01b91ebe10787aea7070dc49c145a78796169a9e5c495279544162cb9104a697158c2f9532f83d6098c48e51c18336470297ac4731e7948563a9932ea3cf098c0f551a38042463e00b814ca24743e447049818c0a4e4a486c1eb06ce08dc119875723fe202c40181ed121a21aa4b4c20f215d25460f5828b056525163028753234642da496c92d126625124a5c8032136202c1b380cd042e162417d81ec926708dc11994889223086c10a88e0921b1a3c9a548e38e8e463c8f3455191ea02ec46341eb8aa20a940f548b182c25022428c7530c06448c8d446379d9e0b6c7a9424380d6167c12f41eb9296086c4c08551121a0a9c22983bf03d623343018b4d272617bc2f688d90486234c31b8d99118118de11a81b1254a10342038e790916144c42883908487140c46741eb8aa224344588b4d122217bc4b581eb035a0d3c4b2850711f507ae2a8890d23fe2024442880b0f32086c3a9893f03d6031c31b85fd0c56167c9d1808f289a238c26d896883d7154448688bd046e08a41198235231a03bc05b80b9050209fc7938f35009a248415b82bb03d6090a488c551116247fc402887f10061fdc4058799169a243410d836106e208cc11a9393122217f405a80bb054223ec06381fb01de24844a8893f06aa24cc4b292a50816101c132848b12c524ce035819b23ae07b4499817320a6238a4a8c237046a06b4a0b8965242a25aa458c3bf27be180c10d8753046608d405c93930bda0a0413f91ff1e4e202c4048799107222145a08c850c564bd426384c91161252e2a8890d054e114c151895109a6252a4a8c5510546238404794a1293e2542a50c2330dfd527e2a882a309a2252a4c0c551054e23542a8949f054e0a8c4a787570432033c9f88b4d231a202c28080b501761e644808b4100d62604a5188ea930308749ff8979294212fc0b08980a947134c4bc54a18042005c0c7814aa93f2434153896692ef25dc294547b8a1a233a9f2d41706a546fe3a593f09d172d3428789789b33143c46749778a1a252a48ccb4d0a1a25e248bc237046a366247fc91711fe140c47e49178a0e143c4bb4915842e4ea2489c21727c9244610b9239018e4e4c2fe8636921b038430c8636921343746a545518aa2243422789088aa31544484890d899e24322a8c55108a20aca483c603120b086c9c949038c7a0aca46dc10101891bfe2e0825e8aa31bfc2a889048dff1bfc46d82370466462c4889489099a245a37fc2370466154487c89048aa3154448146f98e8e17bc37c45518aa2241c15b86ff046e007c2a78235002e0abc156891512263d5479a87bb1ea617bc13f891928f6395a489c9150dfe08dc2a0801f0a9e08d400b891305ca46fc74585fb0f760d447d580c5293b09ec74651bf846e007c11a827d0bde0a0476c89191cea0d448df4e8b846e007c11a8ef11f5209ec3488e8a922708dc2a782351fc23e943dd827d1fbd1bfe48186ff123219bc48b8551120e08dc2a0854f0466522448282b7055e24542fd85ef11df3f7c1738f528dff1bfc1a888ee8dff240c48988db0dfe245c0d88021002e0c940958145291f08dc77282e11d89)) (q (ReplayFast.packedGroup 6 0xfbc1738f34899b07ac14582b309820cc414984cd28220d448d1818c8a9305f414981eb04c60bf485b83ef0bce1f7417388b6899b07ac14582b30a82153c266835a89df1a7436444c183d60a2c2a0854f056613041a58351128613362fd82fd016a52d2260c1eb05160acc0be8541003e153c00b80c505fa179c2fd834d1286154447a820b0ea642c217ec237046a0bf417382dd1cae10c679a827f1ea50bf614983ef05fa09ec19bc27f1f150bf6149823708623a3217dc1eb051602ec159834b11e50a3e0be81eb046e08d417e832306320c947c7828f0cde0b9c16e82e91e6a3b0c131831309820bec72b80bb11e50a3e17e8319064a0a4c0f583ef04c6130449c828f06320c9446e823304be0cdc04785a51261130611b8233046a0c3487c830b0e624ce446f428f8d5a15242a0828f0b8510c614982db05b23b441898e6887df08dc11a8fab05b23d0a19bc2371fe60b647c44313803e005ca4242fd852608dc00f8235002e0bf47f08f6529160b7c06281d71e050bf60f5829305160acc0d682630a82007c2a780170cde0a3417d80c51cb24f4c2a8834d0bf50bee1a58351128d0a3614981ad046e007c00b827b05c20bac7429485291d06b611b82351f4a3cdc1708fba82fb07ac1b38237046608d446a860502fa235c3a681ad11a60a34462830d06161a3c39881f90692231c36c819b10de272a146c1ad11a623540be88d70e9a07ac30282930516007c11a801706321a4c89e88c705660d2c1a680c50a9a23620d6c17d11ae06b4463823704660bec45f828d118a462c26688d085f707ac11b8233046a43e4462831907dd05f61498021002e24cc462817d035a231c14694830d9609740c6814d031a154c010821d03b64254484428d856e07ac11b8235117e0c5c19b417d91a60bec49988c5052607ac1b38237046a520c36589170b82097446388cb056e475c0cd87fb0ffa1fb418988bf062e054c17e8e1b1f4a0a340be81ec8627087484a88cf0982234217dc933118a0a4c17d825d062613bca41843089df23041498021002e22fc0a2812b291e3c0a218c1eb046e08d43d08349118e0fbe15b833784c63e92189c933118a008400b83171e4e22fa17dc6cb05270a4c17bc44701390af610580bb22c10a4e2a787bb03d60a2c2a08017051e526c2e782b30e2e02742a982370042007c00b834d06a20314149814d084e0fdc23988ff1eda0af416f82e51fb50af68268f088577425c34e8d26852707ac4bc88cf128231d447e428f888a02720dac0cd21ed04c611b8ed11de60b64781409d83d602743028131019a08a40da93f7247247fc401909b04fe42da114c2190ea6459a0dac09d051e04c415d913f190a06d426f8131043202743a981eb0aa6008411a91910a52139427384e104520a4c140827f25e90a4e1d081eb0c0a0d9c11b82330fb618a48cb88890d1e129c6e8815105f60c4c25d8936845308640f580cd0ea618141b391a923361e4c8cf84a9213621ac14982fb0b9506d6098809d051e0aec642913f043207ac06687530c0a06d43f08889216e0a4c91e862b0b0615641149275105e20ac8c888530f9e0f1c294851309a216b2114c1eb019a18143f08293190a015485b913f013e1d4c444923d070606c40f586050ea6222431585590b921f841498367046e007c114801704fe09f406284311cae194417b886c857707ac4b5894906a20d3447d8c75127d06d610c81eb019a1e6407681b512d625241a880bb11f506d610c80cd0f3203b4077875310be14a41b3913f190a025c1e482bb095212fc0f681b50a26213c40e942124ea251215dc0cd0c0a0aec440909b216e0a4c93a887320ed0aee302923d0c5650844398cb882630a3c0f588cd11b204c44648351069a230415e88c682630a3c46681eb013a47fc401909b22f604c413188c6851f0274147819928f62d320ccc1eb1192066446091e910ba2214453428f843202743a981eb0bde42c406686050c5222243cc80ef00d602d4896850d0fb61bbc30e85410a9e08cc11a85fb08a6097c6fd83bf07c2060491a8264833307ac1a594b6826318740f5828b12e6236204ec1eb013a033415d81990df60a3c10c813111f623dc8ff880b0f3220e4077917d089e0f2447c4131843207ac09880bb170e1e5c42e880923d247fc4a9893d0dc24d3a0e0c7a7038104c610c81eb0176447c5c3409d857606640f583671182233445d88c7041e035430581ad11a606542838337069a236446191e90e92418c36993871706216427794650be217ac435866b22e20fbc09881290b0e027219bcb4d11910aee15d819903d6230446682bd841e064c131917b0fc21f7442f87f913961c746cc8528857707ac06681990df60abc15d88fb12921d5ca5542bb83d6098ca3a917b0176426c8a188f683330664147c2af0df5066637d81eb0332233446491ff169a202c41c910107d60a3ca3d88d8851f07ac1a792a5118e481c4694199920224640f580cd04521d5c8ff8fe31016200c3cc909b0fee212c0138199117a25ac1a78921127e481c13180b712ca0a4414792a50bee1c843048607009a0cdc203864105760af49df876e833307ac3ab8fe323fe202c3cc884b004e200c84d8839169a182c880917d22f6449404b819909ca1df20ccc3c9009e0e0c8ff880d0eae08640f580cd06ce08a444c84a720ee) (q (ReplayFast.packedGroup 6 0x30628081ff03ee0ddc0ef841f0a0207fc0fb837703be4b4430382c30182030c05a852308ba06b4304863b06761034426433b816a06b4291827d067636945f58b0524ae352219dc34f06a22ee44f08bdd0db2066c37d833a8c1314040ff81f706ee077c303840d1a05181e161850103fe07dc1bb81df0182030c05a851f0a4619ac3b786070e3a30644fb81ad019e1bbc3a48da5231a106420f8be519f6344c92b80370ac60e649dd8cee8c0f19ac3b7850103fe07dc1bb81df0e6a1cb428f86090c0e1df65bb850525d62df2304c66b0ede0fac28081ff03ee0ddc0ef80c1016a345c30481ad0dea107c689476f891e0b0a38ec66b07d64b44304466b8586123c28081ff03ee0ddc0ef80c1016a11740d6845d058614040ff81f706ee077c06080b50a46138427284e70c7619ac1a5835116fa307c4fe8bc905be0ce437dc7fd0f3246a2335cb5505d60b946c492d11af518ee3ab863b16d62a4c4e2463b85ca0b7c886880b10061e643fb90810c7646a44fe834f13b518ee60f834f177d117628081ff03ee0ddc0ef80c1016a147c29185050e9230644fb80cf04320fb4616918d28590fb6067860322f10b0e28081ff03ee0ddc0ef80c1016a148c068863b058633641f68cb708ba335427081ad0dde1a1c2e085bf08a511769848413197e09f467141ad8a3e148c60c89f71862033c1a881ad17c90fb61bb82c319b218ec28081ff03ee077c39a872d0a3e339c1d28cd509c2107c671871b1b550e961bb850103fe07dc20681de858718ec28081ff03ee0ddc0ef85210a3e148c97c93e908da0b0c6618ce70c8a152c6688231160a0e0466a845d196e2dd45bb8b6b0ad214141d283ed20f518ee1bb85210a3e11dc66c93e9091a339a311d0a1185517ae2b391032591116e29084d717f51166364935286ef4b4c0eb81270a021cd4396851f06ee011c22d84590c4617ac2bb85750e3632cc6d58cae8c4718ec33545eb808a173c9698ca30a42147c61284a107aa326a22cc50108b1116e96981270df50dde1bb845b097e30ea1bbd2d303ae06c41bb85050cd6188c440888b0fee20348ff876f069e0d4438e8bb916aa42042058417056a17ac304476f840a1cec5be944b17d6152c1a587a317920c3c8eb8bac8c47075c96983770cd618e42f385050b3e148c3118c1f186a1d4c88c462383ae4b4c1bb866b0c72167c1a881d725a619ac2f3862716f22f9c311920523fd188e0eb92d30e3a0d3c33585e70a0a06c420584170c4e18242f5935117890dde2cf851f06ee0d445f291ff10122214320851f0a4630648978c2c86ef147c2918c190a4230942cf82050e7630c43a4876f0bce512c31c854b185a180c3118881111620341bb8be506962f0c3d1923b061e1a545d3476f8a3e30c43a48b770a4630642908c250b3e075c102873b04b20c445d383650d2a1dbc61686030bde41d46c28d13195e1b5416c878517860cf46b7476f8b7e424a31dc0470c7614040238459081e327a38ec7150cd51bee02384771945116e23b92d303ae328c2468dc50e2a116c6e146a1898e30da1bac9f70a1a28120f2c695062a0adc0f283748d270a9c138466b8cd61a4c98487851092344a349c84d05021822335ccaf1906328c13e84e112e118ee2708ca28c13340c2708d068c0f148428f92d325f24fa468d45f184fe344a22cc1f703fe077c22c8127008d17ae2f582e11b8a367c41f8dba8bd732346b28d631aba33e4270940688bb11746738cb705c2330a22ec45d1ae60b7c68b45cb8c8e19246c992f91ab9172631d94288b4b3afc2c3c27b1fa515462fa85f9282515362a68a2b09b62cb22a6c4d109a628ba2a4cbf909b629ba266c1d30aad130608b93e286271a840b284b685eb1acc1e68391102e204c44887cf0f89066683f9174826318149cc409d813a04c4461409d833204c404e81eb06ce08dc00f8233046a005c06689290982247c1a68351265e247447880c50326082c05d83131cea07b473b815105ea0c2c48d44c18eae07ac06693f110061fdc26094ab11e113060f5834f123a483c877892287df111c159431383d6098c3f087fd05270a4439089ca83330274222809d03d6111c14988d50c0a066417dc21b0bde4e4a149c21902620a4c49242f7817647d2149c5410a9e1bbc2fd874703d608dc11a905f0bde229c85887db1112220405a87992136418485b806b04f637ec9068f5305e61ab449982fb12590a362df86ca835b1d5c8c6413185ee04c20bece591d3a0b84742413182fa0a4c11b8951035a0d441468fe11eca133416f831302610a360be8237051a0c4ca4782e305d63d12146c5410a9e17ec26041ad82fa0a4c00f8017018a06b41a684cd07de15441468e58899b08d4a4541ad803e005c062829302fa06b42a0854f0bf6133480e827f1d3913362a0854f0bf6007c00b80c5098305f414693d287df479c0d642fd85d63b92147c6df243505f6147817d013a07ac11b801f046608d400b82fd05e25224186830b130e1cc40fc8349125a47042a489851b6a031217ec28f0a82007c2a7801709820c5c190892f07de24b41a5834d018a17ec17e43ef89820c5c49c816f052607ac11b823504c615241f790c705ba0ba476c44c1851e0a4c0f58237046a13042c385a5099a153449c45a583d608dc11a854d11b9161e0f58237046a24ec2a6c2b704c6) (ReplayFast.packedGroup 6 0x1de60238d748e8b011c3bc473b808e357a319c0470c651b3e02386ce8e5b011c8c446fb808e482a33cc0472439193e02391b68b97011c85e4585808e207a291c04721c9148602390aa894b011c2c2406f808e01ba23bc0470e89081e023820686ef08749f941f7897e299a086d263080e2902069c0471a6e0ee2068c04704661c0c38685f521ca1552060c031005e3b1204dd0271481022e32d8d5a808f011c04583c103ee03441f387848117011c04580d3079a0304086809b19fd030632780d081371f14023408b81a2030404d8523214e0ddc64d841b011636b21bbc0c1083a026a086c047071e129423c87da8117034429190a7050233fa023c6fb008d014e2638b62808f011c2528d9f0b960344035805301821cb4290873b0a460ddc06986c50ab61acc23b93530cf230745fd888f01161f3c82d810d019e43da1bbc047094a0344029852107ce0ddc28fc4c516e90cee2628c28840b162c43240478182026c37d8047083a325a023c205008e1bec9688d930a4603448538d8d0942014c290833b16ea133ca57433b87ce0342102c0530df62ba429092d11b26148c06881f7214e36342508b7483ef1bec068852101a611dc19d9353011e2fea068c0d10a3e1fec02986fb16e231aa068c0d1030208140fb818f0ef91fee068820503ee316c0c781810ef91f6e9688da28f8b014c4bf451f8df6147a162c65305891ec62638b74894b2ba42528d9f19ce11e49698dc4894b2ba4248847b094a33323c2c0530a4252ba254c4bf09a629ca22ccbd3099229821bbc05316c10346102872d0a4207dc39d8c670f0a049c0c380d1077e48841e486cd095235da068c1f7040a1e14093818718ce33dc1bb802b00a603443c386bb08b235ec085847d0275116639685210e764b4422c40d18056034495a8c708f0b3324060809b040a1cb429081f70e76063c9a987b10d911df60298521147612fc51e467b8a8a1a2228fc51f077e11dc06984a918de0f3c6c645cd805617349154477877e0f3423b45cda14a03460158c6280a703440298d8919ee0bac66480c101361cec396867b1ab21b240ed81170b99014e068867b1ab2030404d82050e76196c3be8053047a0c441688cf70e2e0cf46a092f10ae609f46c2477d81a219ec6ac856f0cb6030404d87170d1519ee33d82df01a233da335c3c90cd51dbe1e3866a8cf7034466480d10cf633da39ac01123891bee0608415013519ee17080c101361ec40688d888983264418a899481a303443b784c1022e030404d872d0e76076c36485cd840a14840fb8784898319ec37d8d7281a30344029856f0182026c96882050a4207dc291873503161c5c26090fb04b6173466c8cb719a2315c16c84a103020f243be8cc28b9b034402987350982096c060809b0e2e07dc102818b0ade4b4429082e505b6341c2e68c5b19e60ddc25083c90efb1a142e08a72898332ec1728cea81a3030404d84c10ede1c5c3be82e505b20344661856f25e11df626080c101361dbc38b8cb705b633cc32d872d0e761a1ca5886cc8edf1dbc68b82e9196d1dbe17282e719cd130639d87350e5a1b2439d8205047a0c4439a867b0182026c0fb876f0f8a33cc08b81db0efa13022f8c03d0299130639a867b19e6474419e8cef022e0b4c2a58a4709820d34641944b0be11f16060809b040a14840fb82e71ae6045c0ed8785a6a61df60a6803d031d1dbe39a867b0182026c09380470ede0b9c65993411ae51dbe09380470182026c641934119e51cd606087b1013510ae40e883d08551c760bd90f08df70b9c679467b85ba0b6468b466b8942117441192408c7715ac94446098ad60b6468a4607807a051228fc3c9078231aa273c3a714f104360868d6c89531484291943a88ef0f1c29085231b1a0f4c95f8c6a88bf00dc85d813c88bb128483b445ba8420034a21442d8ad20b8433d43a78992136460543a58eee00dc67242c3957a141c5d340c181820b0c1d3852126a6023c22d40c181820cee396873b0d990306060820503ee09740c7833b02920e921d3c2050a4207dc0c7935285870b0c060845e874b0ddc664818118ad0dde0bc817b18cd0cee16180c125e50ce656f84c715c90b0e23b82c325a20e9c16192d10aee123c66c80450b9e0f8420c804719450b0e39687350a020ce4161871a8673030419c833b26150ce6281851f0a1e143457842c385860e9419c92d3091a339c24c8376874b120423f8377882e367a19ccdc5092e105c6c942c38bce030428f852306764c2c2fb82c306ee2b745708ae309ca139c301890527b60d3456183630a462b7430187530a422b7c102873b0c52465c44086950fee2af48de833886ef030419d930b0bee179c290851f0a46141c1078c25183230b43a9860327264f6c1a68bc306c6064c1bb842d23a612a40f643778a3e148c60c8377111220e4642917d13ee0aa459443778a3e148c60c86030ea618a2161c0c106760b0c985433b8182147c28892ac858717dc2f385210a3e148c1618507184a306461681ff13ee1144262937a858717dc2f380c10a42148c5718adf15ba07fc4d68451098a2b420ffc6030ea6466489f41ad96ee141c55740c18a021cd439681f703fe147c1bb81df01821dbc3be860701820e946dd82c305d235e2060c607058614040ff81f706ee077c96880c1090612646d884111b25)))) (q (q (ReplayFast.packedGroup 6 0x1a7c4458c73281a1c1c340860f193d375e4478cbe924b24941aa48ff83fa23fa6e8cac927b504f6241813c9b8b07e405990669137226c0494dc38a222b422d4c5a910c136ee5418505151136c61698da0897b12f4a0d85548a3b157428e83909b5b00dc7204dab9f5a3a3c13d8f569b470dac1034d9f8056415247ac8f526f62b6a578c50315e136667398f309b2700e49dc4d8f84fa0a047404d8d9eb20a047484d898a72441a6accd59276135be3f7849f05e235ba6c2d065004601bc0c54d7b8bc209ca6bccddd1bfe0a047134d7785023ffa6bace6504fe3d02539c27114e621226b9cdfb1ae609fc9ce4d739cb209f473b4d6d82c21aaa069ccd91ada0dac4478d6d0686034a6b7c58f0d5535b613982710a864d325d0cba114ee292418e8a6082db1a740b642c7858e0d525d0d2c306360c9c5d04d678ff61a426b2c17b030237c2690c7b70d21318e1e783c91a41315e6318c569ac701148ce4d5f815a43a26aec33d05a2152c63f43a5893a0e926adc5e50aa93566020818c9a93159c2b5936b1f1535063ed868898d715bc38388208dcb0d243728c6a9a6f2f4c78f4d3386460c5455f4d27959a2aa418c8ab88fff176408787ff28261c443644d1b8ada50542db87110e12208268bc0a70bc934562f790629a271ce439586c88dd31b943748c4e9a0f511c3cf4cf78e6233da4c4c9891091340e35a8fbe99ff1c542b98cfb8ba617ea67cd0fd0d8e1a7c12a4cd98bc2336267bc5e5170533ce8c28a9509ae29d2677c11b0f3933ae37591f299cf155c672c0a5069609c2671c761116d336e2fc85f5170529ce00c8a7299b30d141394cd58cc24372668d2ff28ba2a12666d0fb19934c043b54cc381762aca65fc047077532ee00e80e299731f6c34485390d5532de10f81de9967148c3c24cafa54e0b4a389c1791c4d1c2e3858712994f2e0c23b4ca39eca3d141718ec4982b30549e683d127492ba67b18ae91e01327e3ac877c982b3a7c75183cb1bbd0c4e83f8312937726ec60a46a59ace1a942aa49bb89b629e24c7c9bf131e0c6c4dd4c9b99363a7c1e38ea299370f34a5d4c97992e3d9c1e38f6e992f0f341e08f7483ef07dc53284c917c5254e4a98bf483ef134c0fb4c8d889643ea1bac3750a0614144fe4c83842a2652638c50d222531be8b6834918d71ba42aa4c67830205ec6fb4c63a19e05ec6eb4c5b8cc219e486e47138e2611da62bd0cf1bb931263598e9898770d0c0e58358985308740ef4c1f986e14445724c0b8a1a2bd25fcc4db13f52f4e2498495091e40aa5d6c88f07712e8e1a9835d0e221e74a0b4b838d4e1a8c2aa4b63851607ac1b78269068641941034b3d8b0639c2582c1ab09f92ba616f8fde95c33d5c7b083c31eb1214e10e885295270f4c1e38de094e700740b64a0588ee0d2439686aa92871bec0e881c9128526261a18206930f1c24388847691bf2e4418c8bd880cb019446f49858152038a4bbd29b21ce38bc1e18e3492e3384c4b88f071c2925c61e183c51c2d25ae9bd8ad092cf504c363496581762b124b1c0a30189254e5cd831f14d925464a085fa929f3c042479016929b08f40ab820720ce1e124a5d01d202e126c78049498e621c9c3634947892605e46c792e71036002c3c59272928b0b9492d494382da081a2d5c5810b552506a098520927f127c83b45ab8aba16aa49ed33f1a7924ee2df875f219a14ac49cc52304a924de95586cb0ae6504a49ad1a1040d24ce08b8022926303fc0798206925f15dca2f492d925a24bc4c78133131524be096812f134d24b64cd89c5025626b2494c9291cce156473249298abe159475d4925843e06840ef4923a6060b440b1890092431d6448fd08d0e352476832882892370c743164919a8da18b248bc1ab09f524360598022921350c427b4847a4c24ba4423490597be0c6c5d1490193060c442c785c291ff1cdc27e45358ad214d2296c4e10a5a14bc6a986d708c123f65ab8a3d06362cf247cd069096d21a62ec930e905b1a74998479d8e5a0b4a2efc8f90bbe3aac13d8fc68bbf09f41408e7a880b177c20244f589ea336a215d43109f904f608581b9005e10ac3ce813c8edb22e452092cc88b715842e3838309c2191c4348537105a1db422d405389ae014a47dce591ebe06e476248f99cba3ddc13f8f3a91ef3cfc731827f1f0523d6288850515a923ce0d481a5004523c6364869905a523a62628b5691bf12cc8da48dd811e288246cc36d02be081a46bc69f0b82516a06bc0db01ae114a46ac36f02c2087440f87f5030e020c8d048d3867a22e2468c1610315233e06e82a0919b0a5481348cb886a43ea464c06300be081a463c04f0796231a3d4c55b0f51231e0bb802900f1231691184709187159c88448c1803a052a45fc779117b071c10348bb8972432c0b2814a8caf02b410345c98ae609e46d286550cae17242fd48b78d3a1b32449c893030205e476248939bfe05ec6f74683a7ce1a0a023c0471a6d223e02394028b93011c2e4488b808e3122439c047263521be023932090a7011ca3345d3808e174a427c0471f81213602388929093011c653482f808e34ca415c047287903e602380f888df011c23744bd808e12f2413c04711d120860239400903f011c9fe47fb808e4d8a330c0470cc11f6e02394188f8b011c9ba4785808e3ef23bec0472651) (ReplayFast.packedGroup 6 0xb42030c06101c54ab62698a60a54f1c848964c1f983e302e2878c0aa53722d43bc8cbb02994a2601680371bdd40fe81f8c02a4e73f1c344526194421dac9435259a1c24b3c2a2842a93ef30644fb8be5122630b250cc4d9098a286292bc74f0e921d4c6225069a0d211da92ac0db294d490e2e993d108ed4906740882e88d711ac1675211a6aa159c90848c180262302834c5230c3524360599068875f0ebc21e8435121948f626d8a3aa0532b8c56389ad12262b72330c66121c1409681490248eeb1dd46a5523b96fa14145bb522b8a0614345c246a18d42144419c503f8a0a2ff2279c72909e540ae3b59352a04b40948158479207d487e0d184f89c33102c70c44f38e621ce43524121824213ca1b3c36728811d9e3b387eea43b1cc439c873d0d49047e08f82d2a41b223c2aa46a18d4230aa862c1c92189482e0ed90f2863b482c18e8323062a2eaa842c02d009a4212905c31d172a0c645f452078d6e1af475e42f784320bda900cb4d12c947d6320825e88cf36fc2338554a3e714342818c42a3d71d5ca48431d8c5a2d5418e8b3a97632ec418a8beca3cf2e0c8ad4cd586d633548ba48df91be479a32bc0a90cad479e3168b39063a2d42860c0152181474e98e8988a38b030c05f90649d47030c05f94b2898313044c74ddf9d4637a41e68dde9d470f3c1e98ea2a36f006c0718e8092ef25dc4b8827d25bd441e34d9106949349545248a61062e2e424b2c96513bd22b63a588ac94ef46dc9b98a770c5946f605d831fa7062ae4508831f159946de9c28bd8a36b4f5c80d4dc5840237128d1c6e106a5467e153902697eb29b41928bf4a3330864107898a9fff4e847ff518d89ae2a62533d18d08b3116426c84c514cd463652490cb09b21314527c315149d462e16b92632845462671482eb1be5416e330846c9403280482d51859e8e0b747b9517fa2fe0b9c16e8dfca2ff388416c8e0e89db3f547ab82e1200112a625484ec9403134425f8a008f6318b426887b080d302cc9c58068a2fb1344316517981c601ba8b8d38f1d310ed682883b4a2db488c90f5169808a1de2715c3d31c55459e65c8476a2bf019422151438b22110a89ec013029944be11a90cea24b07d488fc203031d161611a8041014a490c8328584a2330df466c8476a22b07cc88a4f7f8b2232fa79ec7532921398679e8e6104fe3dfa884c26d05411ec63d8862ca1ef186413380e127f1350e87b8ef5092a40021dad223076a350c2cc83109e8718647a142c182120b02883c69d0775440e186806506153d0e07082a0991b32341f4484597060c3226ec84509b90cde73483371e8543f65209388a1ef12442498f02a1e317742f084a4918b231493147ff846a1ffa53cca750bde29e214fc37d06f633649419349053e11dc18489889a4317bc96c40f383ae0104690814701e603fc037467d808a501233bc67d0a5e19da847d229211e3212624cc491d3943a62688a64971732140678b8aa1cf4964a2687610fb61a2a13ccf7904f1439614c935aa19f1b0c36085210fb652c2865c4c509b228f2853c4cf214d42f685e8c88a18f17bc31350bd8e421be285dc5ef0df242d4313504d81762a326ddc5ef1a5134de74082d495e34f6c473c50f0a1a2bc229fd04d0a7e123c4734c6f98de36ea5e9cd3717a531be2648c6ea1573a8c7b7828120593de62a58f788ddb1bb41dd50a789b228ea607c5030a1a303a852c47b092a3b22850c4bf09a62a3a84bc5692091424e9029162a0f727d4264899aa0eb41241408ebc8e1b3dcc23d8f6a8ddb1bb444747038e1a1c0c1b64c6f9856141461241d583aa073410344ff835613fa497c6cb0d3a50fca2d892e834b0694637505583a6072c1034cf78e7233da802c2d5267e209a740c11b1d013ff6037814a9fef13245934fdd9dfe3d8416f8fdc8e0b15cc2e987030bf5101638286df080a109a6d1d37f0cb6047e08f811b1b460b427f1ca7116c204ac5684e158eba38527e3d33f0fb53f06234929e89db13b45384fbf864e4cf27dec707129139267248ffd07824012724c3c7079a3fda653c0391c91259e3ac896686db0db46534fad8a1e143456d4dad806636b2724c031006a3922738c7591ce13e3e56f84c9142d3de629e85fa88eb151423a4f778a4615527b6cf791fda0b7c78a4947879e251a068c5f901a133be0f9947281f3028407c481f843a207a49ec20319dd18be317893c9cbb1864a2443b18b620ec2331c6631cb93d9e0b1915e9ea700e491543df87be50da7a0c3e327b111ae371846a9b5f14f423947e9810e0204046809d0045148e11e852281331fa404c40f9803203e228cc5191b5d3cfe10e93fe9a6f122c69b4bd397a64fea5fdc2b1013a2fea69bc4911a6d3cee0c991ea9e4f133c2544f098e9e1d245fa4f07a1c213fa75dc30b062208dc5c14eaba66a45fa53bc32114ed237e46f831526e13a7e193831d14a9292692a831506422922745c3870d913a0608f820690cf00740d48866897b05848e6873d097939eea388bd909a22f426add06909712fee3078d5a86772fec26784d7067534be33c884e87131d241c4852894df34bc53784d317ed39d64588161214e063a739c69d28b51a9635284769ce3504c4b3870308ed39761a082d09c5f1f6c8d64e158dbe11da709c75106f137ee9f2835c8a47055c2914df186da)) (q (ReplayFast.packedGroup 6 0x116a6bbcd771ead39460378145109935de6bb8e8e9c8747b49944e419c86394413e8e409b5b329c6d65363a72e23b2527ca4f147944de476913723fd3a2e3ac85510bea3a2a098c13103d51a0e2b78682a0b341647fd8479201d387e22984431a5a387a9afd31f14820d6a9adc56d128250529aac4991b154d4686e90e1023a062a99ac07d0f414c6e31e93351a3e4c6c11a8f7f130e1544222833aa66b1864621844905654c6e223810ea56718f46985219892225fa719c05701c5382e1e78e0a97230d941b08b909c170f04719465da63219747055169a7222b62892d0d9084d34fe03b90731a7d17862f08274a23f141c5bb45a7893e169a845c6f5180516562ca8a409eff1c4438485f50d4916562ca93b29c6f4f845c94dc1a4322f5a17dc60305f5318e0348dc692df01a42288dc68137026c67545a78bbe35d42d38dda92af32dc1ae46ab879240d232ec3c91ee912be34e8c72868f160c1244089895e166432e86aa80d30224892834700d238dc88f4405956a062a111c16100a501a6228911f18c644a41a382b103b601a46c786c10d8633fc63186c30b6615bc15282b10892109c7e3908b080a007c86740698446318c22883470112431407b87f51efe447c10380f7068e022486281db225205040a18259054a0ac419d85bb12ae25bc6e087ff00d1370621390270789255ea418347218a076c894814302de0ac40728957084e409c6e049578ffe102c27e938b259e40944ab4bb1863a1ec42688bb0a23f02240c64c638112318a71bc1411e59318e63187a1068e414c11182a504be1e1429c85450cf6166c79e4d49a50e097a631c22308a24254365833a868f040c1a38223223d0d1e0818101031a45a48948223212a1e841a383db1c6d0d1e8b48451068e088c0c7815f031a209415287a1222a1de4009931a868f112422891690b3e4454111818d0ef2004c15682a5031e057c0ad87a118c6480c1a34c63a5660ab411182a5212a35241e2902725ee109c2808c632669352615682a5031a049c3d0816f056203946e09027084e4c7c2808d48a63715bc15682b125661c3c6fd8c190e0e1cec9ad912ea2d3088c0c7815f212a1e840c6911522d2097c15287850a7215142cd8f3d04be4a1c1f4833a9e7b1b2ca2d868a9a9335245a68f3c880b52c420284a48e1b4c6c38643bb911e0eea9a7c3cf079a382a976c8a517a1363e6e691ac98c745346318d8e9e7b2f3c56292ed17ad35265ff8ad11e7a2ff20c8cd4903214d367da8f5f04fa405a9a0c577285d4cf62a587a29b83376c1328d4900f518be2b682b1054a16cc31789509a0b37041408d0485530aa499cc34d16cd49b63888709130e0a748344e1d9bb609941e88d74976b2c745de8bff20be300a33dc5390cf501a6205806897471b7c97047af8a1e1eba1a3c223056237ec5d1811f08924cfa056c0ad068e49b469b4b3f862a0c8c5da491b92362cfa6c7d14d1c3a0f046c75335969a23a296fc5df07820992959c2ad06b90f166ed8265078a177a60ac2e9256525c696f897104f63052921c4af2485492670083d31edd3f3e15290268e0b1cc439387049c6f3dfc70fca2104bd380e2ad92488ac3380c7c385611f11380e2af855b0ab23e2a6c7ce031c3e0b8471b48e991d22d426bacfcf1b1e35d298cc3d3078e380a6c7cd8f1f9d425e11d93ad212d4bae98c8acc9907086c6414e8384fa3a0a189cd6b06254afe2648aec99070864641479da57e1e72906c5d3241905160e48144a593028407146a78d4e20aa5bfc4c916fd4aee9db8a62a4771e8488a80b2a00340041708fd4a45701fca5951f7870e504c41551798a460952092c12503de062a41bc6bd106d458623c8ec8a28f27ec26d899a98bf4bac31646398c7224da486c10b0906317a482c90d096d051e3db9179028d0fb6915923a864f0c9c48241a58e8e0fb2010c0210349442605f91469c2b0da470a4fc18e96294a06cc0d9221105960b28fc09cbb038472e512987c219f2499c237126523ae04e82b111d525e604e82b112f1026601b8098940b0dac50249238cb6248a783d4311e0d32e63948cb89d5f1d648944c6b8416458260cc70f18d52536119894c88b7120422d48bf808222fa38ec4930e39239e47392ba86eb0dd495d8507017630648fb8c3098872d9c1a6810e8cef224433b4b9394f6136c60e4b8394821b7c1ff871895eb4b2429e90e095df310c57a850515dd0c9e1938b92921b07e4100890c861f2e0c1874e4d9c9a3ae42448eaea65f2cb45e38c3720be30ca909c24f054142ce859820124254ca68728476988714442838c429b8b175ca56430f9b8a0c3a990c2990c354c6e24893c685eb156c24882f4896712cc1035199842a4662987c24b056548f61259222a2fb18b48be923ca6171ad43d4521d8e5248725d8c4bf17614c261ed8442935308644d4530184b24bfe02d8254a5f3371418552f5a0321acc80a52f384b2488a978d38b031d4bbe1f0825ea5d72aa41938a0ca5d33a0416752e78c06181451450a5a14a3e0423e8ed0a1fb067c0594fefa1fa22e278fcfef1e3d286650c8ad30992284a969c66326be32ca968d1a703bd4b2696781a324b123e608c88f8a54307440e485ca9a1300549504cb59a1206e465a48438aba210a961c4db25dd4afe1b582ce9c3b38c41708e1ca56b50ac8e641998332) (q (ReplayFast.packedGroup 6 0x3bba11dd3bf1dd652bc64b8ca704761efc3f98b4d065d3c7e72494990a8d3bae7b582e505b23b9c23c8eea9c63096c0c6808304b608740c591b10d96433410081a1069601a45b182b291b301a404e91c4834306847184853969a278212dc143028206841b5821d00d2027478d80191e3e45844298dbd0d3e096c75386cc90a70dac0d08f1f043a05040a18f1b069601a404e801922c2214c1a788d90dd2219c6d0865b0cbe3a9c3644f1f90a608741b581a10282050c78d806920a60d2c46c85bf0b823c7c72e845291b31b2c86690c910cd214e10e836b034205040a18f1b03b60294054826906962364429834f1e3e513436593731a161e1278fc0690b7e0aca78dc069013a193c9d84ef380d244540548e329d1b20944784e71856638f614a825e9c63368c1a44e2185323c6a6cac1f903fa2622259c4b308ed051608a81449ae338a41708e1a9733192417086b3092217aa51ed44d1ce1228e30285ef114503662aa90d501b127ae38b8c7292071d84a4648c78daa1d242828b9922c5230e627894889e71a749a844b589e612d20f9c1f30402062a44ac9ef098e27aa40cc01d002609a446746778eee0ba433b88168f13127446144c3a26a28821ecc56900564b021a2c05d07b20242079cf5501e61f0440c83451fce094426183cf1c41130e07987c110323d541a28fe704a209741e68ff285530f3c8c340f381e63d546b884c31fe619043c48e8d05023fd42b6889500d23f844638fab046a17640878845082e11241548fe7047e18bc52348c79eaa1e24a4e4895813a130c7f98f550f123a341408ff50ada19046b8834504f63f9c7d585d9021e1c44384873b1fc20974710889526b64c6c990489581e63e540268f550ad60efc0c0897c8f133d5408084191fce15ac20f8ff504fa3eac05286911de61c947f044c3868a3f9c1e683451fce3d5401c80f31f2a157c1ca88130f9e37547f043459eaa10647468281082e3fd2079c0f3052a3eac7aa949d01e60a547d58f1f1ea903ce0798e3d1c6203cc77982591fe63d547f094a102ee0b943e087bf0f121fcc4638feb250e44d451082f1147a0efc19584c3112903ce0798e8d1eaa0a0413d8ff51f5636544608d7101e63a3487b8f5504f63eac1408ff50bb236541a2806912050d161a2834306960dec1be87b723a6057c65950f79eaa0a0413d8ff516ce3eaa876c69f18e5437635e862c9ddb01a40a090c081e73d5407980691dda075c8768fab1e3f09f420f8ff49ddb03cc71ec257031903ce7f082591fe63d5412b8e2101e63bcca5082e502ee1f043df87890fe6231c7f5928705e21af419540f39ae203ca718c2571c411bc637881389b4f369c71e83cd1c61369e1e783d3205d341e35283ba99df369c48a4ccd8cfe313a35fc7510d7d247e2a1853b235e247a126c24d0565332e159829b04bd1c9e38d8727120932ee86a82b2928748fc87586db0e3524164a4871a8e4f1b7436d8c4e83530d4415941478402457a06fc0df0e4d044e911922081bf037c0a385730ada198206fc2a30c7a2284698856d0a72089406f825f2106044a06fc63d114234c40a385f901be020c03e81a9044a18f40a388a10816114c2b9856d0d9615044828d8519de51e419d49058d96035c2218739239a0cea0d4c22508a6150429c9277087a1fd46c281a906b515d601e818a828f17e40a34375841602ec890414781be051c151835c835709ec7db416ba6ae1af435b8f88828f18f445082b30ae615b436585390aea33341be837b1a6217e422293670816106c06f841f0a8214f40b583dd0102021c0a381ab06ea40942398cbb1a5d0dd6665837526a624148be838d1e3e4b0c1708eec920b21a49c489048357102c20d80df0a8206ac9af416b8c7a2284159856d0aea0df469884450a7a0fa412f928721f6341c0b5876b1286478c2394ccd811e420c980825e92e3437481249439ad6490c3b548a1855a1c9e06f85f906b9037e2b9856d01be01a422886618d96371a2a3d03f25d9044e3d0878481bf15cc2b6863d0226107c20d840b01be0a8c1a5853b04e61b2c2a08547088a44246e3925d06ed151e12b834b04420da42a0853d10f6114c0408087011e52a43d192f90a8e250c46080e28a8f1504922890488db086483040df8c7a044c1a8841f08360d2c205822106d215cc2b685750a7614e412f82a31142037c22983e9199a4bfa06fc53d088a442487b897101be11b40d184fd243e077c39387330cc111b623690251769037e2a085391ad6095400880df0a8e4c9a87bca2124c222e489a41138bf2044a7b3d0f7056538de91193529c3f244c5c941138c7a179c2b685730aea107c20582b30d96044c12f8295053a093414d8e370a82387c46a8dc69c6f097c125824d0d96150429c844507d243441d088d51466522c6d59217239e12443aa8b93211e451a089c63d0566102c20d841f0ae615b436585750bce095c089837706aa06840ef81f31b8e11149198f671466485c5e98e37239d044e2a0811300fa4582089c03d0ae615b436592b102964914048811307ba12dc9a9525d80fa2ad2919c7e924ba43f28b0c183103d3dae7b5849322c13dae7b5847d1d8d479683f923323c94dce12f856f0b6644ba9b8cd3705aa0074719416d8efa05b2039c0cd0c0a01ca9b5c3b51ad54ca62678ccaa52f0f6c94b51ed8b06) (ReplayFast.packedGroup 6 0x8d434390f10d86313c3ed829912f5239e47385070a1e14446184c53807635625a1c9e917fe2ef45688c7516392bee1e185de94333b6c16f8fa492870b641728eef1dce0f0c774493585b20b9477748ff85ce090a44dc00d200a00748db483793822d945558b4318ea2bea3efcc7f22491f664d980bb15391f2600988408e831a7c3a0945b192a1e1e1ae874383420d523a0c2591b791cf61e6945881c7003495880e31ff91cde05d91a88e5f003432b8d848e07003410e89348bab00340c680831b0914b638d86df128512e638b835c88d712442498242875700342b686c30d8216cc2e9838719f509462c58055007208b42b1837f04a2364c62c8b71102217a413e877f0fa221943ec83ab25321fbc8bd8319057205643ef8d5487df003471743d981762b3a1b5c703106d0da622483ee840700348e941fd80fa061a0facd3d0e81055e31a93d0826b01f404188f280530b4c83f801b1972434a006c00d082a00a409a800d02ae08f439b836b0e5e0da412f803f24be467438d8354821748948b44029801a35841ec9251080e112420b81fd0baa11ac65b810b005201a4072813504061cf425c8a19287632d466782811a0a12846e48ce11b6e367c23e852c821717540068571026a042a014c5d51ac200342b8813500523284085c5cf080e105c00a88ff28aa07d2014cd61005211ac63e40299ac2175465283d918a6494407281570052042c2418c911b5205dc3c386bb02760b9464041f59ac207d40fe846b03be1cdc1b5872f06d21c6c1ab410b8212042c64592651941175620a800c88d704d433e800c87b349340064327864e4aec53f41718dde2d342868c6e826b113c2288d30812701f40418022801b003409a8171012634046544171826a003444d8c7707b204d40068d0d0502373a09ac1350baa04d467a81710502360a0b8c13511361f2209ac13508d605c209ac0931a0204d2235c03308d6055a09ac13519da1d0c1738cb08e87055c2c181710e8604d467680930072218468087b91962322c3e882f31b2931662ae91ba913700340358cfc8f930f6463245d58126340464843d982064aca1b7ca3300d247ea15fc4df21d504d6791889a81a7042409a400d82e2097492880e5001a31640698d8702ae01342b383cf2139034e0ab804d1a220f3c9b2400da4a2039412e8f2502e2055c630800d05023d5463d400da59605c40ab872f03ea0dbc44d8cb119221d0c6568c5319160b9c1ec93b504fa0bcc3e487b9077e321c64e82bf193220742e3800d0baa034a630c25d1e4a49440728171040607d41b78ee30836318444d8cb11922329424b82e71b1531860ab827b18c23d561e791da9b3f055c63d8ce11b0601340bb82e51b3d3c9605a8f239a02024a78fc73b0d993c3e71c83d32085356e90e8d5a9e0706e471c47a9809a0f4c359941f20e61ea2768c427088a4c1a764ca8514f6525c5324eafa4ae14a269fc20d19e10e061e5804f1a7d08161c082049c434d247574dad991217bc3a39116828f409c4248d7b2692051c23b4d95857e002c12445ad8b020f1c2d64cb9a8ae1dac16944eb878213aa45fc7391971036668088be803f007c06c48bd83f636522eec5dd1c410aa601682a88b0b01a42c240f99a0203e22f0c5e122c90d1601f8344828f1ce40a347ff871e36b20e7c2b10ffd031602080c5039e340445e49a984364df403489a88133127404c4eb38ade433a491c56f124535062bb8d409d5f0da488c4cb98e7a32e2726c6df1d5d2e0e28a8b829acf34046b347678ade44ba381c5730e050ea63b383a89c970e1ca0741218242109a68fc04520dd2d9e7268b670486120c7594b678902126c72549399ef624e476884831f0124e6240849b1d9120862fc88210e763a2a3ffc1030ffd228686188f48fff0a9445085d904ea347c00c8cd916ce08d408787ff0e221144224882104be24e466d926c92731b84388893904bd3b8e2ec8d1f23a53b5e245923491471d1c4514e5383563d822ccc4b9096e16641dc4e3181de428c3794df98e9e1d5c5ec4dd58a1a2f42418c831252121a613e8fba906f15cc2fd43d1a19a51342f2424384863c9476883d11ea911ae2c1883687a30f447b58f0f079e0f3471843d19da211ac7b58f0f04863c942b1839516e2206c409878b0f9e21a479183d11baa37e21e8c2431e4a3b4413e8ee300d60f42434c46b04ba09646fc8ed7230e3c0a1e8ce3d07a111ae7b58f0f00723b421e8cd351e3e3c0a121cf951bf2090c791846b1bf1090e20f8e531da23dac78783d104863c0c5b8827b05b23b8c43480f29f2b3dac7878ed10072097479182571dae160c41b8f0290d30a544344f6b9da2105c79284191eab0a047294f1f85b20cf40794e319bf209747914dd584ae3c0c6ea8ed699ab11c417980f28b9b1024133446b882e3c3c1e78f030302096476b8ed10b9a106c5e94199a0fe06648ba846a998f337c8a185c294f34f7c5c9493790ea107438d47f38932147e01b8cc6865f01a41588a7884df0c4c238425ba40a475a0d0c1a104b608ee12e818c8343096c0c68083043a096c0c5818d23621b2c8668201034223641a781f106d65134718875f0fb6372c955869b0a020cf41a5815b02c201a404e816f0d5a4194058826f126e4b1c66a845724ee3c7c11d832f169a2f42197cc970a3e0b9416c8ee7079a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0a595c1fb0e2e077a594c70f0e0e11da593c40d0bc90fbe25283ee8e4f1d643934b2582de25f258ec05923c12c5636f83fe8e07050c3814b0f8bea17dc2c88d0c9617057c3814affa0323d7c1708fda953f083c9008b4d17b6277c8f482f710b6079c8d948579f5a370c60143b78b320eda349d0cd0c7a1d7c34082b1013a19fc30784770efa1a6ca098693081a1794052917323e2215a349c75f0562027430784770d3618f4349840d17f51a4e052834f0d25215e42b91f4945715bc3ed85548ecb15bc2c88cd68a9f19644ba43ab8f76153c1d58764936b518436644b5896a50fc856495b879a15741cb490f8dde380a485c03311df158c1ca485584e6388442485430a96057c6b647eb89b2131454046958d7a35ca2dfc011003248aa27ac21727d913ce78283c71e1510ee7759498880b01a404e814303061c0a06dc21d00d20274100805701b610121abc069013a020c03e870285db01a404e843d00ba1c0a15ad065040d065e0cb83cd1c15065e0cb83c9078e38b20cbce2b203d05ce02383b680db1a64364400f887628ac007806d162a0c8457f406d887628ac0078aff00da0d4454f812b1c8626d41a68b0f032606041ba406d965e0abc595806d165a1d842f7834b0442390c4da843b1456084489890630a022ca40d181731172456444d4173801e2cbc1578b2b165a01b457f834b161e1b540b98e43136a10ec51582110bde418c5948dbf062e2c2c4778c9482e710ec515831716160ad43cf8ff680db2a7c5978b2b1c8645dc4da400f887628ac7268b2d001e2c543b0843b1456170426488b7164d003e57f843b1456136458e800f0bce1114592890700d9003e21d8a2b09b22c7400784451c8626d43ab8b25019e52ac54f834f1cca01b62278b2a801f390c4da843b145608441b9880b09b2229441c87990f5a201c3f5880306c20dc4485890f161e0bb40d88357164a033c8d48b41016e02e403681730ee6065c0cd800f10aa365c2894357963a390c1b8844b05650bb65878371087628ac5968e43136a07ac54f84c90256256c79d8b271652140434e83570dbe1d64a0784770cce19fc340941d05da183c5928b0b165632141d08d6a887716fc72182b31c8626d434a8b1d0b7e2cac59684f30eb20d4454f90990a0e2ca42628453164e36e445892c50d3a10ec27a4d4b8b3e431a279cb2f1d662c2c5968e43136a08642df8b2b0bde45dc54f81a1161e1b5489890630a022ca46df8ee3162a1d8457f91e5056e23bc10e90cd0d961b346a5943909e523be2f7859f295a23bc85d4ee39c8626d410c8b2f22ee2a7c2f79063165236fc59681eb1cca36d43718ec1989e43322dfc695163a2cb42df84c525561a74593457582c20874381857521293ace3a08b2c8dff023c37f4695965a1a54597844f1c861704047945b0e621d643a087a104be0acc740c37b18f91a562278b2b0ea6390c4da8b2d0e822c2c1b291770bde2a7c0d08b0f0daa11145928603211e465c1d0868f0d2a47345934b2d965a113c7404b2d965a390c1594b2d8a9a08947408b2d011e42542638b269d032cb426b8b1c9ccb2cbc17d8b2488d3008c23489169c870a947214e519ca2293418a8a3a9ca30c8418d8b3a9c9b136458e4e439c5e114458e4e2f80d213645154df78bde44b269fc751286a34fa3b7ce851d323a54748876f1cdd375e14e82b29b9f4f2c78b82429b930b6417380f29b6f46f44eb4da99c8209fc1408ec09b3f218484b4d9587a639926c3cf5b1eba13847af4ca38c2e0aca17ecca305fa090c16f80f285fb0b8417e4d85a3461c6a6c1cdf71e0637aa6b0d48b05d63b6c6acc27b1c8d185e30b92129aab095c8ad80909a8327145bc8b5527be2daa006c00d1e3d20860068820828f00340a344b3801a12ca69ec00d1e3528f60068a3c9a6f00349504657801a195a698c00d1ca1341e0068d06896b003425a429f801a0a7a697c00d26e1346e0068e429a2300347bf4d0d801a4d6a682c00d25a50eee00683ba9a030034939462f801a18ba67fc00d22cd02b600680ac99fb00349744cfb801a4832539c00d14e533d6006906899db003494d4ce1801a4902667c00d20b532fe0068d408ddb00343764cb5801a3aca659c00d1a6d1d9e0068766996300348784cad801a3a020eac00d03a932a60068cfa8e0b00343824ca5801a4012650c00d20a932760068fc69933003467f4c93801a34ba4c3c00d130d1a9600686a4931300344c44c91801a375a645c00d1b091c2e006870a9833003460c4c87801a32fa640c00d1a352eb60068bac98fb00346594941801a25024a8c00d12a124ee006893a919300344644931801a24c22e4c00d0b91034600680d098f700347264047801a011a447c00d111d222e006888a90e70034439486f801a21ba2e9c00d0ba5213e006884e909b00344264849801a2122417c00d105d11be006846e904f003441347fb801a1fea3edc00d0fb51f1600687c48f0b00343c24779801a1de23fac00d0fe91d1600687448e77003439d4633801a18ca396c00d0e591bee00686fa8cf3003433c464f801a193a2e5c00d0b951486006852098ef003484f44a5801a1292037c00d00dd11de0068476840f00341034c5b801a316a637c195192531964f480bb15a131861fb8266986330c471e8da512f503fe00682550f0a03fc8b94c31801a) (ReplayFast.packedGroup 6 0x3e421b6c0df0bb218f41b685fa8d4b0a6431e80df0bb217ec11a825d147a1a921b6c71106d91a962ec80df0bf608d465d808f089b34449a944418532073c2ec823528962c3c205826725c50db6370829908ee1a3c14a841b054618f419e841f069e176420b81cf046a179c06f840b06da1a94a098b83199e32ec222844104be167c39d8a2b204a0c7481489f727ba361c57f8a0127b6128c05d844d1a7d11062ec82352826110265dc0df039e4c6c971412d825a04cc51b412f825a04bc5554a4f9f9a3ae413d8f848c3708948d845dd8d6600d41758535229e1efc299889124d117362e684528b1b0ab408084490562177412c8cbb0b1a1ce403482a50c364cfc9b48d131b4a055c0f5948906a637ec52792af266132ee395873905620eac364931096d32da42f78b6492773b14780827d1db51a4ea1f865925c914ae29582af088e1904146869312760d74158809d017e471465d493b889e0ac447f452b8a5647d23edc05f259114ae32086cb055e095c31a82a70c82190c34987db18624334295893b003636c265dc2b1054e38cc1ab47518ea213d2596cb290d0d2c9e9a7924892bb497c365492395263aa41e48de8818b41e458e91e100ae031248fc1850e5d0ade98b8b9d16c22ef415b80f292131dac8c5471382f61c4a3b8c02b1be9142e01a850a8903120424182428a1714d43e0863f0f7220f41758d4f288a142c3b848ffa0f200ec94891510f96172a344c4391c6518ce2238e328c1f0b9447f45db87fa24222cac567279d13ae5978827003a1004656444d85c20bac7428e47067a045c5978826886f02948f841f79cba4364133415783ee00a421b815704ae488c220c08f26a5055e32d8029235a13ac0fb83e9086e08dc38b870f0e2a247c12f824b060a055c5944437846e1c5c38787150052247c27581f70cb6469c383906d164e196c169801d23ca46b421b8b2d07d110de32d82d3003a479483f906d008e33fc1ee84b6808f176c213402983ee196c416865b0e1e07dc275804708821c1c38a868119d20cf4014834d20fe41b494f8437011e293a014c2d3003641fc836929f046e0fa4447855500520e2c2f244418d0211040fb4047a34e02341f48105089a011c36644eb83ee1c5422886328883196c344869f105a3cf20fbc4eb0cb61c5c383871508821c3c3be8681046e183c86a85950ed61d0449186330b9e005425492fd099e07dc71749238e2e1c1c22081eb09d61d040a4870f0efa196c34082370c1e43542ca876b0a7e003c0fb834d192a096449141f78e821a7c0fb92d91e7a167c89b4595824622e4137859508e513ae27584410d021c1c38a865b05a600542e78ce90e1e006c83f906d253e0eec19e91a712ba12a449892de92bb1c5c3838715088241fc32d906d253e33a4275868105a600542e788250a7e1c3c00d83bb067a07ac21b8d0925be376c4f48ad114e202ec0bc8e4089d7110434087170e0e1c5432d82d3002a173c674870f003641fc836929f07760cf48f2882503d601a421b853f04ca4b7c2ef84eb12d627a44ae8ad08883196c344844119d20d3419e871720fe209438a85771976318c21b4cbb8a7e0c746b94b2da222109a220c33b0d522ca46b5876b11721c5c32d812308e6290422083b496573d0c1b44b27926210da445d36f17d918ce32d863305aa005416885770b9e235c34446a7943e28441918a0c8c6718cc00a86a70aee113c2e7473f84be0a9c8bc46a7867a15dc38382370d4e2ca483e84070bc91a9e32d834d0aee08dc65d4633869a15dc32d82370c6632ec32d82d3067a15dc11b8b29080e33da319c65b05a615dc38b870f0e0e08dc307877d123e0db221bc65b086e18cc86082d30e1e1c1c1a6873f05661a9c98791730e2e08dc44591f1284e488c00f88190eda1a0439c90a92055222e319834d0e7e0acc32d843721820b4c987833d111620b412f488b9e86114a416c5c123591cfe39f863516511cfe21b90c1046e196c169873f0d52113c19d473f8d261a7c44546338cb610dc86082d4886f0d3c32d82d5003a0b4400a88b9260a07ac11b891d2055100614b827087df01a40d441eb8e2a07aa136c55108ed087e158809d0c1d07ae340867f04da2fec1a78b2f0e7207ac38b870706a21d6479e800d04b218cc2e081a9124601a410f9489086e4a9421393411656112439f882d149d09b60f587170e0e1a04594875907de1df41a7826d0802213693884268803097c9d19413165a1792136c1eb0e2e1c1c3408b290eb20fbc1368377069e1df434e8351164d09b63ac877d069e0d440e881c9109a01a40a081431a7a0274a0994530e8a097c63e826d08021792426c3bd0d3a2134593d0d9149f35cc47ec1f7149e23f2426c69d22462134a0982010bca0a5c42443bd8022006400d8d3d2561011e02383bc91fb23f425f8e50949f07dc1908e51097e293a0f5c7170e0e0d3c1a8867f0d021d6405a81d703a6072c66b828b17f607ac59483ef0efa504c34e869b0d2633a41528b270076172c12b801f123a02446df93e9083201ac2228d0d0a7e3502686c43b03ee4b647288cef20f52c9e3ac87070d0219fc66b8bfb07de2ca414581eb282638f45934cd78396074c383875919ae0fbc3be869318fa06a407d825e99af0d4433f86810202027430782b297f70a2c0f590d4965f0a649a44b2d9c7a)) (q (ReplayFast.packedGroup 6 0x374c40d87c305c614d4a4542e3805a09ec7da8499037218f42b989451f4a042416f83a4818335cc31e82e301810e963f9845f0aba0efc1a0c3ab1ca503066d58099013e3d7c79b80c1005a35cca458595110e20447a2881d08163d6c93a84df2712361a171c7bb0a9625d204fc41b1ae502666b9841b1ae639dc20b8e8f18c23a7431e8e97092e037c2058e93013e174404c82e31022205c448881d07ea0fcc1d2948109be10a411b81171d2a1994966868d05aa0c4c3549223068233ec828837d0e223a843b143a59d0a05f47478e9d0ace492c624825d11310b8e7478cc11cb102662e8809f1d2e3a747478c8f005a1ddc408881b102e207444883f52902137c74a93891d0a042417180990749318672c857308163a4c2e8809f0836105c74b8e8f0ad600e42458399102220741fa948109be3a5491f802d18c225147424c61807215ac245927e8097012c6c04c53817e2ad2602c01318a52e6e10c8605019a41848c08290928b196c0ab868a855305ec4a2404b90361e2c15440498092012c8cd4b2d9a063f0a587c3c1180a44747a9495b879a31b48dc895a9427057c8364973844a186c0f98da2929701fc04288f29263007440c82d4925f170487649118176466a096c149005a04b47f148fb8292346401641478eba0d340a3438d9b920e32477c92f07d10bbe2b882ee9133377472c8e8f10c30f3c90c47e398c2114a3dfcd711bfd07460e481d1040d1ae60eb8d728cab101c1f4465180724a2230fc037006a44ea309c5431e1917762628a8e8b4336a47208ecf04f63b8215cc2eb0c1e0ae21dbc43d076d14c623b8341104d1206240904109363c62289c305023d142e04787a0899b0acc12c861289073b74765827d1e3911c68608557119d10964ca84db13c5104e1ad91ab0dd60ffc8b54347843238c209cce6b1b31043609c810d08323962086c4150832043401681391d2e3a54241850b24e20ae2086c02d02720f8c12b924d1e82497c15c834708261efc44884191d2e126c37a842d1d0a4e2423892230219104e17580351b3d0d1e7a084191d3504e61f18103249a3d04016925f057210541a3828112960bac017901b202e21842ee81b90f820f1c31f9007027205bc1a24347882a3d047b18407068e0f8c92f82b9016a040c0168f5f11f63d6c24d86f5012e0e7c29e84131a1211cc26f9421284a144a209c3e324be02d49268f4106ee2b9c56890f318e6135c5724347a4e20d1c12b924d05721054203841305023d7c7b08f2b1eb608b48f6441385023d721a3c02d24e20ae47a09011082a101c80b900d027a0bac7b142b99eca106474e948b05020db480e405187921172016c0511c8e1074016424587864ee2016c02d1c8e01467628281084a3c02016c051083e00b41f38257082500b620c8ef500a20efc20f8f011d8a0404122802d04fa133476d80a521ca097ca4f8e3d12620fa49438ea70ef909162278051883e014477f84190caa3b12028cefd08323bd42458f01079a23bc29886ad0d721abc48885a11e02187c30e85e91d8a106477a8f010ac60e4408088110fa20dfc662822b04fa25fc4328edb02c63b9432882b911321f8c4988ed5068e09140288290926302940388295215a25cc13849118916158c1e68391102a1f4c2068ef90b8e17cc3778ec504fa364c76d8ed5215a01c2298c4191dfa3bd449889108a3b14c428e49318b3e43342958f010916158c1e6839110261f3c0808ec529263b5413e8edb014a0a5413882b31d4e0d0c64a8e809223106477e8ef509164d12477c59f04861b2c95b402d9be60e3c0164655805a09746f9442584f60db476d441387ba3bdc1f18ef5077e3c0476a8eff04a23b12016c93111de3b6c4888ef5005a15ac1ca881111de3b6c32a8b7105fa35842128efd103a104c77c92752902137c9c48efa91df195449888ef06da3c0249dc33d05f924c61e78ef491df0a042668e468cab19044778c470ca923be76d88ef1ab1244613e8f0091df107c49d46559e023bd401682591daa0f3c47782811022391c3bf87d1014a527c87284a50eca2cb477b86551ade41da266cec51dea2dc413e8edb05fa058e19e8c7f014a35742a5840105aa469c659801502c624c4266462f965236222fbc033005a00e46ec412f825e183c8c4412f9bfe351c6f7412d825e04b4509423397360c5c5364131961e33fc0f58131013a1d642a886c8826333fc2fc85f5161e07ac0988967089218ba098ccff0bee179c58781eb06a208cc11b8911291229443658233046e52242cf85c10262292426c88e099ff146c58781eb19af1d6487986c8999f02743934cbb813a17dc66d930f1d552c3e1a78b0f19924d4a5c1c3e325dd2c3e1a88a3293ef1d640f584ee8527064c131829291cb1ba48664719811e170437f87a1219a31f2352c721272519ae85a8700889b08940b090571cea338a220c1ef11c9028601e820901f61a448a880a10e890db61b6863d0bb2110406f85fa8883073c31e933905650db631e85d9046a0a5414c80df0bf61a9412f84410b82113431e85d901be17ec11a82950d4a097c220871507b611142e083bf08162e0c20d82a3082e073c2f3845723ce4ad41b68719003a1e843779259204a097c2cf82cf063a27dc9ee8d872002330440888170efe2244587842d20264024714866b1f352c3e7ec8fd708ba) (ReplayFast.packedGroup 6 0x5040a1821d0f4234f40349247212a44542cf809d0f6228045d880b1083611141ff92cf069e0792058cbb10f62167c0ed81d7069e0d5c14c80b122724c2457a81e584320ecc28c84c717d22f1c6178bab0eae079228ccbe3182e4b7461343b3a5de41621abc2a11ae617f4395831d07664b5428c85031871007e15a821d011e42540c787a10282050c69e825920a616f42da85c10c82167c034809d06ae491c00f85d706aa09a437245d79ef21d8c8e8893d04d217f40ed81d723ca28046b983b325aa0c7426891f286af0ad42e0821d011e42540c7814102861e8469e90530c820a8c1ab834b07f60b3c0538dc503b61a1c3d882e31ae6372419b86b7091a4cba1fdc14300d202740eb938a86af08741a58854856b076c1ab81430c82050410e8069013a0ad48e2820724aa114a15ac69506ae050ca02864102820874034809d0bae109c229925507f60ad22ebc64100d202742b694ad021e175c9c58d7e8d2b0d5c0a186410282087403483ef01ba1fd41de8d2d069e07de0fb845286af07ec0fc83570d1308740c740d980d2087404e91c501b119de3ab8f088a2740946b18dce88cb197c28941fd88f22c3a07ac0f50d1105760ae81fc801b1a6c006429f852a0a7a200c01308c900be3ff802e815302a4200463180721dc22fdc577264917de0f788bc815b07ec05645eb813a01a4475416d82da11da2e1cdc92001165624e86768af71d64482456b8bf23442056c1ef015914c63ce83050a61159e1be83510696209c16a86310a7a4cda2a9c2dd05d23b0a209c41311cd05f612180f305b60bf2004c17d1b92002473442f79286325a0e0c2f723d2079c0e0885a8a9f02ec89f8541a24e46a229ac94b0f4114b610785110bde37dc390946289ff20e421983a1204113860bc802c89bf1a546ba44ad84c233aa23fcddb1ae605dc2d0447b85460952232c01d014a233a0f2c6d903c9118e7df8a990646290a230c4930059117e17482e71d9d071e05f891d043a071c7768d3c887315744ad442d973a2f4418a8b6087eb14345a643f3a4de3efc51f832315290f5687c86a30f450ece1d983d487e30fc457b8b0d0c590fc65848af906322c621eacb9716b20c645f843b3967e246a06dca1f06422b3205cceb704f63f2a015ca21032d002616e8e56800b1d64383868123ed000e1c680db074a000c22293408007036c00180051cd200ac6f64005800a00ac001838d01b60fcc1d289491b2a11146b18e67082a398ca07848d2115001606d838d08520fcc0018de9074a001435689490012379423d83b31bc22a4c3f3882301710ece2148435082a0fc2004c3a5004a002421a83d5082a50bc29e854121c243ac1d98b04801337642b48de90852378454980088007111400140b98c8e11ec25084628007009c06d80311c1e0e3421483a51ac610547048449080e381405c848d004e00c47078e091c1a1bd400189fd1c0e1d6429643f3a2520e921f8cded1bc6379c6f280038c8e001400184e108ca1b5c1f843a58bee334c70080271cb5036e1d2810301b6111468440db871a0e9408c81150036040c04e83f3004a1d1406d843f0872504493883f5219a13fc256842687eb02741c943f3871a040c04e83a5022a11146848745087e0fcc136825d0b921b2a136c75904d90fcea41839321990e96081838d004a0e921d5c18316390e9604e9255029605340c18356812302443a28405022a05321ccc5390a8a1a6c79e43938b6632d21c6c7ff005e412c926838d0ffe00bc4ae904a871b1ffc01783e320950d066c2835c805f329c72d802f1d8d0bd62c08c588527426c3fb829285c70e3457f42378a56371a102c691013a47c401d891d11fd030670880c103c637cc20c8e230926362a0f1d4511c2103060b18e1b05be5144016409f88ee43343b386c881331a7c7554095803200443e580fb22a2172a019cd730c7a027c04c84171b5600cc13d8fb5012a522c3dd854f0816171482c8fb31f62078c3bd8d52812b35cc06084171b56026404f803304f63ed46cd8811103a025472982050b8a175c7d8809705ea0fd2102cd9b10261f3c40b8891092e09ec31e80df17320f3435983410bf63e94a4987090e2208dc7bb8f8c812b102c7d880971b36205c4488811107a207424b863d012a3ecc6a984e1107e191c2e284611f4a512c25082370e121c4441083db1f5d02562058fb1103a08142e2854b07ea0fcc04a84df0852192496d83991f4908162b6944b0dde1c24388842d0e764cb47d240958ada102c7d8881d0ad608ac1bf863d07ea0fcc43284df085215ec04a86ad0b860f6c12c8faf040a3e3204ac56b0bd619d417086ef1f4a3de41cc92cc806735cc31e80c1082e36ac1bf809f01323cdc7af822f012a102c7ad85d105c600cc7ae854f2916159c6cd8811103a0fcc93a842909be0e4c1d585450c8a154c7bc8e8b07490eae2a781191e6e08bc96d83991e8a1e7c32488650af60e94277948306fa1c446d843a58c7a170c1ed82591eb2081479543998d1a0c4c9118067252d0e4e7ad8f371b36204440e92751ca60bd628282f4868319144878f78806700cc23f9481103a20441c983990b2a0efc2ae834129150b8e7ad809f1ebe02646b984171b563cdc29e85732916366c408881d24ea137c8758d86818335cc20b802d1ae6027c04c8dab018215ac13d8fb50932))) (q (q (ReplayFast.packedGroup 6 0x59496c4377895e30d20c4c01f0e520dda0a8c0e1001d05060a887350281054610989f9041625e45ff80bb069a2f140c984d718661d045d482a30cee003c2d58c268283084c4fc80bb044a0d345e2821313f2111460d80cf089a30cc0c98363041625e48cd8c6b28fe05442838795185a1e9c36f81bb07fe049c2638189028211a4613444d83260d8c10989f90416235c2268ba9184e05644884735842627e405d8515185a2a343d5879704162e1c1ea4469810a11a2394c0bf018625e448e442f82923344016421380d22a1422884e682cb072454285c11ce630d43658667219a2de410983211016227c4528839088a11446168501183627e40b2931307fe0fac3f4842f074223ba390c5c119c512be3908a85239e4b6427381eb0b8212ba390c979003e161c03e808f03e615d40d4833a8867111460d43a380d2390c53d80d514e20ac4542859f11da222441c83a31502181421983a11d9235ac72847038e0617764f0806914ca11442ee47038c822f9c2cf870307ce11145ee8c5d10a2140405a85c10176485c3038ac68e071774532825d0e06161c563470384ba1774532864101ca114c5f3859f03621c0c0078e5d06da07045f5909908a6186428093db0fc6430c63d81f50c261f7a381c1b10c0a4b549ed85110f4236e45f545dd89b22f42273c4d917fd0e9e27383a70bb91bc6557850315611b9e00f83328dc729048aa83528daf529400f8d1e8977160c62c43d780ba0eea0fbcbd31c8507d62b883d724f906a61ab86a303d602741a784bb035207d42a5853d03ee259a0fac1eb013a1b141ab81f504d91b1636e86db11851ae60f581db199d0d5e04e835703d602742dd85b30a362482354c93905022d9a351c1eb0c8218f428d89491cbd1a560a4892d005919de3ac88b1258a27dc2778e730cb21a041c98615211234e445a818c8c2f0c940164607803e3cfa1dbc857153e2294562414d916a1de40a68119076d175e11292f0877b1d841de45bf90d240722dcc0fb086d0cae320856f06561c5434186c10d8632a2195c6410b82192a124c2db05e609243e6832a8b5b007c2f84443881a110a2d5c15906cd070628881c0841b08342838cbc8b0f007c0c645538eaa085c05d914b10161eb43cc80ed1b66079c03581bb024e0632247c4d1097e2bb221ec6e30dce3b021f2c031015b0cdc1408e82811b34248f08d370c0d00e65c784c9148900c601c8415007249348248031078e40dc80e8103068a05bc1f28ebf1f16411c04682430c1e528424781b90de1023601c924d209200c41e39037011a02b421e887b285d02b60468039249a41240188103078e40dc1d58345030a027402e83e51d7e3e2c01f872f0b0d00c67c583e51d7e00c401c924d209200fc046901d244e095c7d1939b04f6183c6e48fd3022e0cf416a80ad01520b3c351874502ce494a1f2c419007340c401c83cd07c900e67c59031007206441ca88130f9e097412b901d209231b47d1408d9f16023c04683e584ba4122046c08d206240742cf83dd244e40dc39e904f04863724043916e811b407404683bf068a0f9491390372092154c2d688710efe1f4412b8fa320ee11743f7849f19aa41022a9c5652785154614e92868977154422484ba8aa31d64384888f013a3a2a0e8c1d10e6912ee25d8c6325c514662c88d9089771b2c3ac84ef287512de2c78d90893301a41568a32886301a41588cf2881f045c904801f02991016365862c875b1a741d642fd86f60aca0bec2fd02fa0b9c2a943fb951617bc54743d58546003a1ded4130d990ece4d089a51326228c4c6438b80ce168424c826486af07ac3ac851b0d8a154487942b780d2027475141c9803e115a0c7c01f06ed050e00e88f8828301a404e85be81733724004833705ba10c2033c8f7017209f41408e7e805747648ad401f80ce0a8c03382af003e05040a1821d03920d2c69e802b056e414c0c7825f01624a1c14f853907f61954a17402b8282050c10e81c91a7a019c157802b056f023c1c5402b80ce0d2c0ed835106ae1a1c00f8141043a414c84a825f23a202c4943802b0a8a0fa44b882b6875f0f54188435780ce1d040e4876105460abc00f8141028608741cc87191a7a0d5c1c5c0d70e89019e033801f0d9607ac3a1435783921e1412f40b18f0a4cd412a406780ce02c400f8143043a01a404e818f212a0cec1f481c7080e113c738938a818f086c10c89e280cf02c410e909506760e2c0eb80c70286050410e815f0b3a01a404e806723421e141ab90fa871702c400f825e818f05040a18069013a019c06390fa86af0a541d740c7a4aa1c0a015c3bf212a00aa058c0b1011e01a404e807d18a62ad42028141028649541d5821d0cae031c1da8d6b0675031e063806b0d0e0d5c98b88df29150d5e15a8e7b099e19dc26b85b913f50ad6267831c816305040a1821d00d20274058808f00fa0eac55a8405103e02ac92a834f254a0ad41ab833b117612ec875854511650d5e1d587290e621ce45d6884f096e22fc971920a856b01f412b808f00d2355487c86a31a5d02c682980b083cb35d42ef85ab04c902c605880d9843a425419d40b1843a42545d8844f222a007c03482b31c7a185c35c9115043a1e841de8141028634f484a80d921fa103c1c5401f80d2027432082b5011e17042da85bd20a6096400f8351211a) (ReplayFast.packedGroup 6 0x29a426d8bf0851308ec15686410512027402387650ade12d2144c0470c821d74151856f18321114680423b808e01bc9a940fd8dbe50ca023c641008d027e9b18702808f027c1448047013a0e4c11d825904ba1704195856f08a618545958659005203f420e847e81fb14fc20c847e808f0a2404e83930b820cac037856f2682052435c88c10d16442c1049439008d027e144809d1962313c32c8ccd04ba30c42d986c30d82027c14c823b0b820cac03782b321ca00a400988c1280a224c62b828101f90a262d9836904760974195806f05120824233cddb030235ca1b4c5c10d821b0c2c6809e851308ec2d9825d0b820cac080858d0ece11fa11dc5b30b821b04037856f0b3e0da415682a508ce0a249be83670bb623845088a650b5e143c11d45db8bb644dc50545db969a143c89b8e4286cf4df42f591370bb60d9a2f5ca6d0a5a2842144c56f00de17042d98369055a167c152846703d60a2453688e1144a417c52b86e90b1a1292144c1eb1a52086c224828888cf17ac53a8a690be228740f58a97169a14142628a9108ce2a2a2f8cb4d0a1e084a2c4c50d14c914462f88a2686d302742d985c10d8201bc2b7866708a616bc2c48511152e26845168369038228741a58a5d04c6231c548843d1b691446288806f0b8234aa2f8c4cf001d14462e084530b1214422edc52d141516262d986c10d86397430c809e8a2315bc36085b3013a16bc2e0806f0cce167c9238511146214b42c48a0b0696288a2d7d41d0a41162686386d5110621fc37c45118432181492786f31102426c85b82630a224ca452c45118a020d2c1a690c314350a263a58a53101222149b182890c0628a21b3ca9726c628c21a3c605019a0d1a11dd2e7249d0456286851109b2285a037c23b022a01a403786410b120d9c9bb4589822a01bc2c486130dba12922c4c06f0c820454034809d199a3062037c25d003e04541ae82590c821a0c6de88250b661b0436191150f42007c034809d0ade0894037835b0dca44f468d41158b821a1c08a82a30c821d7441684451939045622b801f0b121e8408a85f08b1301a422b801f0b121c3c383873b0b5e02749238353053209ac51545af8b8215bc8fc84570b57007c6fd45898b821a1a273c6bf113a33c225ad26709691136301844c89c7033c257c6032122454a234c61f1d8d11363a6862a88070cac2018e26818337fc0608d78880737fc201843385023772201c32b018237fa1eac41d1c490dde20c84171af10d9e04e8ccd07261844229430d92e2409408c8bd282a70ac404e85af09490546a0e8b28805305441b381531f1e05441b3837114ca4664014815302920c3409584e2861b050418683d481cf039c0dd430d805a0dc453283770fc20c342648ba5062e2dd21bbc0cd0f320604077430d920618142c4823d291225142dd8c9482a705041b3802902a20dc4532919902a60d34186917709b21c84601430d95ce44c42f7850106ee239a0a9c14902a60c343908ad0861b0dc40aac4d914c9054e664837114ca0c341b88a6502a6055426c8721173905561b8815514c9054e0c983631676054c05d84d923362d84067844516d50c365a38b8d02ab04ac18b802c80530d9c4d6802902aa27f2014c36702a21d84201869f291a00a4594830d04b25132201c9c506e229944e983170d290d9e0a8836702820d2c1a8840288270fac0ff440386e229941518721001e1324311905f17810d9e0d4837102a22994151834b09b22ed20c4d05f001d05460c48351003e0684112809d02820d9c5e489db0bde086489885050a022f0c99181a3016a47140d29215040e05445df436783120d441518141001e098c82f800f028227f45cd806b0b0d06261b382250ec20a8c0c443779482430c1f581ff15b906264d6821902821d4c3a0809d001e464429487190a022b442628adf0312104a1b3c155036208943b0809d02821d04151800f06ce06241a684030866095437f8b43028202742628377184a27d48e08bc0886716cc34d945a880722d40ae43778dbe003428a8e8b02ca392c33f868126a2176a1b3c741036227f484c85010825059668986c9290609b487941558a5a05060aa821313f2059457180bb02822f9c3ab93f110161e648d48c1b086630d46378c2d0dbe0ddc3ac8979085e06241b38c27283a19fc34084c5072611dca098bff0a160e642018f0708ad05560a08be702aa2de21b3c433186a0ddc4bc8189184e13147508bfe82ab0ddc1908315150a1d045d44141854610cc61a8141150a0ddc0aa872109cd05560a08a85184e05540b28ae3042627e405d820b001e0d9c0c9834d17890dde1bb843382ca2b8c10981c113f10dde61a8c3302ca2de42198377028305940a08ae2886705945718c33042627e405d820b17ce0c8c67884d710162ffc3cc843286ef2a140a48cd10c2d062673985c10ced05961bb8c350e92084c4fc8219089a30cc5bc8165150a06240d085010e82145c5e28529175230b442c87f723ad05960b284e6889b059426b8bfe86ef05945ff82130352135c619416584260ddc10989f902ca2a1410c81890a021d24294885910b621743fb887f0f2e11345f38517185a0d2c5e286fd22c609fc219d1a90865113610989f902ca2a1410c81890a021d242948863101a3f020b2c16502de473c39092d882cb05bc5f384db1866)) (q (ReplayFast.packedGroup 6 0x2572059c19303d9027e23593c8809f4a9c1c4404789da0f3c3df40278022051200bc02700d202f4098844908a20ab404f80170206013c06d87590166361402384a8809f013c2808b4c808f011c0b640db923248849b58a46817b03dc02740b38eb239cc11d84ee812f109c9838032809f01a404b82ad08a2013c530409789b2134c156845117a1009e04b8027089202cc1568069056211446e08451055a027c00b810300d217bc05e8a6314c2180c1528c89144a222406a84fe817b0ab4034845909b24dac52440b3855a01a453684510179009e01382ad012e0c8415884d908a22da422480da804f01a41588449004e525451f89071471009e0348449012e0ab41588315004e294452a82fb1495009e034844908a20ed49b584a9013e005c08180272041025e15682b1012e114407b810101662b2a080c2ad056201a46e0852d017a17aa07bc0f70a02229204bc09701ef005c04f81010c6e109a072c15517a1025e28b850108a20ab403488a501ca34a4034804f0562085426981410bde025a072d2ad0a8d036e5a88b65120e2d7a04fc45100d2027c06d85c90cc1036e04f8103274617d42fc896f147a027e4b7809f0eb208ec228858d02020ab40e78069291a261c34e8a670065027e20d82ad00d2036c0a4937d0476167c00b82b103ee2f4c04f814081b70ac4205810501ee036c8aa80e50cf23de423940e588a20ac411d859f055a144c7218141226e1c0a06dc56d05620bfa059c0690bd61144059852d017b13645ed40b389b22b1204bc2b1028251f472140778a1a050203ac0d70165005e1568016804f01a415884c507f5005e0348451089201d49b584a9082e040c20c80271af235cc00b83c907a645c40b48d8c80eb0a9401380170832105c228810300ea1bbc03b9341005a35e40bc8047065e0f4c8b8407788a2009c00b85ef08621bbc1528417083235cc20a86cb0bee15c4a17895680eb040c20b8419004e35cc00b845100ea4d040168d79020a011c0bc85f719b245c412f83d318fa1c3c1974075882e10640138d73046a1054228806900ea1c9c6e3407588a201a469440518b661b2a013c027055a114403482b100a22e7c267821280a3014411d841512de105ca41940f08a2005c0348dba80a3040c1568027002e1064224845100d201445d0825f20a2248c140865c80a3040c15280270832114436590cd0aee4d0412f904b0892114482880170832105c08180e50b9e0044009825522f2150c3ac82750b4e0142013c027055a1144224936b00d2116425484cf09b20e8a013c0270d3e1144224936b002e516c028c069056234841d3402788a201a422483b526f1005e4b78017004e105420c84170892114408180690d960ab49a0805100ea32dc0f890f5033a34a4a2a929f02e2116203ac103004e0ab4034937d08a2005c36593410892105c20c841500a20a9463382b11a521444537860b00ea29d49c98a6080eb04547874051a89a433409887591ce6327c3e28a4901b64a746c183cb03723c4a00bc2ad00d201449a980510476009c20a8419082e114408194050cfa005c63381652906249422880690cfa08ec20a840700ea13dc3b6817d063501d611d810501ee239c1958b4d0e0501462b884510b1a167c0138415083201a415882a525e612645248a510b661a7426c94050cfa005c290892506cd013e2678a64804f009c356896e804f105420c8407082e1144081804f26820394713900d1d36405c0168097004e06e405e878f0f1a1aec3c1894f0e2604dc03a404f8206105c71384191d36009c80e844908a203941c0901b1ec615a413d8fb902d2401c1e4804f00ee41c43c082e104b21dfc7ef8f9900a2234c808416988921144a1d92970b224d741528169020a26221c0c0270ab61ea41c08f9920a2401a311d0a10c450f2e82183cb206505b60cb90cd0f89006600c801d02d918e69d7887705021c3209ccd990272395231bcfcf00650b1600f813080530ab4014411182220b1207dc0fb1899187e14d82548c2f15c46344611891a0c722f8d431122d176e373916e8bb33cb477682088b5f2dfc521456f85a61e743af8f78892b11ac76384951ee5154e7a883c31e9112c62cd898688eb502c25884748a4b36bc2e744e78c6e3d8a271c28115d2138617282d91de112d6816847f8e2a172223ec02d08fa1254809446f80d22b644f78bd90aa63042212c07d0306061401e806904ae0acc2298069013a03843978f4282cb1d640b2410f8bb218e408742799b4a18e413c43938c861d8a1b4c8af00510cae2378dce8637432c51b42898d1a07cc08f40db81b62aa4506831b1549036e06d8a11062a283a06dc321062e2ae2037cc5f0d4e0c9406d404788a2011c0378dc68477011c3208d8f08a2167c03780470c820a2411d8b4d084a0da42228c5d08fd08ee03780470c82473c2cf806f008e1904144832b07c2096411d92230726320c33384b5084a525c96b872309ce11144f944b580de09742cf80470c820a2419583e104b208ec91183930806320c3338445096a02d4428924708fe4b5c39185fd09ce100453f869109c112d6292850100de167c023864105120cac1f082590476488c1c98c830cce111421383eb09c611fc96b872309ce29fc2698b9288ff298c26d8bde8727211c4eb8753088a0c9c62e80cf10a214048a084ae86d3) (q (ReplayFast.packedGroup 6 0xbfe31e82a70ebe0a3c28a8681128a026c1a942858c3a0abc1538b13169a01a4153828516461a8c54e82fb8a1e003a142c069054e1434007422f845608bc142406982820bec17f814100d20aec25f8c0685771d8415d406985fe01a45eb42ff8282134460842fb89a629d215cd0271bf50aae31e8e18855308ec12f42499ca229945ca831716a909161d485de838f303c81f413b948217846bd91c68213026485640f1813a0eac15c40a78c7a0ac41544097812e023c02a4097889e0b1a02ac2c701e2029c320863d1aea04ec3af81c700aa0c6c04b813705ca0bfc458825702de1b2c084849324be52bc25a82811935071e32080f1014e18f46ba8447058e0ac400f803d0756061412281c704d60aac1a940558c7a1904053813b05fe03c419582571e5e162c02a8d750ebe1ab404b82c702de3b34124831b028504ee197813a82873d4474482811fe104ee04b82af028503c61ab82fb0276029c04b82c7055e01f4153832f01e2190c18d817d21b903c6158809d0c7a0eac0c2865704060c74078853b285e18e21abc2fb012e19040538357055e06e431e832f054a1054308806686af04ec053863d07c90bee09d828c848b195c0e390ff16c609da0e3c6571c66262209dc2c70562020c153813b003e06142238cec8277071c05382c7054e04ec81382af0c7a0ac412282a986ae1d0a122c35d24be0bea0e3c2a7027617dc8138261058e01f4157832f012e0ac404e806b037247ec1f88219019a11b43c9879721362174404829123fe1c7c29486bd038e1404975913906b904ee15382c701060abc04b82b1048a06e4223813b003e0614676413b814e0e3492f813a848b029c31e864124be0a9209dc0a704ae190417f8244826f393c1408f20821318f401a8367050204dc69181091f420aa409d82f30a5e355a09bc63d0c3a3e4c09b8ff086cf00d431e861d1252496c0848e6d1d1204de2c186bd026d0cbe12b82c702be260c911833a86573dd4754828120690c8e112885486370cf43e382b5867a13aa0a1c2b50371029e20c814304ae190416382b1013a18f4053815f1306456c87c840d19ee15e4177c1570d0d029e15782b1018a00ec04b82ef23e2258c053852b0562430420e831b06564c7c191432b8a560ac420e831b21820d645208323863a515429f431b97a60c72177c2c7012a00ec1589151054e111c10e82b1013a471443741c7898a07cc2ba888a8343135c316414380760ac42ab80a50635025e04b803b05620b1c03e809d02861d6c22381c723e2430407e852b0c6a0cec0b0884f0b31050e04b803b05620b1c157809d0c7a071c8f8843706b214ac0d086eb083a0edc0a1934c834314ac31e841d07fe4d3447a814389ae2bba04bc2ef055e0a9c223863d0c82050c16385f7204e3bcc0d08745263e043404b8d771c92140423092ec834319040a181a1058e0ac41db835906861d140868e48828719040a182ffa8c24aaa0a1c2af05fe18f40a1810d22e20f346bb41a185de068429d839f06450686163821d21fe357c3fa833b03421e42191c63d05de0b1c10e801f0562150c30685e31b7e109c22386410c8614040e688b30b960a9c157898519263924a4c92ec86370b1c00f82b1013a247217fc2ef028618f4153810d204e109c28090bf1a864bb217dc717084d050e16382b1003e00f41d58185029a0ac406282c7030a0ac41d5803d013a0bbc32b809302860cea177c63d1ae50b1e6e3864129460afe79387eb0951091631e82451ae90ae601e891e848b18f430e82650bbe091409c42ad9aea0f1c2ef42a584ca0f346ba40f984ca35d409c85a1092610e2062c0f9018908d604e8b0522aa45ca07cc01f075603e48f842138aee47e203bc045081d01a6034821315ae06a460980771699084e5a6850f028107de00b89de83e30a2c029c1b911be07b491e8a7703e211bc9b7832300a507c646f8a7702be07be00f882883db2c840e2c4d1001d06e60dc81c5054e2c7c59041c583da37e40dc81ef042e0714035915720c107160f68df9019a06e40e288df02be07bca55868915b2131c56941efa6da2f620f6c1b9056222520e7c0cd0e3e182c5e794ab159d071691081b991be111c9b5417180d2027406181c681c72304071416d9b8e12f419d4169842e46fc8a28b4082ab03340678b1a828b0b1c8ef413d854e4a1a09bc55f0b51045689a90fa820b330c4e4410385fe3682079c1031ea208ec07981031ea2105c7a38f4504ba37f402582591e51040e081841f0aba041420d8f4f0bf217d43778f451cae1c4438a870901e61ad424b85951b363b0c40b8813058a22443e786750c8a191c7a68119022a463c2aa41158b3e223c291855326163ca2082c5c901e6105c20d81051e8e125c7a74105820a18f47bc85c901e6156c20b841b0816107c1b68f471e9e3d2c72b8f351ba61744408881d1aa649d415f8f4c820b18f47bc85c901e6156c7a2859f1d8605f460a8949020a105c20d840b083e3d1c7a78f4b1cae04f40dc8f4d0a3e041c0e28472820b127424d8f4708423d3a081c4171e8d040607b8045017a087419990df030a08940f783e1073222d4022833307c2097c12a8e3d1bf502f605e84570202011405e81c90ef1040605e808f222903de9a0804505de1b2a06dc2b9005902f605e86cb268215dc1cf818c817b15c4a17818d249a) (ReplayFast.packedGroup 6 0xaee0c6810107d109ce37184e0839b0d2c11083510bce025c3438da500521ab4151876104ae09cc11d81391aea0e2c0ed81cd0a2e0e342d085cb0736497c2438265057612ec37682ac8737179c6ba86ad077e12ec73c839b09e61b32243c5e724be0d7c1329455090e3984140827d1cf90e2e1a583510d0e0a8c6d282730bce025c014818f0c62023492f838a8ca33cd413f8e568c63179c1a5835104ba18c41cd90e70d0d18c61df842707ba43642ef8d731aea019c13285810d7a122c4214469844a023c84a42ab8ca218c423441b9942a28449ef83a2802f005c0dc4151802e0aaa078c01701e1027604e81508dcb005c6514105802e041211ac017046905b604e816c81c7005c07145f1813a17c2087c09d021d130600b84c08dc7005c5fc4279813a09e21b4c01706d10ef604e83bc812702740494535813a14d233bc09d0ced1b7600b92368baf02742eb4695802e1a520b2c09d02c91b1604e86c48353005c0d440c7802e031a046c017011910f604e843c8767005c1d9436b813a0daa368c01718c90bf600b82fc84db02741364005813a0012102c01704091b3e04e8c048123005c04846c3813a2392360c01726191afe04e894a8d63005c3584471802e11c2266c0170999173600b85cc818b005c06246bb802e23fa35cc0170fb51ad600b8cba8d4f005c70c43ab802e0eaa351c0171b6d1a4600b8dd68d1f005c6a0468b813a2c2a341c017113519d600b88368bab02742ea4135813a04d232cc09d1041193e04e8e4a8c8702746ad4637813a23ca31ac017261d18ce00b88528c2b005c9b04611802e20c2306c01719950d1600b83448c170274683424d802e09322f5c0171ecd15ae04e856a8bc7027474545e1802e320a2e8c09d10890c3e04e830e8b93027497c45bf802e43022d8c0171acd16b600b89648b53027437245a7802e45ca2d2c09d1be1166604e8c8a8b2b027466d442b813a10aa2c8c017131d163600b8ce68b17027446a4575813a25022afc09d12a1157600b8962870f02741c34557813a509a2aac09d2861154e04e85b0876302741d84549813a504a2a3c017252914ee00b928c8a5f005c4eb452b813a4c9a290c09d0c29147e00b928a8a27005c6954511813a193a27fc09d18ed13ce04e907c89cf005c2ab44e5813a419a159c0170565114e00b8452844f005c11344e1802e266a265c017134112f600b89c4896b005c4de44b3802e2732254c017137d127600b89c080470274011449b802e277224cc01713b1125e00b8992892702742aa4473802e26c2237c017133111b600b89a488d7005c4f44459802e27c2228c01713a1112600b89ec886f005c4d94431802e2752210c0171359103e00b89fa87ff005c50043fb802e27fa1f8c01713850f9600b89c887b3005c4f743cb802e26da1e4c01713710f0600b89a68773005c4ce43b7802e26421dac01713450ea600b8a08874f005c4e743a3802e262a1c0c017135d0dfe00b8a0686e7005c4ca4367802e278a1b0c01714050d5e00b89e48683005c4e34337802e267a04ec01701390cbe2df8f64865708ec36640b386c602ca18dcae909c2139a17fd34102190af627983c1079a3c42158ca6b09962fb2146c4a3050b2d345f44237807a176a106c119007a16b492241ed8bde073a0f2c0171ce1073e053806883733394159417386fe436c4854169a03a0b847ef4155866e02b42d24061883a0182057c197014d0186227863d0c82106405381551cbe527c02a8977015e18f43ad82a702aa0ac422382af1b0a02fc0e981cb00c21fd40b941558c6a1064053875b088e0a9c158870702aa0d3c05f81d3039609c40dc809702d106e63e28061096505a6320863d12ed055638382b10eb645cc5d68055014e19040cb40af889e08da053c2a7015e029c0b4837103720ac40aa89ef09b622944cb88950a02007c10e8161031e438c3fd86331941055605381ed0562029c0b48371037207944058799109601ac057864101b2111c2a48217065502be0b48b4d056205a4053837103720794405885f06a614041ae863d0c860d040ab809b041a18d4367868f1bf2111c4018361015e05543ec80bb039e2b54272886a815f05a41b88285015e029c0dc82b103ca111c40588391d261f6488083d913cd02be31e816906e2190c2808341014e0d4c1ae81570136111c8138dfb270202ba142c0b50562029c0b4837103720794405885f083a0d4c2068447148205560aa820d935608344f641e59c260dcc10b89ee82ab085c0aa80ed0f2e20241b941c789a225aa0b4c2af1cf6029e15e8641088e187431e82a705620c6c05381690a56230495891e1051a342c6d29341077209d41d281e482d30abc15e863d054e0bfc18d80a705620d5422382850a562d34280832f18062fdc4f48a7102d2071c91686eb262a1b8a197c501038e0d5437586e3080e409c1c540a7855e029a18dc2ff169a0af442b42ff857a0abc5ed8dd505620abc4ef8219088e2f3c5ed8b7b050a216441a910107d6426c8bd80cd0e9241ac17f8ac504fe418c8898bd50da24c4a17fc2b1055e277c0e08bda857b0abc35182ff06362f445ea8ac9158a065414282b1055e277c06686a3057a2b1218dc2af0d460bfc18d8ad115aa140c5a6431b855e1a8c17f831a8657182c1b98d25101608f43cc825f00d62d0218dd37b1699))))) (q (q (q (ReplayFast.packedGroup 6 0x359459b40f5823a11d2055c0ab01e900c60188e3e820713a40be40f3822e3a32071c6410999037e0ae85d4812300f404840d1a2fe1efa058c3bf0c32114a034c161067501462e684530c9e0fe413340278d96239c2608ae5186e45dc207402186da00ca00ac021077e009c23f8015082e106c1f38259083e0db402882e3006637248bf80f303020b747b98ed71e65014623f80210836107c1b6802707ce15b42058ea10c5a00cc35b8a4f0b6a13448be84570f42007c21581ac8043009c2b6863d0042014466f8519096e1a9c1009115274d014620b847f00a21d8427780690c7a106c186802880d318f423f94831a2609b47bc40518226009e0288027002a01a400a847f0162009c028863d011e05f404382fd088a038a058c417004e0efc23f86cb0c5a05ac5b8841f06da00cc278827b165901a620b844507d2045412f402780a218f4159802700a211fc365863d00420bf41be825f00d22462013c05108fe1b2c00a863d02fa0084159825f05fa0df4261806926f2009c2db85970961009e12a80270f0901a631e87a1210631f4a3480b080a30144010805108fe1b2c00a841704be38f4151824b00d2369c593841f1bbe011c31680d100ea28ca068c6b30355011e6e4804680d3097c11e847f0d96005431e806911be03440be80d7041200ca06bc7a10b55034636588df0c5a2d4424e8b39042e4ea440387ed060228dc03ac7a10b560632028c051082e0fa422282a301be005471e825f01a243ec2a8863d0ad6040a028c36d081611fc3658015083e0a8c047808704ae172451980328037210c2c08b3c802b01d400a82d3059e006c31e834d1ef1006e03a801505a6014403a801505a618f400d865f0299006e03a801505a614f42a5854526fe18f400d8d130abd006e00d8075002a0b4c9bf82cf20fe18f47bc834d14660acc19e834f02923d0c0b640518c7a3de200dc075002a0b4c2a585450036008412f8d910bc6512a00dc075002a4dfc22b808f1d42007c88a836d00ea41fc00a937f05a618f47bc841b059e0d34159825f0bce0a842fe8333073a409418e8141027e1c0a00ac1090036093c08b807501ae00840c6801d002a41fc31e829d00a2152c29e855f0c864882028c1090036093c02885f90bea124a028c0750036042414d8cad05460a7408b811b01ae00840c6907f044e05445108cb923de3284028401b80ea042400d863d021d035e00d863d01ae043e159825525520d342db40d784ae0964127829d0546035c08b8457003641fc166844502ca32e40878a3302db18f42f3847d0282485c70f827282cb105c8684109883e042401082a900a1042631e81091d4208ec382944d04da09e2084c11708ae043c08b807520fe18f42f38109146611f490b8273239e111470f410986f632b415184450d8101d6084816d031601d431e830501be07ea03ac0df02da01d4084818b0512260c0b28e36851318f418381fb86fa32a20c5c5f90bea124c1298ebb02364bf20b6c07502120a8c31e8f7905960b243ae8445194905960479082821301d431e82b3021205b4047815f0d120592084c63d056618d42b9865b05522fec043893106d61ad4084416d8c7a18d49118ea126a505961a9835d05921b842fc85f50b2a1c444158492821f15cc8fc4075883e014401085730476196c03a8685192a034631e863504bd01d6068825e80a318f403a86cb00a2344c2b682590bc6157c08781651306240c10084cc82cb18f403a80510bc63de43658d130ade41fc3468015022650141b4411384b213f203ac36d004218f403a811320a60594159923d2441059603a863d06a23de40b2834b0f45059631e83511ef2088420d92d0822701d4010863d02260d4415185b71ef23644657825e822718f46408075004218f412f869101ae0d3c7bc906d0d12198206bc63d05a221cc3888f7880eb008431e80751ef2373432f825f01ae044c0a6c691130d044e151834d2551035e010863d00ea373412f86650c6a1dac841922080eb008431e91a71902097c03a860d06a618d41ae86910dca1b84388856b140901d61bd837d0546341412983050ba6037c24940218c7a01d47bc825d00420d7c12b814d0d96035c08982d2829b00848958075029a0d74151920306fa0d6c1af863d0b6e09747bc85730c96326499b8c9528c20b4c2d481fb0d4d053631e80751ef225d4010825706be035c2b384fc81af09743658021011a05f448c40218042007c10e818b11b2106c0c740218042106c03a835b0a56430c4734021883618f403a85b71ef209741ae835b0042192c1bd84c10c5a0b8c50991a70316081c2e5803d01ae24ca010c37b0c7a1b2c8668c950ae6311c43382890042024a03ac63d08a601d438487110bea17e41d8861900ba182a03ac5910bf217d431e82fd0836020c03e852b07de1c4438a816500ea0eac3188599029a10fc0b646318b2218f4041807507de210203ac5f90c7a0acc6218591010601f417e81f30882166420f840b00e9164631e87110e12196438a86608a5718f422944fd8c7a114c1b68b2a89e72c8c21b9177153913c69038c4889834bd435e86b72089121e2829130874f183ca3782e91d8d0c862c884c106420c5c1d343b18c3203840a8413ba04e04ea1cdc69f0ec20caa1c6c69d0a550e2e34e9409076207e4a0784fd0d2504860d784f10241) (ReplayFast.packedGroup 6 0xa0413e8ead1f920abc15380611a6a514461d897b06620cf478a85431eda3fb439287b90fca0b0417882f31f3a03fc0e9878481f3190431e8d74805f35cc01780f8821b1acc91840fb9352161c2f04021802e097409e4017807e04f400b841f0041005e7ab888d1aee3ffc01d80fb014a16e420e802d0362025c0e980951ff6005c01182970cf232b47fc8fd505be243201fc407027a49341f182ff04ae043420a814d007e3d847b28f5f1e563d6c116858308b61b5c7ae403f827a0f8c0868415029a106492682ff0d96095c01f822b02b213c474c8e6f1d3a3a4c74b85830dea123422d8e950232023461b8525162a024a0acc28102990546175802c829b04f47a0810d08323a6c1f18415202e4d04018924d0d96489c246814d003e1ac20a6c10d07c6023209ec13d06ee388a09ec13d002a389a09ec13d029a179c0f1414d871e00b42f38e231bfe35e4708814d052a34d419e8e1b05be4d541ea414d9bfe388c12f8403025e362c71184911c5104f62198dfe826b00147504011802a004204dcb55095204d4554820b027a2d6404d8603019e1d4c268850f1aa2134c25f862d074228d44588b56826b2d540a884d31469026e5a98159088a04f45ac84a916a2026c0a68151026905360a68b5082b7124c16485d082b318b42688b54827b05640a6813d16ba12a40a881c1155104f609e8159889e2d4209ec13d0951054e00f821d056d05460a881c916a105461df801f043a2344474414d89b228d209fc541190904f604d81a0826b2aa4254917716b9049600287592435047650b8a8302ba299208ac00519ad026e00280150eb2520c38d85010d960a3c1df81a90c82133c0a08c4b0135040600286ca81cb00143ac828e815f114c2038266813b1aa42408f1d207a1224823409b958e17746e8909880231d6438d85530af5001611d809b0d02001423f8c95069a00441de825f05460a7c943865507a1004604e809b031a39cc15f4005813a004404d8717000a19fc3408759002a1c1c1cc8e730d9a0e1c0b081e527d20f44203853e813b3ef404d81eb02920aa445a875902ae437c8bc82a31c7a035a008c67f0d02087c227815301361d647de85a5013a2d6c008873e813b19fc340821f02a6026c59485a50d3a47d409e8c8d015d026e04e823b013502ae0ad81248137005433f86811e7a152486681eb013600ec7b484e71a2d026e938867f0d023cf434f809b0e2e00542a48e73219a00140f5875901ca023c0a48101069a0a8c1bd8a730bca02ac62d853e820323f40a4801508c235da072c6810cfe3cf42a480150e2e114c1fc884c81371c5c00a867f0d023cf40ab869f1ce600140f582af00c20a9c938835301364fa482c80e5058e213409a82b881cb023c47e409d84765132002c7170d0204743ac80e508ee00a434e869b094a1df404e867f03d6055c00282490202063422b807d085a0eec1cf82f68203092409390e1116a05340808dd1062a0b0a080c101062a2e9c8f58abc820326a42ee8ac7172a2f8c5f2815106ca056426281950f4a1e9c5e8877310b6033c8878bdd08960502002c029023a039423f875902ae07ac4d4868108ee15242e2869d0d3612943be809d0cfe199c08a813f024e438445a814d000a2f940a885dd158e37445ca8be3032a4e343d287a7202a3f6c80b900f1afa05642628bb90ee6216c2ac8bd10a6a505c066910f02021cfc1358b16800b1a0408e80e50eb211dc34d81eb005202743be869d02ae045409f867f21c222d40a68005114904067af816502023fea0b2c653070a08c41e68f5303fa2044801886511ba3e5a0a6c4fb0be200f43d0400583d604fc45a8029013a04743ac80e50efa11dc34e847f02ae045434d84a502ca053408090d1000a061435f8183282e16c4768414d92d60eec9a08e48827f07ac014809d023a1d64072877d08ee1a740ab81150d361294340818d005a04fc9f4814d05be3f6c7ec816509423f5c02e880e82cb30942838ade829b063434e869b1ebe05340088085007e441c724896a829b063422b896b0b9e49dc724413f823a1d6407284770cfe1a040b04115829223ec34a8f8f005a4434095814d100e202c4028a810fda1eb43eb91c926b20b7c09f904d01762a0c256828281cb1a0433f802917f6087c0a0800f0bfa1ce40f589a90ea6039408a8a531302108440180cd2472426c13f8290822b31542cf8f3c81cb19fc340821f02820454280802917f6003c290801503d617746e88bdd045244fc64283eb07422e8c458838b01c90456014867f0d02087c0a08115213218ca08ac02903d610846258ac6813b00a45aa81eb155e12f408e867f0d02045462585010a0e2ddc0b0809d01761a3a0b0c69d1a9a152208ac44f022905762838c4a82a32f940df8ac6829b4d0c5264029855e00a209fca5b02562b0a08ec7310eb20caa002c4c9098a127c10d875714a6201c3f6837102ae001486f811d173a10b49ac8bbc800b2d34280821b0eae294c40588390cfe07ac50b850715064b841f583f707fa29ec0029101001d04765a6850102ae127c10d875714a6201c3f681eb21be0534283811d178604fc5d3411d8cfe0474970414d95862af409fc31526b104763ac868107fa15249958476822b2d8426284d916ea19dc51d411399420754213402b82be00aa087c3c304a1037e0f980de8213)) (q (ReplayFast.packedGroup 6 0x26c8ff8809110a201443f8b4d035a2df491886671a961b2a0a7c13d013604c41aa814f0b8205ac1908c4b1ca206b628684d3148505ae12882cb0d3e522419e944d2165053e128814f247a0afa0a7d0a7149104f63c381c9035104d609a81a8826700c409e410f8736240a083c2a3160d03b682f84b4818f0e941e285df1aea0bd4132409f9d363afc7338ea51bd60b9c43040979a3a18b203fc0c706ce06b428a807f159a43bc9528bdf07d6033c89f883b0f3603b45a080b500d6181c90b407f835a0d9c03f9098810b04cc3d7407f8a1e2fa201bc9531d3e470a005c3e3006e05ac00a856100620efc03f8f6f1d9a3e2404b87890e3a421c0bd93c507ba204400581070a6619147be8f750efe4af203fc3e3006e05ac00a85610d96027c01883dd02fa0054053849500d60efc0a7880b00fe043c107885d0f2e103c5a091d480ff0f7418981410c42103c57293f117d24d4c1bd834b010a01fc0f9868b19f9053e24a806b0f32103c2228c1d04322d02087c495074e0e4440a87d302fa47a4087851d2695043e0d8831312d2140413786a126a6128c220814e813f00dc0b58404812f3b341748f88806f00c41df803707c6183c35b86bd013e25fc81740378062183c2024031877e025c0358021006e3d4c40987cf03b200b400a810f04ba406c106831b05d600c412b81571f32524c3568686841b00dc04b806b00420efc4bf410f802a043c106825d22e10836087806b004200dc1df809703b2083412e897f02c63f72106c10f006e09749ea410f83b200b401b83bf012e01ac010897f05be09f4140801507ba095c1068333021e3ebc0b18fd6866708349de81631f2100de035802103b200b401b8097002a0efc7b18563072e2044409877f0f9e023c12b825d1e563d842c190d70d5a0f747ac9077093e4d4a198c17d12764a02106ce6f021e3a420ecc20d012e01ac01081d90ac6023c1df825704ba0e447958f611022204c2c183dd0efe1f3c86b8f59127e4e52106c09703b2023c01e828104ae097492285db02920f740eb876e83b3023c01e809700d6008400a83bf1ec63d4c408877f04ae49147cc901108ba0f74803409780d6025c0108479071e0054106901120b23d74047820d029207641408e94843b18dc1a441bd82b202ec0cb41b7805a1adc121419f9ae60b942d0419d881a06d40de819d033e1fa486281b683db007c61441bd837a007c10e851b03bd06f60da81b7826200ca0dac34f21b106ce2f7824880f707b40734079951217bc0a04049912e206c3c5812b036e06cc03d804900f1054e05a803281930a2c12840b7816e032427a40e782a634a2059c7ad0326039c059415388b2073c0a9806b037a06d459182a3169a2f6a0dec85702e314040b8818e82a706f4198815310ad0cc60de85010c0e215a0dec4590432073c857885d0f2e216c3d38587031a2b6c09381bc816313442354035806a02c20f2c03503c9014601a8050865700d433a40af806a02ba082c03502090c5601a8424861b00d41b44141806a0502185c035085d0c1e01a83b285fb00d417e4301806a0fca17fc03519a10bce01a85cc85c700d434842d3806a1a3a168c0350d050b3601a8eae859700d431a42c9806a331a163c0350c19093601a824c858b00d42f542c3806a3732160c035265d0ae601a8cf4856f00d492b42b3806a3272157c035108d0a9e01a8900853b00d45284291806a4f02144c035239d09ee01a92d884f300d4947426d806a4cfa133c03524f1095601a928484a300d4159424b806a114a124c035099508fe01a8ab2847b00d45a54231806a2972115c035179908a601a8b02843f00d45164217806a2dba0fec035184107ee01a8a9483d700d45d741e3806a0fea0eac03507c906fe01a8a3e835b00d45f841ab806a28720d0c0351665065e01a837e831700d45c44183806a30f20bbc035154105b601a8a9082cb00d45344161806a2baa0acc03515e5046601a8a96822300d45f940ff806a30fa07cc035188903be01a8b8081a7139418540a78c1e117c7c5409788c20082038c0cb01dd018614b8da080ab1acc5434035889e01c401a86410c7a029c02a9319032e1064030407180e2111c227905123e901c61ee805480c3248c1e983c7050238d2008c005002100d62278447006a01548fa4035a0a2095c30e81cf006a190432e4035812e190401a863d1c7647d430e8447089e073c82886aa806b19042b2811904fa00d403081b1012e02fc06181d70396074c8fa82a71192008c083807101a63eda038c0c3017e01c42a1894d088e1ae2069ce171dbe05dc9f5406180c200d630e80ff0b8e190414085651d320abc0888e4f0e4a1ef43e985f30dde0d742b2864101fe0a0474c81111c9e1c943e0863f006a046407c82a719b20fac0d88097262637a40bb948701a63ac49c48e888223187407f85c70232190431e80f905023a64157814d02860a9c66c856507d6056437782c50be60d4c43c887d06621f943e18111047e3ac436b90aa82b30d740ed931307da3ad20a6d2f7067a0b141aa406180c252e208cc64102320b9c16c82e5050218f413e814d1f4e03e476f8fd1055e055c43a414d829a04dc75e8c511d110536a2881631ddd04661408e9904fa3edc0b194511fb903fe32080ff0c7a046481c40ff81fe04668cf840d01f103fe2b286412016) (q (ReplayFast.packedGroup 6 0xc1412c805f19f2095c8ae80270e5a040c091890926a504be01392a881471764092837b06fa009c15180a3040e0c0c8828ce0814710740e585d9024a0dec6568027014606bc12c837d0c2a041c0978733117213da097c5d9024a009c6708253060a11dc2aa841f0af104960be809a8243055c165835d03a6368a083c2570136102c466840d04b235d46b9840704ca10240338e1d074a031c465849f08ce122c35e84dc818f09946ba8ddb0956206c3c583a50bbe031c1928d4482070df404d853102f901e61fb824a80db017c30f402786960d342df85a70136009c3b0806d26661b0c03c81030692043c9bf88f0820716e4618810280f31d8404d81f90c6e0cfc1518527007645e4154817c80db009c3b0834b0e8208942df86cf0d86157427388db0692219c9bf806c804f009c1a585bf1e59009e03c818d00f2041c04d834b0b4e16fc1a6855702fa097430d8199083a10645e98027028101e608380790d7609740054079820e0d2c1a68015013604bc0818079005a0cbc04b81790ce101e604d817d0c1e029c4498079092a429421184111fdd04661bd87fa820f0d3434340d581aa041c5a68164820f041c0a0827b099e1c840e74107820e050206ac0d50336046206ac141002a04842878503035605b436f80d5024a371a090c141020e041410c8015028200143ac81ad169a05b40b28351069a06ac118809b02920c2c17f850905ba090a083c4d103f504162708249020a0e8c3a98107066e49ec42d87a70a0e065410790b90135041e09086df09c200540928106824304141d182490a5a11b2082c12105460484289810501aa11b41a5813f060d0486289810501aa11b409a8372820b048428982490ea6026c19b810508da04c4002834f06a2125c1b9892f06f2096c1db410583660cdc04d81050ce61382082c5050da6048428982490ea61bdc1c488ab115207844008885223611540a783b9075a04120a7c4bf09c104fe28684e0826b0fd4270412189c2041e26883b4820b48a423740fd89aa0502077d0cd0476520a076c4bf0281039626b81ce81ab0674952409b81da06c4077852d013612cc1ad90990a02141c5c290c314822dcc1f5854e8137026c1be80fd01aa00540d6862d09a212f206ac0fd01aa026c1a680ef01da06c41b880152132143c072862d037e136c26b8db90656142c53240fd81360d34077875301da03f425a834103261b6493d88590fee272c09a40d581360d3407780ed020a0a8c06a40fda132143c88f40d581aa03f41f840d58ea6035405d9099019e46a4283879316920a4c58040d5896a0d04239927b01aa0a4c42c410581360d34076837d002a041405a80bb07e212d40d6828f0a2a06fc23982b327de0fac8ca410581360d3407780ed041e0df400a810507e212d40c981ad0c5a06fc23980d525260a4c13187dd0f4a1f5444082830ff2136c26881bb089a348c19a410581da03bc84c801501ca18b436f809b06fa140438d823b069a06c426b82a3065603f42a78851027e0fac35e83a11b3a00c42fd83e881fb2d1463a8afc81df03b404d82a30452075406681b1020a083c0e08b8703161e4c1a68293047903b607e809b047e0d440c5834b047a1d240768107054608a409080ef0a0a483c8d287fc824336d40a084d1087a18b207ec09b02d603f41e08351096503f60b5875301da041c04d837b002a03f41a8834b169e0a8c58391c1230646445c280b50a52068c28083f7034a077a07ec16b01362adc1a68aa701fa053c55840fd82d62adc36f809b069a041c1be837b002a36e41fb80fd051e14540d681f9034e13dc2fd8121289e3da4222818715561364506416b81da041c37785ef20c605ac898850103122ac4861835a8313026c1a5816b239606fc0c48b46837f0a8c04d416b81da17bc04d83c1069612d436a8c71097903b604d821903aa0f041a8834b096603b409ac2a308e5041e04d810703aa0fc41e0860306a20d2c25984b50daa36b428684bc820f086409a8107047e2ab4301816b0a0214546fb8ab682d708fc04d837d002a05ac0d68ab706b617bc2098a40835b0014147416b8c5a1344557410781360d440b5810716e6472c5b5410782d6041c05a80cf0ea6068c04d835106fa0dec00a851703da077c0d283eb03fe12bc2cf85ef148616bc26d88b70c59069627c86d7084d041e0b5809b06960d4410c81a5169e460c083416b81360d2c1a8823d042e062c0b5819b8a1a05020b5c749019e1b5410c852920d6444c42c827f213645ec1518228826b086404d813502d60d440d6823d042e03bc0c586d50336033c3a4922f0a0a418c42c906b04fe47f20d6c1ad16e6121c5b641ad8c0606fc44481ad19122e120dfc7530432217c1f68528835b033c301875304321ff44448c89245218ac493892b169e17b42f4836303361b648b1908110da09fc326857f027e466c29b86af094e0be434b416b8136086409a823f15622a9c0a7d1c105462a6a09ac34b069a08fc5588d15156d026e04d875723fe202c42f8799026a0d4c5a6814f02d61bc493d83410e6e2db20b5c09b169a14048ff880b107229041f5816b0a1e12f405d82d282d70f0411f913f1559053e04d8135169a14048ff880b10be0d4c861809b0eae1bc493d850f16ed04d609a862d22fa07bc0e48222826b04d40a7813d02d606fc269814082d7) (ReplayFast.packedGroup 6 0x1ce4150833d058a092a00cc2a3000600640148045070214b41d48753069a026c24d8193010a103a022c02900060064022804d0ea608648c88c1f0a5101360018029008a00642678219069a2f1c3589182808b0064017caa305f64262014c003005e371c00c8351008a0d2c0148b3523960b02014c0cd0ea600a2022c3c90752417c1a5849a805f371c05a834b0646007c0c78015004a036412e8415005d00660d0801906a20d2c26782c0805305c48354019832e03340de815928fe07043c980f905260d34115400380a6000c0d4807b002a00a411d801900da026a00cc1a90032007c022801500f63d8c2d985bb004a2924a4482a706aa4bec10080e302b5011611d81a9003201ec00a809b0082026c00a81d725f635cc1738154808337240b4402980a6000c00c802504be09440d4807b002a009404d802906364bec02f4029803e023200cc7610696026c1518221035201ec00a802500520104154806d03ae011403193491af609c400c8848808b005404d81a900f600943b0834b00520104154806d03b6075c151822123a2045c15a88b90eea0b4417892230d3e059c09c86ed08520912020c09b011a0d7c0369303063500a604d80150e82007c0368ce90635000e0298003000a039c03d8667039e00a415184f30082092a014c1cf135200a2020c0e7039e011445380410cd500a601486a5115900a602a81ce8007000c12e86cb00a5000e029805b00ce167c11d85bb009a0a8c3b082fd005201ec1a6809b012e000c2ec85bf02fa5234167409785fa051c12540038136073c2f7801500c635cc05682d111720ba417380030b423984a1786471cf212149084029802a00a41a6809b00da176488587c90e8209c403ad1d100c702e46b940298a02073c07384f30e8e1814312888310fe1c0404d867300510136128806700a616ec11d805b004a026c03a804d00c605f2026c1cf0bda026c0298025285e025ca44804d050200242df8d3a809b026c068804d1eca3ccc0518f72809b026c06880a709da3cac026897d02de04b2053c09b05ba37f47948f47014701345928a48812f0944012806280eb026c11d8015004a01b4a1780751ec63cc47068f8b00963dc203ac015013601b403a901d1b924bdc08b8f2d02a901d604d801505ce0b847ef92f7022e3cb46b9406d814e3d8c0a8901c80cf009412f4063a5ee017e7a1824a80b7014c012825f002a167c11d8cd700f6073c1ae82a309e6181402d813b10ae00540128f831c723e7c80b904700ce01342b485d92046120a02dc0e700f6073c47a88e315aa45dc22440539802017c02d83d90432073c3a9910f23222c8415183d90432073c3a9910f23222f6402988a480bf0f6410c896112be073c03d80e70a1a33746fb804f0c0217fc2ad86692265016e281850f181a2b6436f8db5049501562968ac4808b073c82f852d1581010628088a0804b009402a80150082041c04d804504a20b8c165829b049e35cc2d082db05d2016c0aa865b02ae198c836835d0bca044c2bb8492808b0dec04d802500aa005402081071ae616840bd82db05d20554022823b1aea1af402d865b02ae25cc8d380d5020a232423d8c9504262a6421385012261016e0cf86510635011629c85430b26165c2cd83bd0c5d009602a80150082026c02d83711ae6017c012803d008a376c233826504b20a8c1e793ab1aea031c1ca86bd250e206c17887f10659017e02d8055002a0104083806300ea19ec036805e80eb010402a80151ae6026c2ed80b880db46bc85f85db25460c3a031c37d01de148c087805f88f6095c03680630bae074202dc2590596015402d81010d9643344128da080b7015400a80411ae6095c165824d020e28cc91d80d7126641fc412831d008a18e202ac29504ae094466c85f705fa0df414f85230f0a0d2c02a90830291015614a82fd04a20df466c85230bee1e1412c8c95052a094414f833d0136005418d825705fa0df466c85230bee1e1409288c90f3e203c1a68259008242b410183090572111403d892309c61972024c27d1432010e13e82d905ca3b62020c419008208ec02483bf00b60154128825705360a5412783e90742010c1a98445024233ac03a80fb083e02d4104805f01aa04145c581b914c6057453e405f9126042413e831b18ce2dc47ff404383a6203c061804280ab012420c80410476095c15183e9250e325417780490832010411d825707d21674151805b226a4342024c041083e08ec12b8049052a07940138d348093010411d8257009243340808055058e04846d040558092010411d82a3192a0152024c2570092176401382a3031a0154664922080ab0df401385d90136095c20c8041047633a4943831b12ee01ec1a887070b4e45e2024c09b008208ec20c93bf04ae02d416582c7024201d41048a33063600b47088fff079e0aac03d894717221c5c024934c808702fc27f404184ae096402f8251049a0b2c16382950082075c0ee8ca1024a046c02140238186008a021c18d002a010c5e980548087010c011c0bf0045010604b80410aba017c12882950bb637ea04bc257031a017c12b8259058e025a02ac6cb063a3844016832f236a05e402a40978d96089c09282cb05c6041c0cc835d20fe1194519870b1b9e00b434a809709b6047202fc2a301461ae421f85d9024a0a8c1be80a3025e)))) (q (q (ReplayFast.packedGroup 6 0x600b801d00020054012825f00d60084001801d002e00a401282a304be000426a80150d7a1adc00380352156011c022815725f5011e00a86090c76050c0a68136808b000c01284d50d5a325c881831c806b000c35e86b724be001a014c01509bd005e00e8003002a08ec00b802382aa1adc6b940178006000426a8001003a0a8c12e802300061ab41618613002e19f40148025063a43e48b64029802a00a2011c0030d5a184c11d82c3002e049200ec0030d5a008c309823b003a514463f833d0249007601180350412007201ac23b0546097400a8025031a4454150872b0e6624da011c001004a019c10280350801007611d80030d5a184c1618125002e397412540178532009419e893104ed003600a8ef11d860a047224007802a41d47c440018546008c10c80030d5a07c40128007002e092c7a18261001a16b40008ac4801b092c00190ef069e003200bc0070046073c07391cb17a1001e0018023008a039c012824b1e86001c03c81b5038e312a003c04501ce073c00186ad03e2008c48a88050fae005c012824b1e860984143801d016a011c3a68809110a18a42fe8015084e001c81d870f197d001e00a804501ce073c00186ad03e2008c48a880b100a1f5c00b802504963d0c1308287003a02d421380471012221431385a30e9a18a42be85ff045e1e64489821905160e0c95c88330652001c3da864500a2464c7d140519ad201c41234047839e000c35681f1004624544048885002e1acc3134045802e073c00186ad03e2384c4048885100a21fc0868626804702c4001401780061ab40f881cf004a01ec1258f4304c2005c877834f004607dc22484990436424c9d4402380f60d3c001800d84321ab473d81cf2752200c26887f70019005e001801709a22b4200bc0030d5a07c405889a9002e000600181cf0e9a4264280850f26f62f444ac895500f229049d48cef0ea202dc26d8bbd101607a406580010ed202cc0948b60802f01ec0018017016a146c0c780030d5a371a00ec0030a36005e26886d0801b2ff48b18bbc800700341288017004a000c3c3813d06a600742d985bb04963d0c30c826b0ae900760018017002a00343c38115000a1b143ac867704a2009412f89eb07ae1a6c0284019802a3f9474382811e8d000e012802304be006492f8025001a008c12f86bb003a00641af808b01360054046831b002e00141ae8251052e03bc0018047049610d46da811301ea36ec21d814080330064011c01d0476005c2dd8003008a0f3c04d802302fa50bc27685c32309011612e823b01360344011c00d002e4bec0d492f6803b0114006c023003a176400b876100060054006826500a6015427792df079e0f7c6ed4055800600742ec8023001a014c00a8265002e1d843638e1d1aea518457d4053802a08ec152400d804600742ec837b002e1d840018025001a08ec04d82b501de1b3412f80470d3a0f5a023c0151c92325c64d82d90502050c1e38fe8801b005c365825d003a005c48187610d921a6434680ef001a13bc011837b00060a8c2fb8c87229a011c04d4023803a03dc00b401d86f6005c3b0801d0046049419e80a9165e240c67040238046016a00ec023003a00941548419002a35cc2d0815505d2026a011c37b002e007405e8003002a097436e83450d76016402b82a313120ab200ec01d01360154029823b06f6005c3b08003056a0174366401d80aa014c1bd8023003a037c1af40238476005c3b089b5002e001411d8003002a0ab404a802700460d6a02ed46105ee392202ac05b00a7005c04d817d00a61994186405386f6005c04d817d004a014c481811e80a708044c1907f06190066365801780320944012805f002e371c0c691150b0a009400c801704be0b0c6e3818d00b6094402980550b0e1e8400a824b1b720a34875863880b7009415440538032014c1ae4055804a097c0fa80ae80a7371c00b8586809b07f42f78c22805303041e78d76802f014c00c8029009a0d641a18251052e005c35d912b04ba000c11383930b96081c68d86dd00ca392464d93790d45013600c825100a60a5c14c801700520974001822706a644ac1af8343067a172c288820701361b740928b2900ca0132029c019008b0944012805e802f00a400c8251000600940418017006a11c200bc25d0006005400b82a5003201f4128829701e2005c014825d0032000c01280450972015419e90f900a5015600a912480a7094414c833d04d2024c055835d1652022404d804d9c92325c17282bc808b005c00c8015004a0494935833d084e140446288af0509005e12e801900d60944012838f002e02bca35841524be0c5400a812520fe027418e402980320944014807d008a01340c7824b05e6146c07085170726162c376404d81060944125861901c2110c46c82ec808b00a400c801f04a2014c1254029803209440018025005200f4022834f009a092a029c34f004a01367a1833d0d0e0492022c6bb04ba01ac00a8045004300841e69170808b04c41aa40298d7644ac12e801900d6000c012925300ba34dc01480d3002a026c5198021071e3f142718ae08053494c35d8019002a00a4022833d146635ca022c05d0d7644ac1af80190006009416b82c524c6152c32f8c0904ee0ac401982af0a5e343c1934029a4a6016400c825106be037402e80250622) (ReplayFast.packedGroup 6 0x291c2ed88c101a5008600e825700d604cc04d860f0476003417282d9077e08e4177801b1dce3b4c35e84ba801b0074047801d0b821b2c00680a1007a513408080ef013601ac09982d9002a095c04080210ec21c841bd8c95054603cc698800f00a2080418b814906960734424803904c63ea2010c081007a09441ae835510321fa449980610df5003600e808f003a1704365944d0202026c035813305ce005412b8087001a00840138c950546163467480430635008605a809b04a2100404c85e106420a7407587950f2e1e6443f88091112452485e8232801b00742e08101013601ac09982e505b200540cf800d25f60cf43b0837b09d5007600e80c5002a026c35d8205014a008401b897300920c6a010c09b003f183c01682eb065d007600f801d011a061412e83ab002a0c5415180210006137c32b80468043097400a800309e20a04913401f803a095c1d580ef1306023412e81010d96209400f835b0f0e00f403e82a3012208746d2931c803b026c0358021009a00fc12e8015013600740f98441006e08941be89730fea0c6c000819f09c60c8c66c834d192201ec4a18f38809b005404d860f00da00b417582811d39007600a803f013644ac00e80370546067c023c27504e20d34856401da2560d7c04d860f0662007201fc6ad0005008601f925f0c1d006e49a8fdc802f006c012825f0362008402a801b002e02ec11d85c1008a17640c681250b7e10741ed8bd326a6014c6b5802705460df416b826d105d00ee15180508043015405d801b0052005c0128015041606c41ae82a3001e01445c387932136097c1548b8308ce170404f826122f6136c026401b804201ac01480170176082c07581c10f2e217400d82cd0a1e0a8c02884db186d006e00b808f0042005c01480150b82325435681b10e420a8c0078051003616fc7b493470231006e03580bb01d61e4c84d81c1077e0f8c1ee801b099203fa00dc06b0176009485b8cab068e0984287801b04c900860358029002e02ec10581b1011e00c414880eb038236cc3c9879714da044441a844512da2f842808af102ea0082003c029004a06c415b80071b66488c9cf4029802e02ec0128015036200a401d8251009e01ac047808704ba3a84005812706ea03ac0f387950f2e03a43d388090a0231e423883e3008d01562228016809f00ec01480bb0362013c033805501364bdc0044055808a00ca027c029002a013c20e8c78809f06c401d82510052005c05d802508e2013c1ce8ea104be063420e8bd300a705042228a790e05013e0128401289d00ee0148015069a005c05d820b0362026c75082a3001e00440b7812b170e1e543d381bb038614048798c791c2a05240db8bca805300a438b80050476005c05d802504be01ac01d808f01d60f8c3ca87970f4e2024023c04709b647fc826807f17dd011e00b801504160354213844522920fac2a78a628077005c012823b04be00a400a8717069a00ec86c884c8077026c012823b04be06c404782a3002204ac0a485a080531c1c0ab8717000a08ec00b8025036216fc2d3825f00d600ec2ab85b9006208d410e80290546004404d812b064a2f2c1ba40298e0e00ec2d381570b7208741a940238546003a00bc1b1008e005c11d80030d5a00dc012825f004617642d386bb00d21842011c03700020dec001824b028e00a200bc0bb008e06c401b80150eba000c000837b0136005c00482b50045005e1a68d35083a1d7438d86db0136005c3d1804f05a9011e001874f0002003c05d820b170e011c3cc888927ea03f2023c001001e073c03d90b080230054028801100aa0d34191809b011e420c22b85d900b601d2008c05101aa04141b8800f008e1d4c8c8910f0a020d3400890e901aa04140078a5f18ea0d4450f405180a2014c1b8805721d22a6202bc10501aa003c3a980472322443c1b8858880a701443908623020a03541b891cb14c9014602a8051039211a40298159098e0582029c05108d2014c07c84c701fd014e234805301da060a029c4690382131c0f14051801e014423483ff039245dc247833880a31d4c23481c900a208648c8910f00a6302c61b4053898e1344615405186c2131c1d44033802a009401981550272376c0258264805f05e4099400f84a2003c017834d0d5a014c028800314621c8402b4053805e0144029800f0696282c10f9177020901562e08741011e352415d402b8136009487c815f00560ebc0ab804f8b7e0072007c00f00a6013c028802f838a00ba028c0250d5a0142027c351002a041410f8a0b0a9a42642808114801f014c02a804f001e07240e28002801f041410f8a31043217bc00786d518e1013e029804f020a087c51891771415013e01281c500061bfc027405789922cc202ac055038a2c4202ac6ad00a6288c01280518dfe000a027c04f166900be0d0854d00aa0144017404f809e01561e4825109ae131c26d8437079611a4082404f838a013c0288a2f00a7134c00740518392000a027c051154605dc10c800f0cda14342f7804e80a307148bb81a0808f086410a8104808b0f8412584070cfa49340c6857100061ab40fa86170592163c10093a6806f000412840358c1e036a010c357019e44fc1f58a4117760d8c0c987b2803b00540aa85a105d235ca00bc015024a17640314007863e14bc1579177006d)) (q (ReplayFast.packedGroup 5 0x8402d83511d4203e2004c0090016006626d8010802b05bc008c01d00090026002800b0136008c008800f062e00242ec800500620efc00a8025005e006c00c825f0bd217b41168241008a35cc01a8d7706f60df415a81730c92009a007c0050016008c008801700260094007801f06a22afc91192be803f00945db92231881003e002800b00460044009800f0e42325408084c91765006601882a90031004e377800b003e004a010c00502b21c8426481608027004c00580250042097c007828880430354012809b04ba00c418b802104f2488c1334021800a1c8464a84c903d5004e0028023001617bc377801304220054017818123b9002e00180e5000a002c00b80030d5a000404d802900660d441a68041005600dc5608abb043200848c1403789ae000a019c4d701cd00a6002800b00061ab4000802906a226ec039918c8017000c07280078136000c33785ef002a002c017823b000d00a600b80030d5a042a010c31902a5007e0b7801380760012007c6ad003d00362698272800f1af401c4005802a026c002816f0192001c022823b04ba09642c38191031a445401b85bd0b82003c006815f1d760ebc01f80e2800b032404d8007008a08ec12e8259002a00dc2e08013000a0302009c0150a760c0400985ef004204c4014806e8043118c5fa4007800e00da002c03d0032006c6c088110fa24a641ed80048027008400980330096002a007c3bf026600f4842801a80030004007401185160042020c28b064500fe135800e800b00147ac403d800a3d5a01cc0051f0d00d60028e58806700147b8402f800a3d8a016c0051e6d009e0028f4480430014798401b800a3caa00cc0051ec9004e0028e0c801700147c5400780ce09440478257010e001c018810106aa513440c809907ba0e3447e400780ce021c12b808f006201ac519853b0016001c0378131028a052a005c067011e00c429d8a3304ae0944035800b000e01bc0988355028a1fa440c82690e721ccc177933a801b0dbc00b8d331a4d0026017802c800b026c0098005002a1764006805b00110016002817d0476006a009c00d0b3e019a004c00500120a0402040058032196c0098dcb000a464a00cc09b002601dc01a40138032176c0098021067a4cf413b4021804200642ec823b001a00ca010c00d00cd007e2e080028033003402d8018803b0a8c0084019809a005404d8163003d003600e83e3003a023c01080a1007a003404d801d00d604cc16c801504ae097401382a3001e00441928317046e372411c8019028605fc01c851f04aa005c55f91dd06a22eda01cc03d2446034c82e87b7087207347c940278136) (q (ReplayFast.packedGroup 2 0xc28f87210861000e0028009004a488c08785468003000401b81ce8003001400186ad0002002400383510016136c082834d008200dc24c82630059001e00180070065002e00280030d5a0004004809b064a0c64082834d008200ac26b84508013002c00c8005001e002400b80130016026c00883170062) (ReplayFast.packedGroup 1 0x8009000600c4008816f00b63a84006400380020054002809b0012041418b80010992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32712 : (runProg 6 (evenMask 217) (s32712,get4 s32712 0) p32712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7651 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4892,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1907 102),(R Z5772 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2811 63),(R Z6754 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u84 Z177 84),Z3826,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1095 22),(R Z5036 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2142,(R Z6034 u82 82),Z2142,Z2142⟩,⟨Z3002,Z6943,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4178,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,(R Z5426 u90 90),Z1366,Z1366⟩,⟨Z2348,(R Z6202 u82 82),Z2348,Z2348⟩,⟨(R Z3203 u30 30),(R Z7116 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u44 Z585 44),Z4682,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5578 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6484 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R Z7282 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,Z7739,(R u65 Z31 65)⟩,⟨(R u79 Z787 79),Z4920,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1967 102),Z5835,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2870,Z6817,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z5099,Z1181,Z1181⟩,⟨(R u44 Z2191 44),Z6078,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),Z6995,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4390 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,Z5471,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6248 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),Z7170,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4748,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2652,Z6572,Z2652,Z2652⟩,⟨Z3418,Z7395,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,Z7842,(R u65 Z66 65)⟩,⟨Z935,(R Z4977 u90 90),Z935,Z935⟩,⟨Z2015,Z5862,Z2015,Z2015⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6884 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3978,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1256,Z5128,Z1256,Z1256⟩,⟨(R u44 Z2244 44),Z6118,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3099,(R Z7038 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z486,(R Z4486 u106 106),Z486,Z486⟩,⟨(R u94 Z1480 94),(R Z5519 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2529 113),(R Z6304 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z7199 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4816 u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u44 Z1820 44),(R Z5687 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2693 84),Z6666,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3495,Z7451,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z5002,Z1023,Z1023⟩,⟨Z2104,Z5970,Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R Z6911 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4078,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,(R Z5173 u106 106),Z1297,Z1297⟩,⟨Z2300,Z6162,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z7080,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4583,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5544 u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6418,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4852 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1856 104),Z5731,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),Z6722,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7577 u92 92),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R Z7659 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4903,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5777,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6760 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u84 Z184 84),Z3831,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5041 u106 106),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2146,Z6044,Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u106 106),Z6968,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4330,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,Z5432,Z1387,Z1387⟩,⟨Z2355,(R Z6218 u82 82),Z2355,Z2355⟩,⟨(R u94 Z3212 94),Z7133,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z613 u108 108),Z4726,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5585 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),(R Z6492 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,(R Z7291 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7758,(R u1 Z37 1)⟩,⟨Z811,Z4958,Z811,Z811⟩,⟨Z1977,(R Z5841 u106 106),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6828 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),(R Z5104 u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2198 44),Z6090,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3063 127),Z7006,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z465,(R Z4418 u90 90),Z465,Z465⟩,⟨(R Z1415 u20 20),(R Z5489 u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6260,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3249 127),(R Z7175 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4757,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,(R Z5635 u106 106),Z1788,Z1788⟩,⟨(R Z2669 u20 20),Z6590,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,Z7421,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,Z7852,(R u1 Z89 1)⟩,⟨(R Z941 u20 20),Z4981,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5902,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4006,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,Z5143,Z1274,Z1274⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6124 u92 92),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7047 u82 82),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4522,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1499,(R Z5527 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6320,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7218 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4823 u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u44 Z1827 44),(R Z5692 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2707 49),Z6694,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,Z7465,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z1063,Z5009,Z1063,Z1063⟩,⟨Z2122,Z5990,Z2122,Z2122⟩,⟨Z2971,(R Z6916 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R Z375 u40 40),Z4100,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1304,Z5178,Z1304,Z1304⟩,⟨Z2312,(R Z6170 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z7098,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4642,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5550 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6438,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,(R Z7249 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),(R Z4861 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u108 108),(R Z5736 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2757 22),Z6728,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3561,Z7603,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7676 u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z4910,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1957 102),Z5786,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2846 127),(R Z6781 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z189,Z3847,Z189,Z189⟩,⟨(R Z1153 u24 24),Z5048,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2150 44),(R Z6054 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3024 63),(R Z6973 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4346,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),Z5452,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2364 48),(R Z6226 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3218 94),Z7142,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4738,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R Z1733 u38 38),Z5598,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2623 113),Z6546,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3380,(R Z7320 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7768,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4965,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5846 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u88 Z2889 88),Z6847,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5110 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2230,Z6098,Z2230,Z2230⟩,⟨Z3084,Z7024,Z3084,Z3084⟩⟩,⟨⟨Z476,Z4430,Z476,Z476⟩,⟨Z1447,Z5498,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6278,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R Z7186 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4799 u90 90),Z671,Z671⟩,⟨Z1799,Z5641,Z1799,Z1799⟩,⟨Z2681,Z6608,Z2681,Z2681⟩,⟨Z3460,(R Z7426 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3745,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z951 84),Z4988,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5942,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u49 Z2930 49),Z6899,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4026,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z5150 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6136,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3124,(R Z7052 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R u94 Z1542 94),(R Z5532 u90 90),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2537 113),Z6340,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7224 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4828,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1834,(R Z5710 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6704,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,Z7487,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z154,Z3793,Z154,Z154⟩,⟨(R Z1070 u86 86),(R Z5014 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2133 u106 106),Z6000,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2981,Z6923,Z2981,Z2981⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4134 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨Z2328,(R Z6182 u82 82),Z2328,Z2328⟩,⟨Z3182,Z7105,Z3182,Z3182⟩⟩,⟨⟨Z567,(R Z4651 u106 106),Z567,Z567⟩,⟨Z1606,(R Z5564 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2570 113),Z6446,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R Z7255 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),Z4867,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),Z5750,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u22 Z2771 22),Z6733,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3581,Z7630,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7684 u92 92),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4915,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5818 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2852 127),Z6791,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3855,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),Z5056,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2154,Z6066,Z2154,Z2154⟩,⟨(R u127 Z3045 127),(R Z6979 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,Z5462,Z1398,Z1398⟩,⟨Z2384,Z6236,Z2384,Z2384⟩,⟨(R u94 Z3223 94),Z7161,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z631 15),Z4743,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1737 u38 38),Z5606,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),Z6560,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z7341 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,Z7815,(R u1 Z45 1)⟩,⟨(R u22 Z881 22),(R Z4971 u90 90),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u104 Z2007 104),Z5855,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2898 88),Z6879,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u22 Z259 22),Z3886,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1239,Z5116,Z1239,Z1239⟩,⟨(R Z2238 u108 108),Z6106,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3088 44),Z7033,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z482,Z4458,Z482,Z482⟩,⟨(R Z1470 u30 30),(R Z5511 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),Z6288,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7192 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,Z4811,Z689,Z689⟩,⟨Z1814,(R Z5656 u106 106),Z1814,Z1814⟩,⟨Z2687,Z6624,Z2687,Z2687⟩,⟨Z3488,(R Z7432 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4992,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2089,(R Z5962 u82 82),Z2089,Z2089⟩,⟨(R u113 Z2946 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1290,Z5155,Z1290,Z1290⟩,⟨(R u48 (R u44 Z2260 44) 48),Z6148,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨(R u63 Z3140 63),Z7069,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4563 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5539 u90 90),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6404 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,Z4839,Z715,Z715⟩,⟨Z1848,Z5715,Z1848,Z1848⟩,⟨(R u113 Z2733 113),(R Z6714 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,(R Z7572 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3810,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1075,Z5020,Z1075,Z1075⟩,⟨(R u44 Z2138 44),Z6020,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2989,Z6936,Z2989,Z2989⟩⟩,⟨⟨Z390,Z4150,Z390,Z390⟩,⟨Z1357,(R Z5420 u90 90),Z1357,Z1357⟩,⟨Z2343,(R Z6194 u82 82),Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z7110 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4662 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1631 u24 24),(R (R Z5569 u90 90) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2593 u82 82),(R Z6464 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3333,(R Z7269 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z747 79),(R Z4886 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1900 102),Z5766,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),Z6747,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3591,(R Z7646 u92 92),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7656 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4893,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,(R Z5773 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6755 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z5037 u106 106),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2143,(R Z6036 u82 82),Z2143,Z2143⟩,⟨(R Z3012 u106 106),Z6945,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4314 u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1381,(R Z5428 u90 90),Z1381,Z1381⟩,⟨(R u48 Z2349 48),(R Z6204 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,(R Z7117 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z593,Z4688,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5579 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6486 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z7288 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7740,(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z4954,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1968 102),Z5837,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2880 u40 40),(R Z6819 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5100,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2192 44),Z6080,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3057 127),Z6998,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4402 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5472,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6254,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z7171,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4749,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,Z5630,Z1770,Z1770⟩,⟨Z2658,Z6580,Z2658,Z2658⟩,⟨Z3420,Z7397,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,Z7849,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4978 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6886,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3994 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1259,(R Z5131 u106 106),Z1259,Z1259⟩,⟨(R u44 Z2245 44),Z6120,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3108,(R Z7040 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z496,Z4502,Z496,Z496⟩,⟨(R u94 Z1481 94),(R Z5522 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2530 113),Z6310,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R Z7201 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4818 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1821,(R Z5688 u106 106),Z1821,Z1821⟩,⟨Z2694,Z6668,Z2694,Z2694⟩,⟨Z3496,Z7452,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1025 22),Z5004,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2107,Z5978,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6913 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4090,Z349,Z349⟩,⟨Z1298,(R Z5175 u106 106),Z1298,Z1298⟩,⟨Z2302,Z6164,Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z7081,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4622 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5545 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6420,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u112 112),(R (R Z7236 u82 82) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z728 15),Z4857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1857 104),(R Z5732 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z6723,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,Z7588,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7664 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4906,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5778,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6761 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z185,Z3832,Z185,Z185⟩,⟨Z1129,Z5044,Z1129,Z1129⟩,⟨(R u44 Z2147 44),Z6050,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6969,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4341 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1388 u92 92),(R Z5436 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2358,(R Z6220 u82 82),Z2358,Z2358⟩,⟨(R u94 Z3213 94),Z7134,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4733,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5586 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6534,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R Z7292 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7765,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4959 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z5842 u106 106),Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),Z6839,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1217 88),(R Z5105 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨Z3068,Z7007,Z3068,Z3068⟩⟩,⟨⟨Z471,(R Z4419 u90 90),Z471,Z471⟩,⟨(R Z1418 u20 20),(R Z5491 u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4758,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,(R Z5636 u106 106),Z1789,Z1789⟩,⟨(R Z2670 u20 20),Z6592,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3455,Z7422,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z948 84),Z4983,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2062 104),Z5918,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2926 49),Z6895,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4010,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,Z5145,Z1277,Z1277⟩,⟨(R u44 Z2251 44),Z6130,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7049 u82 82),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4526 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1529 94),(R Z5529 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2534 113),Z6328,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z7219 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4824 u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1828,Z5700,Z1828,Z1828⟩,⟨(R u49 Z2713 49),Z6696,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3506,Z7484,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨Z1064,Z5010,Z1064,Z1064⟩,⟨Z2128,Z5992,Z2128,Z2128⟩,⟨Z2972,Z6917,Z2972,Z2972⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4110,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1308,Z5180,Z1308,Z1308⟩,⟨Z2313,(R Z6172 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z7101,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4646,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5559 u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6440,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z7251 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),Z4862,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1871,(R Z5737 u106 106),Z1871,Z1871⟩,⟨(R u22 Z2762 22),Z6729,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3566,Z7604,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7677 u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),Z4911,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1960 102),Z5787,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),Z6783,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨(R Z1154 u24 24),Z5050,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2151 44),(R Z6056 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),(R Z6974 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨(R Z2373 u38 38),(R Z6228 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3219 94),Z7143,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z621 15),Z4739,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1734 u38 38),Z5600,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2624 113),Z6548,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3392,Z7330,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7792,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4966 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5850 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u88 Z2892 88),Z6853,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5112 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2235,Z6100,Z2235,Z2235⟩,⟨(R u44 Z3085 44),Z7026,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z478,Z4438,Z478,Z478⟩,⟨Z1465,Z5506,Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6280,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R Z7187 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z678,Z4803,Z678,Z678⟩,⟨Z1809,Z5642,Z1809,Z1809⟩,⟨(R u84 Z2682 84),Z6616,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3464,(R Z7428 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z952 84),Z4989,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5954,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u49 Z2932 49),Z6900,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4030,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),Z5151,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6138,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 Z3127 63),Z7055,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4550,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5534 u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2538 113),Z6342,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7225 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4831 u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u44 Z1838 44),Z5711,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2727 113),Z6708,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,Z7488,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z159,Z159⟩,⟨(R Z1071 u86 86),Z5015,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2134 u106 106),Z6008,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2984,Z6930,Z2984,Z2984⟩⟩,⟨⟨(R u88 Z382 88),Z4138,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,Z5190,Z1343,Z1343⟩,⟨Z2339,(R Z6184 u82 82),Z2339,Z2339⟩,⟨Z3188,Z7106,Z3188,Z3188⟩⟩,⟨⟨(R u44 Z574 44),(R Z4652 u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5565 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2572 113),Z6448,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,(R Z7256 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),Z5751,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6736 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3585,Z7631,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7685 u92 92),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4916,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5820 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2855,(R Z6806 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3861,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1161 88),(R Z5088 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2155,Z6068,Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z6980 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4370 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5465,Z1400,Z1400⟩,⟨(R u102 Z2394 102),Z6242,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3224,Z7162,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4744 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1750 102),Z5607,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2635 113),Z6562,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R Z7342 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3688,Z7817,(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R (R Z4972 u90 90) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2009 104),Z5856,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2900 88),Z6881,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u22 Z261 22),Z3895,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1241,Z5117,Z1241,Z1241⟩,⟨(R Z2240 u108 108),Z6108,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3090 44),Z7034,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨Z483,Z4462,Z483,Z483⟩,⟨(R Z1471 u30 30),(R (R Z5514 u90 90) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),Z6290,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z7193 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4813 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,⟨(R u84 Z2688 84),Z6628,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3489,(R Z7433 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1006 84),(R Z4995 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2095,(R Z5964 u82 82),Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6907 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4062,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1291,Z5156,Z1291,Z1291⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6154,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3151 127),(R Z7070 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4564 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5540 u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2543 49),Z6410,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4842 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z1850 104),Z5716,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z6716,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R Z7574 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3813,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u22 Z1082 22),(R Z5029 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u44 Z2139 44),Z6022,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2990,Z6937,Z2990,Z2990⟩⟩,⟨⟨(R u88 Z391 88),Z4158,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1361,(R Z5421 u90 90),Z1361,Z1361⟩,⟨Z2344,(R Z6196 u82 82),Z2344,Z2344⟩,⟨(R Z3200 u30 30),(R Z7112 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4665 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5570 u90 90) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2594,(R Z6472 u92 92),Z2594,Z2594⟩,⟨Z3335,(R Z7279 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z748 79),(R Z4887 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1901 102),(R Z5768 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2801 u86 86),(R Z6749 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3593,(R Z7648 u92 92),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7657 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4897,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z5774,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6756 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z182,Z3829,Z182,Z182⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5039 u106 106),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2144,Z6040,Z2144,Z2144⟩,⟨(R Z3013 u90 90),(R Z6959 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4318,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,(R Z5429 u90 90),Z1382,Z1382⟩,⟨(R u48 Z2351 48),(R Z6210 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3209,Z7128,Z3209,Z3209⟩⟩,⟨⟨Z602,Z4702,Z602,Z602⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5580 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6488 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3353,(R Z7289 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7755,Z35⟩,⟨(R u79 Z790 79),Z4955,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1970 102),(R Z5838 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2881 u24 24),(R Z6825 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5102 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2193 44),Z6086,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3061 127),Z6999,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4410 u90 90),Z455,Z455⟩,⟨Z1410,(R Z5481 u106 106),Z1410,Z1410⟩,⟨(R u48 (R u44 Z2466 44) 48),Z6256,(R u48 (R u44 Z2466 44) 48),(R u48 (R u44 Z2466 44) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7172,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4750,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,(R Z5632 u106 106),Z1782,Z1782⟩,⟨Z2664,Z6586,Z2664,Z2664⟩,⟨Z3451,(R Z7411 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7850,(R u65 Z70 65)⟩,⟨(R Z939 u20 20),Z4979,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5872,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2912,Z6888,Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),Z3998,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1260,Z5138,Z1260,Z1260⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z6121 u92 92),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨(R Z3118 u108 108),(R (R Z7041 u82 82) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4506,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 Z1482 94),(R Z5524 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2531 113),Z6314,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4819 u90 90) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1822,(R Z5690 u106 106),Z1822,Z1822⟩,⟨Z2700,Z6672,Z2700,Z2700⟩,⟨Z3498,Z7458,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R Z5005 u106 106),Z1037,Z1037⟩,⟨Z2108,(R Z5982 u92 92),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6914 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,(R Z4096 u106 106),Z353,Z353⟩,⟨Z1302,(R Z5176 u106 106),Z1302,Z1302⟩,⟨Z2303,Z6166,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z7095 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4630,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5548 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6428,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R (R Z7237 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4858,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R Z5733 u106 106),Z1860,Z1860⟩,⟨Z2750,Z6725,Z2750,Z2750⟩,⟨Z3553,Z7595,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7665 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4907 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5781,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6762 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3842,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1141,Z5045,Z1141,Z1141⟩,⟨(R u44 Z2148 44),Z6052,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6970,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4342 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1389 u92 92),Z5441,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u48 Z2360 48),(R Z6222 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3214,Z7135,Z3214,Z3214⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4736,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,(R Z7295 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7766,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4963,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R Z5844 u106 106),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6845,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5107 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2204,Z6094,Z2204,Z2204⟩,⟨Z3071,Z7013,Z3071,Z3071⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨(R Z1419 u20 20),(R Z5492 u106 106),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2510 49),Z6270,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z7178 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4761 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,(R Z5637 u106 106),Z1796,Z1796⟩,⟨(R Z2671 u20 20),Z6596,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3456,(R Z7424 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z949 84),(R Z4984 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2063 104),Z5922,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2927 49),Z6897,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5146,Z1280,Z1280⟩,⟨(R u44 Z2252 44),Z6132,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7050 u82 82),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4534,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1530 94),(R Z5530 u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2535 113),Z6336,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z7221 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4825 u90 90),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u44 Z1832 44),Z5705,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2717 49),Z6700,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,Z7485,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3773,Z146,Z146⟩,⟨Z1065,Z5011,Z1065,Z1065⟩,⟨(R Z2130 u106 106),Z5994,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6919,Z2977,Z2977⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4116,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1311 u30 30),Z5181,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2318 u47 47),(R Z6174 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3175,Z7103,Z3175,Z3175⟩⟩,⟨⟨Z562,(R Z4649 u106 106),Z562,Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5561 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z6442,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R Z7253 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4863,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u22 Z2766 22),Z6730,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3575,Z7609,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7682 u92 92),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4913,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5788,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z2849 127),Z6784,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z5054,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2152 44),Z6062,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3037 63),(R Z6976 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4358,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,(R Z5457 u106 106),Z1395,Z1395⟩,⟨(R u102 Z2382 102),(R Z6230 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3221 94),Z7149,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4740,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u38 38),(R Z5601 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),Z6554,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3393,Z7331,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7794,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4968 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5851 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6854,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1235,(R Z5113 u90 90),Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R Z6102 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z7031,Z3086,Z3086⟩⟩,⟨⟨Z480,(R Z4442 u106 106),Z480,Z480⟩,⟨(R Z1468 u30 30),Z5508,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2518 49),Z6282,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R Z7189 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z680,(R Z4806 u106 106),Z680,Z680⟩,⟨Z1812,Z5650,Z1812,Z1812⟩,⟨(R u84 Z2683 84),Z6620,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3465,(R Z7430 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z4990,Z969,Z969⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6901 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4038,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),Z5152,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2256 44),Z6140,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u63 Z3128 63),(R Z7056 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4561 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5535 u90 90) u106 106),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2540 113),Z6344,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),(R Z7226 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4832,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z1845 104),Z5712,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2731 113),Z6712,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3527,(R Z7568 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3795,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1072 u86 86),Z5018,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z6016,Z2135,Z2135⟩,⟨Z2986,Z6933,Z2986,Z2986⟩⟩,⟨⟨(R u104 Z386 104),Z4142,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1344,Z5192,Z1344,Z1344⟩,⟨Z2340,(R (R Z6186 u82 82) u92 92),Z2340,Z2340⟩,⟨Z3194,(R Z7108 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z575 44),(R Z4653 u106 106),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1629 u30 30),(R (R Z5566 u90 90) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2573 113),(R Z6456 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,(R Z7262 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),(R Z4883 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),Z5752,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),Z6738,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3587,Z7632,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7687 u92 92),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z4918,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5821 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2859,Z6808,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z212 1),Z3864,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 Z1162 88),Z5092,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z6981 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4374 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5466 u106 106),Z1401,Z1401⟩,⟨(R (R Z2397 u106 106) u112 112),Z6244,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z7168,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4745,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1751 102),(R Z5610 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2636 113),Z6566,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3412,Z7374,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z7838,(R u65 Z63 65)⟩,⟨Z917,(R Z4973 u90 90),Z917,Z917⟩,⟨(R u104 Z2010 104),Z5860,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6882,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),Z3943,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1242,(R Z5120 u106 106),Z1242,Z1242⟩,⟨Z2241,Z6110,Z2241,Z2241⟩,⟨(R u44 Z3091 44),Z7035,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z484,Z4470,Z484,Z484⟩,⟨(R u94 Z1478 94),(R Z5515 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2527 113),Z6292,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z7196 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,(R Z4814 u90 90),Z693,Z693⟩,⟨Z1817,(R Z5665 u106 106),Z1817,Z1817⟩,⟨(R u84 Z2689 84),Z6660,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3491,Z7444,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4999,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2096,Z5966,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6908 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4070,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,(R Z5165 u106 106),Z1292,Z1292⟩,⟨(R u44 Z2266 44),Z6156,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u127 Z3152 127),Z7078,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4568,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5541 u90 90),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2544 49),Z6412,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4847,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 Z1851 104),(R Z5725 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2739 113),(R Z6719 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,(R Z7575 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3817,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1083 22),Z5031,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 Z2140 44),Z6030,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2991,Z6940,Z2991,Z2991⟩⟩,⟨⟨(R u104 Z392 104),(R Z4162 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1362,(R Z5423 u90 90),Z1362,Z1362⟩,⟨Z2345,(R Z6198 u82 82),Z2345,Z2345⟩,⟨(R Z3201 u30 30),(R Z7114 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4668 u106 106),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5571 u90 90) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2595 49),(R Z6477 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3337,(R Z7280 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z749 79),(R Z4888 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1905 102),(R Z5769 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,(R Z6751 u82 82),Z2806,Z2806⟩,⟨Z3595,(R Z7649 u92 92),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7658 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4901,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5776,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2821 63),(R Z6758 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5040 u106 106),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2145,Z6042,Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u106 106),Z6961,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z406,Z4322,Z406,Z406⟩,⟨Z1383,(R Z5430 u90 90),Z1383,Z1383⟩,⟨(R u48 Z2352 48),(R Z6212 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u94 Z3210 94),Z7131,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z612 u92 92),Z4722,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5584 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6490 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3355,(R Z7290 u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7757,(R u1 Z36 1)⟩,⟨(R Z810 u112 112),Z4956,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1975 102),(R Z5840 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6827 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2197 44),Z6088,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3062 127),Z7000,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4417 u90 90),Z459,Z459⟩,⟨Z1413,(R Z5488 u106 106),Z1413,Z1413⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6258,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨(R u127 Z3248 127),(R Z7173 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4754 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R Z5633 u106 106),Z1783,Z1783⟩,⟨Z2668,Z6588,Z2668,Z2668⟩,⟨Z3452,Z7420,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7851,Z88⟩,⟨(R Z940 u20 20),Z4980,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5890,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6889 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1273,(R Z5141 u106 106),Z1273,Z1273⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z6122 u92 92),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R Z3119 u92 92),(R Z7043 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z507 u106 106),Z4510,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1490,(R (R Z5525 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6316,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7217 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,(R Z4821 u90 90),Z702,Z702⟩,⟨(R u44 Z1826 44),(R Z5691 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2706 49),Z6692,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z7459,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1049,Z5006,Z1049,Z1049⟩,⟨Z2121,(R Z5984 u92 92),Z2121,Z2121⟩,⟨Z2965,(R Z6915 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4098,Z354,Z354⟩,⟨Z1303,(R Z5177 u106 106),Z1303,Z1303⟩,⟨Z2304,Z6168,Z2304,Z2304⟩,⟨(R u127 Z3164 127),Z7097,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4638,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5549 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6436,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z7248 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4860,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1863 104),(R Z5735 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,Z6727,Z2753,Z2753⟩,⟨Z3557,Z7596,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7674 u92 92),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4908,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1956 102),Z5782,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2837 127),(R Z6763 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3843,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1150 u24 24),Z5046,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 Z2149 44),(R Z6053 u92 92),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3018,(R Z6972 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),(R Z4343 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1390 u92 92),(R Z5447 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2361 48),(R Z6224 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3216 94),Z7136,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4737 u90 90),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,Z7305,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7767,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4964,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5845 u106 106),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2886,Z6846,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5108 u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z6096,Z2229,Z2229⟩,⟨(R u44 Z3079 44),Z7023,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨(R Z1420 u20 20),(R Z5493 u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2511 49),Z6272,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),(R Z7185 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,Z4766,Z669,Z669⟩,⟨Z1798,Z5640,Z1798,Z1798⟩,⟨Z2678,Z6600,Z2678,Z2678⟩,⟨Z3458,(R Z7425 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3742,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z950 84),Z4985,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5938,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2929 49),Z6898,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4022 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),Z5149,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z6134,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7051 u82 82),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4542,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 Z1536 94),(R Z5531 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z6338,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7223 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z708,Z4827,Z708,Z708⟩,⟨(R u44 Z1833 44),Z5709,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2718 49),Z6702,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3519,Z7486,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3774,Z152,Z152⟩,⟨Z1069,Z5013,Z1069,Z1069⟩,⟨(R Z2131 u106 106),Z5996,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2978,(R Z6920 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4130,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1314 u30 30),Z5185,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2319 u47 47),(R Z6176 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3177,Z7104,Z3177,Z3177⟩⟩,⟨⟨Z565,(R Z4650 u106 106),Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5563 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z6444,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z7254 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4866,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5745,Z1886,Z1886⟩,⟨(R u22 Z2768 22),(R Z6731 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3577,Z7629,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7683 u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4914 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5817 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2850 127),Z6790,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),Z5055,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2153,Z6064,Z2153,Z2153⟩,⟨Z3042,(R Z6978 u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z5461,Z1397,Z1397⟩,⟨(R u102 Z2383 102),(R Z6232 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3222 94),Z7159,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z630 15),Z4741,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1736,Z5605,Z1736,Z1736⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7339 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7796,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4969 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5852 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2897 104),Z6855,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u22 Z250 22),Z3885,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1236,(R Z5114 u90 90),Z1236,Z1236⟩,⟨(R Z2237 u108 108),(R Z6104 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z7032,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z481,Z4446,Z481,Z481⟩,⟨(R Z1469 u30 30),(R Z5510 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z684,Z4807,Z684,Z684⟩,⟨Z1813,Z5652,Z1813,Z1813⟩,⟨Z2684,Z6622,Z2684,Z2684⟩,⟨Z3467,(R Z7431 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4991,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2087,Z5960,Z2087,Z2087⟩,⟨(R u113 Z2943 113),(R Z6904 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,Z5154,Z1287,Z1287⟩,⟨(R u48 (R u44 Z2259 44) 48),Z6146,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨(R u63 Z3137 63),Z7067,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4562 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5536 u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2541,(R Z6402 u92 92),Z2541,Z2541⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7228 u82 82) u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4836,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1847,Z5714,Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z6713,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3528,(R Z7569 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3799,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1074 u86 86),Z5019,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2137 44),Z6018,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2988,(R Z6934 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4146,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,(R Z5418 u90 90),Z1356,Z1356⟩,⟨Z2342,(R (R Z6188 u82 82) u92 92),Z2342,Z2342⟩,⟨Z3198,(R Z7109 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z579,(R Z4654 u106 106),Z579,Z579⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5567 u90 90) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),(R Z6460 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3331,(R Z7263 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z746 79),(R Z4884 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R Z5761 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2793 102),Z6746,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3589,(R Z7643 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,Z7738,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4919,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5822 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2860,Z6809,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R Z5095 u106 106),Z1167,Z1167⟩,⟨Z2189,Z6072,Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6992,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4378 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5467,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6246 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z7169,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4746,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),Z5614,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2647,Z6568,Z2647,Z2647⟩,⟨Z3417,Z7393,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,Z7839,(R u65 Z65 65)⟩,⟨Z934,(R Z4976 u90 90),Z934,Z934⟩,⟨(R u104 Z2013 104),Z5861,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2903 88),Z6883,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3974,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1248,Z5125,Z1248,Z1248⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6112,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3093,Z7036,Z3093,Z3093⟩⟩,⟨⟨Z485,Z4482,Z485,Z485⟩,⟨(R u94 Z1479 94),(R Z5518 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2528 113),Z6298,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7198 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4815 u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1818,(R Z5680 u106 106),Z1818,Z1818⟩,⟨(R u84 Z2691 84),Z6664,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3493,Z7450,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5000,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2102,Z5968,Z2102,Z2102⟩,⟨(R u113 Z2953 113),(R Z6909 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4074,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1296,(R Z5172 u106 106),Z1296,Z1296⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7079,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4581,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1553,(R Z5543 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z6416,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z719,Z4849,Z719,Z719⟩,⟨Z1854,Z5730,Z1854,Z1854⟩,⟨(R u113 Z2743 113),Z6721,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z7576 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R u22 Z1086 22),Z5034,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2141,Z6032,Z2141,Z2141⟩,⟨Z2992,Z6942,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z393 88),Z4170,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,(R (R Z5424 u90 90) u106 106),Z1364,Z1364⟩,⟨Z2347,(R Z6200 u82 82),Z2347,Z2347⟩,⟨(R Z3202 u30 30),(R Z7115 u92 92),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4669 u106 106),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5576 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6480 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3341,(R Z7281 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z750 79),Z4891,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R Z5771 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2808 63),(R (R Z6752 u82 82) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3596,(R Z7650 u92 92),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32712 ok32712)
