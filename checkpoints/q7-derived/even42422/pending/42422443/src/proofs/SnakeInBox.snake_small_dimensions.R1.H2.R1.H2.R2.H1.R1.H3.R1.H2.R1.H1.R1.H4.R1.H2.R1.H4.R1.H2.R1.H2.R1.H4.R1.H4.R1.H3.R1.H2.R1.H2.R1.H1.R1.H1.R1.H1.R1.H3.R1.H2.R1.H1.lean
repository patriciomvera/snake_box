import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 1062957271447273508) (lf 57349)) (node (lf 15100813469) (lf 1135039058432458864) (lf 15100813469) (lf 15100813469)) (node (lf 44535523106831) (lf 1135009369000722484) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211051) (lf 122608834625596) (lf 7584211051) (lf 7584211051))) (node (node (lf 9740061028098951421956) (lf 3375473) (lf 13556596796) (lf 9740061028098951421956)) (node (lf 6862972516324592599178) (lf 1080969471201902616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470204565) (lf 138552827412566) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 1099008066416705644) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422773267) (lf 1008913529384468508) (lf 9003056040948131495986) (lf 3422773267)) (node (lf 11437260579116744491030) (lf 9298023790048298139676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778319) (lf 107758515421196) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 1044909887320719368) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107389979) (lf 1008913531129298998) (lf 6107389979) (lf 6107389979)) (node (lf 140750441922720) (lf 783720896652492844) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040927463) (lf 122606687060006) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 107762072190996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3359055) (lf 1099008059235991588) (lf 1597575)) (node (lf 55528894341157) (lf 774698304234946576) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412305) (lf 138552693194804) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 1004418178778546244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3391869) (lf 134153572876356) (lf 13624500363)) (node (lf 11068532865973856059404) (lf 6346436651858344083484) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311441649815) (lf 1008926177526284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 1080956280485314600) (lf 1098997064119550012) (lf 15944596496389)) (node (lf 32439015923739) (lf 8265123215508996046876) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397715736690848) (lf 1004393986301149204) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 115457138689183988937637950) (lf 127550328438796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 13087801408) (lf 51131384569877) (lf 51131384569877)) (node (lf 14295801989) (lf 8264979109117012951084) (lf 14295801989) (lf 14295801989)) (node (lf 1621357445551800360) (lf 882798991828877354) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3375389) (lf 936830091722719252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7453367402570055188518) (lf 4630683653)) (node (lf 127004935774343) (lf 8265123208911926280208) (lf 127004935774343) (lf 127004935774343)) (node (lf 1080987069898670224) (lf 14228602938) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 936859785985917002) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5301985295) (lf 13087408144) (lf 13959397456) (lf 5301985295)) (node (lf 855780147877691534) (lf 8855211860285916020764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272277) (lf 860280996443275272) (lf 15101272277) (lf 15101272277)) (node (lf 2105561) (lf 7969741112153366380552) (lf 2105561) (lf 2105561))) (node (node (lf 1677910035) (lf 1008913530458210348) (lf 8560262138778398425162) (lf 1677910035)) (node (lf 35738222026781) (lf 116559507259432) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 972858889748545556) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 13556596748) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 15033983072) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 981901278542774316) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726091) (lf 13289119814) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 765703198936973348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 129753781469226) (lf 11208417415)) (node (lf 15637749927) (lf 1080956277062172696) (lf 15637749927) (lf 15637749927)) (node (lf 120410953375891) (lf 9298140903429819285568) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 1004421478118785104) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389073414974177288) (lf 123156241842200) (lf 134155988795496) (lf 10035389073414974177288)) (node (lf 33538661834789) (lf 1080949679992504348) (lf 33538661834789) (lf 33538661834789)) (node (lf 999919527894007962) (lf 1004421473286946824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 134149546344456) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 117660831105076) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570810909) (lf 123156577386536) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 122608700391460) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 114355383959564) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 123159530987616) (lf 1564815) (lf 1564815)) (node (lf 15772246155) (lf 8043645202929371578414) (lf 15772246155) (lf 15772246155)) (node (lf 16175177963) (lf 15838576703) (lf 16175177963) (lf 16175177963)) (node (lf 3424565) (lf 753700) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 972888576092618788) (lf 155655)) (node (lf 1008911880453062800) (lf 9663873040) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912858300615) (lf 1080969471201902644) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960527) (lf 122609640030268) (lf 7449960527) (lf 7449960527))) (node (node (lf 79174032212100) (lf 3506545) (lf 753724) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9002984002601856041108) (lf 131956428636256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 765686706262343688) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 774711505823563816) (lf 1044942872669356092) (lf 10403094675)) (node (lf 12282388631) (lf 119857237147676) (lf 12282388631) (lf 12282388631)) (node (lf 1827023) (lf 111057050353676) (lf 1827023) (lf 1827023)) (node (lf 140754468946164) (lf 81366276538380) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698127515) (lf 12483584058) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 864785690750517292) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1004417077253636134) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 115458653700116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3178833) (lf 107763280150566) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 116557896646672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1513262256791076880) (lf 105565330604086) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695761) (lf 122608700588100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 3383707) (lf 13288308806) (lf 24740957921293)) (node (lf 15839109290) (lf 954855490448588828) (lf 15839109290) (lf 15839109290)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023669) (lf 801715503818375176) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931263069331474) (lf 837764099630121004) (lf 7969903274725300846660) (lf 10182836931263069331474)) (node (lf 94905178124558541550600218) (lf 6715389554328785485864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 14966489108) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 11140382732) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1080969474624847936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 7600923344060025405484) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145189) (lf 1004413778987139114) (lf 16175145189) (lf 16175145189)) (node (lf 3359007) (lf 1098959680723976212) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3195229) (lf 7969930279830390702118) (lf 13221666949)) (node (lf 127005875298439) (lf 783712100156669976) (lf 127005875298439) (lf 127005875298439)) (node (lf 63227757748243) (lf 8265105217603160948794) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731804368) (lf 1004418179181199434) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 118761349382226) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278171) (lf 14966390792) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615731) (lf 765686707470549000) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691175955) (lf 878301994572759086) (lf 8560262142076933308496) (lf 3691175955)) (node (lf 68723570860085) (lf 102265856147496) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 1062930883168428052) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 753676) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 16107724912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 8265123224305089069100) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250187) (lf 13960208464) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 972868784883023908) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3260771) (lf 972870984175124522) (lf 1122313)) (node (lf 1400875) (lf 116559775629336) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 119860592590926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 1062963868517261392) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 756694358065217564) (lf 97862709379122) (lf 114908697059465)) (node (lf 64324987412517) (lf 7084387479601361141788) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057755) (lf 81370235961356) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 74772965195784) (lf 2072701) (lf 2072701))) (node (node (lf 10330573015638421454868) (lf 131952334995508) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 516151) (lf 981901278274338856) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 114355585286180) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 1062977062656868364) (lf 3260675) (lf 3260675))) (node (node (lf 2214830105) (lf 1080981569252753494) (lf 2214830105) (lf 2214830105)) (node (lf 15906513099) (lf 119858445107246) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091621) (lf 16376127604) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 97860561813540) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 118753430536228) (lf 1106053)) (node (lf 352291) (lf 702640710196887568) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 14362001460) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343))) (node (node (lf 92368641532036) (lf 3277173) (lf 108864805060676) (lf 92368641532036)) (node (lf 59926403964965) (lf 116562057609240) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106587207) (lf 1008922878588747854) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 972852292208394248) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 972891874627551292) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 954876381169827868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 115455096930316) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 81370034634764) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 981886984287633466) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 981879282806980652) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1044957720237375526) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 129752305074196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3227987) (lf 11140825126) (lf 872488965)) (node (lf 56628540153895) (lf 113259361976336) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448465) (lf 123157516910646) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323209296) (lf 1099000917779185732) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652997285959254020) (lf 92369916026920) (lf 114362765934666) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 9297915703657241051164) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 14965792828) (lf 1777753) (lf 1777753)) (node (lf 17248985321) (lf 972852292208590856) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525670547) (lf 11543273516) (lf 1044942872669552708) (lf 117108525670547)) (node (lf 138001260044443) (lf 7600833269868454576168) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 1004410478975811604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 1044926379994693644) (lf 2056415) (lf 2056415))) (node (node (lf 87971467575444) (lf 1736739) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027736546106338197510) (lf 9298023798844391161900) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 7969903248337021779988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3342685) (lf 1062940778773053478) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 116558701756440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668770955282) (lf 119859653066816) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679219) (lf 122609103241290) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 107213926793240) (lf 14496268376) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 8264925057125391384604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961290) (lf 882810539452432392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255266907) (lf 108860778528776) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 11678277678) (lf 1062968266563747928) (lf 14429642899)) (node (lf 35738221977645) (lf 954868685393625128) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 122606955348004) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 97860561813516) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 16913031292) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 864786790262145070) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 14966997074) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457325) (lf 11945787428) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271621) (lf 3211625) (lf 114361155321906) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 426008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704738771155) (lf 14363033686) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407238955417700) (lf 115455097012306) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 114358941237384) (lf 819744752848519196) (lf 7969876243231931924530) (lf 114358941237384)) (node (lf 64325524299797) (lf 8855274910680699322396) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567320846489067610) (lf 105014769303564) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 7969903241739952013320) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 8265105207707556298792) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 6376095780) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326211) (lf 891794094777729044) (lf 3326211) (lf 3326211))) (node (node (lf 2214797329) (lf 1080983768276009050) (lf 2214797329) (lf 2214797329)) (node (lf 13960298692) (lf 8265069182209072152622) (lf 13960298692) (lf 13960298692)) (node (lf 139104396091565) (lf 1004410480989077554) (lf 139104396091565) (lf 139104396091565)) (node (lf 3350935) (lf 1044932977064558628) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 127550328897572) (lf 1597573)) (node (lf 1466531) (lf 8043483056850111528976) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 16912449588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 909834883244310596) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3449251) (lf 118760409858116) (lf 5033271307)) (node (lf 33538124849165) (lf 1135024762163740696) (lf 33538124849165) (lf 33538124849165)) (node (lf 103366625961301253300994070) (lf 8855419053356566134862) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023607) (lf 1098953083653816328) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 11274838056) (lf 1044950569250865212) (lf 1220629)) (node (lf 1581225) (lf 981901277469032476) (lf 1581225) (lf 1581225)) (node (lf 1153045214564909264) (lf 6376095756) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1007735) (lf 4026826764) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521685) (lf 1135009371618508858) (lf 51129505521685) (lf 51129505521685)) (node (lf 1459221259480481796) (lf 7084387488397454164012) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 11409285162) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375385) (lf 7969795161945964691476) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 801731997163995174) (lf 1409392645)) (node (lf 96218610196615) (lf 123154966773776) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079633) (lf 954868686601584698) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 1004418178912763974) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3154255887) (lf 89619861766160) (lf 129755928952906) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 7600833263271384809500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 189121973370904) (lf 122604673400840) (lf 189121973370904) (lf 189121973370904)) (node (lf 2007273) (lf 91268592222216) (lf 2007273) (lf 2007273))) (node (node (lf 116558232961156) (lf 963877534184423468) (lf 7969903275824812474438) (lf 116558232961156)) (node (lf 1126004372998013082) (lf 9297933724652820332584) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 936853735786283028) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 11945787404) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 14362894422) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 123156845821996) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 778300) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 972858889547218964) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 114360618450986) (lf 11208302727)) (node (lf 57727112241189) (lf 774711497837576216) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 8043708263219759530048) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 945870283775557712) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 286744) (lf 15570108508) (lf 9346855575561)) (node (lf 1089973376620322978) (lf 864776894657495068) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 1004413776705437704) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 118756383326216) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1008913530592428078) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311917) (lf 113260972589096) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 122607492284452) (lf 7852630117) (lf 7852630117)) (node (lf 2105537) (lf 118753161871372) (lf 2105537) (lf 2105537))) (node (node (lf 1564827) (lf 1008919579315667022) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 7084369475098456277038) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 778332) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457327) (lf 13556596772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9739988966106397196292) (lf 3244397) (lf 129754318340146) (lf 9739988966106397196292)) (node (lf 102815948431499) (lf 12885426200) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704470319253) (lf 16913170556) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 122610042765400) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 927831143905607708) (lf 7969939293626715226162) (lf 1204243)) (node (lf 1499191) (lf 954868684588318748) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 778252) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 7969939270536971042824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959644179) (lf 927848737836482614) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253865320508) (lf 9298140890235679752232) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047274567) (lf 1004396186532397094) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 747678906030800916) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 1080987066810892384) (lf 6509830161) (lf 6509830161)) (node (lf 15839396036) (lf 116560446799924) (lf 15839396036) (lf 15839396036)) (node (lf 15906676909) (lf 1004421476105519154) (lf 15906676909) (lf 15906676909)) (node (lf 3473729) (lf 118753161871396) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1098986069003108388) (lf 90117)) (node (lf 12953329809) (lf 1135039060579942512) (lf 12953329809) (lf 12953329809)) (node (lf 100948774286038799349235726) (lf 12885426228) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211047) (lf 111057050353724) (lf 7584211047) (lf 7584211047))) (node (node (lf 92918464454791) (lf 3408241) (lf 13959299132) (lf 92918464454791)) (node (lf 8633913991695816810658) (lf 13825064984) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1098997070630109380) (lf 123159932829786) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443547861) (lf 666607512983797768) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570256915) (lf 1134996726765027356) (lf 936856480001851452) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 113260167282716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843423) (lf 122608700391436) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 1062924286098636808) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 1080963977066709046) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 95669054717996) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 108861583835156) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3457359) (lf 765703200144965670) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 94567664025616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 62127843434513) (lf 981902372551442484) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 1004421477313478724) (lf 1974385) (lf 1974385))) (node (node (lf 909820593553129611) (lf 3416479) (lf 111063962566726) (lf 909820593553129611)) (node (lf 1417386) (lf 756690502795198492) (lf 1417386) (lf 1417386)) (node (lf 135804116164807) (lf 1080983771564343386) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 1134999476013858856) (lf 127550328897596) (lf 29139004497941)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 1004396185324437524) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 129749620129804) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 116561117970467) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 8855274919476792344620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621357445551783976) (lf 1004410480452206634) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3391773) (lf 972858889278554132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7674728331454972461094) (lf 4630814725)) (node (lf 100617059360903) (lf 8855419019271705673744) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 123157785346106) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 936859779543466058) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956875) (lf 927831143100301328) (lf 127557308317776) (lf 9731956875)) (node (lf 1071961176664260774) (lf 9297933718055750565916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159866687700) (lf 9127321608) (lf 123159866687700) (lf 123159866687700)) (node (lf 1908953) (lf 747672311108517896) (lf 1908953) (lf 1908953))) (node (node (lf 1677910023) (lf 1080958479508570156) (lf 1062960569982353482) (lf 1677910023)) (node (lf 68723839311931) (lf 1008898681950601256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 1004421474092253204) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 13959299084) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 16107044899) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 1008922876307046444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 14966898758) (lf 15906726059) (lf 15906726059)) (node (lf 3227943) (lf 11140382756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 134151828045866) (lf 13355901063)) (node (lf 128104447402121) (lf 94561490010136) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092909203) (lf 9298239982621621616704) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 114362027835472) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512728588) (lf 123158389325848) (lf 134156257230956) (lf 10035389081661512728588)) (node (lf 33538661834773) (lf 1134992876326256668) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126021967331868826) (lf 122604674056200) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 801715504489578504) (lf 16846250171) (lf 16846250171))) (node (node (lf 48930482233353) (lf 119859854393396) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723570745373) (lf 131952670539816) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 122608834625572) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 118753430536204) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 131955623747696) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 113261375242286) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057873069) (lf 15839256684) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424567) (lf 15570108452) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 972891874627551268) (lf 155659)) (node (lf 1335331) (lf 116557896417296) (lf 1335331) (lf 1335331)) (node (lf 131405666967755) (lf 1135012667535654964) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927727) (lf 122610042732604) (lf 7449927727) (lf 7449927727))) (node (node (lf 756683911430455428) (lf 3539313) (lf 15570108476) (lf 756683911430455428)) (node (lf 1417261) (lf 15033171992) (lf 1417261) (lf 1417261)) (node (lf 1098995421161226388) (lf 138553498501216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896983) (lf 9126903816) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 774711499381112872) (lf 972886377069330492) (lf 12013707411)) (node (lf 16577388723) (lf 123155772080156) (lf 16577388723) (lf 16577388723)) (node (lf 1843297) (lf 122609103093772) (lf 1843297) (lf 1843297)) (node (lf 140754468946156) (lf 9932275724) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12550627475) (lf 13087752250) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 11543150636) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004418176765280294) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 118757188632596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3211601) (lf 108862791794726) (lf 1597587)) (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 1513271052884099088) (lf 113261912113206) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242088) (lf 1044942872669577284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 127556637229126) (lf 9887580933094851559428)) (node (lf 15839109290) (lf 7895963154052764991516) (lf 15839109290) (lf 15839109290)) (node (lf 9076798002144061571222) (lf 8855446079352376918102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798361) (lf 74770817515528) (lf 16577798361) (lf 16577798361))) (node (node (lf 10182836929063844724740) (lf 864785697394393132) (lf 7969930296323065118788) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 6862963506918730334248) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1004400583371014164) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 91263491948556) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 1135012670153392192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687883271) (lf 954868685662060588) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241449) (lf 936853737262678058) (lf 15638241449) (lf 15638241449)) (node (lf 3408159) (lf 7969876226739257507860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 107762072748165) (lf 3244381) (lf 8560226090190170095654) (lf 107762072748165)) (node (lf 6715398561535624495238) (lf 85765396856856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512453668972421186) (lf 113262583201856) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153054011597586640) (lf 972888576562495562) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11745222795) (lf 1134996725959720976) (lf 14093615186) (lf 11745222795)) (node (lf 1466419) (lf 7600842270470639566876) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 1004400582565707784) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 97865662087176) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 864786790262095907) (lf 9002983999846767853648) (lf 5838659603)) (node (lf 33539064438813) (lf 8264979106917989695528) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 1062972117538930708) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 15570108428) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 16912449571) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 8855419034664868462636) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 13959422032) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 91265639432228) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 11945869362) (lf 13745036271623)) (node (lf 32438747504683) (lf 864786790262095896) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206032956583854226) (lf 123159127523406) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 1062972121565462608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817673) (lf 774708756574732316) (lf 1044932977064640562) (lf 114909770817673)) (node (lf 64324987412501) (lf 102265050841116) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555816989) (lf 6375637004) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 1044909887320457224) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10330573011789929414664) (lf 131954482479156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516143) (lf 1008922876038610984) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 122609505796132) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 9932406804) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 1135024764781297750) (lf 2214830097) (lf 2214830097)) (node (lf 15906463941) (lf 123156980039726) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 16375513183) (lf 16175177957) (lf 16175177957)) (node (lf 3473723) (lf 882803388063301668) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1044953867785797668) (lf 1138821)) (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 8781650092566125297862) (lf 14630469684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 3309941) (lf 111063828348996) (lf 1138699)) (node (lf 33538124898317) (lf 119860995244056) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106587159) (lf 1135023668155351118) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023667) (lf 74772964802568) (lf 2023667) (lf 2023667))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 114355383959612) (lf 12013756563)) (node (lf 12953510057) (lf 8043708243428550230044) (lf 12953510057) (lf 12953510057)) (node (lf 106390194929471084095471648) (lf 122609640030220) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056887) (lf 1062930883167813644) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1008900880973856812) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1062972118746890278) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 134150351650836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 127554489745446) (lf 1409359877)) (node (lf 56628540203047) (lf 14228258832) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353743) (lf 138550679928886) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577380161132188991568) (lf 909835982755938374) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887652997286160605188) (lf 734172510832263184) (lf 118760812511306) (lf 9887652997286160605188)) (node (lf 61026049810471) (lf 774704901304713244) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348761) (lf 122609103093823) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985305) (lf 74772964999176) (lf 17248985305) (lf 17248985305))) (node (node (lf 117108525670533) (lf 13087637548) (lf 8707908145663846449220) (lf 117108525670533)) (node (lf 855786745484361882) (lf 954857690277183528) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 1098969576328445964) (lf 2056383) (lf 2056383))) (node (node (lf 10738704538) (lf 1736867) (lf 10738704538) (lf 10738704538)) (node (lf 12027736550504384708614) (lf 113261241024556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 12819251250) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 7969930269934786052116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 11408998442) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 981870486713761816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 123158187999296) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 1044946171204460618) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 13086654488) (lf 127557845188696) (lf 13892968591)) (node (lf 133603213631667) (lf 8855220867485170778140) (lf 133603213631667) (lf 133603213631667)) (node (lf 104575551798932480008470554) (lf 882780300131205128) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 111059801817096) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 11677491246) (lf 8707908156658962727000) (lf 12282159239)) (node (lf 35738221977629) (lf 8265006128515753967656) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 516132) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 111055640952844) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826977) (lf 963883583041880142) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 11677368366) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 14497079384) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 491556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 118759201898546) (lf 22541129293829)) (node (lf 102816082665643) (lf 123151745187864) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307530389) (lf 14631469146) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675403390463279156) (lf 122609640112210) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 114359947894926) (lf 837759151358033948) (lf 9002893911361545863218) (lf 114359947894926)) (node (lf 64324987297813) (lf 9297996768450533867548) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567305453124927516) (lf 93464864047116) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366077) (lf 8707773004689676255240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 864791194952532022) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 8855401018067335692328) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 14966030372) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 972858889278357524) (lf 3211529) (lf 3211529))) (node (node (lf 4362346521) (lf 1080983770423492698) (lf 4362346521) (lf 4362346521)) (node (lf 129756332376260) (lf 8265105211006091182126) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175177901) (lf 1004411580500721714) (lf 16175177901) (lf 16175177901)) (node (lf 3375425) (lf 107756703416356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 129749620588580) (lf 1138823)) (node (lf 29140078370853) (lf 8264843985735028801552) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092016033906830) (lf 119860995244084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1004413780731969604) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3187075) (lf 13154091076) (lf 5033517067)) (node (lf 59927477723173) (lf 1008926169741606936) (lf 59927477723173) (lf 59927477723173)) (node (lf 103367511432038939215052822) (lf 981902380738756694) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 666607514057605128) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 13087604776) (lf 118753430536252) (lf 15944596496403)) (node (lf 12886393000) (lf 1008922875233304604) (lf 12886393000) (lf 12886393000)) (node (lf 1013431976446263456) (lf 127550328922124) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1007727) (lf 107756703219724) (lf 1007727) (lf 1007727))) (node (node (lf 51129505521677) (lf 12885426211) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221259480481796) (lf 102266124582956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 14966669354) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408153) (lf 8560090972305744085012) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 972868784883204134) (lf 2483134469)) (node (lf 127005338443943) (lf 131951059927056) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206673) (lf 8265006138411358617658) (lf 15101206673) (lf 15101206673)) (node (lf 141303419347177) (lf 122608834805830) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 134153975529546) (lf 5301739535)) (node (lf 96218744414351) (lf 954857689471877148) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622509781) (lf 1004384089891045384) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007257) (lf 6567788562548890320904) (lf 2007257) (lf 2007257))) (node (node (lf 954848892909928580) (lf 981879287706239020) (lf 7969939304621831503942) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 95668786282536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 936830092729516052) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 491532) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 14631067738) (lf 270351) (lf 270351)) (node (lf 127007486173319) (lf 131952938975276) (lf 127007486173319) (lf 127007486173319)) (node (lf 109412288176133265261412394) (lf 13154902084) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260709) (lf 8707836061681529323540) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 118758665027626) (lf 13355786375)) (node (lf 57727112241161) (lf 864783491727163416) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410819158163) (lf 981901279884951616) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 945870277333106768) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898509) (lf 1335320) (lf 15838576732) (lf 44531361898509)) (node (lf 1089971177395601554) (lf 10469408796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 936823495659749384) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 9127559176) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 102265520603188) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311901) (lf 14228455464) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 12818284580) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 127550328635404) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826971) (lf 1080977171206242382) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 7084387489496965791790) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 1826908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162419) (lf 13959299108) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 134152364916786) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 116561117970456) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704738771141) (lf 119861129461846) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 1062972122102333528) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 116561320050716) (lf 972875382221635634) (lf 3422724115)) (node (lf 30239992635415) (lf 8043645193033766928412) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 1826828) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 972852292477452296) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 963870386754863158) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705601568) (lf 8855446054063609479208) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 12819152934) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 93468420816916) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 1135030262339436640) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 864793387331960884) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 1062972119552196658) (lf 16980484269) (lf 16980484269)) (node (lf 3506497) (lf 6174507044) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 972886377069330468) (lf 155653)) (node (lf 15100813457) (lf 702640708586242064) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 116561117970484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 122609103093820) (lf 7584211023) (lf 7584211023))) (node (node (lf 92918464454789) (lf 3457393) (lf 14093533244) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 1736728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972894631594852500) (lf 131956025983066) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139104664461525) (lf 74769206706184) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 972885277557686332) (lf 5570453523)) (node (lf 11437512784544503480342) (lf 14228357148) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827035) (lf 108858027065356) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 8707908112678497615880) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361547) (lf 1135007172595253302) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 819749693805723692) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 111060607123476) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3490127) (lf 97867675353126) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192721) (lf 1080981565829988404) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 107764958068804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3539325) (lf 114362497499206) (lf 15944059559947)) (node (lf 15839109290) (lf 7084306414808068325404) (lf 15839109290) (lf 15839109290)) (node (lf 118211661586583) (lf 1135026967092887642) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896681) (lf 747672307484622856) (lf 16577896681) (lf 16577896681))) (node (node (lf 29138736029701) (lf 94568939159596) (lf 134148203970620) (lf 29138736029701)) (node (lf 94905178124558541550665770) (lf 6420241649148895789096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 9932627988) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 134148203511820) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 981890282822516800) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 9297996777246626889772) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 891817740988891178) (lf 16175145191) (lf 16175145191)) (node (lf 3490077) (lf 81370034962452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7969903258232626429990) (lf 10000343173)) (node (lf 127005875364007) (lf 9298140877041540218896) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026216531) (lf 131953878499386) (lf 63228026216531) (lf 63228026216531)) (node (lf 1085498367919587536) (lf 1004417079669555274) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 129756331606096) (lf 9731956871)) (node (lf 1071961176664260750) (lf 783712100559470620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 12818907144) (lf 1794139) (lf 1794139)) (node (lf 1153056760913527000) (lf 9002758780282980319240) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3691192343) (lf 1135001675037114412) (lf 7969939310119389642832) (lf 3691192343)) (node (lf 33539064504365) (lf 1134999473396023336) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 81370236551188) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 14093533196) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 16107462768) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 8265105209906579554348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 13557555274) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 91263491948580) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 801734196187250730) (lf 13356032135)) (node (lf 15637749897) (lf 864785690750451736) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056162730178) (lf 14228766798) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 114355585384528) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512728584) (lf 131952334995480) (lf 882803388063383602) (lf 10035389081661512728584)) (node (lf 64325524299827) (lf 100066027552796) (lf 64325524299827) (lf 64325524299827)) (node (lf 1126021967331803290) (lf 1062972116733624328) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 9002812823478508863496) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330320810210796666888) (lf 123156241842228) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 138549740404776) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 111057050353700) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1044953867785797644) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 138552693194787) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 14228504622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 15838576735) (lf 16980484331) (lf 16980484331)) (node (lf 3359035) (lf 15838576676) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 1044949469739221028) (lf 286739)) (node (lf 303139) (lf 1008885487810838544) (lf 303139) (lf 303139)) (node (lf 131405666967751) (lf 13825065012) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 6376095804) (lf 7449731119) (lf 7449731119))) (node (node (lf 92368171745412) (lf 3178869) (lf 15838576700) (lf 92368171745412)) (node (lf 33538124898341) (lf 16107044888) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098997070629994644) (lf 138554572243056) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986896951) (lf 74770817318920) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 92369915904040) (lf 972888576092618812) (lf 14161191059)) (node (lf 12282290327) (lf 131951865233436) (lf 12282290327) (lf 12282290327)) (node (lf 53332555800657) (lf 114355585286156) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105000128748) (lf 936830091722391564) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 116559775694892) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004421475300212774) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 9932865556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 114360350015526) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206735) (lf 14228570166) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488510992464) (lf 1062957271447494724) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 129755660517446) (lf 9887652990688889487364)) (node (lf 1933485) (lf 8043537106642709839900) (lf 1933485) (lf 1933485)) (node (lf 9076798002144061472918) (lf 9298167937122211463254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023657) (lf 882780298319003656) (lf 2023657) (lf 2023657))) (node (node (lf 10182836931262867980292) (lf 11543085091) (lf 7969939303522319876164) (lf 10182836931262867980292)) (node (lf 138001260109995) (lf 7084324435803647606824) (lf 138001260109995) (lf 138001260109995)) (node (lf 876579) (lf 882810540257738772) (lf 876579) (lf 876579)) (node (lf 2056439) (lf 972868784883023884) (lf 2056439) (lf 2056439))) (node (node (lf 87971467575444) (lf 13825761358) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027736550504854511682) (lf 8265006130714777223212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145129) (lf 1004421475568648234) (lf 16175145129) (lf 16175145129)) (node (lf 3440927) (lf 9002893894868871446548) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3277149) (lf 8560262118987189125158) (lf 1105927)) (node (lf 8486322024707362447522) (lf 864776894657298456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470404365078690807826) (lf 14228652096) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1990771) (lf 1004421477716131914) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 89620666875928) (lf 127557442535506) (lf 13892706443)) (node (lf 32439284441139) (lf 954858788983521308) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398212635) (lf 105012487749640) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 9127297032) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 864786790463569966) (lf 8560262143176444936274) (lf 5838921751)) (node (lf 68723570860077) (lf 105564391079976) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 1099000914557960212) (lf 1990819) (lf 1990819)) (node (lf 2105597) (lf 15838576652) (lf 2105597) (lf 2105597))) (node (node (lf 1319063) (lf 16912769148) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 9298140892434703007788) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 14966980688) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 11408850980) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541129293831) (lf 3342691) (lf 107764085456946) (lf 22541129293831)) (node (lf 58827831894059) (lf 11677319192) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 131955220676686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1099000918584492112) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 878296495806578716) (lf 1062947375842558002) (lf 87970662170760)) (node (lf 33538661720085) (lf 7600896313666168111132) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 14965571596) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 882780299929878536) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330573015638421454856) (lf 138549404860468) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1581247) (lf 1080980470076669992) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 122609640030244) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 81367887282196) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 1135024762163740739) (lf 4362346525) (lf 4362346525)) (node (lf 15906513093) (lf 131953073193006) (lf 15906513093) (lf 15906513093)) (node (lf 132507057823917) (lf 16376389748) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506491) (lf 891810587452260388) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1062968266563715108) (lf 1204357)) (node (lf 1368227) (lf 85771570872336) (lf 1368227) (lf 1368227)) (node (lf 8191291231262545068174) (lf 15033172020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 3342709) (lf 114362363281476) (lf 1812045835)) (node (lf 59927477723179) (lf 123159530176536) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106488855) (lf 8265105228598277226574) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 1044909887320064008) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 11274616867) (lf 1098992666072973372) (lf 14161240211)) (node (lf 1581239) (lf 8265069172313467502620) (lf 1581239) (lf 1581239)) (node (lf 106390194929471083827036192) (lf 118753631862796) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056879) (lf 91262015537164) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 1135001672419278892) (lf 178127595151426) (lf 178127595151426)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 7231925398996240449556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 129753513033766) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 117657408552976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085573265) (lf 105565599039546) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107241) (lf 1004413780866187334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 756694357259911184) (lf 13556744266) (lf 1171471)) (node (lf 11142112669538808283150) (lf 7084324429206577840156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 189122443157590) (lf 122609640030271) (lf 189122443157590) (lf 189122443157590)) (node (lf 2105589) (lf 1062924286098178056) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 116561320181804) (lf 9003056050843736145988) (lf 85771907383428)) (node (lf 1126004372998078634) (lf 7895981175048344272936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 11408850956) (lf 2023663) (lf 2023663))) (node (node (lf 10537353364) (lf 1736771) (lf 10537353364) (lf 10537353364)) (node (lf 98531217821735768159698950) (lf 14228488236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 14966734898) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 936830092528189460) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 107763548586026) (lf 9597689991)) (node (lf 1384489) (lf 1008892084880637976) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 131954281152576) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 1062972121162809418) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 100066497314840) (lf 129756868477016) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 9297942725255005323292) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 1004410478170505224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 114358336749576) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 13087653934) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 8855301938875533361192) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 1564708) (lf 7047258181) (lf 7047258181)) (node (lf 2105585) (lf 114354578489356) (lf 2105585) (lf 2105585))) (node (node (lf 1269911) (lf 981897979403911246) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 116559909912622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 14967046232) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408175) (lf 13153894436) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666230281) (lf 3506539) (lf 11946131506) (lf 22541666230281)) (node (lf 96218878664843) (lf 131948911951896) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319301) (lf 15034122336) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798452) (lf 1062972121699680338) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 936836693155233928) (lf 864780749122306076) (lf 9002902918560800620594) (lf 936836693155233928)) (node (lf 11363716799950764785684) (lf 105563585773596) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1567320846287716380) (lf 122606955347980) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329235005) (lf 7969930263337716285448) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 13087719478) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 129757338239012) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 1044916484390027284) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 1135026963804553306) (lf 6509830169) (lf 6509830169)) (node (lf 15839396042) (lf 9298167915131978907694) (lf 15839396042) (lf 15839396042)) (node (lf 16980484325) (lf 1004413779524010034) (lf 16980484325) (lf 16980484325)) (node (lf 3408193) (lf 108856349261860) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1062977062656868388) (lf 1204359)) (node (lf 55528894308389) (lf 9297861653864642740240) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 123159530176564) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 936856481008582724) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3219847) (lf 127556503011396) (lf 11476787339)) (node (lf 59926403915789) (lf 1135026961187029016) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748167) (lf 1008923978503028822) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 29138736029715) (lf 981877088682983464) (lf 1044953867785797692) (lf 29138736029715)) (node (lf 1531963) (lf 1080980469271363612) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 129757338238988) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007711) (lf 118753161674764) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 12886237248) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 7600896322462261133356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 1004400584847409194) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424537) (lf 9002812830075578630164) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 91265639612454) (lf 4630618117)) (node (lf 100616656707719) (lf 138548129792016) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948497) (lf 8855301948771138011194) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 1062972120894373958) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301723147) (lf 864780748316999696) (lf 115462680232016) (lf 5301723147)) (node (lf 131403384971431) (lf 8043555121041219354652) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564384981) (lf 122604673597448) (lf 14564384981) (lf 14564384981)) (node (lf 17248887001) (lf 747672308961034248) (lf 17248887001) (lf 17248887001))) (node (node (lf 116558702747780) (lf 981891932693938220) (lf 972886377337913414) (lf 116558702747780)) (node (lf 35738222026805) (lf 837761893560385576) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 1004417076045676564) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 13153894412) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 14631329882) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 138550008840236) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040960235) (lf 13154115652) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 9002983966861419020308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11409260586) (lf 11208351879)) (node (lf 57727112224777) (lf 11274616856) (lf 57727112224777) (lf 57727112224777)) (node (lf 133604958691475) (lf 1008922877649223744) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 1004418179583852624) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 1597464) (lf 16375513180) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 116558701953052) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855771) (lf 1004417075240370184) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 127552476479496) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945346069) (lf 1597492) (lf 48929945346069) (lf 48929945346069)) (node (lf 33538661785629) (lf 117659019165736) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693605) (lf 14965768228) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 972886377069330444) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237135) (lf 1135020366734786638) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 102266258800686) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 15570821224) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3309875) (lf 14093533220) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 13153894460) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 981890277923356696) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307415701) (lf 123159664394326) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 1099000919121363032) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 8560262125584258891826) (lf 5570207763)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 6375833612) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 8560262102494514708488) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644171) (lf 981884785264377910) (lf 3959644171) (lf 3959644171)) (node (lf 11806492703664705601568) (lf 9298167911833444024360) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 14966636582) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 97866467393556) (lf 3244301) (lf 3244301))) (node (node (lf 10805813393) (lf 1135030259721961539) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 12482723892) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368016167084) (lf 1099000916571226162) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522881) (lf 127550328635428) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 1098987168514752548) (lf 90119)) (node (lf 15101075617) (lf 864770297587499024) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 1008911876090232884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 114355585286204) (lf 7584210991) (lf 7584210991))) (node (node (lf 756683911430455428) (lf 3482023) (lf 14496235580) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 14362001432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098997070630109332) (lf 138553095848026) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041812513980628) (lf 747672307484426248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 774711497837576227) (lf 107758314094652) (lf 10134659219)) (node (lf 12282388647) (lf 117658213859356) (lf 12282388647) (lf 12282388647)) (node (lf 1827031) (lf 122608834625548) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 9003074032256896827400) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550643867) (lf 864793393975787578) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 837764092583641132) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 114359142055956) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3539279) (lf 11140562982) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 9664102416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1513271053890756686) (lf 1080987063388209204) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186217) (lf 107758515617860) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559941) (lf 3359103) (lf 118760544075846) (lf 15944059559941)) (node (lf 15839109290) (lf 92369446043676) (lf 15839109290) (lf 15839109290)) (node (lf 9076798002144061571270) (lf 1135030265627770976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896665) (lf 9127100424) (lf 16577896665) (lf 16577896665))) (node (node (lf 10182728842672787832836) (lf 819749701120606252) (lf 7453376426261984362564) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 774711498374479912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 12819005460) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 765703198936973324) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 1008911880586788928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 105564659515436) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 1004411579963850794) (lf 15638257833) (lf 15638257833)) (node (lf 3522845) (lf 1044916484390223892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 8560199068592405823526) (lf 13221568645)) (node (lf 127005338427527) (lf 9298167898639304491024) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618214931) (lf 138550948364346) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837136) (lf 945866978798223434) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11745239183) (lf 1008895936393117712) (lf 134154378182736) (lf 11745239183)) (node (lf 1071961176664227982) (lf 7084333436405832597532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 9127583752) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 93467615510536) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1135014320024813612) (lf 972891874896052304) (lf 5838675991)) (node (lf 33539064504349) (lf 7084387486198430908456) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 122605479362580) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 14496235532) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 16107044931) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 8855401020266358947884) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 13959299135) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 936839987327189028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 1044928579018129450) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 11543085080) (lf 127554691580040) (lf 127554691580040)) (node (lf 8043744303020015894674) (lf 117661569302606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 1044949469739343952) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512712200) (lf 138549404860440) (lf 972875381952970802) (lf 10035389081661512712200)) (node (lf 29140480991253) (lf 954863187030097948) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 1099000913752653832) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 972852292208787464) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054144109948558278664) (lf 123158389325876) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516155) (lf 963886879764824104) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 122609103093796) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 1062968266563715084) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1008923977362178134) (lf 1318945) (lf 1318945)) (node (lf 14027415749) (lf 117659421818926) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 15839518828) (lf 15906726061) (lf 15906726061)) (node (lf 3391803) (lf 16375513124) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 972892974139195428) (lf 77978150488493595035746308)) (node (lf 319523) (lf 6420169578360718196752) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 1736756) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 14966030396) (lf 16175194347) (lf 16175194347))) (node (node (lf 92368641532038) (lf 3228021) (lf 16375513148) (lf 92368641532038)) (node (lf 24741897609229) (lf 16912449560) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 963886882314960974) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 882780298318807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 1044946171204288572) (lf 12013723795)) (node (lf 16577388711) (lf 138548935098396) (lf 16577388711) (lf 16577388711)) (node (lf 53332555800609) (lf 122609505796108) (lf 53332555800609) (lf 53332555800609)) (node (lf 140754468897004) (lf 972858889278226444) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 963864884029063212) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 122606687322150) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 127553281785876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3162451) (lf 118758396592166) (lf 1089541)) (node (lf 30239321546759) (lf 8265006115321614434320) (lf 30239321546759) (lf 30239321546759)) (node (lf 16174948559) (lf 117659958689846) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323242064) (lf 1062972120760156228) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997286160605194) (lf 10939293720) (lf 134153707094086) (lf 9887652997286160605194)) (node (lf 1433647) (lf 8264898035527627112476) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 14965792804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023641) (lf 936823494652755976) (lf 2023641) (lf 2023641))) (node (node (lf 10182836931263069331460) (lf 11544059948) (lf 972885277826285636) (lf 10182836931263069331460)) (node (lf 138001260109979) (lf 94569274638376) (lf 138001260109979) (lf 138001260109979)) (node (lf 942115) (lf 882786897200971796) (lf 942115) (lf 942115)) (node (lf 2056431) (lf 91265639432204) (lf 2056431) (lf 2056431))) (node (node (lf 87971467575444) (lf 13826023502) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027664488512300269574) (lf 8855301941074556616748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080992019110461608) (lf 1062972119015325738) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473695) (lf 9002902902068126203924) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3293533) (lf 1044926379995136038) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 10469212184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12470512451469747699730) (lf 117660629778496) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679251) (lf 111057050501194) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 94568939094040) (lf 129756465823826) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 7895990175650529263644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626072694811) (lf 122604673794056) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 107761266884616) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 11677319203) (lf 1044953867785830488) (lf 12282159251)) (node (lf 68723570860061) (lf 7600923341861002149928) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 122606686879780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 16375513100) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 16912449603) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 9298167914032467279916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 14094426194) (lf 1941613) (lf 1941613)) (node (lf 3375405) (lf 936842186350477348) (lf 3375405) (lf 3375405)))) (node (node (node (lf 22541666164743) (lf 3178857) (lf 111062620389426) (lf 22541666164743)) (node (lf 90068884478223274941366282) (lf 1080959575597105176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 138552290541646) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329415221) (lf 1004421478253002834) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 936836693155233928) (lf 89620667072540) (lf 1098976173398392882) (lf 936836693155233928)) (node (lf 64325524299813) (lf 8264979100320919928860) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 122606686879756) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 891787499184635912) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330573015638421438472) (lf 138551552344116) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564859) (lf 1135023665605214248) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 122610042732580) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 882786895388770324) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 1008926176385433690) (lf 6509830173) (lf 6509830173)) (node (lf 129756332376260) (lf 138550143057966) (lf 129756332376260) (lf 129756332376260)) (node (lf 16980517101) (lf 122607492366386) (lf 16980517101) (lf 16980517101)) (node (lf 3522875) (lf 972875381952888868) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1098997064119549988) (lf 1335429)) (node (lf 1400995) (lf 954848892573417488) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 16107044916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 909834889686761540) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3252619) (lf 115461874925636) (lf 2885787659)) (node (lf 59926403964941) (lf 131955623329816) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 9298122896727891165262) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023639) (lf 1062924286097981448) (lf 2023639) (lf 2023639))) (node (node (lf 14161436819) (lf 11275624488) (lf 972892974139195452) (lf 14161436819)) (node (lf 1499305) (lf 963886878959517724) (lf 1499305) (lf 1499305)) (node (lf 123709622460577) (lf 122610042732556) (lf 123709622460577) (lf 123709622460577)) (node (lf 1056863) (lf 294924) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069837) (lf 1080971125435793466) (lf 51129237069837) (lf 51129237069837)) (node (lf 178125514752004) (lf 100067101294636) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129454243881) (lf 12819185706) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 7305712375291212873748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 134151559610406) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 119856431841296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178595473) (lf 7600923351756606799930) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 936857586962661446) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140973575) (lf 774708755769425936) (lf 127556905664586) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 94568469331996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549291054346977304) (lf 122610042732607) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16443580633) (lf 1098953083654012936) (lf 16443580633) (lf 16443580633))) (node (node (lf 116558702747794) (lf 963864889196724268) (lf 9003074065242245660740) (lf 116558702747794)) (node (lf 1126004372998078618) (lf 8264916056523206393896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 93462515236876) (lf 2023647) (lf 2023647))) (node (node (lf 10738704532) (lf 1736899) (lf 10738704532) (lf 10738704532)) (node (lf 127008023109831) (lf 117659287601196) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960523) (lf 1564732) (lf 7449960523) (lf 7449960523)) (node (lf 3195173) (lf 7969939277134040809492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 108863060230186) (lf 10134560903)) (node (lf 22542605918217) (lf 1134992876326060056) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211795902611) (lf 138551351017536) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 1099000918181838922) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 102265520603160) (lf 134154915053656) (lf 1187857)) (node (lf 837769598262853778) (lf 837755296490618908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 909801897895477256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 115457848393736) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 9298023796645367906344) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258149) (lf 1826852) (lf 7047258149) (lf 7047258149)) (node (lf 2105569) (lf 115454224334860) (lf 2105569) (lf 2105569))) (node (node (lf 1269903) (lf 1008919577168183374) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 1008901980485484590) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 1564764) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440943) (lf 13288128548) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 127555295051826) (lf 79790579942186610048679940)) (node (lf 129204361732267) (lf 12214255640) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 16107864176) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675407238955302964) (lf 1099000918718709842) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 114359947894920) (lf 13087506460) (lf 7969903264829696196658) (lf 114359947894920)) (node (lf 11363716799950764670996) (lf 7600923335263932383260) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1567320846489067548) (lf 1564684) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68726792364093) (lf 8560226073697495678984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 927841589735833654) (lf 6107144219) (lf 6107144219)) (node (lf 1441187619047702560) (lf 8265123222106065813544) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7986815079) (lf 134155384815652) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 91269397528596) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 1135026965952036954) (lf 4362346513) (lf 4362346513)) (node (lf 15839346884) (lf 12214255668) (lf 15839346884) (lf 15839346884)) (node (lf 139104127590573) (lf 1004418177570586674) (lf 139104127590573) (lf 139104127590573)) (node (lf 3440961) (lf 114354578489380) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1099005860212703268) (lf 1335431)) (node (lf 29140078338053) (lf 92368640737296) (lf 29140078338053) (lf 29140078338053)) (node (lf 62128917192783) (lf 131955623329844) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 945863680263340100) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3375485) (lf 129755526299716) (lf 11476885643)) (node (lf 59927477723149) (lf 1135030259721961496) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441748119) (lf 1135024768069632086) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 1008898686447255592) (lf 1062968266563715132) (lf 29139004465171)) (node (lf 33539064487979) (lf 1135023664799907868) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564843680) (lf 122605478903828) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 909407) (lf 6174310412) (lf 909407) (lf 909407))) (node (node (lf 51129237020685) (lf 12885450816) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369674949) (lf 954865387127128108) (lf 15369674949) (lf 15369674949)) (node (lf 1621353597059760168) (lf 882810541734133802) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490073) (lf 882786895388966932) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 1044926379994873894) (lf 2483200005)) (node (lf 127005875314855) (lf 8265105194513416765456) (lf 127005875314855) (lf 127005875314855)) (node (lf 132506252353681) (lf 9298023806540972556346) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347153) (lf 1099000917913403462) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5301723143) (lf 10939924496) (lf 118761215164496) (lf 5301723143)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101272279) (lf 1004393985495842824) (lf 15101272279) (lf 15101272279)) (node (lf 2105577) (lf 7674593206973476683784) (lf 2105577) (lf 2105577))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 972888576361168970) (lf 1237015)) (node (lf 35738222026797) (lf 11274715176) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 13288128524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 15033720928) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 963886880033259564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846266603) (lf 14966882372) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 127554758180906) (lf 13355835527)) (node (lf 11342766217) (lf 116559507161112) (lf 11342766217) (lf 11342766217)) (node (lf 133605361377491) (lf 1135023667215827008) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 972891875097378896) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 119857706909720) (lf 129757942218856) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 981870486713958428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868874) (lf 1004418174752014344) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 129751499767816) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945346057) (lf 14228676660) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723570810925) (lf 119858042454056) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 107758515421220) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 972891874627551244) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564823) (lf 1135020368882270286) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 105564793733166) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091627) (lf 15571083368) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 14496235556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740061028098951421958) (lf 3285391) (lf 13288128572) (lf 9740061028098951421958)) (node (lf 129204361715851) (lf 1008911876090232856) (lf 129204361715851) (lf 129204361715851)) (node (lf 134704738771093) (lf 131955757547606) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549861) (lf 129749620613212) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570224147) (lf 1008895937198424092) (lf 9002983983354093436978) (lf 5570224147)) (node (lf 65424633159703) (lf 8855301932278463594524) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 107764957872140) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 8707836055084459556872) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127819) (lf 1008906383028650038) (lf 6107127819) (lf 6107127819)) (node (lf 1441222253865320480) (lf 9298239969427482083368) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 9932603412) (lf 3293453) (lf 3293453))) (node (node (lf 12953329821) (lf 1135030264486920288) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139599) (lf 116560715268148) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 122608700391484) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 1044942872669356068) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c28f528b871a4a2a232c39108c9494e10b9252a54307fc91851b38a0e46ca8f7c21923dd0c3610a830ca53f1854324529d82d24a6e42c879d91321e7294ccfe70de23f8209dc10d02754a5e16080cf018e021a3d5c7ab03911f8e44c87e2a343468416752958c2a190a949c67307364a464048892a51f07fc1c0528d8f2a224a945c0650b220f12944c0cf019600b21cdc38307354a1e2a08021049d4a1627d874b0a214a0e7c69089033a3d22234c39108d14a061b980c7027949fe0f78861034e1e9e3ff87a690db07ec436527d8db60cd228ac4fb0a290e8e02383a2a4f71844307854ea4f301640228086a4ef1c943968704a4eb0e0c020812b247a0e6a234c66908d149ce3a785f10e0d11a608b846890db13ec3a5851123fe0df219bc36f066d1f362da80970a6209bc43687f10f9949c6086846aa4df00640108086a4db016412844658a0a141c232526b8b1e162c39f42cf84260b3a934c29f1e2d499e1c8810d08d1499636d8336a3eb1d3c8fa5263872211a2930c57900a2167c03e925f90e61dde4298776a4bb0e342c283c0a34b08542c3824c8fa746943e9525b81720ae292cc1fd24a90ce61b78338a4af0dbc36d8338a4ab061c0d952538b9a0284143525183fa03ca163c373058d493e2aa859ea49b0b0c925c61d0c32153a25cc49109710e5e1c18396a493084404b82708f8f0a5c3e352478aaa0e6a922d19f0ef5490e3a086faa48300f41ce523f8422026c138439d8ab60e723e3c55b0b6a0e0c1088097007a09c43e3839c9013214c404479590a61e5291ec80b0f2f1fc43cb523b8a7a14fc37351798b2245e23e4c5650b0e48323c4c7530e15052621281f90e8e13ec303836b01720c7442a885b1152221c3d487d3114e1e2444292350572038c072862f0c6209a42bd804f012e00c42da855104e21f2c3e48853112e1db443387c3001e14c411b81490d1a072439081710d8e0ce291cc75f246f081c1c052358c0e0dac05c82b6910722844518882a467031c07952318ea60e02917c6070baa18ba1bdc74506f548b627d8747084a144a915c2030701466e2ac919aa453467c3da5227a41a1d3439f45218ebe1482912c6ad0d7e1cfa3edc09b04dd03de44d87da81e303dc0e780f0a4473e040b090988a43140c1038520a44303240775137a44215842ae9136a44340042ac9002a43f3f5412b9028a43b045c236430386d20c0a90dc773100547ee1b291fa873300dc1cc5219860e45e290bc7f3242b22a43e9521383a20784077521190ae483e45187a2a41b1b5c36a854ea4173f6c81682571da9093e10a824ea2f308548bc52098db21c2a903c6070c61105e28480d3082d481636e845909c5480e06380f0a40313ec0fd91fb0a2647fe3fd885d90be21728fec36923f707ec1bf51f98da6060419351f786de1b8c8fac60f0e7d1476281851ca3e714141b786e50e7d47c63408708a3df19a408b82da836f031c10180ec836b06d40e581b6a39b14c48e685daa3db0bac07d812ca3d7155c11351e98afe014c1d951e7844a479603d91e38f6e1dce44e8772a3c3185432351df85de0a6c11451dd8db61cfa8edc74f0e09476643c87b8906f1b643824799906e22a43cc51d784ba08928eac6f10bb5474e3b18800a3a314e429983c0a39f14c48e6c8771136218a8e5c6f10ce94726106803b053a08a28e3c629238b16cc2eb51c38732176c4028879912e21e23e3d1c30f8d1dae3b588910ce9205640a91c3913620028e0c01b002602228dfc81511361ed28dec55f00820e728ddc63b0c6a1cfa8dcc6670dca0b728dbc0fd025946d62b082f3045146ce3518157095546c609687938f7621fc3c946b18392210c45187aa8d4b1a94358873ea35f11fc04846bd885e1aae3098646827b185416341378db2138a048c13d002a04da047c0910022023a2eec5030a41176635586bd0e7d0c362c38261061a018412845258bba14942ec464b821204d2322c6450e4e192a8d6c5b30bb546ae3718334a353149c2ce41098212041c0f251a18fb6226c44647c1a3421f0220bc61f082d0b161b982c48e1f142430f841a8e1b1c34391870ea2d308648b451a78a12105a409c853102546964548880901b226c40a47638ec620328d1c80d2343226c437519f91361f1a8cec80f102d466e37985da90671dac41948718af20ec23b2c76510e146662cf85290ce1203e3b2880ea32f206444b8830a32b1dbc3e55193902a226c43b481d8e8218c2160c37305811dbe3b7881ca32311f48c6518f91361f028c6c38b0745462e2bd859ea3130434239813aa30f039c8c2c85b2307221c3c4518182a20554016415382a6053c016438186da0e028bfc6d90312138a8bec0b901c945ee32385650c9145e60328250a2ef141421783d7082d45d60ff8380913f1f94454889e86fb0d941be517382160b6a8b8c083010a00b28b7c2971f9945b614e8f4ea2d745ac1a88b9f867a2e7a8b5cbab18730d1461c51698216197c16d5167839a07540d951658aa619c28acc187030a45628b1c215004215041295161839e075c0d94225841a08928afc2150a7e0b4c129515d8e561c8c0c38336a2b73f4c174906aa2b3042c016854b05b9455e846862921153c2602e806103c93a0e8ab8e83006200d47844e83a2ae3a6c01d8e82a2af00cc01c803f1d09455614a829b1f99) (ReplayFast.packedGroup 6 0x1d1c934922ca6530f1c20252ff8e924bfa993c75125894c9616082c70c320a1a991c56300860e5411393218f7e202a98fd1850a294c7690a8782a6370214078531986fa4c5e3cf816ca62b0304203521189de4842989c6e509cd4c460b981a6a42307bc21280a9245a484442d81c12306038a987c5ed0a9d126e0a6849a8d1f17cc322460b8d9a05d41b384ef0e8607bc27d885510ae1f94907887506520c9c0d381a90dfa1bec8be80970b6a194407d85d710ee467c07b87b304de0b3c347860b10cd4c3621292cca6171d6c96252cb8c0a4b2a984c37d25ae038a983c6df03160b5419d53058c0e4bfa981c0c7260309cc16252ffa5b64bf6445862e914b064c27247a78f4e229297dc1810da60ca297cc0c724a14bde02c824ea5eb0f5c27052f3a4d2144a978c14702d94bbe100851ea5db062427252eb8c0a1012974c1d701dd135e0bb84ed0d96135a973c3d709c94b962ae829d23924b8e8ec85daa42307bc90852e187b6028a960c3d7082d22a636688a90c0e09ac44092150fca4b0415b52df87ae4b760c986e509c918ce39a84ac8c5b18cc38a862ca5b707b496cc74906f94b5e3c587faa5ab031c16252d38e960df2968c19f1f1d4846916921103514b3e06392b6a59b1d2c1be91ff0a254b2e05d8404a59321fc31852c78db21392445c7fd11154b16102843b0a3d1e6e907879aa5874aec28a479f8f3e1fea960c1c106514afe917808aa57b144c95dc85d11114ae64108782a56f185416252b58c3e0b12959c60d05714ac621d85dca55f20cc40352ad8d961352955c51124d31bf492dc87510ad49368c280e4a48f096c7f1522f80aa015c0f252018eda1ec28c3c425230e48b2434c1c910d147f6071862f0f1b1e3444551f58c2610628f8c55f252547b605d80e4a3d73f542af8fe6a3ab1d0c2778510a397185416147ef8fde21828e1c269065146d608b866905b9466676f855b1d9d45f637d85590df905261b781488f9b08443e651598706470a456c553233122ae1b9924c91531d0491748a78ab2472a451c55923a922861b29200913b08648ac489b806e491a44cc6d723e9225e14d926891230dac92d47c9842a1f221bdc36506f50e761c1839c87330e0c1cc47db8b721f6a438c38510e1221e01f91b4910b08348f5485f8e9647f2429c04123d921163a691f086ff0d941bf42b786d60ada138c21104e109be108826e87ab0e1c1ea47ff83ee45f2289c4fb0a250eb61c283ac87670e141d9430586d20c1211bc20f046d08d6107823485730dac15c42b586d60ad21e8c38707a10c061b48300864b0d9c1924227841a089a111c20d044508a6106822885a3084c168437986ca0de21bbc36506ed0e561c18394889f0e2422743af870a0eba1d8c38507610ed61c283b488970e24225444d87121132269c4fd09a5135e27e84d6880b140420244d189fa13423d6c7ff0f591ff63ff87fc8fdf1ffc3f7478d8ffe1e320e4c85f03911e9642f87a4904b217c41247f190be21123c5c85f0f151e7e42f879e801f1fc400747bf8fe21efa3c0c7f10f011de63f887788edb214c3b6484f90a6213a3bfc8530efd20d6429883490ff221c4424823910e208a3ecc8870fb11f4644387d08fc322643f04839913220e243ac8a31141210e45188428fcf228c3f347df91461f7a433c8a910cd1dc64548770908322a44204821915220823f2c8a90fc921ae43f8890909b21fc426483f90fe20fa425c897109520b644b882c9033225c40c477d912e1df241ec89d107920ae44e882a8f67226c3d9476191361d82417c89b105d1c86456872090d322ac3904867914e1c822ddc8750b7514c6434853090cb219c298486390ca14c23d9c8630a611ec6435853083931ec40e447af8f5e07223d6c7b303911ea63d681c88ee31ea40e4400f8ee2003a3b6c76d001d1da63b4800e8ecf1d9c00747618ec2003a3d1c1ef09f6144c42b88a30f4605d40d388a10d9a1bec42a88a90fca0bac19352a987ca4a9e20483f8a3bf08342ac91de864f0d9c193432986ce0ca226ac4fd09a9126627f8498893713fc24d44038a02100a203c501080d0f3e1c383ce87a70e1c1e943cd870e0f32228c38908a1144627d8510a50b07ec942527d86de49f21d1c38b074504de2828136a4db0854936526586de4992938c39124e148662c89218a45b07e491651fb8e9647ea91fc5b9247d48ce1019232a43b19a490e51bd870646f28e4c55d23914a96100851ca3a3016c8e851b9843246e28fcc36723f147a61c291e8a40b1414902413d86e604f2951c569232146ae1b791aa85870dcc16142c986e60b2220dc50908350a0610b8280850b085c1424283842e0a0a26fc50509bd0f961c783e4a2e708648b944158a121052209c50908251066284841886230dc4188433b86de0cea19ac36f06690cce1b7833284a30854128424d842a0932129c21504a50a1e10b828685af086416b42db84320b6a236c39108d9119e1c884668497085412543c3871a0f0a257c507095d12b628384ac8957141c255517586de45d216fc21905bd0b6610c82d885bb086416e4289842e0a221e2c38d07890f061c683c0877b0e341de43bf871a0efa235c39108d5129e28384a68953141c25451778c2645da273c50509cd138e28284e289c3141427044e58a0a139228dc5030a35146628185188a3f)) (q (ReplayFast.packedGroup 6 0x7223c9c0fb05ce1e4aa5cc37106e652de2c8806504a552d629e801b04a552ce2ae822923b246b2a03c099280e02c2a58d38d034d529604c94a4a95f15e41d654ad8c52175aa55c49d2953016c1e154a7813202c2a52c7bd0efe02c2a51c76b0f7552861b78371293f045c33482dea5470124951549da91602b2a4dc36f06e64d0aa4cc12b251a19caa4bc43d01e5525632f82d8a9270d046005491a6ee02c2a47c097016152360118138a9171df43dc5489809251baa43d46b044d5216404839a95af2b6456b834315c51e4e09587931109520e2bc80510765520601f812b0f26089aa3fc579249d51f624e9266a8f71274a3cc585078551de32b8105089d51d6022847928e7043409c54718ade11ec1d1546f8ade4b32a36c22928d719cca34c86b0f75519e240946580924632a31c56f074551863288672a8bf15a41d152718cba49c2a2ec37106da0c6aa2dc37106e6016412554598c0e18ba8fac43723e9515e1b386cd10cd51560e781d70359514ea298c0306862ff2a29c34906aa30d2a28c749261307dc984544fa89e5144635842314715146212841f1461513e51d8c6d08423222a26cadb18320d3c5fe532180860e549908224a89314fc1e09448a897085c10a82c2a893118c25754478eaa16b432146638cce198a37ec6cd0df91a1633e86852495511616282c704ee08ec2a7443f840a10fc3ad85dca6e303049b854438e4a1cd432153c989d21b2c3a181ef26a60d849e4544183fa06caa1fc07d287b478c113543ba4360e5aa1cc1930dca138aa1bc0c3018a00b2a1ac757254950ce96b837ea86312f49d3542f82ea1b34193542d8d420c42a15c74309d2144aa14c827284f1ff48fd54258eae14729c5c1f908424e2aa11c691029a0c129a4c36304d64d22a10c7e30fd1507e2778b6ea83b158c1cd46ffa4b61bfaa0dc41f1619506621883c09e1f3d2c14e8fe2979b06840d18f0e957b2af45e684eb15852af627484ef1579505e7ef90d5053a3d1aa0ac5d50dfd504e0ab84aea65b07d49964a5789d2295aa08c6cb25e545b67f3916d21c5060e29e8286822b060c0d64111822a04440f2540f808e0232a06c453094d502e0d99255030a0a1aa04c01300360232a03c4ed07a550160f9837b86aa0deaa01c36f030e0792a00c18706714ffe0c483dd09c94ff61d083f8a2f71c8c36f86e322f6153a9fdd32b27a200b29cbc2850c2e4e5a9fcc61f01a61062948c55f07364a4433853f7851e3552970c0cd25c14fd67e98f3b051e414a9dfc14d277d4bee19f826b25f54fce19492d38fce1fd23e8d3a107351f3e2e182848e2b07ec96942a184d60cfc15087cf0fa248543fc82b70e2a0df29f8c5fb05594fbe0c39264a7db080492a53eb83ee48d43a492150fe60dfa452d3b90326229419c488190ce22029f4c0bb03d610849f3d35327cb461407153878e8e07e49c3537da6fa038a9f1c45309551ea63d4879d02c94f569ea818d05ad4f860278236a783187c9e053df8582077418853d5a3de4f5416c53dd837e0ca29edc12303d2069a9ecc6cb0df94f5e1748ee0a7ab199c27153d3808a0222411c82310b54f460c18131035d47e616691f8a79f0b3419353cd82160b5a9e5c15709594f2692d86faa5e71d0c97953bda77a114c39684e2a78f0e441c784e0a78b1cbc16353c3859a41aa9e0c0d3058d4eb61359235275a0ca29dfc69106054ef622984e109560f7c8c053bb882e494c95a53b987be064427253b7808a02249dac01d02694ec61eb93b08f371e6c0d253b38f5a209a95cd2b901c94ec6391872709ca4ebe0eb91a68f4f1e9c0d453ad8fce1f529d5c79d0f511e8e27787a2a753075c27248638eca218a9d3c45323654e962c8806507854e8e13992b581a64ad2988c781101509c6138804f0eda1f2a08fc11f26214e862cf939f8eca200a98bd31706fd4e76022922f00594afe02292bea737496c288503d9dd240f412b8ffaa7331e743fb837ea72f17348d352cd8902463277bc1fb25993afe0858138914b0a1414085cd114920e625981470a2a126441c88589d5f3bdc75782591d7d4e563af82070a3d4e4e96b91faa72301d4072538f86fa06a49c6c7a50ff54e2e05d80e2a7134c841cd53878c0a02ec8fe534f8ea24bba99dc61326754d369a782730702072c0e7934ca70b1d749155383830606148b8534782ea4d1a9c0c183030a00b29a3c34f268d48c61019230a6ff06240d9537da3061eba440c8810c5d4dee0c39256a537145494d816ea6cf181c05c885510b648548c1887f246a4d9c07153798bb64dde3c0887ca6eb09ac82953738d361cfa9b8c60d0809198e331873ea6df07fc9b6c75d07014dae30682b6a6d307fc92a5367852e18ba9b2c59f26c71d943db53618ff6217428a535f80b602229aec5cb05114d6e3718338a6b302e430391fca6af0d6c1bd460b869e182a9aac0b901c54d4e27793518e86144a9a7c2730e461c9c19c81d72601481e42d887f2306215490a80b90c0e481c448825b01c94d36980934b8e5e0ce29a4c175268f1b3419453458eb6147a9a1c5c305054d062b7918ca67f1d6c977533d8e8a4ce299dc75d0c914ce61be86fd266f21d43fa533584d60ca2999d17707ae034406684e108b600b2998c6d925cf062497352c3a58618ba997c5cf07ed4cb628a929b02d94cae09981aea4d3) (q (ReplayFast.packedGroup 6 0x1d942cc4b218cbe2b7e08582dc8fbf11e42408ddf03a6076c28287df1ac235cc6b68d670aaa00f41cd84c70132202c4038781109a06cc6ae81a3016213d41af8ade8fbf377c240847908fe360439887290a06074c0ed850503661f7c7108e1b1c5237fc26381a316421a0456f8b2307020d54a0d47df8076155c1cd82f58076155c400880b101a20bc3c087bf28d6089412a825904ba37bc04c80b1015a035c3ef8e0f1c12131c17a4def9c0a0b846f742f58cda493c17a8def9b0e37d4658c30722d10bd69278099079e02c41e980ad0a56035c0f580bb08a203fc08182f50fbf068c67192791b1d0bd627c8cb105ea1f7c3d54d818076155c2838509053237fc7078e0b1c123814263839b1002463c406882f199a493c293852b1bde114422591690012124417c8e0125163aa46c055558ac651aaaa9c297291e4c441ce555198fa107c63f43b180a615fc1d84a9b8c9e2a6c8db554f898e2c22589c5050a120ff42638b128ed320cc3b447678ece2064a78554d88e65462aa5c14703ea12cc3a1929d0a21119e2338465002a14dc8c6554988ea546aaa3c56f08f65192aa2c5070a12544aaa1c76b100d55060e981db0a0a04640cf81af098e2c62a9fc7290e6e1b12a9ec4772a3154ee23783a299e30a5c67854b9a972202a653c5030a0a2c7c65284eb194d54e628285092a6f02842e683e4aa6b197c16e4a978c82295a548c5030a0e130a05fc5030a122a54548841f152d02f605e80bf0ec154ce99b86f89527140c2828a92aa63141c2829516a51b141c2828509077a0efc29e801b07c92a7e024847d02712a76340809095374a3433a4a5394a62a7c54d84ef15392a7e27584ed153d2a4e5498a9509d629429b5c0c126d554bea8b848aaa5b17bc220483d907a200aa95c7490c0a07dc2119529a5920dfa95dd2bb0c61549e3be8766aa4b140c2838c7ca5934b243fc5523a66e1bea8f1d1e30101548602c808caa3f0434236551d860e0c6aa42d48510e5546628385052a31546e32e8464aa330434233551787224872a8ac2f3044d544e02d83beaa231d44952550f89d22c62a86c6e503260ce299cc7450d964ce2a85c439267d506e27484e315f5295ea0d8b0294a7294c52b8a54aa1311d41d151dd8e9e47729cfd39f0b394ba60e592e8a58b1d5c96255078aa619caa82c31d050d540e2c394e69d53096411b4e9f853a221a74dce9f05d20bac74d4e9f9d3e0bcc75455018a561142a7cc29929f15366a6c881aa9ff1bc433854ad889e00241d951cfa39e52b2a7ec2ef053208a2a7dc6d909bd53e6176819d236208a2696c5511a5a53de9b1822488570fec21554f5813202b2a79c697098553c604c94e8a9df15e402883b0a9d316cc1e852498b6a0a5c92454e7860e0942a70c6db0e0d533e2bd93e0a9870c1c16d54b98f2e04aaa5ac6a3282551ae02182289d1f00ec01a8e8ea8b709e40c78332a83b4abc1cd5407808650729c7d3570ee21fca9c4c1ed271d493e082865708a1458e2b586869cb3058403e4e41a71208a271bc5b50bb538961a18b889c23493c4398809072937161ad8ba49b83173c1524db790160e6a6d5c4c708a11f76a4287dc9b4b0dbc1b894949b3f193ca354d7b86de0dc49e64d39853a0892678c5b51145333604c84c707a533066608db3299e35ea2ebd1d90bad33066bd94b9199a33046e04ccda9ce35546bd825504ba53ca660d4e7198252d4a778d550aae08943da87bd0f721edc406877f10f21d946968cc1296a3334a778d5529ce155c67b8dc907ce37146788dd69a5b15e467fc6290b3933c68d685b3280d33066f18cf703c233341f683eb296a53bc6aa94e70aae35eca5c837106e6458c10a81d91982516c02c804704aa094c112853d0f6a1ef4406877f19e2028c0168d97012e523c67f8e371c8234e42dc810d07a639641e84cff812e35eca5c8dc129e23712678d4b529de0dbc1b98289012602c46eb81a31b6d330666683ed296a53bc6aa94e70aae0dbc1b98cc504ba530c11287bd0efe532c0568cc101265382660d4b529de3554a7385571af652e46788da5198236ac028825d01be479a666d4b529de3554a7385571af652e4666825d044a1ef43db88090eca53a47088cd18af2167a666d4ef1aaa539c2ab8d7b19a20894114825505c2516c6664cd1a9de3554a7385570f7a20241cd87bd0efe35ec67f8cd11b3e016405680b101ae38940cf93d31a5953cea2d8cc4a9e316e41fe83d0a96b52d46aa54ef9aaa00ec67b54eda93a0892a75c09907a153a66aa80350735539ea738ddca33b46741e847cb8f961dfca4754e79af60dc41b98261234952d66bd828b296a365c1478cf6a9cb197493154c98de2456270bc36f06e6538a6cfc0970132367ca648e16a43700dc1cd921b00f5538e15682a329c3170c14454df90061d9492754b586de0dc41b98283296a0a02a6dc77729b55376403865110d619caa68c04329a2089aa6dc05100f953664358670a9af004400e8138a9ab15e43e854d384aa5172a68c7b70eca51faa67c36f06e20dcca66c2d905ae14fc00e8252a997025c05654c986de0dcca63c5cd01420a22a62c8630b3d398e2dc83d09cb30ff473184c71cb134e6731819f1a71530e06f8dc8a983154c1759460902320cc40854bf8aae4d9444254bd8ac20ba411351e3a3c60892a5dc5010182) (ReplayFast.packedGroup 6 0x1cdc2ca86c4999f370c28385090779332612c825d197d32ee12e8cc89967013ca1f43c9898e0f22657c4792a312f2e02c940e978f0c1c16c4bc180860e6a591ccf52a72342a431c1f9230d1f1e0b4859b8f3e0df2287ce55098e39d2233c8630b3501360268d56888b068c058404d809a377c5e08caf088a352c28785070a1215ec2bc84668a1f54e464f803b0aae1f1c672850f04ba14b43de8777101201ec1cc80df1c5e0f9c73547c78a12155ca9c8c9f0076140c3e382250f7a1edc3bf88090eca532c1cd859d01ae38bc31183e716451f1e12c87df1b2511166948caf0b6a0134a9c8bc1193e00ec6ef85570e761ca432182a7088a3744a9e95191b7e11e46ed94c91bd911161068557007611149468dc2888b0e242da8579088a37341f38dbf1bb645641cd86f110021f1c6f687b3063a2c8432b8db4888b0e2428385050c52473c5e38445179532be02695391b35327e14e828f1b5d2f06026953917820a3c6cd4bc18076377c2ab8c9f10160e6c5e04c9f8a0a013428485c107ca008c049801300761e040588195026a34a25e0c04d07d636fa591d44f1cd52796085813490ef4d9411243b187fa0ec240acb2310051b4643b880d29e118262bd804f04b608d2296c55723ad143e283850900a2013c233ce3d2516364a223c5c3050d066e1c4889a81bb07ec3a5837f23fe4a12026cddf009a03746a38d37033635346a38d310aa600f41cd8801101a026423383d30a56111c2828443091631ca223c553007a0e6c403886b0a0e141469f8391243a111c69544678aa600f41cd880710d6141c28284c71a7e0e4490e8d2b0ca2111e33982e91a3d066e6a68ddf0e521cdc362855301fe34fc263864f0336119c6998579088d119e2838509077a15cc223c00d07da16cc6a5419b83c6074c2828d3d079234ccaa2819b19750f26282850907fa31a207fc5070a0a11bc23340dd809a03fc06e419b81de037c51b40ff8e52140c28387370d8a11f426140dd9bb601346ef89e52a9a36fc1c18555007a037407f8e491cae193c1cd880103361ecc1068d668337141c284857b0af2361c9458e3481ff377c2aa80ff007a33340a5c815073503feaa68dd081bb376c02689e51b7e00f46ef85550706553429380dd0736200440588070f0221ac42680ff19be551471c814b00a61f7c6c5414baa9a551471c87631c92026473b852d0a561d8443880f90792327a07fd54d007a15541cd88030eca328c6b640dd8a56376c0268dbf007a377c2aa84f907362004405882f0f02052c6598e571782336422384510016002407f81030a1e182436880dd0336036490d825d1acd066e9d9840481bb00f40cd80dd01551b4620e83f08a1f14142848c68888f00f42aa839b10061d9440087630a4e141c284844729de38d49458d8704b6167a223c6d1007a15541cd8801101614b41c18caf2a4a111c28785070a12111c667800f1c6a013c9458d86995f00f42aa839b100e21ac29584e90ce12f06026814b1cae376c4f28dbf007a377c2aa839b100220bc3b1852d0a560e0c5e086d12a8a38d46578ce7088e333c287c0bd012e18241fb83f10b9e10742874ce78a56149ca564ccf888e0ea43b04cafaa8a38d41d887df1b0d2f0601e85550736201c426886b10161e04400882f0a0a1424228800b01f22f04634414b9bb601346df803d1bbe15541cd8801105e14ac29381d303b6131c22880f9029635dc6578ce7008a06cc09a4caf90061d94651414b8a56376c4f28dbf007a377c2aa839b100220bc263845101f2203404c83cf10061d94403884d10d6202c3c085270296327c33886f5199e328e2aa825d0b3d327e04c8bc1896201a402286710dde04d40ca80ab09e62c6621080bb03f24c7c072414b8a56376c4f28dbf007a377c2aa839b100220bc26384510206112c0a580f9101a02641e78807109a21ac4058781096213e458c80450ce21bbc09a8195015613cc21080bb03f2145442a8caf0ee12c666ed8dbf007a377c2aa839b098e02644018765100e21ac40587810a06141465e8c830a56149c338859f09de2a2403a80aa801b131c1c38ccd10361dbc41987b1001a11423b4c3871bde04143b449e5809a54fa265c4cd099621a2413c48302711f7e02287ad84be5482264c5070a0a547a201c04905eb15b48c6404d8fbe377c6948ca508061324714803d0aaa546c04c81d303b614141cd8801009a306c6b981b31c1e0bd41ae8b18809b1eb4a8d8e73070e01342838c70809b111c3b0804d1c7612445488e78809b01342838509077d1eb61068d728993100ca8d84c9098e37422ddc5c30bf91326a8d8dd103a6076c28284c9036637fc0d18b188993141420181d303b6155401e839b1002203466684c903662c62264c4030b6e140c2828ca107e210741fb85cf2a3606540d1819b178213bc65385ef1aba328c6c0874709624b0a201d51b1c92394470d8555007a0e6c400882f265e39542b583f10806493c6fa865f0d0e38040d18e048807107472a803d0aaa0e6c40084030991143e20288250b7513262818c748807546c7248e5109920e24659850709f2142427484eb1c02327c4f28c93088e02f435d8e4d0926124428787ad104e100a700c1d303b617ec0d98e051ace0a6455d4ca58ade51925e0c5030a0a32845e084ef0bf632923efc7df1a5137be263924e9647)))) (q (q (ReplayFast.packedGroup 6 0x4c823c9c03f0f254e1e2aa94d0a6fb1d04a0a535788464e1a452c6e511494c163a4930491530d3445447a386921e8a9a9c55b072938a62c08e289b1f044c6c74cb783f232da64dc56319352186275886099eb155c67a4d39807634e2700c2eb1c0147761b791dc9d3f083474f532f807a0e6a98fc55b2359471e2a891c6a61b0daca5d529383ee4d52908c36324214a160fc930c9ae71a8c6b9452d806a14b293cc25b299d49d62b795089d1f010c7475271869e50ba934c47328f9493e0f69356a48308049bf521d83de4d4a3edc3832481084610887da910f08344434ce3885a338a90bc47924e147d62609434a2ff03248fa4d918a0a45fa006c00d1b21475e0e581d701e5473e2aa8398a36315e41d951a18abe0e6a8c3c045027143d6022946e9f7f1a8c9e54faf8b02160c39f4f9789de49a2754cc83146e10846344e798312138a739c2010a3539ae02380889ca31b747284e5780c60efa72ac1d5039a06ba728c18908be138a720c01d02a2512271dc5c507c938a62de85650a9d383e2c483c09c17017c0f24e09a17e3b6406f8f469c0b0ddc90b88909bab07f406281e49b7f03ec3c84db19b620ba41738fae9b633e5c17990f49b5736ac88082f31f3536ae17482e71f7d331666082571989363e0ed81d91b17198c16e4d898a1203240f24d8783e605a26bcc215071a16449064d73a826055c23884ac940b07b40fb81f3140934b62638def09ea342e425883094f72be4602812314f533be30b854e99c70f5c665d3b10a3e072c0e784e5197f1cbc8d34cb7817210949f2922c91431d2c4504cb58baa1d043174c9d8176108c3028406840f081c3af851c9937010c7204b138e4e1cbc3824a9b8e9a1b1254bc4310192236610180f290c305dc430489b83de069a430c1ef03511ac60f181d3292d13e6a13886089a700fc1798a9a8973395ca9c8db0859f194416744978a0614146418b0909de321a1e5c2f305d6356205ecd8103a6076c2ca86bb017a55241e58d171cde013408c81af0b2a013473c819f0a0a125c1f3954f1c99125e2ca8e6116262a5c72643cb817a55241e58e73017a15bca338d81092234a405e83cb001a1eb42838ce302c22a1a1e5cd81017a165424b84910a06141c0e981db09722c1c0d78119090201341e58c9d098e143468583e71a1d12e624885030a0e141463d84eb18f9125e05e9549001a074c0ed85951a2601340cf8119035e1eb466f8161149d0f2e28385050922326a07cc0fd1b5502f605e8dbf01f234a207fc49128ed03e62aa8d81001a0e143ef80f910e620245e0889b197903e6a3f8cbb1aad02f607c80bd1b7e155435d80ff1bf203ec93a82e71add03fe05e8dbf0d761554a988e6f1ade03f493a82ed1c1503e605e8dbf0aaa03fc93a80f901fa0f2c6e840ff817a36fc6c0855500820e6c403883f10161e5c07f8db52a6212e46e840ff81f60b9c07f81268797141c28283a98cba11b205ec00d017a01646df8d810aaa01041cd88030eca141c28283a90cba11b400a808d04aa51fa1d4c6bb1baa1aec08c84850a06141c24a40bd9b7e1aec2aa80410736202c3df87970232140c28380bd07960ea4242849598e212cc63a43cb8a0e14141c8921d079633846fc8d6f05ce33d21e5c5050cba141c23680f9072248742818161199632f4173812d1c5230421d4c6bb1ba902f635d8d811b7e1554020839b10161de43cb8801001a140c28385050a122a1c5428a8915062a2c46c83a9197e33bc05e80f901fa03ec6fb865f298502f61d4838509f2049c05e876103de05dc1e58495196e33847378079092e1084052937c892b13e424a8491196a1ac42694cef8a062a2c2848a830a0a2a24542850700820e6c40587790f2e19b432e846d19c603e403c9275024e1a0421093c9151d32fe08c85070a0a13ac24281270cba03e42364791807e46c41134465853a34b207fcced033e35ca006c5951c76363c0068d851c0a15541cd880b0f022004417880d01fe362c7078cef033e0f246c395391af2523c1478d4e8793131ca808ccc801b03fc6c587911b1a333c232847b1b2a363c2a9864f079233bc1f383ed1b0e364c2d9800c879303fc6c58d8f023236040e981db0b2a36241e48d8719de06bc0cf8a978e761ca4281850907d62a5c58544658f222a446c640ff8f22363407f8d850aaa381407f8d850a0e14141c8921d1afe11942388d9505d61944949446581fe36142838505072248746bf951b08ca365432682eb25251e466c087290a0e1cdc2ca84b11c12361471d8791197e05845428a870922362c23a86c49c1316547048e3b809a33ba704ce091b1d383e283850501fa03ec6c595171afd382608c85030a0e074c0ed85051c1231ec63e84eb035e2c1a704ce051b0215541cd880b0f2e140c28385050922362c1c8921d1afe03ec7078e291c1249d2714c4b31c43048c60a4e0f81f604b4704c2e71a9d38160218d4e8f23360408c850703a6076c6c787911b2a15bca848cef035e362c0cf8491160d380607d8651234253026ffc5070a0a131c63d4dafa9de366e40987bc9b03141c2848dc3251635f26aec30722e50b4607b82130f660b442d895049a8f141c284928b1b8534c600e82da999f15e42b98cce8f5b011c3d64cf584ba089a672d469044d1e462588ce48ee71dcc3c84ce7807e04aa672c66d0e52) (ReplayFast.packedGroup 6 0x2eb23f5c7eb06ae0d045cd47eb956e0cfc57547d98fd61f649b54af1ac0a57da3d7c87f0f5d2b065d18ac1067e2bc2b1ec1fb03e62a2a44dc17709d6226ab1ac4c71379532e629963518a9416e7a390d31fbe416c2ab94caac771d241bf5639a1324c847ef56378e9218bab1ac41f18952e863a392c295df2e84577833f157d58ce3a4862a97470d5c1a08ba297430d5c1a08ba0a9970a3ca6555c9a4fa57249324a55ac0a07cc0f68a54ac63045c24444d58d9605dc27684d48fdf48743f79346ac5f1084625562da382099ab15c5f32ba158a610b82a2846f014c11b46fd8dfa4d1ab13c1cd0a3958961a3834916012fc605d80b917e106ae09181aa942707cc0f48a12ac4713a457d562183f6145239ec73d0059587e08b846aac3b0ee403354d183d2048ca68561b821a120a5fcc34915d52b9e5738bf8ac33227c18855dbabb62a2ab0bc34718694e6e277939aaad71074996473d8e7a1cec087956aac2b09e40515319831e4c62b09c205019210d4079561184be0c42b07c589078958361838266ac17197c16d5609819210528f3c03523cd581e22b84aaac0b07ec0f781f51499580e60c8c1509d2304ab00c4eb18e557fe10285dcabfb16241de54cf839a533aaf5d5eb04cd57ee58084eb18c130be0a38145185d564ead19592abf30cf41a9835515e503d60e680f4abef29fc0f48afcaba3085c15341ab86a657449c681aa85530aa419b8288abeb0d4c587445d8e5e1cd42a5866b08ba00b256ac35306aa2b52af5c73d0e5e1cec39395eaabe7017c1e055f1887603c2af7c5c7050957b68ba8b48abd749ac12955e98052153423555e78906043409a55e583fa475c0d755e383ae0ceaae3c35d06c6302a44fc1cd2b8d1bf644f86fcabc310e49ca55df827e0c42aeec17703914c9600d80cf26492b9e0918ae6abb7107c54153df842e085410c93deabb3130421f55d7926624bc2a755d58b0216baae9c01f078157460f6835306f9573e0fc84210a29573629f85450c41572e0e684aa87df0e3c1c585ef07dd506e19a941b066d57260c78284aabb1d0c09184ef2ab903d60ee80f4a7a303c407991d727a206bc0229436ab8f077407955b58e5e1cd416995b50621571621e80f08cfb17bc33e55c386a62e9aae0c06902c956fe22a84aaab7b062490255bb83960e02adcc5ef0e0956de0ea8136ab6b075419d55b383fa56ca33ec72f0e4e19f438255b3819210c407955b188b20f5c26f55af8b7a17f2ad6c72f0e4e1c22aaec1e90a22216442b879d241e55740b44cef8c3633baad5c7492b512ad61b08ab4ab5307ccad455a7897a569aad4c12306a61f1aad3c4552b4b12ac25381550781568e1c8838d094d568610c83910cd2153a5dbc4b3176d567e5dc841f1765234646788d10a9d250649f89410a9d56768d9831aab370bc480b559985d63fbaacbc0630621565610b821529753dc67b88a68ab274604256558f8bd6563aabbc4ad2aee129aac8c09d0509563e21e86448f571f9c3d5558d878e4dc2192c6cd06494e6e9cd86fcab171f8c1815589850a02740765587828e1d0c9965527aa4e02c2ac2c4390c8949fe0ab8310837f048c1b0921d09de216442b879d241e059c0df889a8dff13bc90e83610dfd3fc658e8123183d3dc655d812317193ade93f85129b5736ac7b88ff1203d3a6e74d8eb6ab07016c20a4ff185d60bcc7f855818e8e55d2abfc1cb09c555f60fe8d88aaf71e640b6557989de0d6c436557782a211aaabac145265955ce0ea8310aae3139426f818d24c550f61a895048f370514091879a9eeb1d1c28a4f719b563dd26d8cdb11ee11e6e0f4879b02d101dea1e8076aadf15e4a5f556d821205628f1c03523c54eae9d581688b3707cc09183530b3605aaab5c11303c955a60c9818b08d5559e3788bbcaacb00d4296805123c9558e8c39561803a0222421c8430fe9557e102843b01e5532e01d8ea32995522e01d80031d47522c11247a782ee1e9c9ec4e9b9d363a8c1738ee4a37f46fc1e941b9807e08920b7c453287105ae0b781b902d555760df81a6aab70bcc64d525b89de487492d937c8f471d0c3d155598782033c16042358afe014c4098234a633062c8b8406180c20942803c1f326313fb61cf85709ee3401c7b882eb1fd9555e8da8310aa9f015c257554d967e54fe52e8123154d1f06032824e8c1315ec30487c10b393ade74d8eb6aa4b013c90d551f88a6120aa8cd4090509542602c80570621204e3e2881323d154160fd9360aa031f8ca1154ff80a2486aa7cc76307654ac610292b0a53b4a7428a54d182d206fc0d254cf83ba03b29b0c74b26c21c5259ac57b0fa11f0e088846c8167000c3be87c2815f2cdc52c84b31669000e0598003015d532602d925ca977031c16054ad86be315aa3ecb8b174e0d545de546f857a18825d2d46f06aa0cf45d2546f97320d245d8546b81321da2a34c1cb03ae03b20d6c1fd0359519e020865123e1512602d83c0a88b00f49cfd39f073550fe2068e0ea85f04b400580b0a84f07f407642cf81f60b3a698c3071a62539aa0dc09f0509505639787270e151da610987688fa315543e8541389825092a08d24b28894a6e0fa929aa2f71cbc8bd47cd852e1f328acc55b22b138160fb8e0488cb00ec23253cb8ab253fa67fc55119fd4f2601d94f8a76713a4a0853218ac6)) (q (ReplayFast.packedGroup 6 0x3baab86c4ff0a025c341eb8c67097e140427d970d07ae31aab87c0c908315c36b7a84fd09f612fc641570b89fa13ec6415709819249422c1c5830d36153a9afc04726bd5c1e024847723195c16022935eae07067c40d9701909a13ca67ec4f3034233f2b7fc7570a315bf62e0854e87ab00f40a596e88137140427e809b0b720f525e2c4ff09f631245e2834d19595bee3a88518adf31d5432056f78eaa1a5c3624d9b9b3652bab7ac4fd09fe31eab79c50109fe319ab78c80707295bbe41e84b4add3140427e96e8addb0bcc00256eb89fa13fc327844a9a1713f427f864f1076342c225483b89fa13ec37884f0896f13fc27d8161096e1134417883aa95f140427f94aeadd302641e756e7833e13ca226c4fd09fe03f422656e5879e203442356e38a025b8627d8c6aadbf1d5c97756dd8eb61462b6dc051075d5b662d983d2adaf463c9f056d589de0d6c94256d38cf219fc67756d186e21a6439f530f8d121cd4182822b058d178e2f1930ead9b1854097406580ca5b327cac5a90b4a153a784cf0904a53dbe7b782f305d23e52b67ca7100ea289ab66c591078148a691482289fd71a7c2564f6f9ede0bac7f556c1ad820b0ab65c66305b151b62b0946cad932a9c03a8a4ead8f006c065825102795b1633286610e7d5b0e34d873f0cca12bab60c0cb050d57ce92e85852be6019409e56bf8b0e0942416c82d10095af621c8648ad77196c32c873ead7307ac1b180a9035156c636e95b0ad6f07dcb5ac35906f94a260988133251147863aa91e0a567030495956b386b6226ab58c6950d26153ab57c71b0df15ab62f89446ad571814211862ea86707dca1956a98d2e12f436256a783ee01d4a19d43301c910ce21986130eb61922b52c4c1040d5a863a396a0ad471d3438256a183f2109428a569f8cf22a6a040c697095901fe040800100fd55de29985372b4a55dc235801d07815a762e083e4ad37163439f475f8ebe4a3a61cd45318715a66302860717c55a5e1fa82f507e15a569d282c70c3e57f2b49d44b005a4a2402c82c6ad230854164568f802e007c045568d871e0e2c1fb43a9891a0ea4242568b83ee0df261ccc57067a311a5d5d43301c52e7e5d58c39173e2e3261cc351067e2ffa5d5cbab187230127e0cfc109ed574e2a195d2a8fb51f4b44d4ad18060d6460c54ad86a252b2499c92f126600b2b43cba52ca95a1629f95f2ad0714cc29e85fca8a3022c02a805b08313896211945080bf0f0c02f91a6970f2e945c38e2517295a062fd870c8f4f07ac1b180a90f4d59fe2df85fcacfb1cbc3918642aaaf055c7df91b30f82555a8abd157210559ee2d485a5241959e605e8ddea5fb1d2497e8378825f16b4094c7550c9100160978005025159de2c285aeaceb16fc91252d1833e068c7bf4b47a5a23d2a552caa516ae0d3c5a356738e8e1d0c63156719916314c1ad8b0aacdf3d2c147905eab7f1bd47f344d38ac2134aa37c5c728dd40762b1901ca577173c95d4a1383e2284aaa7c69b2b7d4c5630693149c831a6c72053ff806e468267ac03519e934e62ae8d388f8316443e053bd8dc24ffa265c4fd09954cce9e393bca2df4f1c9994f7580b6553a61dcc3b1ee9412e31a904aa2ab322464284eb16193cde102851e9787005400e808c977f16042b485ae94d329a45e184b3177d3c668aa916f1e320a4479b516f853a45bab36c017003e02324e2c41f138959ae02d8e0eacd3160431050679ffa3d6c1479066accf3f7c8698259205d316e62e8af909d6316ab32d25307e1380686c90dd20ea38047c6566382da1e7e3cf8376acc316242089448acbf0164b24565d83aa138ab2dc4f11f83212c4024f159e2a0a4c7e05659833e04b400580aaacaf3d2c12c8f28acab488484556539fb6430c12c902ca4433f4c12c9026a09f07b47934435840a10d49104fcb818e03b2761cec31f96097412b904eaca3162c1265633ac6658ea95ec747257a18ba793cf272c7551be2c5946eab3f567c5dd51e5969a22845b04efd8aae01448f24ec19dfa3b0412c8eb0ac9f437c76f825d1fc92e8e2c4840d0c412bbe5778ba2ac67222cb19564d969a2cbc1ab8aa6ac973c9c96c55dbabb62a32900cba118a53c9e44596369cc7026c7314baf95822eba780c299051a3c9a744c28d1d113b0e7618eb304b23c02798cf2104ae3cc274ac05324013a1e74382591d294066790825b1e293f2e80c825b1f95407e2af901ea03b156c2aa901ca267155c2ae8563226559262c5824eac8f15ecb22c259297d47ae8f585610ac64282923c6510ce940ce8198edd2c8a3a9a819d033248e3f0a819c25d04ae40cab22c25d04b23ae281fc86b1dd7193c33a4eaba07e3bac75582591d7940fe81f8ffd04b63f1281fc25704ba40fab21cc7718ca107c63a56419db240bcb1fc2571fbd412e2c090498aca16ba806ced91fbe09748694fc79dea402c12b90489d5f3abc806825b04ba3f1a806d00d04ae412ab0fc55d0aa2404aafbc2bd2bdd479601a91e5044d1cf610c873ca5c70a7497153798cd2587a964c5b5052e025c9bc80aca08f412c1fe9046a577156c89b4ba397462bf2830cfdb053a3d0a578caf125751fae3f58af5174e0d2c61a4af1a2aa41841468fe494ab295457852bba0a642341488fd298771d1c95d4bad8e924b2496d482390464dc25d1cc3b0696) (q (ReplayFast.packedGroup 6 0xc5c16d54e78042150448d8fdf2c7e097481790d329ce1ae483990d705d22572bd6c2e923e15ea62b18224846f15fc11b56f3871e0e44b7953c7885e0e341c7979e93ef13044ef46fd8dfa4f1c4d049058eb20e0247ec8fd13ee24124a3c36106ba251a9e3c021003206dc9c8c31901194c4e3ac928ea03307c49c84f31828e3a36259932c94070e3c1c8898b262626f24f3d01904ba3cc24c0c38d072205140a38981296a279a37ec8c113421bf49b797ac8dfb1bf44d049f793ee27fa4efc02b071600641c897a8932f1a04386498f8c2a17cca2346fd91ee5ebcb4697a30dfa57842f9802b0042009c00c89d1126626bc4e080a927d11bf6bd7838f07160fc420e968d0b9e5e8c29c85470bfa4d3491c898f03d60a8c13486fc931f0e3c1c893c709be072c4b5c72307011bf6bd986fd131e280c4b587a3132d263e3028e8c8dfb263c4ef834f0df95ece4ff896711fa0d848444e8da57a13bc4fbc4eb13ed3a267468e891d095ec683a90dd05d23f82bd7d68d0bde5eb61c7838b07e25e8c91c8440af571b34bc055bb8c0a2e824f7c0a904363c5a305d21d0f46182a480c7532b76499247ec8fd09da13bc4f748fd920213a447e55a38d2e568abd4c13509095e9e34b84bf2b455e961c7839129f55e8e30f838d071e034c20d57a1871a0e3c309841aaf3f184c209579983124f1a47dd79911f51c3e069870eaf3b4574947579b85de3fbabccc02b003204e40da57978a6614fc2d2974cabf345e49e04ad786b62b5aa49cad72bf2524abcad2a707ed5e4e57a8c570fde30d2bc8d2d3249d5e3e2f99294af1b4e949e09512af174f0470782c6af131cfc26c9784af0f10c40325785ad8a11aab0ac18f2c295e0e20f8b589d6f07bc2758eb6af0313bc0f792f2aeff10c4a89577dad065dee2189448aef3163434b94a8aeef016ca074fad8c2659aa7b7cf6f1f595dd62b586c4aee716f42df873eaec75d8c1c057718ad65dbe32e86869f333ef47b982e91f315db62fc85e70a9d5d3e925854f0b860b12b03c48d2e9e121296ac5bd0b864b5237ec74309de1bf2abdc4eb10d94b5e20b92d689371a440a3957b093544ce0a89766a03b1a5cb035001a266407480085511ffd5dae33c867f0a9d1e6610280f28933051c259816d0f321262a70c75329c10f162c6869707895da634c8310aecf1a5c25557658eaa332a8cac5c3232909de2a28276aec7073c16357618aaa15ec9cf575f8e9e1922ba7c65d2df9589639287350c9146562238283013a0b1a108ce63232a0842b07d1ef20e15776309960eaa57031c1634883ae525aa2315c8830c55225e44b8fe505323d32a6fcb2f144601d4533527f8d4649faa6dd4df239d3eb67d690028f971f2c924427784ee22aaa10c349059a47e4a1093be88931d4428e438980a20e243b187610892520a96bd74f251546962048064a32716a4b5850ef84a2469402e82c49f53536c3de4f9d9f3a0b9c17690ee9f3b3ea41708f9c8bb702ec0f683650a0258eca9587fb2bba1fe443f87fb104a1e2c3a481f72d56181405d8551080a038c2d980a9014a176c8c996d881c34b5c07041a982ea0d3c0d4556584ba559256bcad72bf25894574444581321112994c7fb104a108c30280bb26521fe443f96ab0b9e0fd29b9c50726e55d76063949783fa525a16fc66305bd53f6211964aa933031caaf445b8c9e03f4a4c418d831a116c27041bb821204e2073c56129f9038607081bb01cd4fce3a2817709da4e22712c0bb1c494ae605d92b919394b6e1a092db02ea4fcabadc613085e1922bacc21b1d4d5d5e38c83268f131b6c3c4575580ca3efaba9c2eb1fcd4f762aa921a8fcf59448d286488fab14cc29f8686856b0d34366826b056a07040e2832928420c1215ac34d04d61b3415a87d70faa1f8c3f393dd06094c7611680b90c0e224498e80e4a6cf1d1cb50842526cd4e660f99398aea316b4322569d8b4e16ac2a7556daada0792988d311015543ce1f8969d07f13eb67b790f305ce3eb280fc555203d5a4610b9690ae9f46cc8bc574da4f6190aba5c55d0bae34e2ba4c023002604d2ba3c7550c8d28360f981f714195d161978d8eae874b4478581a11e755d0624891e89d2b083c74a573f8a0e1424b93573d87fa1244633573b84c62f2ab9cc491290533962b08ce51dd55abe3a285d52d5e4bf2b9bc68115355cd607e97338c9e1142b98c55704ba14b49b18cd0ae5f1d7432151ffad4247fcb1d572d89821472b95c697094d5ca6341867b0a9d5c961b9861d0e7d332e93d8648997f32fc6659724ae4f16141de5725883a5bfc65f571983225c629d7d7132dfa139265fd6e3275e32fc20e93b0a75f4ebcb8556f5840a146a9d7c757197d38865858e21151532feb7a970b197e5bd427d841d07ae4ebc2298c74997f5bd465f43e3ae26153c1f184e4adeb1074b7a8519097613f46718c72adeb338cb7a57238cb6197473c572183261b9419b571f8ade463400b854eae3b186c1db8418adfb0e3c2b596fcae375aec32e865903be12aab8cc18d00595c5e22f869b2b495c5630982652ba932fe27f84fb18f9139e0ea81dd197e139ab86c3d7234d572e28d86972b955bce36c84e6a753104c20a872f27514ebe26f84e10e5e4eba989c1932625332e25f96f52e1a107466584bf2de55c4e36e86e10a9d5c462b086f505de) (ReplayFast.packedGroup 6 0xa2c01389671406568c034854700321d241a88939200d00664b38a030032008429c454792ce280c1f782a9003201bc01088e3287a14e69c889a087df16643ab89670042006450192b101110aa64b38021003210741f78a0305525bd404443ef8b320aa64e082a9004d0e3e3ab8f3685533ec487b421f83f210949ac406f93a6259c29c85991382009c3a3841d12ce01bc1c788c10dfa2684b5081f912aa481c18c891a80df01bc41389a080df10741c7402791ba01bc4c7802713e626bc1f78975028a257410f8967055227441aa8745280a401cad487fb00d223dc42e9427136e230426095cf13810aa60f989f3135e14041f78975028a272442f895512be25742a5802b05b626f447b93ef1b220cf44c5402780de272442f895512be24cc1f78975028a25742a5802b05b6009c2a381d7039e0c644d089b913a25ab42f8872f055126e60f9896706aa1d14ad487c711ee04640d7495f816a0304bd089ae9267257c4e084fb004e00ac0108019126625741f789750a960b6c0a281f5137227444de88f727de36441a2898a937b3ef44b38123275605c40bb96f3137936464ae83ef12ea3ef42a5802b05b60e449f78d91131626f40c087ab23f126e64af89c1004e00ac0108019126601bc81f898f863226824afc599043d217e03789c912ba259c0158021004e006437e96cd083a217c499943d233d217e4e4898f00dd1f5e3aa978e8a831d5494a421f87de152c01582db12ce087c839406f9392257c48d806f00420fbc2a082511d4a0e344ba88c122fe4a044d789550182183411682b90fae48543f187f32846217c4dc97a713813a96010854104a2006437e897512aa08b40468eb892bf0fbc4ba891b00de0fbc4b380190042035c0458a030a8209442a5802b0d76257c37e8955045a0b6c4ae8ec51d4a0ba475d495f92ce006401080d70116280c89689c10b3313044db438f92ce13e2037d23f12ce01a4501802107de1504128838d0d86272448d88dd12ea4a040378955045a40ac1f7897513924a044aa822d071a45fc4d7838f087a257c82385550b31257e1c5838f20820ff48214599845a15e42cc886f25661d8c3eb950107650fbe4b38315062e26844af806914061b0c36089c912360e3491f917f00d24c2c8199287253e185420e896712ba2704a1e83ee92bf0c5c00c8021011a0c5c18a89a1071a0e44a5a896714061aec36186c1123640cc183928712be13044e089c911ba26e43a58615028e55ac324495f8056006409c8e9b12bd49364608075123513e63a584f89273259c0a38981287a24e291fc8c1123601d446e43ef818e259c0158021004e006449989af138258f4a13930311ee262cabc834113a221b49b084eb07dd467e21c89c0a27f098c2d7512f88361102896c8c103ee259c87b874b0a2a44b442d89af23065e8c3ff8954a25b02ec210924d2b9d44a67ed938721293c561b28177271d3c06396870892f33c0478a49498c0a181c4bc97a31291447e212862ea1f7048c44d44f989f2588287cc1f5253943de4608421084a26bc4f9d3c713910fbebd2841d083e0fbc4f94fcb83fa3f2a878c1f926cd41a60fc924ca07f0d644b3886d09d213bc4de979911ed3ef61b2836b2c7d274e1c5838f07e125e61c6839112f252d44e9495782f64ab24a4c38d07222524a5a895692cf12c4ad189668fd3562c3f449df8c0a53f24b3c96709623ef44ef89b69f7b12c4a1a89c09f630e341c7841d083e58244d74fab8826513a696c745286527663a4863092b3181430389d92f46256256bc35b27b64e34a0249f780ea4c724b7d4b12d15259e4dc84b311b9258e12b8eca92c307b40bb81a6928f4b4c938494181524e2249ed23d072d234e0ed873e8443010c2b18940843f087c110838b0722257cad184850d02258408c896f13be234cbcc91f512c6539c4b34221843e0e2c1c8848312bd087e1c88221043e4322110c38f2165087e1c590990a7224f410f8221073620044178def21a12506a0e8dee927b14e41c783912012403c7fc835d06be34b48084935aa860e5247ed03f10f523b60c38332913b1dec4068ccc910f0bbc1768fbc904f1d64915480595ae524a29ccfdf071623b48829321280e0954400880b100a20bc3df8879104e221c29c889d13ee0e4488b838f221a00ac88d8def11fa439c47dd1b909bd22761c89117071e44341c591050dd25e9498f911b223e131c2fd893c8a730e3c886838b220a152c29c86870dd24c7c49a85fb223d221e0ca88fb0722445c1c7910d140600841c58019223612146f7889d21cd209e1c5802b00320e448908887104e3e8a476c95d1f623f7c2a58539004e151c2a0838f05c20bb47d594071002467c87888ed128e0d1c1a997a50dfa268449e8285040e2504275913f247e41a2878c38b071e0fdc2fd954b11ed3eae1c5801921e227947d54fb7829210949034fb19fbe280c010838b00320e3c7db90fb22524c84a03825510161efcaaa82e105da43dc44e8fb09f6f280c010838b00320e448969321280e095440587bf2aaa0b8417690f9113a3eda87dcfdf2f3258d45018021071600648979321280e095440587bf2aaa0b8417690fb1f72227644e944124dd58fe37e8954aa970d844e854e789d2552a501ced929ce0e3c859839121922574b1f9073062e25d41668a03098e4342b1fc54b0056))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec2a48087270a58a42fe81b08557086410a8217066a0ccc39695728363085c5784149842e2bc4493408786320a5410c82152472021c0d8962b02920aac4658a0103f210943a392072d42239c03a84b3263a27ac93f898485570524b4781b12c5648e404382ab11920bf44f8806f132a0864472896900ea0d247718315059a260a17ec1f9052a02e427d82fd11ca01d44b488e5052a0dac10c8029002e1ae418a8e9b1306046409a81450f5226840c0899485570524b4781b12472021c155862f118a0bf427482950c0e1d0c10b859510d2370431593d88c5f48e404381b12d1e0524155862f042a21a481e462f89de0a6c45942ab852a1d0c0fc8425240e4874a1582950172181c10b82ab0b9e18bc444878b2032237c466829b83fe4dfa0a4c1b12c560a2c91c8087052a085c45a8921124607e430384250292244414d88e903fe22c46e092bc916313a49bf891c85371b3410b834f1b823e5a0a4c42511620a5410c820b042e23b40a4921d11d106c691c808706da0a5429d8549042a085c45c85fd15e224244a288b712861d0c05c81f90c0e1094903921d285623ac49d81ff0a0a062414d81b1257e40ca45dc54d0a7615242a188d0917322ec45f88b9122d22ee4e68017003e022c10c82171392230c4638e8911760ccc0e5936c917723cc05488ba918f086410b88ed002e007c04588c312225d644ad48c3852a085c1a6826b1d9122f629d85430b5d22e603a88da90d3086410b88b906920d8445d88ed1165021e4fd808712ca086410b834906c2264c47688fe810f231c00f8215002e22f443480871d7922f648f807511c121a648f8295045a0c544bf4631803e085400b8fd3204e021c265c2571d990a564a88215042e52ec14a4405880a132c494835d11e5132e1a2834711d51016492895b069623ba18fc31f124a256c1a6896c863f0c7c1a4835f12510c7e4a2834513310bf610a9032853716543188889119e1e2c80c429592a227444d982951d8a110214ac95110d20a54aca88c30536108476288c8852b21a474a8951052a086410a82172b2a512c8e582c1116a17fc39788c903ae0cec18c88bb042e22f40fd9629116e0cfc82c8fdb0522592a14ace9512a2086410a821728960b0439a872f03ae4f7c19d82951222243c48682cd20e10a5614a831913390a5643484fb12a2274410a82170e960a54202831f0e2a4ca4a2582c10e6a17fc05a93df05fa25da18fc2950432085c838831f20b1101618e8375042e0a6c7628405068626a44c78a00880b02ec0fc8215042e512c16087350bfe1cbc0eb81dd27be260c3a583650e2a3bdca8287fb096220942038405074a0f1c25684e513d227c4348814d09950a564a88869052a086410a82172896472c160872f2bc6265214dc9d1042a085c8e589da852b1d2c4e88219052a3bdc38a9329131a01bc4ea84eb09d223e49f789dc852b27444f9898d052a58a44944295842e269c9ab829505363f3a4d3c21705260a647e74869936625444e889d71d2a247c76289f90c0a140410c8215042e5654a2582c1118e230c39a872f016a075c9ef833b12fe264c17e8319134d0bf61b48219042a085c3a481f720e24164816832105f70c8c17d82fd10d13b1610a821723953a564a88215042e472c74a4ebb8d120c42752c7452d6d3a564a889d12b2a3a5475288c3119210844ed4ea58a76150c12a82150b5e594a74ac9512b2a09544d98215042e005c4fc88c3252e482a743c0bb2865230e4d9895113a23a1c46188c69d0f26cc4a889d1084a108c4eb4db1917a22ec1a088b29b57181479348c3883e230a6c8c1fb083e4af258fc3431251280e50188eb068224a2501c33f06ae23ca4ffc92b13560d344c349a9928626a419f899493e7086410b8333066a075c397969093cf130428c49e193ce3a1c74249df83ee277a4e9c3432d152746069861f2d212706260813893672544a258217042a0b040e789c1136527262a6853b0a92150caeb49c18e4e5cb24ded03304ce245a4dcc2650b5d1e4e0b08792936f085c9fa49af824601d40b549a18432085c476498f8bf60a924c5c215204d26063a085d50df125d60f8807502c925aebab830292cf0ccc0e5896b0669064e260848680df064c037495f8632023a4aec58704c649b24acc49d274925560fd841f12931814013487184b609747e446b3897a0202353c6a70d661cfa2cec6370c7e5aea029c55500a652142ce841f10e2474c1cd493999162c2c2768c82926715ec2ab82590b3d246e2b185551fc523de60e84251451238e39a87270d89237634a8592918331cc6208c7918e25084616485f982a228460146fd808e022a2ccc7452a460de22a5d15b211d151e00c86df0dc63e5229cc57f1d290fbe174946c87235d0c941438d8c2604a21c5cf552226067c7d042a983de07b40f58a2e80df086410b86e5067500ae015835506a62c7a015cc2106b62b72013c7492a51008600c867b0d06504200cc95d11ba00641f782a9004e259c01086fd134201bc0fa8747005605140a389492586173cb46402b863207d44b382a9253a0464996924d250e035c034854b00560e2c1c6831505b61b0c35d8db11ede36ac819805127b901be1f789c080430aa4037802712ce0e2c1c88749287a0d440f9895913021f1cb2581190baa27844ff8681091500661f782a900de) (ReplayFast.packedGroup 6 0xd8c92d413784ba3bf2037c2e720e900a60378029026e1d3c2f792090e1a14ec0128549002e06d410f83e5085e4b341fc421f826e01bc2f78232826f0bfc10f802905420ac4b1482b3051a24ac4938137127e1c543f987e52882062449d91f9124904de09b82a085670c5cb14828d043e14ec10a85430c562422158c7d3054300a403792a1042e0c4c10f862f051a0bfc14a836b0432085410b88b7128624ac05c860703ee1d2496c9053204e36e43f9832106461dc417d8867027e3aec493428d85fe087c14a821726e9087eb14821f139108ce014806f036a14ec00b870d259a0fda10fc2ff052a09ac10b821f05323cd210fc2171f99082e06491a682933cd41468f16810f1d1c10f4029810e00a4b1489b711d5021e10c821700de49f401488f3010e1d44477833d246e23d2014d6290052086410b806f24fa0c7c0a488b71b6226da0a4c087026f4c9c0374029810e48e417e8219042e01bc93e9629026e58a4014814905fa0a840bb84fd052a07ac05c836b0562086410a820b124e49fc49b8147119d082e0a288ce805300a40a482fd010e58a4037820b054224ec2f78232854307ac14a80b9042e02a478c82a0841701bc10c821724fa04de4db892880530a540a482fd03d602e403780870432085c93e836b042a082c93f82b3005226544f4817509fe04dc158c7710fe60dda09bc219042a49fc4f4814711c900a610c821524fe0a540f580b900de1d4410b927d06d6153401486070e924b643f98db9242a48d4158877102e205d44c886d9046604dc38485cf24c64bfc238840485630a543038219042a0dac09f83110d12219c15882ff8432085c037927d13110ace10c821504160a540a482fd03d602e4037821724fa0dac27e81770566181c3a492d90ff61fcc0e4813f06221a2443386d313110ace1bb8219042e01bc93e8995052a1fcc3f292fb2c52250a105c14905fa01bc043820b0b9e0acc17f89f10db221144f142ff852a181c97f841d0ea2153401485190a3e12fc26081cb1376498c09b42b38416173c14a814905fa07ac05c806f010e1d441b584fd02ee0acc30392d925fe1fec20e81c90a3212fc61788da85670bf403785fb136e250a105c149010e01bc119820b13e20bfc386420b82920acc0ba82fd1b72082a17fc06f0d020acc0ba84fd0416278a159c06f010e08cc10c821724fa26544c884fd02ee082a119c7512411082e0f582fd052a4b643fd80b906d607241bc82950c0e07ac17e92d90fe6485444880b9056e1ff43a48219042e01bc93e86e906d6082c46b88d5115e09ac13682ff04660bec3908fe921da1b3c1594379852a181c05c87f3242a0adc0438219042e01bc93e8145028e25c44bd826b097e249c1bc8405883a5bea0a4d6290432085c037927d130e052449542fd863e10141a0834b05f9101610c821700de49f418f89872c52280a18fd239010d0c4e15285fb00dd0ace2ae91cc85630c8c3174087810e01bc2fd95d1010f021c10c821700de49f414a8215116224a4475893f02ea07bc202862f204e0c8c15982b11166249c18f892b24620c4c318890891670b3449244058432085c037927d08090c7e27d829506d6086410a874b0e2a1fec3f981c9063e219a458c219042e01bc93e8405136d021e043962911d6085c8298f35034641723e9d23100dd021e1458219042e01bc93e8405010d0aae3038747246a1f4c88f4149869626da043c21720a501be03789b7029101be03781490516021c10c821706b20d8c4ff88ed11e901be0a480870432085c4d5806f067e0d5c4cc88ed120501be0a48295042e01bc491898b045a26141559375133101be0a482950432085c4b6806f133209ac83282cd116101be10b9053010e26ac10c82170666061c48181ed06ee1fec03789f509fa0aac4c28171010e26ac48181ed12da0a541b58029042a005c4738135028a048c0e482b11ef122c618b898490d313b49ed43798ff221fc10b8dc12c6d0bfe3f992150ff60dac05c81f711220bfc0e4414982920de4b148945042a0c5c4938925119e05141aa8869280a07cc3178fd3211e1fdc17386b90f3a570413348698432456a317c21920d5166665f8e0686f3021c17e4149810e052417ed62912550526b1482fd0292021c2a6853b0a92150c4a289290c5e1d146dc83790ff61fcc2cc81f311a118be58f892a8c5716bcb2a4599852a0dac10c8215042e409c829906b045a0acc1588321124e515c0e4831f8d12577a0d8d3e50a2505260a489230556261410c82170666061c4818295045a021c4d58215204e0d4c4b641498432085c1998187010e05240d888f506aa23ba18ec03d291d06c614a80870432085c1998187029206c4155831d045a01bc1ad89a509da0854818431d92e60d6c47841b192260d6c4744149810e0a540d88149045a0bf6b1489088363086410b8333030e0cd436382ab00de25cc493897d11e207b427681b0829308547e282192072085c8118333030e0cd4363806f063a021cb1481488363370499e4149925624ec47584ed03da4fcc2cc933900760ba42b092292491021e14a82190052085410b80172c520c6404381b112122514116814911da23ac45d892506c2048c09a8f78829358a40d88295010e0c64484822d04320854494831f124a0b3481c40878a76152404393852c5217f418a81488363)) (q (ReplayFast.packedGroup 6 0x8be2818c8b09662a3a07bc0f71aee353c6ba8559041e1bc411783cb0462359ca9c8d51251a358c1c2857f239a0a5c67642319aee0f2c1078d7505a208c21e5c64f0ca227cc6b642d18a0e14242b9857f077a358a118c387045e35dc2ac87b10f6620d444680f9114e35b4a9883ca845f16cc2da8d672a72354207bc0f70aba158474040f79bda0464006805301ee110c113c6c3090d03de6be82f30e521cc4382800d044e379c37886770232014c07b86c3090e54c46da41998a0e14146fa95171c9103de179803f112a1efc11482910516224c3ca888d01ee1bc412b820d01f61944167812d19ce08c4117819909321d8404982d08933140c283838513da12644fe42d18a0a14243d982d10b6216cc1f28da8844f0bcc01f82270f7621ac33b86f128c21cee28385051bf6545c73a400d801a1cec6f649f3aa62356239dcddf13e6141c2828d5719f60964026819f05e61e4407d80fd164636d224dca1d143213a450d4125a89e373205fc4b31901014e5488cef0e7659e46ef8ccf017e327c28185070a0a336c650806919722da418c831718b62a4c0488a551a522b9c092812316362c5c259849b11be014c7114cb999de1cecb3c8ddf194b09646ab4ca18e7633bcb3c8ddf194e336c39d8ddf199e02fc64f85030a0e2a4c0488d2902462c6c58b84b31c46536c6704b119bbe329cb3c40bf8e7602fc6ef473b8d7233ba05fca91194a33245498cef2a36165469480bf07ce1cec0b08cdf19b2550465c473b99de546c7378e4d2a82345a05fcca51a522a445498ca1193e1cecbaf80bf1cc22c4466d40bf99922a4c0b08cdd017e336a549cc9f15252c46281850902463fc458d841f162102fe64f85030a1a02fc0918b1a9993518c6774b69993e140c2828b68994b32946774ca78456332412d8cbc96d32aa45b584eb16d1328664f8ca1194d33be64f87310e5232843848ca69943327c28185051942543c58d4ca18a06141427784ed1941336e64f85030a0a307460d84eb15b9332e05d86050baa47f2662c03f2c8926e64dc80ec993f074c0ed81b29647545c6e8450f9646143ca9c8c9f1aea0a5c6a8450f8a1e0a746474b239a3a33b46898291098e2c8a647cd67098e35b258fce7705d237da500ca011cf91eae3d59334941b39342638e6e9407213427a4a0185d237e24ffc14721f127ee73b82f31ad927e61e58d4d1a3e0ba469549f583f6592a1e5c3cb1bfa0b9c6bb44c9891a132424149f38aa6155c6bb45e38d2a1a4c39a85e3288d27c6340927692f325e48118f2b051e3f124bdc18922de0e844bd49eb8bc217ac2a749e98bca17d449249e78966107c64749e398ce12cc54149dd80820e5a4edc55f0de2550c1ce469b8d36054425449d981524f9a434c17710d1275e83890c705d23f6a4eacf171e720ba47a7406f9f1a01bc7f049d38d72099a4e8c1f901c5261e2768986939b1aecb7d49c980ea271675393d71d9526ee57889c8936f3e4c7be82e91ed526ce90796b88fb309ac3ec9348935716b413349a98982269e3ad84390a3126960c481ac9343159c343499d8aca17f2031c0631c151e9e27687a6933323d40d7499583fa264e49481ae8b9b02842e6828493230344016498f838a05b24c6c5050d4a49dc39f498b89d22d7a4c4c4532b6e4f8a4c3c177255a210c92749858f82105c03246fd80b61bf234dc4a71f7e1a6c16d412b8002002409540678a86161c2c280670059260e25d851d039a4f8a4bfc5ad0719204e024810d08ee04e22d1c813046d16862c3913e8a47168c29185a092fb00cc72c45898b125a6a4bdc3d707e1006600c976492ef0064ba7497380325daa4b8c0192ed925b600c979692d700648c94277803209da441c019110525a600c969c92cb0064b94495b80325c7a4a8c019275d0f8e00c83e2928b0064b8945838032160a4a1c0192e9924fe00c971892770064665493780325a4a495c019251124a600c9380924f0064b3d492580325ac2491c0192da5248600c8f948bc700642f1473d80321cf248fc0192631247600c9382922f0064677491380324f42488c0191c511a1600c8684921f0064a1b490d80325042481c01927f523fe00c924a91f300648bd48f580324e72479c01924f522ae00c88aa8f9300643e448f18032489a477c0192419054e00c815291d700648c048e9803245c2016c0190059153e00c854e91cf0d248fc48e58fee1fcc3f187e512d523868eb80a291bf051c3a58e8c8a4b1bc429248db8a56228a46bd7531fa1235601f83ef8ca20fba469c9ad138a26fa468c3f109be11bcb4b48cf83e6598a466c4e321e5232e39786489193076446948c784320854bb442b383de0aca462c74513a5230e30389d8900b0dd440248bf807a0e5a45dc35b27e522e629f9716916f141cb8d48b583f647fa150c693054122ce3ab89e69163010cbd448af897a40723feccc51aa9039e01d80e68fa7157c99747218ac6407a38ac7512e591bfe0fd8a0c8da707dcb1d46cf897e572a344c6932d3d18c63a596728c5f32fc69d462b997e372a2a4ccbf1c39117665f8cda880b32fc7334379997e3992191ccbf1ad10c8665f8d0c863f32fc7344313997e390a17fccbf1cb50bf665f8e5e85f700e4b2c42b38e864e6a158c54d08b906fe0f781be835707cc0d542a18a7e569a146c3612ab908ce3a186fe843f) (q (ReplayFast.packedGroup 6 0x342ce46a7801a1a9a549c00d2d952a46006977294bf0034bc44a1d801a5e1250dc00d2ad906ee00681ba85bf003416f4a19801a5c92506c00d2d8528060068d8a93fb0034b6249fb801a5aea4fcc00d1e1127ce006967493db0034b6849dd801a37524edc00d1f5d26e600691dc8cc70034331493d801a500a088c00d022123d600688f4922700349174899801a2262478c00d24d5229e0069224911f003447846a5801a1a92439c00d237520d600691f68bb300342ec464b801a192a084c00d02111cfe006873e83cb00340f2481183fa244a3e1c00d2d8a1f0a3d8ca5f16d612cc5b347ad801a018c1e04773801a085438087030bca49ac2a746618a7e1984188961125ed00360068dda8e7700f48f8473786b63bda398d1c90e5300eca4e46b18a7e14dc2d74677986208b45f5467182ee3ada2d8c035297d143e62784b314f1142651a84b31411141e01a825719651416124802c8a07178432344d3853a4c8224cc0590931132601a804f04ae01f224cc2612a05125e01182868793544c2c942d180224ed2118c80d105e0f22117d4b913b906662489741102251da026ca89151613a4547400d809a351c00640bd808a04d2029c315026a0044128404d809a0034394873703321b140068199009a140c28282610b0e13242d782d12c06014c0068307017a161c13093cd0332013426485af05a21ca424b91750635014e05e80532a7a00340cc858704c2013426485af05a2355c28185070a0a280458f822f0922126463d4053801a06640268053090654c42d8800d0332161c130804d099216bc16882308993014c29b8569099102f60268053017a377c0f1800d0b0e098402680530a0614141cf85af0d72121c221850f2c060b4639887292b7102f6026800d04561ca439b8595017a1b120f1c6b90919076e2c385ae83a7322c05f8a8e833308ac35c9678809b003402981d303b60664026825f0f5a01643ef808d1a52122c99584430a1e0b4467d404d801a0664029804d08fa11bc694873103c61ca428181d303b614240d784970e0a0fb42f780ef289e39b472e8d0f033e1cc43948505092e1ba43828b0909a60fac647404d801a1b0c6ef822b1b0201343388555072a200c3b28cbd197651fa338c6c31bbe15541ca88030eca333c6518d56809b1b0c00681991c6233546b08ddf0ce20bcc0268d028ce3097401a8ccf297d066611586b72cf1003600686bb0332353c33895451ac615fc0068d6f0d62358433b8ddf0aaa0e5440087632e8235b46578d1f008232943e846b1833219c4aa28d63001a55246b684910a06141c2828c7b18fa323c28683e71ad519c60cc8d4f001a014c2818505197a013c3388d6f0d62358424095491a3e35b407e803302c21a0435c8a5316220654093c07d0ee6049a358c199197a353c00686b1199e329ca6d46b18d72377a0ccc1991bbe19de35c800c833300340cc80530232074c0ed8681035e125a338c6bb0019066600680530b2a34a4240804d017a24cc4398809280e340a092c4e9155903de020893d0259003600680f7033204942b280530d86132429f8670892f140c2828939092e13ac2748b0e8ce3078c0e986b113710f2e01d946c824b0f2c2818509088204921e5c00d0796014c0cc86c3090654c42d8cded1aae0ba46da4227844e2e421e5c0f70bde08c628185052c05089e5c984e9172906660cc80f7001a014c283850507d60fb411883cb13f2545c113450f8a0a141c4fc951713f634fa1e5c0532a7a11f41e58e611cba39142488dfe846303dc1f683eb00a606642838505046254f423e83cb1cc239747228491098e308a1e5c5030a0e0f2c1fe8e4d1c9214342488c7c8797140c282850918d631a42868a0c8463076c07b81d3035e0fb400686c30462350c1688d168463076c0e981af0a0608c46878d3d05a3067c56d42318a1a30520cccdc32e7e003207bc00d0a0e14240cc80f72e4e38fa07bc1991aae03dc006856104620b44b9f8d331c7a54f43788e390c9e19c4446888f101a20bc43c83cb1c6a131c25cd6d900165cca1e5d5391b4e33c468342d18a0e1424b938e148463066400685070a1208c437897271c7908c66ab856100a62f04403886b07260664006823105a21b0c24142d18a0e1424a9897271be508c62b082e9248d06666ab80f7001a08c416883cb0d860e1402984830992110ca98864d033215fc6c98d851afe010c17489da833315841068199178238bc6f882e90cea22343d985b30b6a386ca9c8da2833315841068801100e1ecc435867505d21cec2d985b5033254e46ce43cb801a03dc6ab8231070a08340298d951d0238c42bf92bb1782200436184c90c9a0f2a168c00d0d8603dc6ab8231070a083402984c90c9a0b4495d86f11b2a38c42bf8bc110020f2e3d985b30b6a12e2168c0f71aae08c402984c90c9a120c2218e811c5e1cec02197ac84631ca4398870500a6140c28382311a9654f423e8e751cf612441e5822e8463014c1c2820d0e521cc438285050aba0b4423e846f1a9a348469f86f10afe193c6438d3f098e34dca9c82311a450b4639487310e0a140c28382d11a9a39f4a9e822f1cee12441e5c3cb093313a463e43cb8a0e141463d42d1870a1414378822f1b1a350c2bf953d1cde193c6438a0d2a7236b4118c50f0b6a4732117c5030a0e08bc65680bf1531) (ReplayFast.packedGroup 6 0x315c1a68c349cfb0d6419f8c469cf73dfc179908e9cef57142d68085270a0a2c73781490b860c5c12f92812b221f3c9a18023013e10f446580f3066e07f44f282db0cbe39d42f78d6c9ceb3f4c813908b211e3dfc2bd82f319890a4e1a8835d06be2c020a4d3f502920a641498fcc9cd30a2ca4d8e689cdf225c7e98f3b053a4232736cfdf26464262734cd9727ee33da733c5550aa2427a732c90f284d398679c829d20f1397e33189209cbb56940ee91a6861b077418682c69cb702841fb4e59813e0a1a726c54f260e243a70dce1b150939262af8563257640826e8c33b0dbe3742722c0c31205390e2c28fea9be30dbc39f8835906a37c271fc6df067538f649286c49c7313bcb114e35952217f2718d5b3289138be54886e69c531d3c3214e238ad6167434341598036056270ec3db234d07860e881e101d9232e39188ca9c372f540918acc9c2b23c44fc4e0b8c2a17bcb97469d8d3a1cfa703c05d04a124de00d893693e327c4b9b400d801a0efa6ffcb4d2a0a2d8202cc059264937f63a689ec9bf701248c84df98c2a0abc14a83730eaa37de492873e8d3747bc34d4df58e5a5dd42df4df39b0a16fe2df8df18dbe153a49bc011126d37b69b9869f0a9d379ea428522995f3e646579599202d377e2a282869bb707d45034dd58eb65af26e8c6e30a9d37363a688369b9716241e0469d8d421a742a74dc3928a370649f84e49b730abc14a861d0c3225944714db58e9a0abc14a8db18d5228644b94dad8b921cfa6d4c6a90d6a1cfa6d3c7572561368e8ca82c29b3b170c2a7473d8e7a04443354159804605626cac3ed01e1364e157829506e6170c15e8d629b1b027c223450f8a1e314a6c5cff11509361635786c10e7d3606474890f014530f657f834b187935fe014891f067135f663a9601160935dea3481ac9aeb0944494815303c924de00e893683571d2c0d54d6f897a4e926b6cd6d2b8e2bd26b6c35906ae2c3a47bc8f7183d35a6586835718a920b602d80652f1510a62b285c31ad10e5e2868429105a0e5a6b5c5270b3d25ae0ac81e490e725ac43948f98aca170c31e826311f250241434d698bfa0dcc15e85871ac1359e16a854e99db33b488a4d638bfa3586492888e9ab315549cf4d57811234eca274d518aaa51126a7c42f0779353612982669a970c1ca5b4d47a8121f3a6a1c8f104a534fe085802c9a7b10f42f585e112420062694c6f10dee423a46bcd2911ad34ee02a9582942f15bc23a976e9417282c5148123142d34de69b8f230aa23c8269bc5570aba3da2699c8ef0e0933ee20e8cfa88b311645114d2ba0c24312200c4010f79349649f84e29a073f6c7a18299210533be0e881e101e520664a284de8ccb015c44f80888a071c9439a8646880300e43ca877f285d007eb9d84010232517ca64856904ca503c00d801d00aa015c6778d03003e1ae428182ad003d140e1f585f30d86121c2d7853f08da4b74a71401f84ca007c04744599a4a2eca00fc6c304ca503c02b8055103203cc35c81d128be007c00d94c91a06007420085690232121c35686bf1a5616bc281854f08b219941f2887307e934ae29f85a513b611b426c86d92cfe0fd2694c2f31f3934962108bb89a47158401f95149a4347642924d1780763a8c68b4d1f9166513a68ec8eb0951345e01d94f4880309942004731853a1cc2689c6972b49343e14e85b32e9534362d991be9a0f312c2118c5499f722cc2d6944e880310040474865a14e40bc2bf88648a07183c28147a98f9e0a14af7853d2e8e16ba200c819281e0154aaf88d9003e517c40894c900ae340c67d806905a23e0c7858d2514aa32fc3618f8b1a0e2a2c63e8b0b18d6051c20087a9032e3e32683c50d1f19340e359945e99f720640478f87281e007ca2f881910220b42677c13d177e0b1a5aecb5d16c212cc52e4ced85e63e82670c2f32241337e33182da99bb17241f244dd89ba2322615ca1f08422d62515ca2b084230aa66dd62f1459336651e8c6f0842322a66ac94509c923f62ac86f111fa149240cc819011d333e1b785470e7d1e3e7ef8f8b05ce41ca096c0fd033e00e4118878f0259219686a90c9216640bc868886521ad2066a07843d177e15a42d780eb103133260da8cbd87222ada40cc9050d7e2062398c0990e6132ee7f38fd91fca3f0c7f08fdd10cb083c25c48198a7e016402b801d06360dc4a1689ed12260cbc16e4531a36a4b74a8b44b98ab216cc1c384c70c9e21942988819106612e265cc93f07be028a659c2ed05de3e4a657cf9905e60b9c87f4cad87be1382653c50d1271329660b8c0d083e3052647c4ef09d22c22045c5691946011c64783e70862106c068808a9947184caea4437886e1aaa411c823243932863aa85ad2529327e06680c30881323eb87945098b72d8c50f8b612e1e5e0a0c7c27d031e4d2c1624c238aca59da5e0c40925152e4608b866929852da612e932296cf154c8c5414fa85a053c23642cf85d60b3a429c853247a4682591c029123a06ca58fc0450c9519de1b983710cee330258bc6db0e112576309842f234e105cac848f98b0e257431d88f90a9e1a7439f4b11813e0792573cfe721c209747704aad83ca24a432547c98aca1f24b3f4a9988f25dc22c6c43d0be60fe2031c7350b1a082c1e0400d801a018a2c4c00d0b11266600689988b3b)))) (q (q (ReplayFast.packedGroup 6 0x3f42147cf6b1ef60a3c7854cc58af63312795c2f31e563e3a885c2d5066d43e67ea909f053a3cf287bcf6b1f220a74785427b9fbe326c84c418b831609ea117c041045d43b67c08fd505ce41b206ac41301a9432e84c8f8b1fbe556c86b50c9a1423f541798f80a15342848368fd511aa3e0283ac80528a6315a470c02d121e2382831ca7902462bd272fc755043218d472f5043848a04f2820cbc305460cb4500503f83fa475c07881ad2812410a818c6692ad246d2811c03b29d940864fe84aa84f700a413d8338a03f044c0f24e159fd22d8477b8b4c9bdb53d49bb91c49acf2a9c5b2835b169934f6a82841d2bc92cc6629967116612e260f6933c9663322c49c933c8b37322c5458c531616166c60a4b2b85ae390416c4ab599162c2c6299791156904de88e8ff91dce04dc8854ac38cda1d148114ab596164d1c62146778cee2d8213dc27b1ace0cda552c8eb095528768a79011227a559477d497f8052249c35c927292db1d3c4b686430c1e25cc471492f813e0a22485cedb2062095c7f04909865a0a8a460c48502220ea2347cadb18060d6c60c443d900a2a9200cc43d003116364608c0e886f044450e401981e210dc00c868f003e1632347c68f003110de3aa80190be610da483c355167123c6479873e91af03ac07481e4803310f400c4467974e40fc740443f9bda1cfa215c26d17110cee49388a685671d544b640198032418c13086450bde4c2c83196cd20c60064130864504be589446592e9045633042158755062e385454888f103fa24bc1594019803216b483142b98232235a159d021171509b65618ab5176104be1a782b2803300641339062803309b40e88203040a03ac0fe86450bde1914ac785e10032020c465864508561d544bf812f1b9618440149041203d006621f842b12122ce459b8b2d15421d5400c95790a7e24ba136c43d0676191418a83170bde10fc2159281164a1d543248613166203042ff8b2714b2242c4848907165a19143118b39280a0d543f9921505724dac1348d3d0c9a56d47e9908b1656155c2bd826d08cd0cee21e833a925f24bc5da8883176d4196492973697132e245c95041976a2edc35986971106077c548501f956e2ef45dc9579174d0cee9409063010a020c034897f063204bc308860f119610ac8eb80f301865644ac7833b203e57645da501f8c8a00a40168d3d1c8210ac21f80d7176e416c26190410fd6407a831c42b087e2cba726c74f0e15132e7e984cb204d0cee7268219067541365dc84f9174d411e30a96509f5b249471e87010e7d3cae12c8f768c8f3f4c64d907c887f10f40788255208e413479587550c8e3eb483186c3087d418e82690470856418436186b921ae3f7c84382ef17153cae31e80f10eaa1a641b88a910c6a18f42d285a9281259b44908f2b0cc6111ca8492cf049e5862826d0470d321d541b8904d1132418c321967d0c221c1a831c5ef209b10f482641d983120762830c4b11f7e2eda826c0f10eaa192421590470c8a4a7c18a8255281259b4b2f87cf171634f4ada9686a08f411c9c2842b174d2e161168b84a08f09541ba831aa0872f0c47a5041887a204281fcab706a62e2a5ccc34f173137161a08dc4919313e44644ec1a6f2198423548c991922f3a438cec110e2413412b90129c5f051c98b48c986aa2e4a0ecc1d91192061c717503d977a0d6c55b4ac386aa0d4c561502b8cbe0c42811d53306f92ede5338bb717712e265c48b952af22aca2cdc7450b3540865338bbd17720a3455b501f974e2e5c4678a66a03b08ac1269007998223c2771c7c10b0a565c1e14e81974e54145dc46418e461cbc32046f98e8a1be499b94049cef030c87948f984ae409a415c939211110aeae28ee308564e14b4447a985a60c6a215c7a90bde1ea40a485c31cd200a414585eb085618ec31a88f91e564652215c28b02921ea42e19007087a475c31180d72116232c215907f105641f41f5930b211226162728938905715e47e98f3b0076501c7408d591016409c10d87970f021f7c7bf82fb211110ae14581490f52170c803843d1cee188c06b8fad1baa422c8418fd3085641f41f58985211259547f4442ba80e3a044019027105610ac0325007aeba5644a4b49399272323c58784eb190d3fc6b5484bd08ea5d9a7f4cb6516c213bc5534fcf805206cc0da804512513f1649f84e09dd33fec774825d22453ef6a0f8aa89f6300f498888be9f5f2d941ac8b4c9f4313bc5824f9d954e29745b28b3f051a2d827ccc743255539160fe921301ea4ba407789dd1c89233e0a288ce92d7244c4b54f9780361f3a7caca0d1fd6153a49ac72112693dbe0a388ce9ed33d3c7f3828f20c53d56b2b8f169e73432c85a973d21513cae4928cce9e433f5485082e920d93c661b781e49e13487c7674efd9e7a3f5414790549dc717bc3d4c43d0f521912383c02912e61c1a03bc03500ed3a06021857b04b2356273ecd6d030e39f2580d25d077a004425e918c95e7172c1414ae99d022bcc574834d160114e61c285388f5310f473b828b01e22bc42d491e128121ea2764cb4d09f22d825abcb7d2a0a2d5a762c32d1b093af667b8de3053a355275dc1e506621cfa75bd75524fd3a8e62684f918e93a6e7e98e95a11609747664e89ad8e0a0a579c33f06b22bca740c35706c60d2c61f4e7d9cfa) (ReplayFast.packedGroup 6 0xc4429995350db61a1a69ec3d707b2032435d842b92ca5c741d4421d8d6a1aec34c837100d2532c65295db03e608742158cdd134a295c1a9812306ee3dac7c78f811f061fdca0385790f3a20040b28763028e050c1d94cdd99ba38ec4f6442b80b6383ca898a5f2ecd08760f9881114ae0d4c09183771ed63e3c7c087f704b208741cd879d1eee20040b280650ec6051c0a191b11f050b3e18d8699011e59b4a048bc323ae227c653837107623e9c03482cf096217240b580c907ae10ac261971d1a7a36469fc8ec1095d34f6b36808f2cc234f46b085f50ae1166e2cd80dd1806315c53c828d15e910ae18d8699011e59b4a048bc323ae227c65382cf097a3e9c1d8837100d212c42e4816b07ae56cc215970f27f2186c97b952f062110ae36084b117860c6c34c83712cc24e946c2831114021b6c19681492caa4104215416ba99632941f289a514aa295c1a983770fee1e74aed812302d5329e1b88d90859f0c6c34c8a9b11c6023c44f91d706e20be41d8848d1c025c3c6c495b307ae079c1fc82cf0b9e599c63c8ca7189a303c6398355267138067d3848d2c8517262e285c91b092c6e8c08041007a3c2a167c48d24320b3c700850d07222c6a8d1d17121d90ec61d8808f2cda2f0c8fc804707e145fe681917ea33f0bcc7eb513f9fb20bcc7c250a985e23f9a81fc9330aae53da3cfd77701150ec61d886c30f3e0fd2815c42b1ce91e7e7d383b107e251c42b683a3011e011cb368bc3121e1e6436088112a4212c43cf96531d913dbe8548fe28f3f12c403484c12d5229545e596092bb6295ca658ca502460d4c3cf816a9b231f7c8e983109ac731e46268c71181e2a141aa8f6e9a7b12c463c8c4d181e31d4542828d06aa34f45824bcbaa2652a430d820a8cc3401c89f43b1811e5bd41fa808f07e2011c8eb8cef247e358c2fd8d6320560fc42b685cf011e227cbbb80812c12011c04591d71f4e2f2c1d892292882198439788e32b9a139434384811272143c8608f8d207e3642330c89f0102237433043b1a17e42cc81790d31fbe429c1d891a3126519862f3889f23ae33bc9148971124a5104330865b1b5119867d3831b062219844f28391090e467a6b1c3f10ada023c44f9777008e022c7d392291ac61cd4ad7973705e948a6463831a9ac70fc4bbb808b1f4e023c677856d205648a446e889f0102358c2e180d702922edcb33905aa4530854914965f1f5a17f2815c3f10ada5ddc045808f113e00a406392d5124a2f2ca95918b11c640ac18d525b8d1223fc7d6524d8aca076a925c029111d474e02291d313c939ee73d8fd2a07f33bcaed8123207e295a6c8cc17181a364460a5249821a02f2923c67f111d48fe101891301192f2e5e583f0a47b042cb184f2b84b23cac81b49758f3a25d291bcf8705e6431a91ac5cb0b8e36a2917d417219542a67c782f321c13e561b886991521333e35a8cce936f47ac85482b9857226da319c6331f2948a629e92d525ed489e0408bb6a07b40f45d3511398ee2a145f2829318993d863a68708963b073c20d469d86e21a7257cd1131ec206747da4acd8e9a38f2528c39115f2294458e829315993ee6afc93f89ec73d8c0ce8fb8957712341c881b51575489626d848aa2e3010c8b8521f8a7a14d42d7521398aa13e4644433185120dbc39f833111ad48360c3892ea29f33046ee914f1aa942a68548c9b07363f9ca6e8fd091932edc843966711922cb28b6d6f5176e1192730d1eb21ee45b487c91bd100e21aca308e611fa147fe02d943ea3fb1cb439186c4a3ef47dca63445588aa153a8fcc90f11b111967a390d521a6429c85f966708ca3f7a8fbd7212a6d47762e68af084f7505c13d51d996a6296c318929aa3ab15b41d151d383fa23d28e6c5572915295e52b8b0aa38b1d5c26095fea37f41f48478f7f28ce41aa7d6c74d1f5946ee10b8117293e09e4016473ba3763c5c7f3873b1fa946ee64d8f3d079642828cfcaa9163a594cb338b1b13ce29428c9d02d214a41c40cc90bca29f15ec12c8cc5297e00ec7854b7f8a6e17f25b9d14f213929865b98b7f16f6561c5305191922e10628c5c8ff058d460679e80391f0145fe7ed8c9b212945ee7a58fe30532422a8b8c03d1e2d10067e9932320f903de89f80f71936155c79e8f812136067c20040f79e2e3dac7ea8fe1033e03da8b7c4470291453e81482591fa944fe84e8c9b1fc544b6218820a859f47ac16747dd9fbe3d1c14c9086859f3f7c86b90731f16426401f87dd059d3e9e00c808e9f373e9c17682e11f353e9e87582e71f4d401e7c78fe305ce41da40ac555102a0e6a599cfbf14d2599c5994ccf8d522a444b24cad8eaa333a3b9c5f50ee516c612e85b085d70baca3349ff896627fa4bdc42f12f5008601480208a5f07b42974977805225da149c1f3223d09b6149826c90a7010442946618cd2198213bc53504ed243601e9552915700a448641ef805222aa0c8c1ef23a9022e045801e831f064465640cb8196063a58bc753162d27ae01489ea915f108c965415182a222ba78ac22b200d25be0f5896e8bb7108c2ed452f89fa3c521c4c52f0711447e3038f26a22b0d64b5747c783e61f1a6c8c6051b2125061ab89408f970a5c3e54f7b853a5d2a351c6a32aad27ce2de89f28c13096c304440181ee3f5479e8401045103de64d80f701f6)) (q (ReplayFast.packedGroup 6 0xdb20abc0af02d610747d3806906361d64542843718ee31d46388c2f0e8e3a32057c37102d6087c261815711ae1a6436080af04db0dc48188f75296a50fcba28dca843f05ac10f831502d61074034826c886f1a5c36294c90d3602ba0f1c1e30d76078c047843702d603ac35a821c886f05ac047806f086210ec1d8c41d00d20c5410f826d98e22a1463a88df1899078e0b5808f01d6078c136836d8d820872136c16b03c601bc047843b08620dc40b584c302ae235c136966b296a40c41c7426d8d820dc40b5815711ae1a645e180eb01d236141b694b500ca09b493f86db14010db626e843684db05ac7d3826d2ef9078e037808f02d63e9c21d84311786078c2b285af0a7e0db416d838f8572303a1b6c371011e05ac037843b0862078c7d3856520961684a9586bf114e09b43e78149157509b658d828b208226da0f1cbc302d6238c8fe826d06360db43ac81e284db01a418a8dfd043e2a1463a8c710966358a10fc37102ae46cc75b903111ad078e1c78c0e80df01bc35d816b011e10c40f1806f178612f407580e91f4e02bc10f82db05ae14fc36f836f24da25ac19594bb2b9a361210fc1e302d6023c0378371015e10c4360830911ae0fdc9128cdc83c701bc361806f02d6023c1f48bc301d603a47d386c103c608761c0831a83c71b0435784bd091614c415c914f15222c6c0f1872f09162c6c4db8845051617f429b846d25ba45ba0f1c31506e21b046c287c3134a1b648dc86e5057226dc57491be81ef3e0c8cf90ae80df078c03740af96360ae473089b680df05ac047843101ee544c21d806f178659b407580e928ba02bc4b5848507ee136c1d440af862a09b41fb83a9055a02ba07bc69702d6023c218848d00de517435a821d289214f424283f708a64aa2037c1e3178605ac7d3848d0d021a0c1f4848500de0ea496e91b5076101be07b816b011e1234242843b0d022f0c229821f1ae60204b058e55127201ba10fc16b011e123424284310d023e9c10f977c8663401c3e890ec843f512429e869702d61ad419840f782d6023c246848508760fa4340866d17862c6c20e8fa70ac60ea44d292dd15b646d460a8c171832087c07b456382d6023c24684850d2e10c43408bc32cda2c6c7d3945d0d6a333c548968305160cc46b9960b01ed0cc6074805b287e20b4252833105451266b05865f08cb044c0878f1905b10876a0683f7043a0f9221ec78d2d550ec61d8828b0b7605221d8cb1b0cc203dc8768555072a202c3c08391076209ec78b94a71fb10ec678594a71f0909ee1768464815f0c6c34c8371087a1ad410e8681090a259426c8a191e2a173457880af114a54d2057c31b285a3954057426d963609ec7ef8f8b07620b9cb33830720e502be18d8b8b015e09b4b2a8f7f1fa60c1c232c2e720d510f6917848d085739bc53443b1a1a64264853891b29a90bee7e9821ba64241f20b5c21b02d63d0c17d90c51fb65ddc04590c30aae42942bc83b126ca34e21d8c16b04365ddc04580472a42594a17dc21b07d60ec210dc16b212a0bec04788d901863f6c860940710161e0410191d701ae3d0c1b6917f2cda2f0c4cc88f51f0e067ca9f821b00050bee0b590951fb6158c18d8699011e227c46391d71e8600f46e483b11f4e0bec36186bf0d720874863839b1002202c40387630f7e21ac2159071093240b421e8565218a50245e18ca71d3e3e1a21ed0bf2cee42947df9741217a545c8da95a10b0247ca17dc31b011e05ac7ed90c301ae42547a194071016200c3cb87810eca24cc816830720e21f7c7c390c105ce0bea215d0950ac6431c1749460871f238c66f82b882d7023c413816a85a71f447f1421d8b8a36b20b5c21d0636023ca0486992cda2f0c8eb889f194e05ac36186b905a6022c2468b5a85a73e9c4ee416b82d60ec47d3821d0636023ca04838f07ae227c8eb86992cda2f0c65380d708561aec2328c5b27f2186c97b82d31b22130a169c699113e0c441eb837123ae36240fe84bd2a2e122c1f5839f1626245c169843d1ce911965ad831b2eee1aec25e93a5295254bca16442b876205ac7d3821d0636023c1c783d9113e035cb3686990856316c7df93f90c36238c97b896506221ec432f96fd08c910ae10e8b5b07625ddc0b5831b011e50241eb83d901921a64b368bc323ae227c653842b091905ae18d8699011e59b4a048bc323ae227c65383b106e20e3c10e8fa700d21a1c25885c902d51a1e04780d728120ec47d380690d0e316c7df85c516ba05aa343c08f113e50241d8805b0782544c29e976707ca114c5ad446188c25d9a10ec31b0d32023cb3694091786475c44f8ca7043a1b0cb7a8fa7243e1ae41d8868713ce022c7df970f209612349178495892a2a124f3cfa7043a2776bbb96770aca0fe2343c069003e5324aed816b1f7e123463b89e718e90b3e14591dc843b0c6c34c83710762023cb3694091786475c44f8ca7071e0874bbb80472a420b3c35d83eb1f7e0ab4737916c859f023c44f91d7008e02344ee95212eee0ec47d382cf2e1e4fe430b88e309620fac58982ad2a322bc481542cf994a576c52b8f6f02463cac7b5421d87620c6c0479409071e1a64b368bc323ae227c6538fa716360b3c10e8d3d0d0e5c3c9fc89232cbe0c441fc865f22c51a1e35a86bb0d320dc4b308da913f6297c8d993a52952) (q (ReplayFast.packedGroup 6 0x39928a6d0331b5930966128441289e44ee7ed90c304ba3b5289ac21513790b4e8b8932105a544be49c912b9fc24c8484d51219fc2436412e8eda97f351348908bf9161d44861b08347188d446662a8c8d06b62c325b3c8030eca2d9a110c2212231447e6068a271806277c60b5115a42613e44c38bdea21f333c18d859100dd01763e0824b2ca2017420d510998a62fac9828b0aa20f287c5b1842516c143f612e82e121f9440e1db8fbea203385424549918dea3392372c6e5174103360668990a1ff017420c50efa64244aa19ec33d15d5309e27c8c27223e2f5a875c57b2dad3c063928f00a1cf0c6c8d98494a1cb2f4c5388c17144e2fdc59f89f783e227da854cc15182e289c60190a7884a2282810cbd3182e289c8108c02a0c3181c97e5041982e405c81eca27084a3052730d27f1cc246ca81cc0132919356e6dd93211ab504be57a8c57025e30d2818c0a311d540ae2b094a304512f565148c0517aa307c810c1f7223d407e63a8c4d18ee22d4519501794e22f4c60b8293180529ce5148c05183e22d46038bd714e60a4c6134ff7a2064c847fb432f83ca0cbc46f415382a60c42803c1a323993ff639085610aae44d27deca3d191a108c6374fa798ae2fbc6468293151d3b9617082ef1dca09748804f9f918e30927cdc4bf077d3de663c8b0509da31ca110d10f21d644241108ffc9eeb3ba47fd9321220d222e445963a9edb3ef45b54f5589d231ca795ca8516b601d45194e758e4a39d278cc22b22f2330425687250c653b060c484e09d1b0fa48974e758e5a1cd421f4e61a6f254348da488b911618b2721cf9b1c863982460c3b71181390e17390e51c8640e2730cf791eda3e7c721c259264138ee2448e15a3de0ae2700ce011c2a0b94bcd4e15a1fe0b8480b4e01a242439c1748ff88e731cb439a8739087d119623282da9bff2dcc8bc870e8f1b31dc519842518e90bc6178878c86c70d2c1b18c46892f0d0ca8242df8b960cb424b82de9b6f006c2234dad9ace38524ecc1f913b12ffe5ff8b2e96233cec84180df1d99027604e8b109403042c5004d919ada40f2483cfaf164e241c5964d8f878e1c3a6b9c3b70985358e19686e69a7b2cdc27c8b2c869f2adc1a78b9a9a431d540148cad1401336e847908d0de242220aac15519b533b676a8fdb21862da484a4cdb81a25872347c8a50d1d2d1666d8c529257073c49581ae95472c9c5518b4499bb164c6f84aa386c62a8a092c4ef02492d0e5b08b4d154e2d7c27588a0967b26a48c645839c86153c2c190208baf15742eb82288fdf2d0c5a28aa30fde2cf2653d72b09292b067df8ac098b728cc63a842118c930f62b4946498731574690822480bf017cb934c2b85ba0ae2612ca1f169a2d644ef8b6297ff287c0548aa68dcf172c3734bc3821e0b6a5d7c48107ed2e266158b6096ff59346ff4b738c3e034c1644b4b81522c2a599c58721dd08be004822e963715a40ed4acb9dbe3a9c14e8e8a80f300dc03c4ac180c212b2556c5d50e821e9a53ac1f32c7519be33787b294c312945564a5f8af6536a52bd1fb0fea21d41ac91150a1a4df2520d17900c202024f3c4ed148127762c793a493330064513458fa36645e425384a90b1e01824c3c607174125ae2b496769227031cac8490582260ce246fc10f05b9236689d9565229922964528c5706c22bd206ec0dd18e91a6e35a89fb0d3523262a28b7e918f2d945a68343169122961aa95f490ef315c62984e918a1219663e8c8109d231ea402cb0b1906261c64540dd81ba31323e1d5db0246295a3d8d453187230622cdc9390b3500ae0158c4c8b4712442d1478d99da3fda39dc41f2b751b96303860515951a6e3738da88d0f30145ff8c21183a2b7440286cd09de2e22330cf9b1ff9172638187010d3917165ae8f9c8b4318a486d45978c523e422b1c7390e561b1226ed2d70f810bc67c382f1218d136e8548f6a821f043c80f4437958230f45d743e593d60ec6308859286db36e4a95426d86361d5c34c86c4843f30645fe87ef15b5087648b841a82d748d44b240af8ad62a4438085fc811b309c53a84b3184901be12288dc80b3155c43b4003a81205ac04780eb120a01bc0228bc3027202bc23f8a9f096202f40b5808f01d203ac0468057127a065402d95212cda046406b841d1f4e01a418d86c323ea1a6435986c12a12329c6c78adf031217fc397864d0a8a47ac422843107ca57341fb80590b9e0a2c39d800323b2298427c92fd067a2d2a001cf5516e6000c8b887811b6d02be0b5808f01d624140378bc3017a05ac04780e901d601140468057127a04e402d9521063647d434c9509164246d424183ed07ce39bc156906110c901be0b5808f01d602bc360821d015e1b04357816b011e10c421d806f281e03ac1b895091226087c13684c2843f05ac047806f015e0c54a3884b107ce10ec023952107da5ddc045841d1f4e11bc9098ec903c63dbc2cb8f2b1975078e60a84f9180502be0b5808f01d602bc482831a82af305453884b3182102be037977702d6503c02b808107ce023c21d80472a420fb4045841d062a1a64a848531015e15bc15683a31cde5cdc46440af82d6011ca9083ed2eee022c24382ad1cde2cca037c0af0d76023c0b58431087602bc03780eb0d6a0ec410e40af80de023c0b5843b03c610c40ab80af01d6) (ReplayFast.packedGroup 6 0xcb6097821f0aca0a2c36186b90d7e0c649478381184616bc0e6832d1fd61252196c0912195087e09786c3025e1ae410f856506360cb407894cf083a0fa461185af03b63efca1685310906439c751432d966200a410f831b06e204bc35686bf0d7217ec14582a304d223e43d88c2320961a3c1398fbf114e47cc2fb832d17aa590415c90a90266125247ccfd31d9a23e417d4b31825e087c9264505a10242242639084843f04bc2fd82a30b8600a412a856505161ae42d3850505f61ec42df8187066e5684241821e946b0a2c13993c10f621104a278ff693f306840d18f0c925f586c246428da106431c1778fda825f04bc91c828c8ef3306460a8adb2f562ff2146c12f104e179c2fc85fb005204bc2e783150eb20c64492928f0702079c0e681cf166224bc20e944f220e0a342588e3d0ef210946ba8a8d161a27e460b4779941228cc25989652e3a28d2146c779084a32345468b0d051a305a497cb31005224bc2588ba11c792cc651c8b3116c12e8633684b1124a2e846ba8daf096636e41198aa7160a2c1c03a896501023b541db84409b7312c48728157181e36e478c82c69b5f293c1198a709aeb12c45478b0f16ca31e460c80bf00ea048cbb393e3242e3a725d0ca15147a08cc513492f9f3a24bc51c8b3196162a2c6458c1513f301d41b08ecc925f1de4497807513f21d0caba929b17ee048c57249f9991a5604619492f951a2a3c5278a7109de0d845d0871b1f311de650a8a3d14120a345134455a8d227e215ece5d09550aee0f787c0848713041c7412f825e57c4121425b9d9a422c813825b14bd090e2fd85cf0486099c151903304d217dc9e082a3206609cc7cf4243848604bc2f382bb0bf6090c15e87c105161a3c83f8ecd21165cc47e942bd848617ec09782a30b860af446342bb84020aec151438f8eae38f215ec201057706cc92a892e84870a8c1218455045633042fd9135025e0af43ab910f13f6458a121c77908aa17ec09784c106360c1c1228243054608ac6609135051609cc13a82bb0f620e3c1008d75005e423c83583ef1fa51de622a826d025d115615185fb04aa0a2c1399228871f02441c7421f98f23134607835505f5078615c911e829f14fca8b814e825f0a8c22a80f1083a085c2e78b31099e295409785fb03c212c488491152ce107862fd812f0546085c22a8b31099e087c078841d01ae0a2c8ec8dad0f8247748b8891b0736200440587630ef21efc0f08229114a3a520f0cfdf1fa63f5c7538fe32ce20144a4184b300f104be151821708aa2cc426780f1083a09a42e782730bf641d455a812f0546085c22a8b31099e087c2fd80f1083a476415e827320ea51a40f085c3051617e41f48f7512721394391910f1c792cc622a946928822cc42588daf08aa03c420e85cf14aa445463a4b319b5e087c151845501e2533ca3482170bf6510420e828b23b21f042fc83e9166224e496e8cd520ea3fac24a90869b5f0a8c22a80f1083a09a47e582731b5e12c42fd907515ae2ad26d7c2a304e611547e580f1083a533c2fd91d920ea421c24a97870101087e151821708aa087c2678c258bf6231e12a828b0a0b1a3c17d44cfa8d239940d6412f89625414097421f88aa03c420e85cf222617ec151826708aa03c420e8269042e3f2c1398239047602443478ab50096087c20e85cf0bf20fa46e184ce88bf085c11d82bd1ac1115615182690516173c22a845f0bee40cc3fe85fb118e30943d8868f063606d4183850508fe5c846048bd4984b467c1fd8c248a0b0c1c10b85c30bf224943d8868f04f2457436281b5199e04cc0988504918f09a42fb87fd2066231c35d8c0f18120c1c8e996511d8930262a58ee51fa20b947f348c7a0661f04607903306360c1c7df8495210e3f7c87e8ed88bef2d345b18a1f27d62cea22fc4550516173c12a85fb229e0bec2fb92130d761ec482091eb22da117c7ed8fd71d4e3f5402880df243517de145845504aa0bec2fd85cf2c72484c347904122ce0204287835503a5117e2e7841d08820fa47d383fb25ba2cc46d7835510ed115615185cf04e617dc2fd88c708aa117c25e93a52449117e8bf8455854609cc2fb85fb0bf2173c46382bb0b86085c22f92252d2a164422a858e88bf0a2c15182730bf6117c3d8922918ea420c774850d203d117e14582a304e617dc2fd85f90b9e231c15d85c3042e3024b4a85910b1e153c22f87b1245231d47748f559eaa31e22fbc2a304e60dcc145825504ce08ec15e85f724531ec417d45f78b86085c2fb8d60a44b173c60493f90f623092463d0332782231c6124c0988820fa43874987930e3022909c267062e52da222d1710c8e326c7ec84451e2d47767ea909d04ba3b3a8ecc2672299474e18394cc85c70b8c13d8fd0a37f45b47f051b997fa300c1a08adaa2db0bbc8b651b1a74a46cca5b519f8f8236be7e9908b1d9a41fc6d7852ca3033ddc0ce8f28a213484c52a91152211307620a841301a25922602cc052a0a30728bfc4b1203d45be7f3916da64242820f7d2b500ca07bcb4282c0a29f3c5c9908f3ca153516c0a94a5fa1163b3483e8a5f204d1da6028876897ab580c8544b31a24244aa267c9391f4a133c83148f791ee2f5256bd5051899201684e8ecf1faa5cc484844cf94aa3bdc64588051616320c5458b31099e2b5a732c1310266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40bc7a38e09016649e20efd193217d04be76a8fdb214a430483890b11e8642f401a805128d504360868d1c801b04bc006802184ca000a006c12f00060c64612800d03fa2c8c097400d825e1a6c10e81df03c215ac00682a3036a0c5cb05802927a6461c02a83f10cf600848c891f6843b04bc34d85fb0d1e4edc0f0825f04aa003414583172c16191c3308e4323463fcc20c8ff483bf04bc2fd800d04be078410e841d0516173c34d81b50d1e0c5cb05827303be0e3a139c28b0b9e4f040ef911e843b00a42b593b727a61a6c02a91870cf647d422083e90439078618c8029025e1284042827903c2097c0068c2524a22474061890f28aa538c08583370e5a1cbc36f8272894304bc4af8c2503c204bc006828b0b9e06d412a80450d3604e48fa82fb094200ac820916d0af212147ea4279863209e2169c6972b2509e613c812f05a603ac591438f9806305c56d930517a509e609782d303c2173c04280eb01d20e3c20e8317054600a480b82b904f2008c70b810e84f323a413c82d6871f04d432580231c2d0b4e097895f083a07842fd828b0b9e40847d3825505f645b4adf91be84e7164c4b841e1825e097c9e085fb0b9e0a8c13a8273071e078497c82d30e4e4a3c18b88e30d360b5c3d8911f13ae0ae4a27804513810b4e49b93d305a511863978e7921e50786134825f278201a40f0952b23ae031c3cc92330e5e2ad4318831711c612c423087210572440459584c28e43492446641e184be4f049db8319062e41d40f0438f825e0a8c139827504be4f0401482770bf6173c2fc892506321cf4220869b071e13048c381b520ea1c8239ec373010a54ac04180eb01d223a4397873d11fd1c8618b8319276e078634d82d703c11a6e00a95608d0f3ff439090030aa63ffa2cdc57b090912867eb932121210dbe1b78df2890b155470844198af21f42169d455058d055e0668418805742749908fe2801b04bc169800d0d76055c097800d00b600acb098f9a805704bc006800306325de40ab85fb00d2173c01584a1097a1214a24853f0b364584928459b86321b0425880910d0e47cc2cd4687862e0c6416c82b90d0d121625895b3090a082a250c4b100d2544c5e595b3090b0f5c2cd440f92725ec2015c157025e003400183192ef21b0412f952b0bf6107407580e92efe10c425084bd2892574c29f802b123a5102015c4b101220a8c207802b180a008c13c8c2a88c330545fb8ca52aea29c20abc12f001a000c12f825500b617ec14585cf0112011424286bb12be0c5c23084bf097a23dc14581572f164f041399455289e41d47fb4665a12a4c847ed4485801a1aec20e812f00b600340448045002a00a4001825f09620a2c2e786c112be0c5c23084bf097a11046b993c112e229cc15c866308c70dbc16b446180b60224022802f002a52a429f82db136d0036006812f05a759848ff83f083bf390c7e9400d825e0b4c02d85fb0516000c12a808508c2077c33291d72ef25bd435a88b7001a5d9c9f18a99035a44ba006d6f519de475c1458bcb001a544c1eb81fd225d077e230812f00060b4c042825500b617ec14580e90bce0fa421894492ba6544c3ea8151063223a4b0a81df132a121483a84531ab61a6a0efca99017a5d9c76081df0d351186097800304be0b4ca958085146a199423084632ece547c246924924a25c2473b44639796544ca5483d70a7e231a230c2d3025e000c12f952b146a17ec02d8085063219942f385f92dea5de4362856314965d9c23194490a7e574cbb383f114c2008c2304a6191d20f7c2354463876e4ec4af4854f08c60cc2230c46121e5292e8eb800d03fa12540159086946b04bc001808500b6107407580e90862574ca8983190ac628d42468a61090528d62e79112866300b40668e1c85a70cc4014812f00b617ec14585cf0006095412f8319062e022400a8045146a1ad4b0585e7149622dc4b285731166410416990ec916f1f548b188b70785292e35a977900b60dccbc681572f1609cc4fd81dd0d364f8c8b14a3580b60224022802f2ef20a2c2e786c50eae28d447b848923de26da51aca3502ad23de8f588f721923dbc8b7932114960e52570d0ef2015292e5b38fc2881f0a8c70b8ebb29c50cc6097895f083a016c2e780030112095412f8317002a00bc02285f90bce2e8435a960b081e10b428e9449039e15cc41683309183292c570440f825e016c04480030b9e257c12f80450bf65de48e085f90bce2e8435a8441081e4f0446043318662405a460c029036a385ca7182090e7e27ec96f8df51182458a5d0c41d00520e3c24684412782444a111c65105d2528c1114ad98aae4f22006cd8900192b163a88f3694972b1456c82931495259e13081da918f120c497846c82af4ad40ab40cfad2a033c06983be8bef3b841728eca83df259c19c86df05b5055e0f780650a665562097c12f0d86055ca1a85f6914b10b4b7f45f78bf6055c097856505161ae42fb81db247247ac47c8d67114a3c241ca802b101622cc3c0890b07d211122fbc1570bf648e4463432da4463b3a10fcfe7206e095c7704157843e04bc35f8319065a308c0ab86b3039a0e020abc21f051617ec09786c306321afc947856503b617dc2e286b1062a1ae419681571c7645cc47c8bf92e4224e44854b319cc63b1a2fbd6412c7114c675380df1e2d) (ReplayFast.packedGroup 6 0x99c1569469035a533c1a5823904762bb48fe96a31b22506406b8081176e04da576c41d0962119a1a5c0d724260d2c8fe80812d462edc6c8813686971074258904c826f137409b434186820d2c576833f15ed0d2e1a58357186d30be963968319a90c4646f83108deb1bd469490e29763436c37990dc9733198c6b1873e950f2e645d84a77a5fa48020a6cc2f150e053453b4ccb8102125264ac55d25c634e261fcab717762e0c9828ba6985739bc6c6814886bb0d7459f4bfd989a228463a433da3722ff41a9833c984f0264b6c4c259b2a003256bcad718e93076acf84669837303c5ea8bb49823392489b4ba98bea301a5cecc552a0a322255ccc8b2a0a315a1a0cba915720d045ce4c07805223bc7b040dd9afa0372195c09f0656377c46f4c058e7212ba5fed61715e91c86390885897f32f54ae18ab686bb2cbc1ae8aa697ef119c48d81e317aa41f476694ff20fd2f561a8835d15e901e601b943b00f10d8e46685ba869f0d3c1b18b0f069a2baa1a7c34f17790d7e1af8aa296ef00341534b738d6a1aa471a4b2ba74a0b245b995fc815f1cb439180ae8dc350e492982870dc2137a55ec8930f2a339a53fd1251ff63e9446a90e8936f2af44db46ff8dfe2caa517c6ff14fe07c45174aa189da13bc5bb4937926e2a8253fc6ff165629fa5e8c7430a292f3e71c95fa9237246c7ea855721392f26b378fe288af008c22b8aa49787430c89490a4974b23340a44ba18a96100250cc75514312d9e1708f7c967315541ca4b2b83f2376a13dcf7f04f63f4a231c46319bd1a1e5cf8eaa888b1a1c8ee91710736202c3c09121181224d422242c3a56e381c1614b239fb648dc6764a19abba19221afc93706be2ac2350c6a1143129361c18385224d28165028a4c84f33d0c8588f8704f24302583c4fb09fe140464a467b8eaa19ec49d4b0187da00324afc95f01012be61f68ae38be6003256cc973124a286255fcf1504a52ace7ed908305da3e1a283d027033241fa144d1610a0d062e011818b051129ce88e857b2075041e09c9473020d1e462f9808c8cc3198488840fd81fa1e42096d11b222e3d64886812d1f4501f63bb800900f925463a0895080df18740374a718052462a4bdc02912f50d161a28ba494c31d14b5a4a4b9cd23af2159c543056509de0148276857f171c15f4a43843234fa51ac2171b3928463a38fb693f302146c040538632014a4c6c74d131927062c28b0092a3108c66547078ad6254237cc74d0e0d180e1aa86f88c03180430187b2830b4da40d98185088d26de5e78bc909da2afa4b8d2dd0db24ee4223495f83aa07748184935926a257c4b8917a930f56b4ad74975858e368c0eb926484df025ca47924504dd25c612e8e8b05323b324afc935264641f414c8f3c926b3f4c7ea8fe71fc23f4437a8651126924feb4188c912ed24de1b0835d1671243e5568c1a921324a40d945078a0e04c2482cb95156613bc5c9434586a20d141af8c3e826304cc098802c91ef0b6c48282d881ab035457c4107820e12ba466c5c32b924d0a45bcfe7211e0a647a748878b864d0cac88bc32b91044e16d82d90226495a15fc2bf2b211e662e1959085cb0b947e842c591fe0b123bccc2717a2261c60347398e4a1ce239ec7252c4d137626e88872b363dca390c7e3277d19867d9914501fa402c7af8ad92291164e3a4837f2d4e1fdc0e289748a0f061405144dd9f4633847fc44a1a34e105430d83c2871f40cc1339106871740f460b408d811a00342b685fb07161d5c0da83ed0a321304250438b801a17ec1f5808d0ada0fb40da84a107420e441c5868f1aae0e3a1c5c2f10716420a250c3a307221a3c1c7441996162c1c2598a4e871f2c447e9908f1efe0bcc508421d843a42fa02ed1790e1e01721c5c24915c50dc620b87c1183909e609690bc84e7033448b91a68493431c37a90c0843b3e1c8638fdb05e63e1c8638ed51fb640b42b081610a0d076e7638f3501be416206ac9f9071502ce76d80df1e910236006856d011a09cc23b80d500060c6c1b8869901660fb435f83eb0bf63b0482585af18461cfc209923b1a3e242409740b3801a09cc23b847d011a035418d91b305f2000c8fa81950516238c1f583ed03b640cc5ae80b283b7000ca8e84dd1f5604ba06ac00d011a01242b680d50d5a0c6c09a89e5020e076c18840d5811a0034139847708fa0124014945d11c647f41f5826d063604d44f282d104121a640118107021219ac18883ed12e2137412280d483bf20642708249127d0236006856d0052077c2f39465102617ec1f5804907da4a8c13285950516173c10e8ec10262459c73991610d7e1ab418b89692ece193413c8d7b19be0b5c2ff893d03ce0e3c2879633011a32341aa8b112102421484484c714850e3e7a3908721ae3f7c17783ca84f3169c335872f234e017c67d812e843b00a42e7813513ca0b4401186ad12d25bfc0a885a70cd60ac4a3c85bf082641d467d89d70ef1077e00680490ada0fb4b8381df1d7e11f41f589e522ce39cc145821d04ce4f4c69d805b289e12a4852828d217e42f42488c10843b097c0f0821d1daa3f6c85297312185077e00683ed07d609cc23e827904be4edc9e98e731a76016ca2781de84f3099c0f0812f2dfe087610e944e84e7100c006421d91c6104a0f0c065082e46c2059ced921a6)) (q (ReplayFast.packedGroup 6 0x2744517492f924e59f2486c6db0e1522a6595870e863b06d49a788a907d24d3c45483e711520c743a8934f24121f6e2169536863b1f6ca88850b0dd20c7435b891a863b2bc40ca831d121a45c4497490d95e23cf484f90551faa38dc04b803b29210c760ca909b21b6417418e8f488fb7142c3748195121a13dc426880710f62da43ed90a1213e33c482a47db8fb61f4c8714b699e9e3cf42af8394921b065484d90db20ba24347a448a9aa2222a42fd8b6885030a1c140853d0b8e0dcc4474b6996d247d45da4b69a69e4fb4a888517185606ca56ec03b294a2fda514c03b006a3a2a4f7cbb3174e288c4ef8bba925f3f041cd48a98e1a551c1fb431d91520c72487d48f11534ddc71b44018eba4a52029c5330ad615b42f584010f5a27bc45482070882243c069861f091a24bc02982c6921f27bc1f487ad0bd622a410384410bea10042b5856514524b7c4874a298632187c18a8dff00ba4652487c70f121e0c545b880ce921f02445da82b91842307c514890f15b922a62b687ad080215ac2b285371a620b4404893d30bea36444548ecd20fa423c7e9908b125e099c5b494c322b527be2b2856b0f5a34fc20089ef04da32dc6984cbd829232f265bc5650a6632da4f7c5eb0f5a34fc2b6856b0802159429985f51a5227bc65bc317196d34fe2fa856d0f5a10042f5856b0aca14cc103831913dd32de16893d31a9927be04789ef05a2093c8198bff143e2cec5b18b611fd232da4f7c48d16b62c145da8c0f13de28ca698c5f51a5315ac2b684011b223dfc1c8908f1fa612341798adc94a32cfc5ff89d4910f221c0f288cc8f5b209c2b585650ac61eb42b5812d11511eb620085eb0ada15ac2b2841d0b9e03ac07480031a622c7c12f848d11c60b1c5284401880217d421d843107d234a40fe856d0ad6159429d85370a6634c43d68a5f03651eb60fe841d025a0c6c8fe92ed28d21eb47df88c71a3934c62b585650ac51cae39587330e1134a641384009a3f0c640014a5f923a000a200c40114be075c0e7805527a606ba52fc5eb0aca15ac200943508820fa4471841b2e0a06d229ac3170005100629a856d0bea15ac2b2853714be099c12a81b528fa10046ae854a9a3b2ff47aa8c7494bf14d4454c5f50aca15b4a3e88a9211633ec9108a5e915315b42b585650bea0fa4a3e84450a962cfa29ac5eb0a6a07fc45482070882502c95a48a99a3a17ac2b2841d04ce4a848198b6316762cbc5b2936911522d2268ec5eb07d2081c2208319062a0172683c0452ac533ee29b85331a612bde0da8af7156d339e8f7943927a9258e9e095f2927b3f444b19024862324f41884ce18456330410a924699bf2c445114c3f9a0e28b261bc0b522ed2e160018ed89703000c0784b7d88e651ca5bcc4dd0e7d2dd600682ac96e31a5c8f791331536232416d4b2797022e1459349f393e6267207fc0ff255e501a4a3c947249d2ac600c8c5485630ac42614aab859e0fda235cdc108d52a8625f96f4824b04945578b7d16e2114c5504125824a13bc2758b7508a62de2092caab1562114c09247ab86ce02e43d54c138aca35824c1cc1313061f7cb33963898271ae486b90991fbe326c177908693074034b1c451d88a6260c28e872d2afd2fde01d822484a752dc87f8252979b2eec511842517712ea6632842314652bbe2f8800c95770edc256432b86563b7255ad0771d9609747e8436986d20d946144a7f861e09324bccc77189a31944ef8a328b573c5c745825d1e95119e55a95052f25030663580c117d50cae0b08f8e825b03c4233812d0d5a1afc54885ab0b4e00645808c07133904b607884670656006458083ed025a27a4218843b083a2aec258831904aa035c04882d1097a0efc5fb432b88ce0064580831906562aec6c8432b825a0c5c00c8467160223248b983ed086210ec20e831904aa0cac55d8019119245ccb4185cf2e920b443e78253187e2bbc83389790b363c82195c31904aa006406b80c7299e509c133809100ca1acc5fb8bb70a960caa233cabb063204b404882d114fe2ea415694cf01e239bc20e843124ba119a5d4c0f1025a024418c82ad0862107453f94cf04ce39bc03284678d66119a577c019202d119e5db8466957707f4a3481b280f701ec92f8cd08563031ca9582b114e110deaa88c66868310dc577873b068129fe21d83f908fa369a482c47d07ed13762e58284826f1cfc1878d42825b006409b83190b4e16ac36183170d5a1afc6d380f11aee533c5d4812d180e38d2096c0291a6639bc6c88abb07ce24148f78a7f09ba04b25d4c01916020ab257bcaf7179a3d8a57bcfa31eb2067c88d49e980522a6c8fe89e92d452bb660a8adb180655ec6094a7f896229fa09bc13701e129fe5db831723de5d9a3e1c0190f85241615c890514fd24d61ab8b04891715b4006445598aa2c3464288bb191904de49a960d126a47bc57b8aed026e173c20e801908aa2ea46bb848b14a12ea609b8aed08aa099c49a91ef15ee10ec20e823b1aee533c2458c371752364261bcad709625d9c24a44558032080c9189683036e115249acaf715da0ae449a8b8a95ef0fb409b4aed826e00645804465860e119222ac45504cd1f1e3a487c68657303460c8c151806305c30285d513e90796184832b03c904de18c813686971bc477541ada3fa5a8a09bc43b1cde) (q (ReplayFast.packedGroup 6 0x18c2e1899d0b7615b413a8467083a12bc0969121036e2dfa257d0dd1fc2426c001808504aa4c8cbd882f313ca3e32233d0c101e208d45fb93c084eb16ec2b682752cca09d42dd856d0b862674127811500c6085c13e80c712724b04a1c80f1170223a411a882d045e095408b82b9178509d61f4841d0b86093c08a84b104d209d496e8e5909ca1cbc6d18bf7036e41d42334275822a24e2127c11500c6170c13a84af0b760a149a185cd0ada004c01183f125ba107421d824f2a32095449c909b1fc2437499182f3026a3e32127c5c3050a006cb41899d2936018c5b4812d0406093c8a644af822a018c2e7848b001a0fac1f680f117024c6c1d1869306322dc48e29609020e0bc617880d5118109d62fd8274847f457c2a7823f05b509d69a1806303cf1b6c7b0411583ce07f42e1940b018e0dcc0fe8217284e09d400188e9021204520f3c5c3241a5102045c2172872531c7e240638ad6079c2e185bb095e000c0418217001a0faca3183ed28e2522493a8cef113e20446d3808b1796018c255408b8042022cb048235170e1982372c08303fa3f3a0f3c5fb095e00840f344af8d7212ba2dec28500460b6a257c56b06c6079c2dd43f3818e29c21b1caf901e1079e34082170ad61d342e1870115b225cc78a83f3124a19e42e7949b06c60a149a185cd2b221cfc2c4932712e24de4011903924b2248cb0594b5110e0c5c0f38b8120660e4420e8b5d16da1b9455743f38ad6170ca31800d06c60a140119409062e582a1e0c5bd0c4108d60b6861b020e006420e959f046a0b3c1f9416d80060c5c0838019083a05b4001808511a6227c0418021194a12bc1e08e0f0a6614f4b4187c319de3eb23e1c4bd2c8512be34b84ad095e1aec5be8e148c37107444f816d0d2e186c1d185332892518c023816d003212b42578b7d194a000c18b8e148c37000c023816d00321074010831702a20a8465282db00520544408889f026a1f0c7f84437818e22aa083c4370a6a000c0428019083a227c0b680210c363294083881102a20a847f882db026a1f0e35a82b8820f00640018ca502da1a5c21b8535010a020c20e889f28c60e8c17a8533054e5124257810723760ae230dc01911a510de20e8436878b12ac1e284a8846b10740b680c7105a08d221bcae307f105b600c95db1a3e532c0b6879d0fee186a0b6cd1f0032234caed94cb03e610dc0a3841d00d205b40b2849510221f0c652461b94ea47ec64443bbae92290a11ac48f00324fe421b800325f200a4157808504aa097ca9594bb0e6a0eec011827504fa47e43f59027046a41fa1ddc003010a0064474959311d61aec257811723120ae4652438f969e186c8d381cf08260edc2c285910a360e3c757826716ba42fa1c7c61b234e073c28d8b4f08260edc1dd85850b22082c50c838e970f035420c4b5598a6109462a4b4f8c36104c1dd820b1cd60fc2513ca2701522b6a5a0d15717752cce9e0859127f12a7e04c8d391a1a16cc14e8add09da325253fc6c300bd296e2ab862923523dea4f3c2550005272606f91e692c706d465e487382920ae45c5427985e209e23eec6cb09d23e623d5c4ef13cd1da621684a08b4f169c60346f599b61bd45d846578cae5312264c93324be1322367cfe11e920a7486d469388fa024233bc67708fa0e8c29992c529e6130c0228e31020d19de34d8a9e869b1d6c94f4345868a0d346058b95067e30021a6c6e9170e0d341ac8bfa8ce71d5436286950d26510c2f58a34882b104c15f8414857b006415e8a5a8c77579c246445b82c2116a2eec259207d163e55481231681107e302841f13e90af65aa8b53169e07d439d415982b2027215ac72d0e4a3c5453f422d8e4a0c2c23141d18c9e19ca09fc0310ed1017e2d6805e811739d4253405f8be60064047805f00521784490405f8c7a04fc2f0808b0bde18ec31a80190cc627ec36f805f1b4604bc18a87b11622152c513405f827e178404586df0c6a18ec4fd89fd00be18f400c8af3090607420edc14919bd07466208bb514662f9413581da80bf18f4b6e805e811700a4439405f8be60064045863d00be382409f863b0c6a169435c89eb0cc61f747008a20825f5afc6db8b3280bf0064045813f0c7618d42b280290bc2017c0978e75094e27f4490412f827e00642f0808b0bde017c1f58b5d0c6a18ec00c8029124227f42d28565114e251472f86b90c7a5e7c045812f1e72143451c960313922a2a09fc63d0b5a372431d81d10bba374c33b850d1bad017e2c285f30d5a18f431d8635045a04fc4b183eb13fa0af402f422d8b0a27aa09fc5850c6a00a42f986ad195a18ec2a2858f050608b409f87fd165e2d2459d826b1b2d04fe2a28635003200a43568cad0d7218f431d8565114e0cec4fe85830d8e2514367813f090631d463c8c4117ca28cc5da8c7309f607e41a681810f5508b631a863b0b1e00a42f986ad195a1ae44b1833b13fa198c771848318f230b46208be5176a2d6c638822d0d220ad24b1ca4b0ffa2cba2c7c37312c6033c4fe858e9967098458d4c2189023afa60fc1a100092dce024847d1d7d1bf62b58b7282af00a4022869b02ad08be022918880f308bc03c408b8dfa022a5fbc25f00052dc602d84bd1796022226dce7b1966136a5b4c5c32b11038607086d2965706d4a44968096272c4c71440e381c6) (ReplayFast.packedGroup 6 0x107437486f70de23b8414d8e8b189a1f544d0950512b61a5c75384b11d9e0fdc269898d04aa4694560400f960a173c1f48edb1d163b4c01e88bf0132200440588071f6220343c0884d01ae02c4007814307a60f3c29383fb0882188c31e88151db9050e63a8e8b07d23b4c04c8edb0b9e107426284e9098e31e476b952d254217bc9bc83fb189a31dc9f783d1188216dc19f89f4801f26d44d8850b087213dc2798c77150a1d043d781410286003a4ccc3ed16563b7c7458ea7053a2ed24cbc4c3092a3b623d7cedf198e330c1f4843b085a3b4c5198c65099a02ec0f887af2d55263612a800320650a7e14f919a882b4fe42e684148aff296c9b18d3884b309642bf80430fa125ee01080f092ef0ff45188bb301522c0a1abcbf91716300c1ab8ada92e301244f24275844609d24a8c5f11625244e111800d0df9242625e972a91e3430c2bc90a491d715742ab90de857f088c15f8b7891a702e44e848a983fe0c6a3fed3991b0d1e7e23b8c3c80ef0bcc03b4767870e02643b3424f849e284c502456384ca1e7a111c5631bd21ae41118d271aaa158c6f48da51b660b9c01f8cc12c8e37722b1cd550446349c17985610ac637743fe8d230f761bfc4358dcf294251846d947fd915209543cf87fc8ac735541118d2705e6158401f8cc104b222143dd86ff10d6373ca6094a11b65088e6aa94d31496088a1e5c6770d25088e1e58d7b1b6622a4a448de90ac6088c23e84031bc61bc46eb43cb9af636cc67b86b91bd20ba432883ca91831f54bbd48a9a9a6292c6aa93211b751cae24e94e48853265c39585a708511cae2b28429862e0c643a687090e5656b436d86d923fa2a4c25884c1085222a45768693057110a618b874d08521cacad68a93115222ae23e81b4915309545d048879e9a037c86247398e722a92093c03302c2049a41cc19f1e0520b653f812890235b2450a407b80a201ea3ecc0190be6288a3e1cb6516922d643ec8aa68f5b1a5c5db42f782460d4c17b47a786e2513a000c57919a20164437800129f11da60018e9c8e673dac4f3873328e23e4c2b0953b1f12193c785803b290d1ccea3884da80fb54ec29994aa80ef00fc691948100fa1ef2004d481001201da37fc7bb10d60bcc0e844af804a12ba34fc55d153d199e0f9837e8cc3034c454432f8e660cba16fc72305bd19262b489c08c671d4441b422d8e6a08b22fcc69f1575147625d851c8bdb28bc28586fe891717b424545c9870e2932031c01900c516f6014822b19821d3c47842c584a214fc10a8533058a092a28dc1f914210dce1b9925a830b07fc0c241df842a077a272c2151e3112be00d8cb888cf1b644c6445f80522422111c56104450cbe333832e85bf1cbc16f44578ad61722066c18900524cc497383d719c625ec646872f1d82063464484570e8611142218453019a28ec63f841b03f20e9441c8a8c88af062420e8449289e4b9c1eb872f031a5c34066c1cf26560332224c41d102111161eb912c88531b6c42243c992e65a8a1b1c3c709ad0d0600c82ad00c60a8a178c4b11b4d0ac62d6864884f330546068ca50842266213ac09d0509082e1568d908277012423b813a82db289c5c54107965e07ac4a88741165e2d6490887a716c2338c5af40d5820e12fc06a41078ea217d42e1821702da1cbc0838ad902da1cbc105410782da0afc39781070ea203542e182850b9a006c3b4946f0e120c7403191af2c5a0e448198aa682db1d442fa949b0b86085c0b693430db637da0b6c5f501aa526c10b827502da145c13c820b0db623bc223824502b109e613a91950db6082a13ac7510bea170c10b870115b1093e0f481eb03da281a105c7510e1105b63a8816d0e1104562e182850b9a04520b6c6db1166494c223811580265a5a083c6c301ab526c2e1821701aa073c08385f52df61d44216811502da10a49e289db15b2301a0b6d49b0b86085c9a196690db6276c6094115820e5bec1f48971085a0fb43a885f501aa08040e68207022a526c03185c3042e173c14293430036008cba486db1b9618cc1d48c1b12f10456a4d85c3042e496a083c5bb00a65bfa06ac4490b76014c28d406380c604546d3406381aa05b42dd81070042045403189e882db035408a8537020e0084031800304be170c18b88e323fa54ac8ca85bd2835041e08392310b860354489816d2936018c0c5c12d063505b608385f501aa018c4c3816d03ce4d0a0b6c2c7048a364a083c0d5022a16ec3d680f081ab0d8c580889f23ae000c12a80210bf20a2c08a806301ae170c2e78bf7001a0fac1d1944102da238c8fe836d0416041c12780d52ece492417840d58416041c0108bcb0832237406a818b0179093e8058f5f22924444803914682db0214010821723f248ac54b92330e4a1c8c39384570792062a08ad2c5022a2fdc1584115822a09e4127411584ea17ec0b682b1049e06dc20e81150962018c10b83ed08520fa45bf951d08890ac6127952b04ea018cad6427986e6018c096416d849e09d42fd81150962173c91980f114aa09e413e93bb02da0d048414279849e09d403185f51702085c07888e90bf6111c041808523ae031c1b985c304f2117c1f982d51c820ac213cc6db1666442c4bb4275849e0454031827508ce480c006856d07d61a4ca9d841702da09e2233cb0104eb093c1b981150962)))) (q (q (ReplayFast.packedGroup 6 0x20bc42683cf079a5bac27880070a4e344437483b5112e341204dc22f106e177c6f5835100a636f42af83d51a2a346430c8d1b0c7a026c30ed40719d5186627f84fb096a20f459c4351919e0c82117c445106e1a1c2ef8deb1a12386469a8e4f09fa13ec3e98801100e1d8c417884d2dd613cc72381950c3238cc1a88cd7045e187230cc6670fa6200441796eb1c8e1ba401e8313112e18647254897a4d2127429f8d4f1191111641b86871bd613f427d8897088a24d230cc4ff09f61862222cdeb0bbe1a1c41b84450aa6225c1ea895491ff13f427d96e6912f13f427d8d01237a3464403884d19f9111647f88971a02342468d85650c7a46f468c809b9002201c406884d0136111467986e90b75225e27e84fb112e24d670c91bd1c9e24d44034897912e255627e84fb2dd25c0c7134935833e5c0247fc3210626233e2a488978abe0f5241bc6871bd60fb42b6832106260de427e84fb2dd2206c419884d106e5b9c3174837a8ca11dcb7582fe8d0f0fa4315466789fa13ecb2d87d28c3b13fc27d855f007a0e6c4008807101a20fcb7484b51c951866b7791a08bd31efc42845df95f218aa222c4fd09f613c21a8c50109fe5b6a178c1f717550b0621692ee852b110c26a42778bd2177c52640ef97ca0d4407782c100060bc45548019052a52642fd9203299e1074218844504ee54ac81987350e4e1874aea8973106e1b0cabb84952c81111663a806509f212c4665435185822aa4a4c8c75150a1d2c0638003284e199c3fd885d18f22c1490e8305883a2e02178c2c116b503be1608b5b003231dc55480ef05e207ec0f98a9485e32a1400c8aa9058258ec3fc887f01de2ed41ba829517ca31d4178964318ca13e430289550962125465a85950d2e31e454d800306090bc6b1d87fb0c3e11148968c73256a494c178925912690bc663a87a524a6496458290fb181d03be5548be5018e0d4407781f3150903be54280ef08762a82077d63b0fee1e741028c7105e24bc4034843b01dd0d4600c8c76860b19e433f88ff0d721aa4525831b111e1b6c122868685832aa414a8be506822b04160866d018e006463b8a85176a29d43fb87f50fc621d418b8c2d028a4c3c35c86bb181e0d44133822b04760c1438c898118f21a2433f88ff19c10b0629a80c717ee0b040318619112e2ed230ccbf72a5618643978727176a01a4336801918ee30b454288cf09624ac463a8db514ae31e2575c57706092b061a08be5018e04b45fb82c100c639bc5da4aa997ca313410180c70632000c076483995522dac5a8873716dd064e9f881928c83592409b43c9877e0ef400e95352859088e21c85ef00525d7c32086110c1e0f220c9c19304461d4441c96fb07da2b0256ccfdf21aa3d1c868869f21652b06a44870b0dae1b6c4b1828700261a048c648398d76064a34ec69d08c5147e11d89b083271c3441c831d07da0fac2f785fb0b9e48e41ab87510a3e073c28c822324724c9c0c984bf231a25e400884a090731d4438683ed0a3212c42f7831d247222cc25f8c0f189a2c145428c77029a56aa38acea110723a5a0c9c3a1044600a43a88b3d1166130438a83ed13e20c5c0e688370e0a34cc2c385850d621acc36d942d15be053c0c946418872190255dccf5006a3ea2111c5f50ade1c320c5c22303152abe111957c82b3088c0ac409d8446027237ec2230df90c46111831093e7088c4f9412d844604b254fc2231825079611181e4826f088c09b4a9784462e620b5c22302d52a4e1118d209403088c50045838446160a16fc22305bd237e11188de821f088c0874a91844638d2057c223015d2a1e111923494e7088c925433b84460cea538c223199d235e11188d694b7088c711443f844610fa526c2231f59292e1118da89463088c6c24a2f84463582513c223163d119e11184668b13088c2c4459d84461672353c2230d4d286e1118a929433088c5484a138446286a0ddc223037528361118a0c93fb088c4fe49fb844627ea4edc22313b5198e11186628223088c08848f5844623d244cc2231131223e111888e8d4b088c35245d984461762325c2230c95042611181088e7f088c39f4a1194662ed40548b04940f4f8c229965c940b01d453c49f5a23a3b9c8828a7329b527a623d934093832e6c0548aea936b3dac7c18f8f2e623a724d8d6c114e11dce111877293332ba44cc49a187ae1c3a4cccab71b8a2a1a453c223114d20d63968834932f2edc74048159e4a3a6412b8f328f5f0b34472475f8eba1854bb1473789de1cda37bc4bd0d2e4f8a2dbc1470e9612ccad444f79cde33221e9c4f707a63b7a27bc4f70be62ed42f78c79003228cc2db8b0501523a2a2dbcedb0032003c76a933f18ea316c28684e90c263b64639970d07ae4bb476093a901a251ec46544f7801e3b5463b8e8b01e228cc5d4842518ea338c76d96df160a3de405485fb17690f4e00780f11466173c76a83d318ea316c2128c770eaa1aaa1e9c00f07a65b7c58244f58246303a007c00f07a7065476d8e8b033e050e0488e9c801f050c1f6800f1d9d050e582841d1dbe050c21d8439085a0c745198c7718ca3b6c63c8a8501761d0437b81f101ca1d7c8c18c4d0ff20df20a1cedb18ea050c2748acb18f20f469f88bb482872c14639814318f213d44cc884d1d9e4664b784143a77a265c7288c751dbe) (ReplayFast.packedGroup 6 0x1c342fa81b322c20f34014831d2b5a079c1f4952d08365c141ea826707bf35e47b041e787c617bc0d98aef079a095418e81e702920f7a0f3caef03ce59921f1c40322c22cac1f683eb0bde06cc18e847d08ee459cad68f01234e12aca278d03176e42fa1efcbcd0cc90f562f28585153d0f361e681b527e206cc0018f610daa1b6c56f94df138a2e2a1e9c18718550f36ad6870d0bea4a843a681b5063637f436d8a010e1a4fc460383cd12ea2e921e6c24517490ef626d8b8a876b3cac1e943af842e26ea0d9c1fd005245840d98a5f284d03ce2589226819303c407980c904690eb6ad9823501e10d466c8801912720d446458a391616314c5dc80a90e8a4c2405a80bb22ee31aa1a8c9391b2200641a884ef177a28f462b80a90e964c2405a80bb22ee31ba1a8cd9112722adc57a8b0f0e86581453087fb0f160d44a828323075a50c420c43ad95b6006450a8ce715ca5c849e189c086f345dc5814351803228549c59309186e2c0a191cc751f4231e2190c7550d52286435c86bb0ad600a433c88f314990c7e3d888ed0d1d0c4e62d8d1c85fb0c5c23141ff860e40720e1c5851a265c9a0dec4710e5506be38086a4827700d412b8224813704ec04d862b037a06bc0e383b4835f06bc09d41bd8c560c7c09d409b8d76026a09dc4fd09f6320c09d85010c5610bcb70413b83fe18ac09d839301360c4c14582fd25be0f5c21883f7005215ac0578c2f2772137c0eb84470cba245c20d82ff0386128c548875915d206f20e1c28b0e3a070c27f84fb18922f1451f8cab0cc24eb45f942ff8ad61c0c2f285890a9d0bf6189828b03fe18ac67c850109f62c5417f83e907be0bf414b83af0dc2366217fc50109f607fc17f8b1486270c4c315850109f610c4635431383fe18ac22083d706262adc17fc2ff03790c4e315844102760e4c1eb8ae307ed06f60de8cf91c063dfc1908e0c85ff06f467c819d0346351217ec1bd19f235240cf8e7e83ff06d40dec1bd01360c4c0ff813b07262a641fb41bd81360c4c32e82ff24ce0bf40de81ff02760e4c28084fb0db20fdc2b587030bca00a421f891718d50c4e0ff82fd05fe04ec1c9809b29f6137c1fb865b22c50bfe17e81bd03fe18ac09d8393013611e423f84df09c21cb40ea93e3160e10bc5d78ae3015d0bf6b8581bd8c5610b404d82fd08fe06f40e381ae837b0bf428084fd013611fc1038c5903fe18ac65f871f037a2ebc21c85cf1e4e326217ec62b085a140427e8c69248202420ffc62b06a210b40ff809106a21d5c28084ff254a12fc63341ff8c56026c27e84fb08f211fc0ff82fd05fe102425384a90e5a07542718c8285ff18ac04d847908fe07fcb7182fd8a0213f4117840918d2071e28e8725038d08be253873d095107fe0ff81af8c56140427f81ae83ff13f427f84fb160e0f5c65441c78e46281a09dc22f0a0213fc27d813b18fa06be2168c66827704ec17e8d2f19f206bc17f8e26835f0bf4117809b0a0213f427d81af038e320c63589bf2e46062420483b70e0e0fda0e3c22f02760c8a0d7c22f0276140427e81c7040206bc0c48312838f0bf4709813b1caa33e404d8cbf0a0213f40e3871709f6320c63589bf2e46062455781af151628e40e781ff18a65a9c1bc856b0ace38b47158d5f1b3634e21bcc3e3122e14f42fc841b180a136435342fd845e04ec04d850109fa13fc27d856f05fa0f9c1bc8c8318d631f44df972303120f8c48b81af076e2c721bcc2fd064708040d78189063f140427e8313885a31a217eccf906260bf40cf8dd886270f9c69a96e9103620fc1da809b09fe13ec23d84b51a8108be09d8cf90a9218bc117837905ff067c17ec50109fa13ec5818b0b19c62c22117c19519f20bfc17e8379013651c422e8313108e214440687bf045e0c7c19182630d6e101217fc379032a18bc1d6845d05fe211c18942ff813620bc226927505fd0eb62588e730c5e026c27d8161096e0bfc23a8a94862713f427d84f2827736f4a44809a81cf15541cd409b99f2026c6f5813b063e0de4191883b10a21efc0738598827704ec6f583ad06250ed628084fb18ea10b463243ad807a15641cd8807109a20ec40587bf1ae2039c706413b862637ac09d83ad07ce0ed408c83bc876b37ac189813b075a0f9c727883b109e224c426887b0de20ed469a8477187a394c6b2829d11b645921decd651c9e34d441d85e91d3d0ed609d83131bd60ed472396eb1062212c41d8e4e876b0f9c1d6cdeb06260eb409d8e190626026c6f5850109fe389c378883b109a21ec6788da1076a1f6c31983d7192e114c64943b5ae160f5c1d7c50109f62c1c2298c90875b387c6858e26827737ac189850129e2206c426883b1c4e1404a78881b109a20ec41996eb1ce235c428094f1103e1efc3c0803b053a3a7ca538d45032a04ea1a8c4fd09f65b8c1eb8c828643026428084fd2dca23fa189c09b1bc9098e14e852c845f0facb748312813720dc1908deb0bbe08bc04d8d01088a34bcb74881b102e20cc40782632dd6387a131c54906a2384c1318565295e38aa131c54906a2384c28084ff295e0ebc1d691e91c5601442b98d830c7a16bc1318cd286a349a424e88970a7e151429b854d077a10345174321845e37ac2af83d5013608bc22285df1bd633a468c83210a0213f427f84fb0c3a20044038763101a)) (q (ReplayFast.packedGroup 6 0xa409781290eaa17ac52d8e3c858b075c49542998aba0a7456e4277a33a53ba128c4cd261907be12e857e83cb10741d6418392ca38f20b6c7550b52169445382c3106a172c143412f84ee25b2017c75904aa0e0494781cf005e04bc4c6816d03ca0b44ba4825103060b120f2c4db292a09ea0b6c75904aa04bc1c08203251e000c0b685aa825f00bc3ac838104064a3c91c825500061b0c35c81e500be412c0978a1b0996368c10f80cb071643920f2c255000607942c396bf14820b4426d8e6f14422e4c5318b8f00ea12cc76c41e584aa000c265821f05b2136c9e680cb85de0b92017c7590702072c91c802904aa000c14c86c308be5904017833303de0ce492b935b23de44cc2a3899d085500be12a80030532117c26586b90d5a1d649478029005e229c6569763096e1b8c36d9749133a136c73780ca805f095414c81e50006117c26586b90eb24a3c01795ef2e92136c065904b1cdd032e55b8b27230100be14c86c30eb20e040e681cb0e5e0cdc8f7976704aa000c22f84cb0d7248e4014875f0196412c5df82550006590410f8f09005e0b6c91e8494805f193416a802d005e47c494882ef0de63f920f2c45f0d861d641c0820303964a3c00d801d05a212dc397833705b614dc0f284f6896f1d64453976309b9117e35c86ad0eb20e040e5928f00525afc00d801d05a207bc26d95f7114e32b43e482d99cde2e2a14cc7590702072c12a898d05320934125853d0036007414281ee853309544c687590702080c0e5928f2472000c06582d904a200740f795f708c65c84932829885b326343ac86950b163c548f986db0eb20e04101928f247209540018299a24209540018a53136e0b6403a8ecd1d4e0a6474543a9849a263201bc03d006e010c742435d83ee07c4532422da10a41ac2839086826707f40da813308bd082649385d8820f2d8c5b28a1f154e2ffc083400f8b861f3c04f82830db60cdc104800f00c61f3c01185370aca530c25b420980c61f3c01185c305061b6c04f833700361d340078217047e12dc35c870883cb079402f95d5114d07964c68bff06ba3cea007c7cf0026018c2e19591004606cc09a82830db6006c00781e512021aec10441e583660c6c35d81e51bfa1b0c15c9649131a2cfa007cd470b860a0c36d81b30f9e027c00d85cd042e1074029800f063637f431b964901aa30bc5a1904b2065003e0298d4700c6170c3e780130046027c0d9813505061b6c2e6821712021d4c11683810d3a073431b83ed174612b461783a907222044007420980c606cc58b81e5863608240f244b7ac5a1f3a03bc55304ba01da25ac03f05e6348ca5f87bb0a5221aca8344a98ada5c1a0dbc01900421ae40968581209206dc1568e6f077906de35c80210b020064096921f086218840db843b018e509c82494cf05a250fc73782ad01e6307224fc49f0985128e2c78a8489371a0c4a14471a8fa2b5a232ca2907dd0a1e744828688572bc45db441b80aa106a1f9c2ad08550f463dd852b0ed50c2e26f8938857f00fc15f42d989361eac52284eb148d0afe69187bd0f2a1ed441782f319ca5cd427691b685633a447788eb11dfe1a7c77d42a58eb60ac2089c67f022509d610c88d701d203ac48f88de822709d415f865f0db62f1c1f982dd00464d7457882d91642044c10282a508e10afe3a6870b04eb044c0e5870100c60ce4590834112c5044e32f81130e02018c13a83391642018c2fd896284eb018c0eb88df28d235fc0014113a82a044c24c865f11be1b6c6fe41138682197c0eb827524ae2c840898307057e4c9c238427583ba197c1858a8704e90afe15f865f06162aaa15fc65f061639bc15f430b87e6031c23242bf857e0f44a4a43098e9a1c2a15fc4a306120274185834103ca1d3415f44a38cbe044c18381b312e20a940c9847183661a0435d8f711cc229a47c5442ba82e2bda104c51704111016216851885c73b3c9908ea685034614b5041e7805223ca0d9c31d254200a40f393f105021014001847106361aa435c874d0d0219fc33c81b3083a0b8c251873f111e1b5c254842b0d4609144d844a9a01a505c69e42e3880a0f420d9c1e703661b6c2518a4a83674a849f881e70d0206cc5cf908283674a8414093f108e21d3420281b303ce00a433f86810d520c6c18e84a30e7e223c25493bb22062bcc57882e289531ae4014896d289d128e202941488e31aec0f3440583ce1c04381828127e200a495081b522ce0c6c6fe8f950d0236d44b994d7080a5924590942c8503079c35481e70cf24fc40f382810e021c0c39f8a19036a11c49bd9167094615ac01492a1063a153c488858b04ce1aeca3a86812ece0b8e53482e288e3079c14081b50ad61c0438193f1036600a423844a383ce0a042b587010e064fc40d98029036a0524238c5c308e2197c8b48a3508ae16042c586a12c5a57ba238c2810b86079c380870327e200a49f788cd050e11c439f8685207111c62e1856b0e6a196428f8a3488bb197c13d428183ce1a04140444da0f23f941738f908137026c44044478136515a0e4c09b0391111604d8770887f026c4334281850206d21e8c74d12190a0681c83d127e2079c014874d0cfe1aa4486828115e10b8e843916b171909ee13d82e316ce3daa202d37b20721f3a1f1c14905f50f5630a82b0879b15ec9d041e7836a) (q (ReplayFast.packedGroup 6 0x41c408580031fb603ec861809b1f0e01f485f8ed522761e4a085c25501f6430c04d8f8700fa42fc7ed803f02163b540b09083156622143de8795183e4302085cfdb0136097c8168ab301f6430c04d8cc51f0d03ee07d86b9218d03ee07d800301363e1c7ed82f30ac2095418b8d230f761bfc43590bd28c2583a07dc07d01363b54336821d00fa42fc04d8f8702c23f6c2b082f3007e116c85e8b9120e203ec55e946080ef058403b409b813609240de9071057e431c86085cf021608dc7ed90c30aae371c08b8fdb1e8600ec04d82bf021608dc861828d1109045e3dd87b710d61d9445685230b3e1bbc3758116857f012461041bd8136042c11b8fdb218606f42ab82e928c222543df94bd00763d0a124c10b046e3f6c8618557218a092486382bf20e2275c1739460857f042c12490c7218a026c11b8fdb057e11dc85e90c10c9e4f2c173c8950f7e34e47a142bf8136012475f4249a912026e08582371fb642549908d2b218242547ed810b280e200c3b2880710d6010c11b90c31b8e173c12490c7095e15d42bb88ad0a461bbc375809a849342547ed810b046e4c8c124907105c2420a124cfdb212a042c861940710061d946588933205908de12a819b800644ea085d0c10d7200847ed90c7033642f408590951daa4ffc403886b2e22420a085c19b217a3f6c03e810b00be52240108ed5006a32cc905828d218e339412490828217042c0ded489218d042e0cd90bd1fb64314378866d00423b5401a81bd0c4616b42818d2b187223f490589d7060e042c8238a92837b066c85e8fdb0cda008476a80351966482c1468ce483373f6c0cd86b9218e00843cf8ed5006a431484a940710161efc8ef908283373f6c03e856500be1ae4010970712ce425490584b6822f15d42bb809a80fb045c7c386c300fa01245be819a80fb01f467686bb0519045e361807d1daa430c7ed811711e216c408c86bb246d045e08c811720e2430c7ed82370aae0b9c43586bb28c2431a08bc19b093a01f408b8469037a11bc5914237857e3f6c3dd8236857f1aec863419ba17a1aec8638fdb0ac2066c91b8d9f03363e1c7ed86bb218e08de03e8d230d8644ea0cdc07d1daa3f6c35d86c32186066c1468cf483371b0c86190bd00fa3b543da87bd101208dc0cd9094846f20bc85e86bb0d8601f489d8ed51fb600d48638b7320e2275c8608def19ca42c437883eb218901f625c89e71fb601f435d9095246e4c8a03ec9e709723e1c7ed9471218e348c3da918f0042430c2ab803f17ee40b415f807d214a08dc17c84a4857f279c25c9471057e430225cc4b91fb6011400186bb1d7e0f2c84a89d704aa4c8a25cc47f08fa425400182551fb612de1469322895f1f4484a44a585e622143dd886b28c20744b0790bc835f19e42fa85e50052245c2a78773035e23721e0c58b0781119602f88e31059117e4c687a7227510aeb0282a915f9082602f863504110fbe7f282e920f10eb669d8e6a874714ac815433993421102186c0031da90b9691d89da85b70ab427b42cf803204b44b54025a6be016c0238023004a0b3c1d682e507da0b6a172c2cf1cde0c32167c2e5004a008c9af805b008e0b3c1f582db80c62382167d35f0006030caaf809301ae09542b182cf05b60b7c7f18fdb0c360fec1ed8fd90da2471a167d35f0186000c12f805b2f160b3c1fa42e587da39bc9af843123a20e8c1f680030186557c04980d704aa0b6c17282df1fc10c3604982db000609549af85631a6e3c5c1d68f411e920c3478581b90f6a1ee4406887906710eb6061955f07ce0f6c30d8f4286735b648d684c70de23d1493a8f4e861b4d7c06180232072000c87a8f4f04be3ca410785631e9615ec9af804708ee3d1425c8f41026a0f9c92842e58126035c001825f04aa158c16f8fe31f8615442bd82e500723dac240847719760f9c1ed861b1fb50b96001825501ae024c16f80c3004a016c02380ad0ef61e04406887d05ca3f3415392c919e21ba47f38481132a12bc4db42e580b6027c05083f51fb210c446b85b3077e12946668fdc85bf1ca469c42dba6be035c00182550ac63f947a688eb20450b6697484e285ab168486c42bfa17a431c7ed82bf1f0d0b0e057870313f60bfa123c45312710666651841282db19dc048412f825e017c8f0841d0b5216942d687550c2a00a4186833b0d5a1ae44538cad05aa578418a800326de0b0c50d816d04d2172c14589210b06091c4fe80cf05a25afc16c82db2c82087c2328fc31fba06647eb42db8fde2d7470042d9a0e624f45ae42d5825e16942d480290c2a229c4a286ad195a1ae419d805f0eaa0b541a28e6f1e76423c7e982d900760fbc134906b2396198c5e342d99cde3cec8478fd320a600ec1f78a9720d50b5609782c580be0ab2123c12f0052185435c82470eaa24844fe8486848f04bc00c85ad02b10766a6f8ecc82b3000c1da412f8eaa185494a82d5025e1d5494a80290bd629c42f08e3c825f1d5494a85f30eaa4a54014853d0a6638f433681590c2a04a420e85cf025e37540ec82339b220d4484441d9862a0c640178aa716c22d941198b3e82b3185416d80290eaa4a542f58925025e38f44fd81d905b225946fc87d7058a04f495b9043048e08ec16f88a906365e74481932b24764ccc0ac42db8eaa178494a42d98eaa4a5430a82d58bc2) (ReplayFast.packedGroup 6 0x82602f83190006209c10383eb07da15b4104845f08d206666118198841315b44138029040e0c6418a805f07da079c2f389250eb24a3c2fd828b0006441c10483a108020e44a4484a92e921b1439c896716ba13c2200c759251e55321c8cfe91f6908263ac928f0122128c7b68fb483cf00bc1c8405f862a17cc0178319104e00a431181d703ce017c2f7820704121022161c5fb005206bc20882c286bf06bc20682c2858b10247dc83a8850f017c4f9425b904e44b4629894918d5092e24683b48413173c1048827020d082631e862300060fb426e8b2e83cf578418a80190a06079c143835f058a000c09782090f9e006c125840907da096a190cb2f16ba505a162c34f050f140c16285f30413140c3aa82b30c86238c04d8b5a83cf079c2f8897f12d9079e18a81e704121ae422d85a529c20a1a0f3c6890ce619fc3548a870642079c20089b90505140e35786bb0d86140c44c89510a0a17bc27d45059c160a0a281c4b11f390d7e551835f126d13761868efd1792246c6f34409881201f20ebd36f16c5048627784dc818b04848be8dec818707f40eb80c3018a240a280ceb319363bb21a7c01900521b0c02f8e6f0a060d3c3a786bd08b201f431c833a869f140c28086c300be39bc2d68019069e076600181d8869f0d3c02f85050c7200a43568cac8a0b006403e84590d561d746c845038d86017c73785010b5a006491c843900065beca6f8d911d99140636181b30b5a006402f8e6f00421ae4a6f8edf1d9a3b843798bbc822f1734af7811689ff0feca7544578ad6115c2fe44e58c6a20b2030c5370a8a14fc03084e489fb493c42184d684e3224413882b689f7226436d89b90c221be2278c4f108ee2b82278c4f12296402c177911089e33f1c80591111dea451c8a59145006a2642086c02302190bae360807d07da173c18c947d0962130455c866d0d865aa418b80190c6e28c4363907d0bda13c427c82eb147113c653c8c29189e314cbc0874317a227fc429872085d7053427c8ea50e8a30c463e8a8b0fee1ff43f182eb277d0b2605a81c123860b22271c6f5177912963a68db087a7032c8ad42ddadbe129205ec34701790b4e20e82d2859f008416742d186c221a2151c42511a50a263408dcc838f12ec0e3423f842a08fa113c029051105ae151896282530a5c4874125824a3db2085c1f30b25026e10b816a80af00a42718045000600845fb86bb27a6006c00e805700b601545be82d103662b8c1e9810b26de04f42f085eb0f9e301449281490762026c1b78129068a10744cb410b8366232412a846927821f3c0a48bcd22de44ac08583e91d1a3b04393872f044e4a3ca0082dd068a456a1e9c1b300520804a85923927da23d446482dd068a0f4c2a58646813718dc309809b267e1162271c47d23a909ce014841d289e0f5c139839f07e109ce1eb818d2b6209cc1d083f085b3114c16c44dd93b248740e089b310ad132602e93c0821304243f643bb85a2104c1dd44b9ad9e2cfa1ffc85d032248743f887a503d2226c0bb84d702ba0ffc0e444b78f5238fa257c37113191296459809088d31104234449d9fce438c8508f4f15ce134a234d44f00f9104e20982ac88b7171c2e588a688372d4c3e38b7a882701245714409a20e4cec5c443c588120fda1c8d10700f90c9e34a85a507610c3601b8e8f1d5a00c478d42218442448a17acd91003d0b4eb8782348307060c8c6428d94f228b46298c4f00ea1d0c798423785a61252116cc79189a2c1445d8c7283bb007c17d41bd9b16282c7b88c73160a2ab463c419ba7a6099a0abcbbd17721cdc5d3410990ba50aa076c10911d203b2099c6cd059a0d2419340c9883a032205ec175279d02260448319062a00bc59740898292018c737404d809a2d844c58b64809b01d402640479fa6422c12e87df1d99007e0cd801f09020a3200fc089003e011c11b81bc808f08dc1468003008e066c23e869b0112007c05e88e3286a511c220404783360a3423b847d0112011c00180830266055c1e281cd03ba192a0abc28d0fbe022400195130336020c099847d08ee011c4f2822c81130bd40ab804707ce10c408b808885eb066c01482f50c2e1c9c146948908fa5c5471e42f5873e066a0abc28d061a0bd400c861302ad0c3611b82ac85eb008411b8e6f16810a3616d8237851a08dc1f583ed008e34ec1a08088851b08dc2f983ed0336092445982e684930fb403e423787da15b40cd824908fa0a3411b807d05ce064c2dd8962846f0a3400f819b049211f423783eb07da011c11b8019119601f46ea88d10a0a3aa211bc019036a59ac11b807c851b0924a38856d051a184c4c3428d87d60fb4896935f082509261f583ed0ada09241868d3b07220a34a44898705e90e466d38e6a861b0c3412483ed0ada173c9ca96fb1b4e16ec0a489ee861b09241f682e700f90bd669d912d27a50b9e11a944e82af4d7c0ab428da10e01f40da839121121434585424980be0fb42b6819b005219ec1f68464846f41fc79d8977210108767378f708337066c7bf804705ea06d473782ad1ee106f68ab86451cde0ab45dd419b8122000c37280472ac5045e02d841a81f7063447d407d821603ec0cd810b061a045c04d80fb21863f6c2ab8f87007e01f40859261214a4864264902c80fb042c04d8f8700fa42fc0b0830c822f))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c89685c10bfa209c04380470e9a0824bbc86c501aa29cc2148d72811f018c0a44087a58a021c0c280cb011e064c04386bb0495032e04789cd010d023e37e8087810e064c2b683ed272a1e442dd8047011e032c9ca81931b2209540ee81da819722ac739408f810e064c1f68403272a1e442e781b51b2225e467180ca810f011c18c8087001a173c044808f0ea20c7407996fb09620354607897919c62c146398a11185a2a140bb879a81e7021c047800d0ea20c7406a842d0b9e25e206ac1070e11023e00680870b9e023ca1a8d91114a25e2047c757001a021c0478ce3085a0b0416e8d91037a3dfa047c00d010e173c0478d9112f1023e25f8089010e49049f6858c81130c5c023408791661304125405d8632011e08a85fb008e04543a8805d0326022435d80870a3102260448029008e04542f285f500ba023c06a819301e6090c0ac4115822a01744f9968303ae02240ac41d7808e00a42608a71040e09b208ac047022a061635d8af92dfd045602e80470112023400683ed2729032e508822c80bb17cc02384392a1617ac2f7875b011200a49ca93450396017427288cb253e07fc78a864100361f3c6e889990292076202ec04708724e5400185f32a1617bc311808900ba26641a78e9b03b23f4c766908b204e10cc2ab87c30c1101760238439268a073c09e81cb0eb65b749ca85eb0be600a436184c11276045425b404780ba011c57c807c80bb075c023807d07da092c143804700fa02240eb83e908d2032c38793a5091e017495a85c30052187c22b830707da09240018959061a06148ee8ab515ce4684400882f28ee3f7476b825d2199061625881d7011211a4143804700fa0fa402e80cb256a170c014861f08ae0c1c764818514a1032e0eb808908d20a1c023807d07d201741f682490b9e1f042e4828d0962000c18680cb16c62d8450f8b3b21e22cba065c4b1060e246c8ee8ab50736084c40086bb062a2b9c0f185ed019619441b9860117390a36023807d03ae0fb4125428783ae0a1c1f6824b0492263402384b11d9212c40eb824901120a1c57c898d16c611049e08047062a0a3459b8a5929be5604594428d96c2287c8788b3a850f011c03e41d7808e01f42f981d7066e0d642f980030492075c19b900d00a60cfc0448047058a0a1c01485cf061e0c1c50c873f0bde1b1c02f842f0bda3adca3e8e3d03a62b0c14641d78be6092400181d7067e1aec2d58359060e000c55a8ae707da246c8ee932f100e21ac604946086b300bc18d41d7808e12c431185ef1d92075c7ce433f885e0fb42f580470be60a1c1628249131a0cdc3578b2f000600a419f84bd131a2d6a19fc98d0c4613748ca8cdd019e3e5c1df43378bde17cc0298047058a0a1c12480290b9e178402f831b1c7a27b452e8b65167e2d3433686c70c050b1631b807c850f18fc03e4249808e092431e807c8493011c3618249010e01f2135c613105906665158c30808f0664023841d04d617ac2f088cb1bf109ae20e8047011209ac5c4898d03320b1418a8286860b052422c42c584d602245a280471712263418284590332107446585ef058a023c1438e9b060e0d6419f8337188d0b162f780031cfa3a6a135c41d008e0e340ccc047083a0224a279107095e02241828bcd289e011c20e808f033214cc135944f083a0c54162426b883a0c140238089289e2f34883808f033217d4a3e8e9a83330fac2e080890bfa0b0c0cc81b304d5066658b96650291011e20e80890aca29fca2786c303320fac0234305891610740448ae30be60faca27910706e206644c64089803202240018c24841302bc52541078fd61b6c6c84089904e018c00c80891701011e571841d00be082408383050052441ca278bcd131a0fec1b88003201a44841cb850d0366314c63a96831916581c1ac8046872f0c342d591dd201a44841cb850d1695041e20e96f515c61074b7d8e730412173c08380031ce62b8c02f96fb1b223a6a104cae3083a27cc0798c232df6018c20a944e81e7412c53f921f0d8600344ce805f010e229cb7d81b30db601f43f59089210e14340a48bb8811302240a480f2811308240448063083a173ca5d898d16c6052452c8b2d05262c92104c3ed0d86308c10440f38006533c20e843b08620194079904c87231c04252437394ee2e720d5c1ab0a1a534215dc42323d90aae5ac8a1f08462d8a143c7550fcd09ae1ab8f3b1d362ffa125c08704aa017c57180530496098413585bb28fa0f8a135c2150bca1a243b98acc84972b8c0298087062e095402f826b04960a1c2f281b3005205ac8328090850f2324b3f85fd029223dc8d5834505f507760a481dc84d72b8c02980870d72169c143424b842e170c03185bb2c5a0dcc1424087810e2b8c0298209184626342c887c11b260aea104c00304122b8c029808700be092c4f9896703660d5c265424b95c6021c02f898d06360ed41879737122651f4023824a84132b8c029808700c610ec00194cf010208248068149176d08264b3814901e65902043cae300a62d8c20e805f0b9e2d340438b590c0a413c97e8aa70366241a043cb6307d210742e7842d16c207ec793860716761c3c95a93c1019e0edc6c9405f8b9e081c4138319062a1d6402f820915c600bc0f3846916c60fa402e93c1165e2cec50f8b61010e0aac5ff826b2bd9) (ReplayFast.packedGroup 6 0x23687b8acb02c2505a044c0070159021e10a858711de259c8c6833b0cfa16f202fc63d0c7200a43a7892f0d4a1c1202ed3a308d1015e06c81a480ab10f415d4047a6262c1454284f501220c647958768804707e40d8401b8242182a009c6cb0e8a07cc0bb835b09da13f445d800f018a069a008c17503da0d4c0a282cd11ca0df438887130fd202f2007c4fd09aa131c99c400d801a011c00d800f00ae06cc3aa8317063200441f5947d00250046011800d008e006c00c83f1135600447354023801a006c02385ad1196004402e401b80220fa40078057003606d411381491769006e006800f0bd6178402a80570366006401480470b5a188c12a85cd0f9e0a0c4ae801b0046017c31f863707da45d496e962d047e019409b85bf0dbe459c0da857320721acc236947d1e7641f46a8822080bf015402b87cf008e00342d688cb0036006402e962c80ab0154006861500ae003c0d98029008e17aca85805f083a18fc0088319025e1aec2588087047601944f5836f068a459c5068e8109860bac45b40878c2a16b400c82c70336515202fc00d2d9a011a02ac00d085e015202bc5f300190156135800c8023003402380111356090411c823d00aa184c217825280ab01540068047002217cc4d5863f0c6e08f400e846307da006c11c87cf001e06cc12a936f02920c7c17d4055803600342f98047002226ac11c87cf001e542c00c830500f90046023800d0b5a016c12f80190052006c00e800f0bc217ac0088055027a17cc142808900be24941f283b100ae1aec3aa8087030e37446f886690c2618dc230408785ae21ca02fc00d0be6003c2f585e1036600a402385ad00be1d544928e3d07ca197c2ce865b066a0d14009401180aa0034023825f027a016c00d8011001e16b42b683ed231a17ccb1285e12a160f943e783b10c9a021c006804704be16b41f69625076200641f583ad0be615b402b847b00fa09e422c80f7011a3da41fe913e810f00342b685e10052011c2d687550305003e00685f3001d0176b668755062e2afa007c00d0bde011c18c800e80a7055c55b400f801e003431b80470b5a3754006800f083a08ca007c047001a003c02e8d91062e1d54009c5ad0c4609541ea907d21163cec01e8d592ec215e481394b720fd003e00680470b5a58944658019005215b4007875b054a0d3449d8a190a3237ec4b195ef0506004c00d91c1231a27a44d5846f22be19aa007c04700a6003c18c800d1b222c443ec400f801a011c2d6805307d6232c0078a170d76137c02f868f1055014e023804b86320bd2007c00d0bc20fac02389ab001e01944ae8148801f003403e83eb0ada5e7c13c84db1bf61192006c00d001e0fac02980af008e1ae437e80f304cd003e029856b001a03548c68011009617ec1f58087015e011c35c800f22c6196c18b8a4b019e513c20b95ea81ab014c006800f009600a4043847b14e20fac1c78468815f00341f5800f0096021c1d68468801b014c007804b0052021c00680af01aa11a403e8913071606bc17f970508b9035606a80870096014c2348913058603ce0078087009611a40298773035e197435d81e081ab011c4e98052811b3da415c828f227e56841798fcd1fba3f84731919701f1014e02e804b011a003c04380530ada0fac067944f179a105c4c381490f32469a067c00f00f9014e043804b00a611a2047cbb31b562e9a029c08700960174046800f008e01f45e6805304be4f041c584db27a6470408b814880a7012c043800f00ba023403e8bcd008e09541c5805304c247ac047907d1d9a409c588952480a7012c007808700ba023403e838b179a0fec0238255011e423c83e908b1d9a157c8e78801079a1d8c81394ef20fe0f4c26d8d4b060e2e448b9861f11921b545188052811f2f540d994ac80a7120c3c6400f808e0c64023800f010e012c220825f27822be404783ed083a173c12585ed0962015c26d8778801f0fb400786c30495003e02383190096021c57c800f08820fa420e80d501a61c3c067893f00a612c425e847081ab012c0438af9001e0fb420e85cf28fa0354258824a81ab2e7406590610c0e314c51681f906e5032e5ef84f917d5003e043804b15f2110404783fb07d20fb4065870f001e03cc7a58f3d1d16035440091ce81e703cc82f90e1216e3b7484e8e630062157c0a540f381aa200407991cf2126415484880990b7209da079cee10fa63b3a06ac763101a0354a778b311da503568518e6320ad032e0238267010e012c2208af9011e17d41ef408f80520d7c37e404b808e012c0968063011e03a4075808507d22be4065864b10e6086408789f903aa09d41978f611191012e04780cb00c6011c025808501d603a4325816a8097018c06a8113011e2be405783350196209c02380870fd600a42f286b908620fa41f6825504120e4434086bb07822e8c04889f50096257c24a40d5811e2be437e40cb811e011c0d98af90dca1bf4096408f810e011c047848b001a0fac0788085231a020c44f897b00fa032411a81cf225a12843938ff0811f01f404791d700c6021c078823525c2079402380850106209c5c580cb0bea15ac6c884db1486152a065c087011e209c02380f11716475c031823503ca032cad780d5066600a41e987eb1246423a06ac0850226279426d40cb810e03c411a81e512f6)) (q (ReplayFast.packedGroup 6 0x143c20c83650e8a0d6c92787370fe61fd443a86fb0e321c6c04740ab80f61a0435a80090d7210ec02581d30143533c7f8407b801210ec0258019025a01ec0508cb30156012c16788271f7e062a055c90b16b9028603d804b025a0fb44f88827087610740508dac810f012c09680090876012ca6791212ece2d7203dc39f07420f9c1f6843b00960064a34807b12ce021c8fe898480f7012ca67812d00120fb421d807b13e226345ae848f0d2e0494255407b8096533c096843b0d5a0b3c256841916ba068c2654009904e0fb421d804b083a006400486b9196604b4a0b9641055a34f2004c04b07da27c4056800900f604b4a4483f280f7209c00383e70862012c06b831b00f6019418380ab018600ec14e8a1d01d2033c46c8ef881d3450489c95651de1033e2d9889d29e9030e80890091d6240147f7900f013204fa055c47708ea32ba03dc82706360be4003961f07ce0fb421d804b083a006406b887105622d8c018807b2012404c7e483870132189c107804f0af64f8452e87c50efe1dbc3b694f501565b640a0811d1f5e19c420d407b853a34e468b87b5228243ac8224009800e587c41383e7086210ec025841d0032035c7488f1d1eca097401a807b00120194796857b04ce0c6c5b182f927c2463c3da82250baa3ebc5ab40ad9e8e3f7c00383e701ae1cc4859408f888e10fc62186cb25ba320a005cc6526d603ba004cf5d227244f434f9004800f0024003800b104e00645b184310876107452e808f169a3c9c3028b58811f07cc0b182bc8013002c00483e707da012c06b8f071d2e3ad477985611596345a005c3ed0096593c1f6804b1dbe001c004807f00322c6c1f6800b2036095c828407f8ad2006445e86b10d5a2c6c02594cf1aee07f4413946501860c440c5400b836e229c3638007003225ac35686c30b2a209c1f384310876107452a800b00fe023c5588af504b6312c39d84eb0a1e3134a068c50811f10ec52a81b70b2a0fb420e8019111635a46449155161a5e042338c8c80ff00640478bba80170fb41564009800e1ae402583ed2c9e1ae4004843b0d76209c5ae8b5b08ea5672004c6bb29120fb40258fbb202a3d9c8a88eff22a6067c12e8008800f0fb412a80cf2912001c35d8f6722a200240cf8fba80131aec1f686b922a63d9c06b9015282e4732003c6b907da209ca448255086210ec025801901ae12c40038f231e2634dc74b8161151a2a145418a8b23c629e400489f1295a107a003d48900960fb435c825501ae001c7828eb50e2a2b2c8e64007a912012c1f68e8304aa0f9c00383ed29123e42003c07f000e002c04c9143033e049a03fc0d702c201fc3ba877d015a02ac0cf86ce819f012c09640bd9fca438c86f84b51f2102bea6784ac8143012c890409f8b6615e41c285510f6601441c2880d0ec20e244ab96d8810f49dcb9b8569010d02760e98ef709d22a242598864812715741144085801a0fe2041c6b90259018e3148f4c8097018c04580630096000c04280e901d6020c0ca800d0c962bc41de408380c6000c04180eb001a2bc47e78ab681170034153406380c6000c04280e901d6022c0dd82da8117022c049806307ce241416d409381160f9c0018085042e020c049804b086210ec031825501d203ac56c809d090e03b4012809f2e560c5c509409da31a474465340938006012c04583e70876085c041808501d203ac010811111d2027404980a1231a14dc8fe846a8143018c045847705b5024e237849e8117012c0018083010a03a407580210862018c10b83f701260284a9b86dd09b21b840458571086d024e21883f7014254dc01681111a49012e35d80030126033c29a80f7010a03a407581bb017a012c006849904aa10ec10b80af1cb608da07bc0bd1181033e04980bd0096000c010801917ee0c5c1b68b7501d203ac24c800d0b9a2ebc737827b1715024e00680932ba226ea049c003010a03a4075809303760c6405e841d087634745fe89a50645024e00180cf02a223a407b83e112ca15cc049800d017a012c12a802101ae2bc407c91710fa200aa07cd09f1faa0b7c79e40f7801a02f402583f6819f033c001891d0106021407480eb062e284c4ca40cf8876000c18c800d017a012c20e801916ee082c5788996817b03a407581b3144e02f4031816a817b1a0441380e901d606cc51393f10612041c10e8f7e8097012c001808507da15bc8c69489104e026c15381b505e9012e1f682ad00060214041854301d652244c9804a808f033c35c84db001a209c010831909722b2c18a86c3019e1ae405e8047091247bc41380210632033c35c84b91d3a3b8476588d51d4d011e4138046819f1d64067928f012103ce00680f2819f003406780f3855a0d3a067c0f90d72003438683190eb2033c9b4829b05ca16ba067c0bd0d721b0c18a848323de033c0108319104e081c006870d088203dc07940f98d7202f43618315090647bc103800d0e1a033c0108319005214cc29b8827088203dc4638a4102aa0fdc1ed813101e7103c07940f7801a0f5c1fb40f389722b2c49c8500819f1ae43ac80cf0d8602f494784130c760242067c6c30a420c6418a8827019d02f636180d5040e003435683150632031405e83590641035600682da819f0d3c0f340c5801a0ab205ec0290092204c55284ab22ce5d22057c78f1cd9) (q (ReplayFast.packedGroup 6 0x1ec51d8007190a2c340bb915512822eec05180130bf6305c1a98ef7083a007c1fc40138026028e03d8a3b001e322462a874b03f6001c6428029191a1b2c27480fb2d164ce477b886d0ff6173c20e944f09621fc49fe83f907ea0e7c1e383d907b62a3426884b308861ce463f401380f628ec0078c8918aa001c0d98b0d22aa305c1a980b31ded003e26091f5000e32141038a8d18aa014c64680f5001e31b2003c0f9014632340839119000e03e40838c550e8a5a2c3fd878b06ca2c340f580cd19c631b405d81c718fe270c4e38029151a051c00980db1166504c0e496a723da029405381cb02ea05cc0cb8b6300d61d849028c45100221bc96e88bf0a460f9c1ee89692261041eb5280cc81f347d4066c00701ae11a40518c8d000e322407c89c3138e033496f8b0d0036311207dc355182d028e36c8844800f28ec00380a318aa041c6468ac501f5028e00391c50145041e51d8a8d00fe009400380291c8a004a07dc82718aa01fc64480290892305c5868a8d0db2009400385b705b231fa07cc0d704e503d658681e909da05dc3a2801306b6493c03f87fb14761e2c05d896f23da056c297400f802601fc51d81f30e8a1ba41ba911906fa1fec3c58b0d0fe2217490e8c8901ea039403580db014e1e944e183fb19c6321426b800f09da258408d876681eb02ec05c8c6d17da10b4671841706c6321206dc0130e8a1ba41ba911900fe28ec98480f9017631b2009c1f30e8a1ba41ba911906fa1fec3d287f70f3a2c340098c77015a32240d58c168027004c20e88b318ed004e0f987450dd20dd488c837d0fea21d43fd885d161a32240c88c77096631fc07d8013190a1bdc06d841d05ce03d4a2740fb83e61d14374837522320df43fd885d161a06442598c7f18ee10741b280a91476009406d80f518da1bdc1ff8c8481b710740f987450dd20dd488c837d0ff61fc442e8b0d01f2036c0548a3b004a03d421a8c89032231dc25884b318fe1bdcbb38295190903e60f987450dd20dd488c837d0ff61e94586845519c6322427781a925be311206dc3fb03e61d14374837522320df43fd87f1161a036c644842719c620a4642880d09ae53c400740db883a07cc3a286e906ea44641be87f510ea1fec42e8b0d032231dc25884b318fe1a5c0098c8507ae4f8c22984e6802721740c887f10f4a07cc1b281772d66004c0ae80db0391032686f90e10de24362042c1450d1a10fc32a830280f7009403d40639026433a012c0c5001a13dc01286bb2912018c0018255104e003407c8d911cde0bea031c085004a1a04a314025800e009403e808501924c9c41396df05e90096042800700fa000c12a8827001a008400c80d703fa08140128af117762adc07d839f00c6416c3d68a9b05e9018e23e873305aa067c0318b4681f70064006802515e22eec0fe800700fa00840488b8b1ee2165c7b740258006097c003807d040a08d49e081cf010a4e5c012841481f3001c03e81fd1ce60322042c007010903de0fc939323d903c625889ad18d603b44f140ef83ea07e450440ed83121bdc99981cd265503ae9e0846881d316b4067c00d2b09031e006864481871074057c00d2ea102b620e88b2803b00740a883c2815738840b440a38406032403f40878d761ad4952408382ea072203fc00700f901ee07880078682001a005d0631805001e00381b3000e0034386843b000e01fc20e807b11421d34354868100161cfc36c8d7c8017107403f807b000e1a045da866d23f61fcc90a87f70fc210c400c85ff181e2c140058c77150a0bdc148904e80f701ec21d8c7480ff001c0d980070e9a0034413870d0d02024453d870b020e3dfa03dc00700a71a04025c00d0e19001e413843b083a001c0298017801a39ba003c00d000e012ca1380c7075e133c5558bb48013327c0514007800e0fb4737400787da0ab44138007096210ec20e904c800f012c00c80070012005c0db85690d7204b490f86bf00f6533c2c1407b904e10ec00b86b9009604b403f8a55000e165420e801901de31dc30380270a1e30ec62e4017802e01241f682da802f001c8c685370a66012c9a0812d104e0f9c218843b083a03bc157801700ca093415a8fbf23fa2a6cab88d1c802f012c0039341025a209c1f383ed087610748fe96a3002e4bb468e4017904e001c21d804b083a20e41918ec28013005c29d918c800f012c0038215137a006404188bc800f209c21d804b083a006403d80071d26002435c8cb3025a3cbc78f825723c9002603d804b000e3a4c0558009104e0fb421d841d13e202840b08f11291211dc04340a1951e293c53c87371515001e055807b073e0e84413800707ce10ec02580a10d7211d434080ad015e4b7440c80fb20ea15cc7a98f5b1ea23d5c1c385b30aa2084c32b40af887624e2056c255063627840ef8938814302b40558009000e0fb421d804b025a121c05789f1048e0282057c0ad0096121c03d80090d5a0b3c057839f009604b400c85af1966209c00383ed08762d7440a86f103a60a240a7818a815b02ac1d0882707ce0fb421d804b0032522423b80ad19661ab44b8974902a6062a056c9f123fa0c2a055c04b099d02860e98b5d0de22b9a03dc04b099e002421d804b00f6522435c86b5015602849688418815701ec35a882700121ae433683e70876012c20e80ab0142) (ReplayFast.packedGroup 6 0x53e018806b2a4d053605c817502e609c20a5c28b2a4d05260a0870c8097012c0a0c00d02820b6a0a3c0710f9505060d98a9c827f0f140894029897a00a2086c6490385023e0fb808e802b0054086413d801a190a09cc00d056504de12e8aba826315748e483d125c904be212828113a103d61eb80f4825b109483496a0824f2d540554125882604e2090c98d065a0484869859b205d04864c6832b090a15ec75c81611eed047e5fa8ad11d9a0d845eb411d801a0acc2a083a8822f2a3c5b28075014d03b647581b880f701ec61f4029805203b2077c07b01dd03ae03d80ea80bb01ec02e411580f60aaa086c0290219044e03d8468822301ec19c410f80f6341a083c07b1e5503ee03d8bcc81c701ec07140f9805204c207ac0291f8903c603d869a81d300a419840df80f63ef206ec07b220d036e03d93b681af00a440c40cd80f60aa2065c0291105030e03d94de818300a44b240b5805224a2059c07b088100b6014802c816300a42a740af80f6283a055c07b1459029e03d8a3c814301ec50f409d80f62822045c07b1445022603d8a36810701ec512407f80f628e2037c36701050096012935e80b7016c01293d280bf004c0034023806a037c04489c88037149c67f401980321ae4014800d0d7625b200cc00d162600a4006892723b5003e03e84390032003c009807d00fe0c545a68a2d18a6023c53c80750366315c3a18f31189e10bc6258b1923da12c48c191b31d6e313442d91b50036144a00cc31500fe003c2158a2d00262d3403e8a7900ea00648f6808a8033003c53c8af518a601fc5168013169a1e1c3c291830f3a483c42d921d18ae1a64601805f135e43ec258850f18a22624626400f802601fc1ba800f0046093c04e8b6114722a2c58580750032460c3fc837706a6305202fc00d09f60cf2011c00f002601f403f809d16c228e45458075085e31ac05d8d2d0366322a00cd1ed00fa10bc635400f89f212c4007805f00f9003e03f874b0032004c03e88a109d2003c5448b5f146e01d42178e8718d1003e27c84b100fe1d2c00c88a109d2029c285801300fa188c217800f004602ac0508b5c804701fc014807d09f212c434c874b003222842748755014e142c009800d0c4610bc00793bd015602ec74380a12d4e3cacade89210d8a008c4b28a6d0c22091403791f31cae0f22055c0f118c9029e03f874b00321cdc2858375002636b450a8811149e5a9c4508e87016a0de46474019803228f2050c0d700523a1c4508737009a20440768f2a80bf0034014805f12d90066050807d0eaa003400c80a70d7a3362053c9a918f1028e25896fe814310740098b65085e31bc05d96a7151d027621c807c811f07c453c408b885e312a00dc16f10ed004e07480130632003465087550b5a5d6c051801b013a0c5c04580c3003217b41b58029001a217c4508a39018231ac6458c31151634b4306874506f60d540a2807105e21fdc3fd87f30fea38143f188250392485443a822b010a4dc498a8171012a0adc1e385b9074a0fdc193839f011e335438c8c8322fa05ec29c409d81d20c640069751083a2ff4045c01b014616b43aa80290632003400c83170bda022c191868f06ee02bc3fb841d0f3a0d4405094470bc60acc307888312ca053436284b109f202aa045c01900520c642f683170036028c2d687552eb6004c1b5800d0116580c04e807d2df23aa466c81990bfe184430786cb0e8a0dec18987f3110610fc3488864813b031420e808b00320c642f683170036028c2d687552eb6004ca3e83770ff6029c04e8f54814f20946358c8318622a2c9b8814504a1027600d80290632028ca3e808b083a16b43aa975b001a13e4258809d2dee0a8424d408b815e4ef400d80a30b5a1d54bad8013001a10740458c7523f613e43fd84b1092a2094b7b88b90faa256c632958d07ed022e20e84c5032a006431183190bda0c5c00d80a30b5a1d54bad8013001a328412a8023191628e45f88c6b182a30c454584f30e8a34b4178837b028a214442480310ff61fcc98687810eca485404a80b10a464dac14b90de804747ec27c87fb096203c44129371078e4bb41fb8ec108ea47f200dc0a30b5a1d54bad80290632003400c8b451896314c00d8af5004621dc62693bd2b7a0acc4a189651fd9008e00c8319145a07e42d687552eb6312c62b9351002621544109371078e48549b5826901721d0c011801b15ea022c5d3947d052e4ecc9798c510d8e4bb200dc0190c460c6451681f90026183405c8c57133e266c0ca8823243a4fa409084ef0036026442a885710b6029c90a920f23064dac8f685b904e2300c347811e8147014c05181b300520c642d6800d12da12c406e40a3801a1b6472640138c46003465087550b5a0064512801317de5d6c5f1822317d610840518be905122f92009c623000e0034650802906322f7c3a28019144a07dc2d680c7083a2f4c1aa837d0ff62174536843917d6032c90e80a3096212cc0098ac88147001c0068ca101662b2427580a28167001c0068ca103662fbc27480a3863222845ef401397ce2f940768be8801f12c40038019005228cc28480ed146d001e63b8c1701462c3400980b3000e0d84646800d0f11001e003800f0146455484440b3800e003c0519155161a31141a3908881474c4c009c0a30366003c6448c550e96)))) (q (q (ReplayFast.packedGroup 6 0x49a059c00f027d01ee007807a800f003c0034009801e002204fc00f01d5024e0078c7680bb003c02e4091801e0452046c00f16c502260078bba80ff003c0884079801e25aa03bc00f01f5019e007896680cb003c06e4063801e18c202dc00f14dd01660078afe808b003c5694043801e2a02015c00f18c5005600a8091090200341fc8481008a1f7c186804319621ae4006900108f2005c35d8001005609544ee402ba25600ac8a7805b1fba3f547e880e7020a2004118882f1fb20164a3b405ba64208943da882f212e41b434f9477212601662478bc0808b1ae42408017002a036c1868045131a4c8401585dd20510116186898d00563f0c59a8fd48087005406d86b9001a120400b830d000220141ce880110161d8c3df80431e7e3f5c76882632155010e35d848113061ae423c8059008600ac86680451fc5016635d8481130611e435c8ea71dae0b8c022c0ff131a32c455a4043ae625ce47ee4015802e005424086bb001a010c0628983001e11e42408bb702261eb425392a7175d010e8fa8015a9121aeca1a800d002e260c007849502262ed4bca80148083003c06f403f8c52000201dcee10de23b6a01ac64f0b66536466640339cde0ab401984db156e0d840488053177900ce37a81b31cde0ab45de402387ae004a00dc00f1fce158c65983e7043e006c7a74021801e02ca009c00f0225001601183cb0fbe008402d800d0002001414e90f91e1e3cfc12c8f28800b1aec002802313ce0f2c99090a105de41f2002c00d002600340198005021d00ce35d802300b600843ef90af21c240dc1e582592141008e006801280330f4c2a582e120f5004e737801900260bbc79d80191cde004c174866d00021574361802316e62ad483b89c50d2607bc0ca807d15ba0f9c83740238d860064737801305de3a6c73780190d86000469c87b70eca1ee443c855d09a642748958d6b1145006600080190d76008c361849c80473b8495190e115ce07bc03e83e7003742ec34f90dc803339bc51480010aba3a2c7a786b70b5608943de88092a8e0e6479e4013803201f40008559145208a43db87650f7221e400992a3004618a429285d72242006a011c01300024a8c3368f4b019204c200cc0011452004c951811907ce006437894b302623d0200cc559145208a43dc88790f6a20341068edb2242436485a8f490532345c68785b3184e53c404c829f03d64b940bb81a70f422084420809f1939004e000801321361bc476780351e7a43e41d192e4802739bc64d400588fa11cc0028013006e00042ac839b1936201c14e86cf10d60d2c7a2401380021564767909b212e00d4378864f0cea22543df90f901250016239847d0002000c12a93232136425c3788ce500763cf2000c00500263b7c7f2800100060954011847d003100967f28001000a008c23f90e305de4232011c02321c61aec00040239fca004c76f80050002000c12a80451d7e0fbc0b69323213d00060098edf0046427c000802521590006011909f000a018c86a849100263b7c011909f0ac6437c7f288eb13ce39bc00040239fca010c0098edf004640d4001802104aa2cd486f4023800a004c3ef8ede80273d340098fe511d600d4034964f21be00cc737852d2e62177402c87b50f7a42b481a8527101a1dfc011807d07ce42e427f80648067004c034964f0081004e737800f0026427c7f2940710161efc35c8c1121c622c4aaa813b04aa0fbc81a8cfb12cd004e0078005254643542b480490b2a01a46f08007291230f4b8390e3219e436c3278f4d002610741f3862d2172222404c84c7006602cc1fd83cf007e206c6418089106607e406c844b08a2124c08181c8807f03d40c684e1031e035c06881d500cd00ce2b480052e0e433c86d92a321aa004c1f390b9098e10b40869425215a08bc0e5849109c231ea009cc3d00fa221c28688b300fd001601990df1fca001435c90e3213e004c76f8f912ab63d3401f86c3011900fe8de880b0f2e556c179807901525bb2019c0130b2a593c7f28019000b3e447f2800505da4232002c03f00263f94002964f21be3e4476f8033110a1ef43ca877700ee4354095897c80ef02f40098fe5000a593c7c88edf0066437c44287bb10d600fc09b90ad00263b7c7c8800521be01dc06790d4807f004c7c88edf02c24354065803e819f001447590df1f22004c76f803303a2433c4ac96472069032e7f28f9105e602f201fcf9100263b7c0b090d521b63d340cf8fe5000a593c47580fd219e11bc01f40bd8d76438a01fc0132c9e3f944758edf1f2236fc08390791722099a002cf9100263b7c00281610d864352002d0db001e3e4435c90e305e615a40098edf12ce40d412b8d230f7a1e54002819f1e99004e01f8bf7206a000c00990d504ca09540658025215a02f407892752c16433c17c85a2807f3e447f2803f0006099486f80cb004a42b412a844d2add032e00182550081004e010800304aa3e447f2801310161efc73780ec80273e447f2803f21be000c12a8013004a51c485690e305e655ba020cfe50033427c73793208027427c7c88041237a438c35b90df1cce0e6a007c00f01e61d5418a80190026033c9b7811d027a04e45ad860f01961712063c1410359003e07980c7083a004c007831a819f269c36180ce816f02dc0724015802a04920a9c0031db5) (q (ReplayFast.packedGroup 6 0x4c5e7851100b2215c907804305a201a2017c0ab001e0154031800b004229540098bcf0a22216c8c1885510822d349038035005e0e9401c8af517be010462540398176406453c402f804201540098bcf015600bc5a68a79000601d4777402f969a0154005802114aa02ac0318013179e144442a8821193a003c903802f007235bc62593c117bd00e65a680550016008452a80ab00c6004c5e7851110aa208464e8035001e481c4208c4b15ea2f7c26a844313ba4f0201ac00900a900be62f801318a2008457a805500c6002c0108a5500262f3c28888551082135c1c380ab001e216c8c18857241e21643ce8b4d01262a144d1807505a2406443181c502ce067401c87dc801f002c00740218016003c0ca801300aa018c5a680170156001c4cd899f011e2e9c004887718a25a84365885510b6481c3f2918317be018403e80210c3e034c01a802f00ae4c041348c350f620ca201ac0ab000e2814431402f838205fc0bd812d00e6549a009cb4d006a00bc57a800b001e01ec0c4809f002601f403f92f512b22e1203dc055015607e4031800b001e145442d918301ca02e45ef402f8156002c00780110016033402a80630a2a216c8c180e5017201f4016802100c6033428a88550fca06545ef861f00fe313496f802f186a41d49d286cd0591008e006802280ab314c005c00b169a00d650280aa8017002c57a91f51899002e003804b00221d04055808f1336002c1c180350ab617440a984ed18a231341ca8ce3038e200403d8c4b189e181415d92b9074e1e0c3d988210d1622bc22383c725ba30d201ac04b00221d04055808f00aa312c21688b31899002e0018035012e08040058e9c806b028c00180952dfe026c61e83e707da522423b80011db63a2c7708ed300763b5c2ac80348147025404d948904d9026e0018ece812f509404ac4c1189902060e0817902fa04bc0a7812c80df1e8c034406b817618143a481f706ca1fec3f987f90f16209443f82bb080e5aac03585790ba61744a62859f0d9221bc21f87630d160eca036c6530f99008e01183f6807317442e9922d10ae21d490788551082208444d88610d96135426b80390236029492181d10c9e2234406882f0f661d84a74844f07563272034c017018a2e2a030c06d016d0176270881307ed01066c784d6805f114c37b81d509c100465478011177a020462b805d0962002464580a7000e01a45878d6d015238944528c6e8023018405380070102315c36987f910fe1fec3c58749062e30cc0a2809517de4fac008802f008231bc3ff929328b2176c0a3401180c20c5c619808118ae30640048c8b0eae01742588011254a2c3a017c009191600bc00380a70102315c04a8bef00c20c5c61981450da61fcc0f8836501721114004806f1915025603083171866051460c808118ae002464580a7000e02f458785db002231bc9d18c4680c32d940408c570012322c05380071832025420e8061021502560048c8b01460172040c05d096200241038c8a80df05dc6718c8680d3002405e8c8a80c3048c017405d80ba002491c8c8a80bb017405381f10012322c0038c570e9238bc0648c8118f2107425d96fe80bb032c62b81171832001c3a4800919160c5c61981452b5200be05e8b0e801300240658a8f000e1d1c0538425005e12c402e402f951e001c3a380a7084a00bc02ec12d038a4cb2017ca8f017e1a5c00487590a16029c003842506322d9418a8c3313ee2fbc02e807d002600bc264809f0816034c98083d700c21b9c39f405d951e2d9400380a7084a002418a8c3313ee2fbc2858057a56a004a004c05718ae2a3c0538007084a13e4258800918f1015e02b8bbd18ae0d9454780a7000e10940fc850b022e50a445091fb09f21fec3f984b1017e31e40af878b00ba2fbc03780a901b22c3c2228029190e06042668c4725d631bc04f8239256a01a413e80f880df015c00380a703f210945478c57177a47ec3fd878b00ba2fbc285809f014e07e402b8a8f000e109462b84f923f61fec3c5938b18de045c60c8bbd062e30cc02e8bef0fee1f8c0af8c79045608ec18092b50596026c4ea405da6aa4fac14b829280af315c54780a7000e109427c84b118f2002460c80a7000e109462b84f9151e057c0b0806b00e247ec3fd878b0fe6020402e8c4706ca07e428589cf13961ec402b806f01c6070418b87af186501be0fc80d9088a02540bc814a80af1e940ba805700dd01761458c5706ca2a3c0038747014e10940fc850b139e272c8fd84f90ff61fcc3fc878b242a21fc02e8bef0c0e02e43ff88c327d60a8ca2c803102be15442da8097088a05340944081814e001c21284f918f212c45478117001100b61eb80208013033c0a880070e8e142c05381f1001a22848fd80e1286603dc3fb81c5017231bc3ce8bef02ca04640cf8b0f1caa02042fc954f0772002424683f707b20302004c61f073e0e8405880e9016a00b41ec827f001101a664580ef014e272c00983fb00fa0034000811700ea01c40358319062e315c6198369114247ec27c81450fee1fcc63c81610fc601a491183e71e163e1406c876729e2111440d817302f6280a034c14500d20e4c24686b902420cac1158aeb29b5033e0038747017e320427c8f3118ae032e18c8116819307cc1bf87f70f3a263ca1940bd836647d463c400f801e) (ReplayFast.packedGroup 5 0x340108083000e2b24b6a81490011001e00b8b830026142c9f88011000e00a42748be517d250e40da8477004500a60098021214e020a009c02f0042004c5f593ed005100be564802101062fac5f280ad09821d5c0fb804b00d22b5496c80130002253c4a9840514da5a645f1806b175900b62bb843e803b01ac00e402997ba005c014807d0106108c5f18ce317d200b4b6f8ac8805b1b3496d821109f900a6041841d17ba0d0c3668745002e07dc46287fb0fe61fe43c588250fca21fc014860513be3894457801d23da3274223894f12a6174404c803100a215e4016826f2a4e0c940808328805b174c366894700da4b6a014c42d17c5001e0088001167600a402f802f17ba020c0168007158d00b6b6a8ac88053020c0108be5005201a40178bdd005a25344a596a110aa1f940ca800116760c5c5ec8a6b010204ca016c425092d00a60008b3b084a00d40fc802f17ba00a40348349062e00b494284e917d100d65f384b314d900be0008319167500b65ec8bdb17c20424473402b801a120438640218002017c59d400184aa00045368b3b00ea020a003c42500dd000601680070042000c0008ecd00d200ac74e8123033a068402d8863013900ae03483bb002a17da000c00300022cec02280af14921d1c2128759008e0e04015898d039a3cc43e086b3159d00b698980008057386c0a14021800248e498980030096047a003c017170500060418b3b000201d4536400180422fac0258bef001607dc00380011592493c3fd878b05762f8c21688b317c900060108beb00962fbc001800d0002021c01d4021800e2f940058083004222d40078ac88043002c04184250e6e003445084eb17de0a245f4401d8c0a207200dc6b90036136c034401b8ad2019c0628017003615a4b838c3d2546158c484801d001a01dc5db807d2c820f9c56c401d987a4a8ca44820723ea0d5c4b8854b00d1006e0628021002e161461e801d00925224034800d026a014c8fa8077000201f4bd895670035008600b8585187a00742b49707021a01e4951800d0d7e0bf41568405081a01dc03e401380960042002c015001a000400292990e1a0042007c007001e003400b82ad0115003e00980210962142c18d91b31f7e06d423b800e8043142c0d981d300061094005800d114201a41aa8ecd036a01340c4805d005a01f2009c00b002e000c5da810727e231e403483551d99003e00680b307f1002e626800f0156012c0058b4d0006281443b8eda801f003c2588013274e0c6a009c00f0016143a007c04b00aa2d340098021001e02ac0158afb18c229f403a81bf00d100ae017802b00aa018c005802114aa))) (q (ReplayFast.packedGroup 4 0x1f42002c00500d21aec26d4007a6a6008c0038800804745642959290804315f40134001800214c200fc0011fc500760008d52803300047ea401580023f82009c0011d4d003e0008fe6801700047e140099fb2000603480010012005400c400980d209ec000c001001a002415f82da8013005c000800d055a01a426d80491d7e00ac27140018012005c0348001002a1ae40058255131a3a6c90c82ed1369002e000801500d2005c007400180020074005801300d10076000806904c2004a000c0690012000474d82ef15cd0006000800d00d2005c12a803305f5004e00b800900260bbc850821f2641004e00b800911f1003e990800f05da3e02007c01705f5002e67d80668013002400a80d48013003403480090066007a004c00d002e01a44f380330435001e2e8866e8003001c91c8017165e0024003804b00ca005c0468b6101420044553891512324874037800116910026989800794ba023400581f3000e1d5c050800f0026007496c87f910fe0b040488008803b002c0098343000e003c9f68b488027001c05e800f8096359c5ad8a5d0096002c00380a116ca02340f992d90ff221fc3ab84c11166101420e8009922a246400e8b58800f012c0038b61011a02842128dac800f0194764800f16c100069a6851b00022cec18c8bdf0026) (q (ReplayFast.packedGroup 2 0xd7400080c5041e0e0c2ca8089000e00845d34005818a0014034800d004a005c0448ba70116023c533963b0fee1fcc3f180c5002e0034044801f007e01f4498808b125a15443128627003a095418b8b97010a008c00c83e70012031c00a85b300221bb401694c4804705140118071007a0382011cb3515d6) (ReplayFast.packedGroup 1 0x60c640008003802e000c00980c501850006062806904aa005c0068025000a006c35c826104ca006400791eb0016004c01b804f2436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34410 : (runProg 6 (evenMask 217) (s34410,get4 s34410 0) p34410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h42 h70 h76 h82 h88 h90 h92 h94 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7255 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4726,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1984,(R Z5531 u90 90),Z1984,Z1984⟩,⟨(R u63 Z2808 63),(R Z6500 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z167 u36 36),Z3826,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z167 u36 36)⟩,⟨Z1070,(R Z5009 u76 76),Z1070,Z1070⟩,⟨Z2182,(R (R Z5778 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u124 Z3003 124),Z6712,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4176,Z7631,(R u1 Z423 1)⟩,⟨(R Z1362 u28 28),Z5147,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6063 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,(R Z6878 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z634 15),Z4456,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5313 u90 90),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2621 113),(R Z6252 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,(R (R Z7085 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7292 u82 82),(R u65 Z27 65)⟩,⟨Z882,(R Z4785 u90 90),Z882,Z882⟩,⟨Z2039,(R (R Z5571 u42 42) u90 90),Z2039,Z2039⟩,⟨Z2855,Z6548,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R (R Z7530 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1100 u24 24),Z5057,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2224,(R Z5843 u42 42),Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6746,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z470,Z4242,(R Z7726 u94 94),Z470⟩,⟨Z1464,Z5183,Z1464,Z1464⟩,⟨Z2505,Z6108,Z2505,Z2505⟩,⟨(R u63 Z3247 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,(R (R Z4516 u36 36) u100 100),Z690,Z690⟩,⟨(R u102 Z1756 102),Z5359,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6311,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3451,(R Z7121 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7354,(R u1 Z44 1)⟩,⟨Z953,Z4894,Z953,Z953⟩,⟨(R Z2081 u100 100),(R (R (R Z5665 u36 36) u42 42) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2906,Z6602,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4012 u36 36) u100 100),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z5085,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u124 Z2280 124),Z5970,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 (R u92 Z3116 92) 124),Z6774,(R u124 (R u92 Z3116 92) 124),(R u124 (R u92 Z3116 92) 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4300,Z7809,(R u15 Z513 15)⟩,⟨Z1503,(R (R Z5228 u42 42) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z6151,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4576 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),(R Z5398 u42 42),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7173 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7409 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u92 Z1005 92),(R Z4934 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2122,Z5746,Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6636,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4106 u76 76),(R (R Z7565 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1293,(R Z5112 u90 90),Z1293,Z1293⟩,⟨(R Z2343 u110 110),Z6012,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,(R Z4400 u90 90),Z580,Z580⟩,⟨Z1519,(R (R Z5273 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R Z6196 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R Z7018 u70 70) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R Z4660 u42 42),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1907 102),Z5459,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2782 102),(R (R Z6393 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3566,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7267 u82 82),(R u1 Z9 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2004,(R Z5539 u90 90),Z2004,Z2004⟩,⟨(R u63 Z2820 63),(R Z6512 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1075,Z1075⟩,⟨Z2186,(R (R Z5783 u36 36) u100 100),Z2186,Z2186⟩,⟨Z3018,(R Z6716 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4190,(R Z7694 u94 94),(R u65 Z437 65)⟩,⟨(R u92 Z1370 92),(R (R Z5152 u36 36) u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6071 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z6884 u70 70) u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4474 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5329 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6268,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R (R Z7089 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R (R Z7310 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z889,(R (R Z4819 u42 42) u90 90),Z889,Z889⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5598 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2871,(R Z6556 u110 110),Z2871,Z2871⟩⟩,⟨⟨Z261,Z3881,(R (R (R Z7535 u24 24) u88 88) u110 110),Z261⟩,⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z5066 u42 42),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨Z2237,Z5853,Z2237,Z2237⟩,⟨(R u124 (R u92 Z3101 92) 124),(R Z6751 u82 82),(R u124 (R u92 Z3101 92) 124),(R u124 (R u92 Z3101 92) 124)⟩⟩,⟨⟨(R Z482 u42 42),Z4266,Z7743,(R Z482 u42 42)⟩,⟨Z1471,Z5195,Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4542,Z695,Z695⟩,⟨Z1783,Z5365,Z1783,Z1783⟩,⟨(R u124 Z2684 124),Z6320,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3460,(R Z7127 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3743,Z7378,(R u65 Z70 65)⟩,⟨Z963,(R Z4906 u76 76),Z963,Z963⟩,⟨Z2099,Z5694,Z2099,Z2099⟩,⟨(R Z2910 u88 88),Z6608,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z335 79),Z4038,(R (R Z7552 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1181,(R (R Z5092 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2302,(R (R Z5976 u24 24) u88 88),Z2302,Z2302⟩,⟨(R u63 Z3125 63),(R Z6782 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4320,Z7824,(R u15 Z524 15)⟩,⟨Z1507,(R (R Z5248 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2536 113),Z6163,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4580 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z5408,Z1885,Z1885⟩,⟨(R u113 Z2743 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R Z7183 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3771,(R Z7479 u110 110),Z141⟩,⟨Z1023,(R (R Z4945 u42 42) u76 76),Z1023,Z1023⟩,⟨Z2133,(R (R Z5763 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6647,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z386,Z4122,(R (R Z7584 u94 94) u110 110),Z386⟩,⟨Z1297,Z5127,Z1297,Z1297⟩,⟨Z2351,(R Z6031 u70 70),Z2351,Z2351⟩,⟨Z3177,(R (R Z6835 u94 94) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z588 u28 28),(R Z4410 u90 90),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5293 u42 42),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6207 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,(R Z7034 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z759 15),Z4682,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1953 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2790,(R (R Z6398 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3593,(R (R Z7216 u82 82) u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7283 u82 82) u110 110),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4754 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3847,(R (R Z7522 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1083,(R (R Z5029 u42 42) u76 76),Z1083,Z1083⟩,⟨Z2191,(R Z5819 u42 42),Z2191,Z2191⟩,⟨(R u63 Z3037 63),(R Z6726 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R Z7713 u94 94),(R u65 Z447 65)⟩,⟨Z1393,(R Z5165 u42 42),Z1393,Z1393⟩,⟨Z2477,(R Z6079 u70 70),Z2477,Z2477⟩,⟨(R u63 Z3232 63),(R (R Z6897 u70 70) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4494,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5335 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6284,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R (R Z7093 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u1 Z36 1)⟩,⟨Z926,(R (R Z4860 u36 36) u100 100),Z926,Z926⟩,⟨(R u102 Z2060 102),(R (R Z5613 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2884 u24 24),Z6568,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3907,(R (R Z7539 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨Z2242,(R Z5910 u94 94),Z2242,Z2242⟩,⟨(R u124 Z3108 124),(R Z6759 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z492,(R (R Z4275 u36 36) u100 100),(R Z7763 u110 110),Z492⟩,⟨Z1493,Z5200,Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z6132,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),(R Z6929 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R (R Z4561 u36 36) u42 42) u100 100),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1788 u36 36),Z5372,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z6348,Z2700,Z2700⟩,⟨Z3465,Z7147,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3749,(R Z7393 u110 110),(R u1 Z92 1)⟩,⟨Z967,(R (R Z4914 u42 42) u76 76),Z967,Z967⟩,⟨(R Z2108 u42 42),(R (R Z5712 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6616 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4060 u76 76),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u79 Z344 79)⟩,⟨Z1260,Z5098,Z1260,Z1260⟩,⟨Z2316,Z5990,Z2316,Z2316⟩,⟨(R u63 Z3138 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4330 u36 36) u100 100),(R Z7844 u110 110),(R u79 Z551 79)⟩,⟨Z1511,(R Z5261 u42 42),Z1511,Z1511⟩,⟨(R u49 Z2542 49),(R Z6176 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4588 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),(R Z5420 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,(R (R Z6380 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3531,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z152,Z3794,(R (R Z7494 u24 24) u88 88),Z152⟩,⟨Z1048,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1048,Z1048⟩,⟨Z2165,(R (R (R Z5768 u36 36) u42 42) u100 100),Z2165,Z2165⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z6659 u110 110),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4138,Z7592,(R (R Z402 u70 70) u88 88)⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6042 u70 70),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,Z6858,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5299,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),(R (R Z6219 u82 82) u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3327,(R Z7044 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z763 15),Z4698,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z5484,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨Z2794,Z6412,Z2794,Z2794⟩,⟨Z3613,(R Z7224 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R (R Z7287 u82 82) u110 110),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4763,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2028,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2028,Z2028⟩,⟨(R u127 Z2847 127),Z6539,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R (R Z7526 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1093,(R Z5046 u76 76),Z1093,Z1093⟩,⟨Z2211,Z5829,Z2211,Z2211⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6730 u70 70),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z459,(R (R Z4215 u36 36) u100 100),(R Z7720 u94 94),Z459⟩,⟨(R u124 (R u92 Z1438 92) 124),(R Z5173 u42 42),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R Z2501 u110 110),(R (R Z6087 u70 70) u110 110),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u63 Z3237 63),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z684,Z4510,Z684,Z684⟩,⟨(R (R Z1735 u36 36) u38 38),Z5352,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6295 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3432,Z7102,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7321 u94 94),(R u1 Z40 1)⟩,⟨Z949,(R (R Z4864 u36 36) u100 100),Z949,Z949⟩,⟨(R u102 Z2070 102),(R Z5656 u42 42),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u90 90),(R (R Z7544 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z5080,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z5956 u70 70),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u124 (R u92 Z3112 92) 124),(R (R Z6765 u24 24) u88 88),(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z3112 92) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4292,Z7771,(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),Z5207,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),Z6142,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4568 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,(R (R Z5378 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R Z7163 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7404 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z974,(R Z4921 u76 76),Z974,Z974⟩,⟨Z2115,Z5727,Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6630,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,(R (R (R Z4081 u36 36) u76 76) u100 100),(R (R (R Z7561 u24 24) u88 88) u110 110),Z354⟩,⟨(R Z1283 u90 90),(R Z5104 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,Z6000,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4356,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1515,(R (R Z5269 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2546 49),(R Z6184 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6987 u70 70) u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4636,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),Z5432,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3540,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3813,(R (R Z7499 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z1057,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1057,Z1057⟩,⟨Z2172,(R (R (R Z5773 u36 36) u42 42) u100 100),Z2172,Z2172⟩,⟨(R u124 Z2992 124),(R Z6676 u110 110),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z406,Z4158,Z7618,Z406⟩,⟨Z1341,(R Z5141 u42 42),Z1341,Z1341⟩,⟨Z2401,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2401,Z2401⟩,⟨Z3199,Z6869,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z630 15),Z4440,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5306,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2597 49),Z6236,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R Z7057 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),Z4710,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R Z5514 u42 42) u90 90),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u102 Z2798 102),Z6432,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3617,(R (R Z7243 u82 82) u94 94),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7256 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4728,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1999,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1999,Z1999⟩,⟨(R u63 Z2811 63),(R Z6503 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z173,Z3827,(R (R (R Z7515 u24 24) u88 88) u94 94),Z173⟩,⟨Z1071,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1071,Z1071⟩,⟨(R Z2183 u110 110),(R (R Z5779 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3005 124),(R Z6713 u70 70),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4186,(R Z7690 u94 94),(R u1 Z424 1)⟩,⟨(R Z1364 u28 28),(R (R Z5149 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6064 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,(R Z6879 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),Z4458,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5317 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,(R (R Z7086 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7296 u94 94),(R u65 Z28 65)⟩,⟨Z886,(R (R Z4789 u36 36) u100 100),Z886,Z886⟩,⟨Z2040,(R Z5572 u90 90),Z2040,Z2040⟩,⟨Z2859,Z6552,Z2859,Z2859⟩⟩,⟨⟨(R Z244 u70 70),Z3875,(R (R Z7531 u24 24) u88 88),(R Z244 u70 70)⟩,⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R Z5059 u90 90),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2229,(R Z5844 u42 42),Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6747,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,Z4250,(R (R Z7727 u94 94) u110 110),Z471⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z6112,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,(R Z4525 u42 42),Z691,Z691⟩,⟨(R Z1762 u100 100),Z5360,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6312,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3452,(R Z7123 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7355,(R u1 Z45 1)⟩,⟨Z960,Z4895,Z960,Z960⟩,⟨Z2083,(R (R Z5668 u36 36) u100 100),Z2083,Z2083⟩,⟨(R Z2907 u88 88),Z6603,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4018,(R (R Z7549 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z5087,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5973 u24 24) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u124 (R u92 Z3117 92) 124),(R Z6775 u110 110),(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z3117 92) 124)⟩⟩,⟨⟨(R u15 Z517 15),Z4302,(R Z7813 u110 110),(R u15 Z517 15)⟩,⟨Z1504,(R Z5231 u90 90),Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z6152,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4577 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R Z5399 u42 42),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3501,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7410 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1006,(R (R Z4938 u76 76) u90 90),Z1006,Z1006⟩,⟨Z2125,Z5751,Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R Z6638 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4108 u76 76),(R (R Z7566 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1294,(R Z5114 u90 90),Z1294,Z1294⟩,⟨(R Z2344 u110 110),(R Z6016 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),(R Z6807 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z583,(R Z4404 u90 90),Z583,Z583⟩,⟨Z1520,(R (R Z5274 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2551 49),(R Z6200 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R (R Z7027 u70 70) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z4662 u42 42),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R (R Z5465 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2783,(R (R Z6394 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3575,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7273 u82 82),(R u1 Z12 1)⟩,⟨Z811,(R (R Z4744 u42 42) u76 76),Z811,Z811⟩,⟨Z2006,(R Z5541 u90 90),Z2006,Z2006⟩,⟨(R u63 Z2824 63),(R Z6516 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z190 u100 100),Z3832,(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z190 u100 100)⟩,⟨Z1076,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1076,Z1076⟩,⟨(R Z2187 u110 110),(R (R Z5785 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3030 63),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4191,(R Z7700 u94 94),(R u65 Z440 65)⟩,⟨(R u92 Z1371 92),(R (R Z5153 u36 36) u100 100),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2454,(R Z6072 u70 70),Z2454,Z2454⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R (R Z6887 u24 24) u70 70) u88 88),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4476 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6272,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,(R (R Z7090 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R (R Z7311 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z917,(R (R Z4828 u36 36) u100 100),Z917,Z917⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5609 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),Z6559,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3885,(R (R Z7536 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),Z5067,(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2238,Z5857,Z2238,Z2238⟩,⟨(R u124 Z3105 124),(R (R Z6753 u82 82) u94 94),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z483 u42 42),Z4270,Z7749,(R Z483 u42 42)⟩,⟨Z1490,Z5196,Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6120,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4550,Z697,Z697⟩,⟨Z1785,(R Z5366 u42 42),Z1785,Z1785⟩,⟨(R u124 Z2688 124),Z6322,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3462,Z7132,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3745,Z7380,(R (R Z87 u70 70) u82 82)⟩,⟨Z964,(R (R Z4907 u76 76) u90 90),Z964,Z964⟩,⟨(R Z2104 u42 42),(R (R Z5709 u36 36) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2911 u88 88),Z6611,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z4046,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u79 Z340 79)⟩,⟨Z1235,Z5094,Z1235,Z1235⟩,⟨Z2303,Z5980,Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4325,Z7826,(R u15 Z525 15)⟩,⟨Z1508,Z5254,Z1508,Z1508⟩,⟨(R u113 Z2537 113),Z6164,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4585 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5409,Z1886,Z1886⟩,⟨(R u113 Z2744 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R (R Z7184 u82 82) u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3773,(R (R (R Z7490 u24 24) u88 88) u94 94),Z146⟩,⟨Z1025,(R Z4955 u76 76),Z1025,Z1025⟩,⟨Z2134,(R (R Z5764 u36 36) u100 100),Z2134,Z2134⟩,⟨Z2961,Z6648,Z2961,Z2961⟩⟩,⟨⟨Z397,Z4126,(R Z7585 u94 94),Z397⟩,⟨Z1298,(R (R Z5128 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2352,(R (R Z6035 u70 70) u82 82),Z2352,Z2352⟩,⟨Z3183,(R Z6836 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R Z589 u28 28),(R Z4412 u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5294 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6208 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),Z4690,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1956 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2791 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3594,(R Z7217 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7284 u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2024,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z3848,(R (R Z7523 u24 24) u88 88),Z194⟩,⟨Z1084,(R (R Z5037 u42 42) u76 76),Z1084,Z1084⟩,⟨Z2193,(R Z5822 u42 42),Z2193,Z2193⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6727 u70 70) u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4210,(R (R Z7714 u94 94) u110 110),(R u65 Z449 65)⟩,⟨(R u92 Z1425 92),Z5167,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2478,(R Z6080 u70 70),Z2478,Z2478⟩,⟨(R u63 Z3233 63),(R Z6899 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z5336 u90 90),Z1712,Z1712⟩,⟨Z2645,Z6288,Z2645,Z2645⟩,⟨Z3417,(R (R Z7094 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R (R Z7317 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z935,(R (R (R Z4861 u36 36) u42 42) u100 100),Z935,Z935⟩,⟨Z2064,(R (R Z5616 u36 36) u100 100),Z2064,Z2064⟩,⟨(R Z2885 u24 24),Z6571,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z273 u38 38),Z3978,(R (R Z7541 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1142,(R Z5074 u90 90),Z1142,Z1142⟩,⟨Z2249,Z5922,Z2249,Z2249⟩,⟨(R u124 Z3109 124),(R (R Z6760 u82 82) u110 110),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z503,(R (R Z4276 u36 36) u100 100),Z7766,Z503⟩,⟨(R Z1494 u94 94),(R Z5201 u42 42),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z6931 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z4562 u36 36) u42 42) u100 100),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R Z1789 u36 36),(R (R Z5374 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z7153,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u1 Z104 1)⟩,⟨Z969,(R Z4916 u76 76),Z969,Z969⟩,⟨Z2110,(R (R Z5713 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u49 Z2927 49),Z6619,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4068 u76 76) u90 90),(R (R Z7558 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1274,Z5099,Z1274,Z1274⟩,⟨Z2317,Z5991,Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4331 u36 36) u100 100),Z7846,(R u79 Z555 79)⟩,⟨Z1512,Z5264,Z1512,Z1512⟩,⟨(R u49 Z2543 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4628,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R (R Z6382 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3536,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z153,Z3799,(R (R Z7496 u24 24) u88 88),Z153⟩,⟨Z1051,(R (R Z4975 u76 76) u90 90),Z1051,Z1051⟩,⟨Z2166,(R (R (R Z5769 u36 36) u42 42) u100 100),Z2166,Z2166⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6660 u110 110),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4142,Z7596,(R (R Z403 u70 70) u88 88)⟩,⟨Z1308,Z5137,Z1308,Z1308⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6043 u70 70),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3195,Z6861,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),Z4426,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5300,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R (R Z6220 u82 82) u110 110),Z2594,Z2594⟩,⟨Z3352,(R Z7048 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z764 15),Z4700,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5495,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2795 102),Z6416,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3614,(R (R Z7238 u82 82) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R (R Z7288 u82 82) u110 110),(R u65 Z24 65)⟩,⟨Z875,Z4764,Z875,Z875⟩,⟨Z2029,(R (R Z5567 u42 42) u90 90),Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6540,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u1 Z213 1)⟩,⟨Z1094,(R Z5047 u76 76),Z1094,Z1094⟩,⟨Z2214,(R Z5838 u42 42),Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R Z6731 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,(R (R Z4216 u36 36) u100 100),(R (R Z7723 u94 94) u110 110),Z460⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),(R Z5174 u42 42),(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R Z2502 u110 110),(R Z6091 u70 70),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3238 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z686,(R (R Z4513 u36 36) u100 100),Z686,Z686⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5353 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2669 u60 60),(R (R Z6296 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3433,Z7104,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7348 u94 94),(R u1 Z41 1)⟩,⟨Z950,(R (R Z4865 u36 36) u100 100),Z950,Z950⟩,⟨(R u102 Z2071 102),Z5659,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2896,(R Z6588 u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z309 15),Z4002,(R (R Z7545 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1167,(R Z5081 u42 42),Z1167,Z1167⟩,⟨Z2269,Z5960,Z2269,Z2269⟩,⟨(R u124 (R u92 Z3113 92) 124),Z6766,(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z3113 92) 124)⟩⟩,⟨⟨(R Z510 u90 90),Z4294,Z7782,(R Z510 u90 90)⟩,⟨Z1499,(R (R Z5212 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6143,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4570 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1810,(R (R Z5379 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2724,(R (R Z6362 u24 24) u88 88),Z2724,Z2724⟩,⟨Z3493,Z7165,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R (R Z7406 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z980,(R Z4926 u76 76),Z980,Z980⟩,⟨Z2116,(R Z5733 u42 42),Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6631,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z357,(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R (R Z7562 u24 24) u88 88) u110 110),Z357⟩,⟨(R Z1285 u90 90),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,Z6003,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R Z4374 u90 90),Z567,Z567⟩,⟨Z1516,(R (R (R Z5270 u36 36) u42 42) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4638,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z5443,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3553,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3814,(R (R Z7500 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1058,(R (R Z5005 u42 42) u76 76),Z1058,Z1058⟩,⟨Z2176,(R (R Z5774 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u124 Z2994 124),Z6684,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u42 42),(R Z7623 u110 110),(R u1 Z414 1)⟩,⟨Z1355,Z5143,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6048 u24 24) u70 70) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,(R Z6874 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),Z4446,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1629 u28 28),Z5307,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2598 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R (R Z7068 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),Z4718,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z5521 u90 90),Z1977,Z1977⟩,⟨(R u102 Z2799 102),Z6444,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3618,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7260 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R Z4733 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R (R Z5535 u42 42) u90 90),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6504 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z179,Z3829,(R (R (R Z7516 u24 24) u88 88) u94 94),Z179⟩,⟨Z1072,(R (R (R (R Z5014 u36 36) u42 42) u76 76) u100 100),Z1072,Z1072⟩,⟨(R Z2184 u110 110),(R (R Z5780 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3008,(R (R Z6714 u70 70) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R Z7692 u94 94),(R u1 Z426 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5150 u36 36) u42 42) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6067 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u110 110),Z6881,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z646 79),Z4466,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5327 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,(R (R Z7087 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R (R Z7307 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z887,(R (R Z4803 u36 36) u100 100),Z887,Z887⟩,⟨Z2050,(R Z5574 u90 90),Z2050,Z2050⟩,⟨Z2860,(R Z6554 u110 110),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3879,(R (R Z7532 u24 24) u88 88),Z249⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5062,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2230,(R Z5846 u42 42),Z2230,Z2230⟩,⟨(R u124 Z3099 124),(R Z6748 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z473,(R Z4258 u90 90),(R (R Z7729 u94 94) u110 110),Z473⟩,⟨Z1469,Z5193,Z1469,Z1469⟩,⟨(R u49 Z2510 49),(R (R Z6113 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,Z4534,Z692,Z692⟩,⟨Z1765,Z5362,Z1765,Z1765⟩,⟨(R u124 Z2678 124),Z6314,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3456,(R (R Z7124 u94 94) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7372,(R u65 Z63 65)⟩,⟨Z961,Z4897,Z961,Z961⟩,⟨Z2095,(R (R Z5669 u36 36) u100 100),Z2095,Z2095⟩,⟨(R Z2908 u88 88),Z6604,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R (R Z7550 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z5088 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,(R (R Z5974 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u124 Z3118 124),Z6778,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4310,Z7818,(R u15 Z518 15)⟩,⟨Z1505,(R Z5234 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2534 113),(R Z6155 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4578 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z5404,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R (R Z7177 u82 82) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z7412 u94 94),(R u65 Z130 65)⟩,⟨(R u92 Z1016 92),(R Z4941 u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2130,(R (R (R Z5761 u36 36) u42 42) u100 100),Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z6639 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4110 u76 76),(R Z7578 u94 94),(R Z378 u24 24)⟩,⟨Z1295,(R (R Z5117 u36 36) u100 100),Z1295,Z1295⟩,⟨(R Z2345 u110 110),Z6024,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),Z6817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4406 u90 90),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5276 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6203 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R Z7028 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),(R Z4669 u42 42),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R (R (R Z5466 u36 36) u42 42) u100 100),Z1923,Z1923⟩,⟨(R u102 Z2787 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3589,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R Z7275 u82 82),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4747 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2009,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2009,Z2009⟩,⟨(R u63 Z2826 63),(R (R Z6519 u94 94) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3842,(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z191 u76 76) u100 100)⟩,⟨Z1081,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1081,Z1081⟩,⟨(R Z2188 u110 110),(R (R Z5787 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3031 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4198 u90 90),(R Z7707 u94 94),(R u65 Z441 65)⟩,⟨(R u92 Z1375 92),(R (R Z5154 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2465,(R Z6075 u70 70),Z2465,Z2465⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6894 u70 70),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5333 u42 42) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6276,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R (R Z7313 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z922,(R (R Z4849 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z2058 102),(R (R (R Z5610 u36 36) u42 42) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2882 u24 24),Z6563,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R (R Z7537 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),Z5068,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨(R u124 (R u92 Z3106 92) 124),(R Z6754 u82 82),(R u124 (R u92 Z3106 92) 124),(R u124 (R u92 Z3106 92) 124)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4273 u36 36) u100 100),Z7754,(R Z484 u42 42)⟩,⟨Z1491,Z5197,Z1491,Z1491⟩,⟨(R u49 Z2520 49),Z6130,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3253 127),(R Z6927 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4558 u36 36) u100 100),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1786 u36 36),Z5369,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u124 Z2691 124),Z6332,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3463,Z7136,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z7389,Z88⟩,⟨Z965,(R Z4910 u76 76),Z965,Z965⟩,⟨(R Z2105 u42 42),(R (R (R Z5710 u36 36) u42 42) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2912,Z6612,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),(R Z4050 u76 76),(R (R Z7554 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1236,(R Z5095 u42 42),Z1236,Z1236⟩,⟨Z2304,(R Z5986 u94 94),Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4327,Z7834,(R u15 Z531 15)⟩,⟨Z1509,(R (R Z5258 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2538 113),Z6168,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4586 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z5411,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z147,Z3774,(R (R Z7491 u24 24) u88 88),Z147⟩,⟨Z1038,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1038,Z1038⟩,⟨Z2135,(R (R Z5765 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2965,Z6652,Z2965,Z2965⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4128,(R Z7586 u94 94),(R (R Z400 u70 70) u88 88)⟩,⟨Z1305,Z5130,Z1305,Z1305⟩,⟨Z2358,(R (R Z6036 u70 70) u82 82),Z2358,Z2358⟩,⟨Z3185,(R Z6844 u110 110),Z3185,Z3185⟩⟩,⟨⟨(R Z590 u28 28),(R Z4418 u90 90),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5295 u42 42),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6212 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R (R Z7042 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z4691,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1962 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2792,(R (R Z6400 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3595,(R Z7218 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7285 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4758 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2025,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2025,Z2025⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3849,(R (R Z7524 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z1085,(R (R Z5038 u42 42) u76 76),Z1085,Z1085⟩,⟨Z2198,Z5824,Z2198,Z2198⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6728 u70 70),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4213 u36 36) u100 100),(R Z7717 u94 94),(R u65 Z450 65)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z5168,(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨Z2479,(R Z6083 u70 70),Z2479,Z2479⟩,⟨(R u63 Z3234 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5339 u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3418,Z7097,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,(R (R Z7318 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z940,(R (R Z4862 u36 36) u100 100),Z940,Z940⟩,⟨Z2065,(R (R Z5653 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2886,Z6572,Z2886,Z2886⟩⟩,⟨⟨Z300,Z3982,(R (R (R Z7542 u24 24) u88 88) u110 110),Z300⟩,⟨(R Z1150 u24 24),Z5077,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z5930,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u124 (R u92 Z3110 92) 124),(R Z6762 u82 82),(R u124 (R u92 Z3110 92) 124),(R u124 (R u92 Z3110 92) 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4288 u42 42),Z7767,(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1495 u94 94),Z5202,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z4563 u36 36) u42 42) u100 100),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1791,(R (R (R Z5375 u36 36) u42 42) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,(R Z7154 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R Z7401 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z970,(R Z4917 u76 76),Z970,Z970⟩,⟨Z2112,(R (R Z5714 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u49 Z2930 49),Z6624,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,(R Z4070 u76 76),(R (R Z7559 u24 24) u88 88),Z349⟩,⟨Z1280,Z5101,Z1280,Z1280⟩,⟨Z2318,Z5992,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4332 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,Z5265,Z1513,Z1513⟩,⟨(R u49 Z2544 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z6985 u70 70) u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4630,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R (R Z5424 u42 42) u90 90),Z1897,Z1897⟩,⟨Z2768,(R (R Z6384 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3538,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z158,Z3808,(R (R (R Z7497 u24 24) u88 88) u110 110),Z158⟩,⟨Z1052,(R (R Z4976 u76 76) u90 90),Z1052,Z1052⟩,⟨Z2170,(R (R (R Z5770 u36 36) u42 42) u100 100),Z2170,Z2170⟩,⟨(R Z2990 u42 42),Z6668,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z404 u88 88),Z4146,Z7604,(R Z404 u88 88)⟩,⟨(R Z1311 u28 28),(R (R Z5138 u36 36) u100 100),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6044 u70 70),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3196,Z6864,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4432 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u49 Z2595 49),(R Z6228 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,(R Z7050 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z765 15),Z4706,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z5505,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u102 Z2796 102),Z6420,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3615,(R (R Z7239 u82 82) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7290 u82 82),(R u65 Z25 65)⟩,⟨Z879,Z4767,Z879,Z879⟩,⟨Z2030,(R (R Z5568 u42 42) u90 90),Z2030,Z2030⟩,⟨(R u127 Z2850 127),Z6543,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R (R Z7528 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1095,(R Z5050 u76 76),Z1095,Z1095⟩,⟨Z2217,(R Z5839 u42 42),Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z462,Z4234,(R Z7724 u94 94),Z462⟩,⟨Z1447,(R Z5175 u42 42),Z1447,Z1447⟩,⟨(R Z2503 u110 110),(R Z6096 u70 70),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3239 63),(R (R Z6912 u70 70) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,(R (R Z4514 u36 36) u100 100),Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),Z5355,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2670 u36 36),Z6300,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3434,Z7106,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R (R Z7349 u94 94) u110 110),(R u1 Z42 1)⟩,⟨Z951,(R (R Z4867 u36 36) u100 100),Z951,Z951⟩,⟨(R u102 Z2072 102),Z5660,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2897,Z6596,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z315 15),Z4006,(R (R Z7546 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1168,Z5083,Z1168,Z1168⟩,⟨(R u124 Z2271 124),(R Z5964 u82 82),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3114 124),(R Z6768 u94 94),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4296,(R Z7787 u110 110),(R (R Z511 u76 76) u90 90)⟩,⟨Z1501,(R Z5223 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z6144,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4572 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R (R Z5381 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z7166,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u65 Z126 65)⟩,⟨Z986,(R (R (R Z4927 u36 36) u76 76) u100 100),Z986,Z986⟩,⟨Z2119,(R Z5734 u42 42),Z2119,Z2119⟩,⟨(R u113 Z2946 113),Z6632,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R (R Z7563 u24 24) u88 88) u110 110),Z364⟩,⟨(R Z1286 u90 90),(R (R Z5108 u42 42) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2340,Z6004,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z569,(R (R (R Z4384 u36 36) u90 90) u100 100),Z569,Z569⟩,⟨Z1517,(R (R Z5271 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u49 Z2548 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),(R Z7004 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4646,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R (R Z6390 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3560,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3817,(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z165 u36 36)⟩,⟨Z1063,(R Z5007 u76 76),Z1063,Z1063⟩,⟨Z2177,(R (R Z5775 u36 36) u100 100),Z2177,Z2177⟩,⟨Z2997,Z6688,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),Z4172,Z7624,(R u1 Z415 1)⟩,⟨Z1356,Z5144,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6059 u70 70) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,Z6875,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z632 15),Z4450,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1630 u24 24),Z5309,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3375,(R (R Z7082 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z786 79),Z4719,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1978,Z1978⟩,⟨Z2801,Z6448,Z2801,Z2801⟩,⟨Z3619,(R (R Z7245 u82 82) u94 94),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z7264 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R Z4740 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2002,(R Z5538 u90 90),Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6507 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3830,(R (R (R Z7517 u24 24) u88 88) u94 94),(R Z188 u76 76)⟩,⟨Z1074,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1074,Z1074⟩,⟨(R Z2185 u110 110),(R (R Z5782 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3016 u90 90),(R Z6715 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4189,(R (R Z7693 u94 94) u110 110),(R u65 Z434 65)⟩,⟨(R u92 Z1369 92),(R (R Z5151 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),Z6883,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4470,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5328 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,(R (R Z7088 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z30 65)⟩,⟨Z888,(R (R (R Z4816 u36 36) u90 90) u100 100),Z888,Z888⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5581 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2870,(R Z6555 u110 110),Z2870,Z2870⟩⟩,⟨⟨Z258,Z3880,(R (R Z7534 u24 24) u88 88),Z258⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5063 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2236,(R Z5849 u42 42),Z2236,Z2236⟩,⟨(R u124 Z3100 124),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z481 u42 42),Z4262,Z7733,(R Z481 u42 42)⟩,⟨Z1470,(R Z5194 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R Z6917 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4538,Z694,Z694⟩,⟨Z1782,(R (R Z5363 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u124 Z2682 124),Z6316,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3458,(R Z7125 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,Z7374,(R u65 Z65 65)⟩,⟨Z962,Z4900,Z962,Z962⟩,⟨Z2096,(R (R Z5671 u36 36) u100 100),Z2096,Z2096⟩,⟨(R Z2909 u88 88),Z6607,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),Z4034,(R (R Z7551 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z5091,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,(R (R Z5975 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3124,(R (R Z6779 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4312,(R Z7823 u110 110),(R u15 Z519 15)⟩,⟨Z1506,Z5247,Z1506,Z1506⟩,⟨(R u113 Z2535 113),(R Z6156 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4579 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5405,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z7181 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3769,(R Z7441 u94 94),Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z4942 u36 36) u76 76) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2131,(R (R Z5762 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6643,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4118 u76 76),(R Z7583 u94 94),(R Z379 u24 24)⟩,⟨Z1296,(R Z5120 u42 42),Z1296,Z1296⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨Z3175,(R Z6834 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z587,(R Z4408 u90 90),Z587,Z587⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5292 u42 42),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6204 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,(R Z7029 u70 70),Z3321,Z3321⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R u102 Z1951 102),(R (R Z5467 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2789 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3591,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7278 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4753,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,(R (R (R (R Z5544 u36 36) u42 42) u90 90) u100 100),Z2010,Z2010⟩,⟨(R u127 Z2834 127),(R (R Z6520 u94 94) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3845,(R (R (R Z7521 u24 24) u88 88) u94 94),(R (R Z192 u76 76) u100 100)⟩,⟨Z1082,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1082,Z1082⟩,⟨Z2189,(R Z5817 u42 42),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z6721 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,(R Z7709 u94 94),(R u65 Z446 65)⟩,⟨(R u92 Z1376 92),(R (R Z5156 u36 36) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2467,(R Z6076 u70 70),Z2467,Z2467⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6896 u70 70),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5334 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6280 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R (R Z7092 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R (R Z7315 u24 24) u88 88),Z35⟩,⟨Z925,Z4855,Z925,Z925⟩,⟨(R u102 Z2059 102),(R (R Z5611 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2883 u24 24),Z6564,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3899 u76 76),(R (R Z7538 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1129,Z5069,Z1129,Z1129⟩,⟨Z2241,(R Z5886 u82 82),Z2241,Z2241⟩,⟨(R u124 (R u92 Z3107 92) 124),(R Z6757 u82 82),(R u124 (R u92 Z3107 92) 124),(R u124 (R u92 Z3107 92) 124)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4274 u36 36) u100 100),(R Z7759 u110 110),(R Z485 u42 42)⟩,⟨Z1492,(R (R Z5198 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u49 Z2522 49),Z6131,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3254 127),(R (R Z6928 u70 70) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4560 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1787 u36 36),Z5370,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u100 100),Z6344,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3464,Z7144,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3747,(R Z7392 u110 110),(R u1 Z91 1)⟩,⟨Z966,(R (R (R Z4911 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨(R Z2107 u42 42),(R (R Z5711 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6615 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4058 u76 76),(R (R Z7555 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1259,Z5096,Z1259,Z1259⟩,⟨Z2314,(R Z5988 u94 94),Z2314,Z2314⟩,⟨(R u63 Z3137 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4329 u36 36) u100 100),(R Z7843 u110 110),(R u79 Z550 79)⟩,⟨Z1510,Z5260,Z1510,Z1510⟩,⟨(R u113 Z2540 113),(R Z6172 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4587 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z5414,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R (R Z6378 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3527,(R Z7195 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z149,Z3793,(R (R Z7493 u24 24) u88 88),Z149⟩,⟨Z1046,(R Z4963 u76 76),Z1046,Z1046⟩,⟨Z2164,(R (R Z5767 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨(R Z401 u70 70),(R Z4134 u90 90),(R Z7587 u94 94),(R Z401 u70 70)⟩,⟨Z1306,Z5134,Z1306,Z1306⟩,⟨Z2364,(R Z6040 u70 70),Z2364,Z2364⟩,⟨Z3189,(R Z6852 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R Z591 u28 28),(R Z4420 u90 90),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5297 u42 42),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6216 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R Z7043 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z4696,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5472 u36 36) u100 100),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u102 Z2793 102),(R Z6408 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3596,(R Z7222 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R Z7286 u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4761 u42 42),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2027,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2027,Z2027⟩,⟨(R u127 Z2846 127),Z6538,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R (R Z7525 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1086,(R (R Z5039 u42 42) u76 76),Z1086,Z1086⟩,⟨Z2204,Z5827,Z2204,Z2204⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6729 u70 70),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4214 u36 36) u100 100),(R Z7718 u94 94),(R u65 Z452 65)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R Z5172 u42 42),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨Z2498,(R Z6084 u70 70),Z2498,Z2498⟩,⟨(R u63 Z3235 63),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z680,Z4504,Z680,Z680⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5342 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2654,(R (R Z6294 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3420,Z7098,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R Z7319 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z941,(R (R Z4863 u36 36) u100 100),Z941,Z941⟩,⟨Z2066,Z5655,Z2066,Z2066⟩,⟨Z2888,Z6574,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z305 15),Z3986,(R (R Z7543 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),(R (R Z5078 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z5934,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u124 Z3111 124),(R Z6763 u82 82),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4290,Z7768,(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1496 u94 94),Z5204,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z4564 u36 36) u42 42) u100 100),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1808,(R (R Z5376 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2712 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7402 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z973,(R Z4920 u76 76),Z973,Z973⟩,⟨Z2113,(R (R Z5716 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z6628,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,(R Z4074 u76 76),(R (R Z7560 u24 24) u88 88),Z353⟩,⟨(R Z1282 u90 90),(R Z5103 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,Z5999,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4348,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,Z5267,Z1514,Z1514⟩,⟨(R u49 Z2545 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z6986 u70 70) u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4634,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),(R Z5427 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3539,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z162,Z3810,(R (R Z7498 u24 24) u88 88),Z162⟩,⟨Z1053,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1053,Z1053⟩,⟨Z2171,(R (R (R Z5771 u36 36) u42 42) u100 100),Z2171,Z2171⟩,⟨(R (R Z2991 u42 42) u60 60),Z6672,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4152 u36 36) u100 100),Z7607,(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1314 u28 28),Z5140,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R (R Z6046 u24 24) u70 70) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3197,Z6866,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),Z4438,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5303,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2596 49),(R Z6232 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R (R Z7054 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),Z4708,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R (R Z5511 u36 36) u90 90) u100 100),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2797,Z6428,Z2797,Z2797⟩,⟨Z3616,(R (R Z7241 u82 82) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7291 u82 82),(R u65 Z26 65)⟩,⟨Z881,(R (R Z4774 u36 36) u100 100),Z881,Z881⟩,⟨Z2038,(R (R Z5569 u42 42) u90 90),Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z6547,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R (R Z7529 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1096,(R Z5053 u76 76),Z1096,Z1096⟩,⟨Z2219,(R Z5842 u42 42),Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,Z4238,(R Z7725 u94 94),Z465⟩,⟨Z1452,(R Z5177 u42 42),Z1452,Z1452⟩,⟨(R Z2504 u110 110),(R Z6104 u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3244 63),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z689,(R (R Z4515 u36 36) u100 100),Z689,Z689⟩,⟨(R u102 Z1755 102),(R Z5356 u42 42),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6310,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3437,(R Z7118 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R Z7350 u94 94),(R u1 Z43 1)⟩,⟨Z952,Z4890,Z952,Z952⟩,⟨Z2076,Z5662,Z2076,Z2076⟩,⟨Z2899,Z6600,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4010 u36 36) u100 100),(R (R Z7547 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1171,Z5084,Z1171,Z1171⟩,⟨(R u124 Z2274 124),Z5968,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u92 Z3115 92) 124),Z6772,(R u124 (R u92 Z3115 92) 124),(R u124 (R u92 Z3115 92) 124)⟩⟩,⟨⟨Z512,Z4298,(R Z7808 u110 110),Z512⟩,⟨Z1502,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4574 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z5397 u42 42),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z7408 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u92 Z1004 92),(R (R Z4930 u42 42) u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2121,(R Z5737 u42 42),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6635,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R Z4102 u76 76),(R (R Z7564 u24 24) u88 88),Z366⟩,⟨Z1287,(R Z5110 u90 90),Z1287,Z1287⟩,⟨(R Z2342 u110 110),Z6008,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z574,(R (R Z4396 u42 42) u90 90),Z574,Z574⟩,⟨Z1518,(R (R Z5272 u36 36) u100 100),Z1518,Z1518⟩,⟨(R u49 Z2549 49),(R Z6195 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R Z7017 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4648,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2781,(R (R Z6392 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3564,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3823,(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z166 u36 36)⟩,⟨Z1065,(R Z5008 u76 76),Z1065,Z1065⟩,⟨Z2178,(R (R Z5776 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u124 Z3002 124),(R Z6695 u110 110),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4174,Z7626,(R u1 Z421 1)⟩,⟨Z1361,Z5145,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6062 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,Z6876,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z633 15),Z4454,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5311,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z787 79),Z4720,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1981,(R (R Z5525 u42 42) u90 90),Z1981,Z1981⟩,⟨Z2806,(R Z6496 u94 94),Z2806,Z2806⟩,⟨Z3620,(R Z7254 u82 82),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34410 ok34410)
