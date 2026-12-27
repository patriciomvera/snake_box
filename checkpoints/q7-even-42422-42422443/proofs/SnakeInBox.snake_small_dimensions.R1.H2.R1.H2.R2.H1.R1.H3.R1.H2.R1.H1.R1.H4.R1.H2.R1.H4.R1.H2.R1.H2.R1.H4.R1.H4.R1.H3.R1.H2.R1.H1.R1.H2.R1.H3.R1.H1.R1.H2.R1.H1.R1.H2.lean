import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952513) (lf 127550597431316) (lf 57349)) (node (lf 319523) (lf 16913031292) (lf 9003056058540317540434) (lf 319523)) (node (lf 1026937276495052932) (lf 123159664394326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 111063493083210) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907719) (lf 3211577) (lf 11140956198) (lf 9731907719)) (node (lf 58827026571307) (lf 9150341751067296202780) (lf 58827026571307) (lf 58827026571307)) (node (lf 8781650092566125265038) (lf 891817738707189768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194667) (lf 7453223270889304653832) (lf 7584194667) (lf 7584194667))) (node (node (lf 10035389081661512712200) (lf 3285391) (lf 13154222148) (lf 10035389081661512712200)) (node (lf 134152768077988) (lf 138549740404776) (lf 134152768077988) (lf 134152768077988)) (node (lf 121510330785989) (lf 120959097602068) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250566740) (lf 7674584201973245181964) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14698373275) (lf 837761900606865448) (lf 8560136028093227171896) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 9150539919346505515054) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 14967079004) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732019293) (lf 945832894810177548) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597575) (lf 3293449) (lf 111061680865316) (lf 1597575)) (node (lf 15369314469) (lf 1135039058432458864) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 8265096221399022469198) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 115455969452114) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3547567) (lf 103365502009386) (lf 13624270987)) (node (lf 59926403964965) (lf 113260167282716) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 76972189450252) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194319) (lf 111059801817096) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3187075) (lf 127557308317776) (lf 3422724115)) (node (lf 135802102669491) (lf 1008906378532012076) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 891802892548751396) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 7674611223571009454092) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719763613) (lf 119857706909740) (lf 7305793462074738245692) (lf 121508719763613)) (node (lf 11658900736126696767532) (lf 9150539923744552026166) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1135030266232520860) (lf 990896933328093234) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 1044925280483049492) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 7453313358275015016484) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 7084369458605781860368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 9150593983432754987092) (lf 6241738821) (lf 6241738821)) (node (lf 66527500738601) (lf 6124949611188743929864) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 702640716170477700) (lf 3195219) (lf 1098971775352274986) (lf 702640716170477700)) (node (lf 131403384971431) (lf 8855446047466539712540) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 909804096918732812) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419314385) (lf 9002839845076273135624) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237015) (lf 105564055560256) (lf 7748479285549995622450) (lf 1237015)) (node (lf 66524816023593) (lf 14362001452) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398212635) (lf 765703202493775910) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121131113) (lf 7305712370893166362636) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319063) (lf 864793393975787578) (lf 7674755369545411149892) (lf 1319063)) (node (lf 516151) (lf 9298276008120105762874) (lf 516151) (lf 516151)) (node (lf 123709890896033) (lf 891820484734795844) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105591) (lf 14764703764) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 8560280132286187012132) (lf 10134560903)) (node (lf 128104447402149) (lf 7896161305839299887120) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 122608700391487) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 801715503818244104) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3473761) (lf 127555697705016) (lf 11745222795)) (node (lf 12550824083) (lf 7895990182247599030312) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 778260) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 9002956938666584981512) (lf 16846332147) (lf 16846332147))) (node (node (lf 12349341846) (lf 1080953530431176720) (lf 8560199075189475590194) (lf 12349341846)) (node (lf 16711622825) (lf 1008926169741606956) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 12819333180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 7748515293456293724172) (lf 2056315) (lf 2056315))) (node (node (lf 6509830173) (lf 1116998271643877440) (lf 909835983628353606) (lf 6509830173)) (node (lf 1153027620231151776) (lf 9298239982621621616704) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1004417079401119814) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 990899676335603732) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 91270471270436) (lf 155655)) (node (lf 1368227) (lf 1135020366734786638) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 123159932829786) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693605) (lf 1099000918181838922) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342585993) (lf 3391803) (lf 7231952430489609371686) (lf 11342585993)) (node (lf 90068884532267569981440010) (lf 1116978477548273692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965263) (lf 945860934235734024) (lf 7583965263) (lf 7583965263)) (node (lf 8389533805) (lf 9002749773083725561864) (lf 8389533805) (lf 8389533805))) (node (node (lf 88520417976457) (lf 3482023) (lf 120959567364166) (lf 88520417976457)) (node (lf 31339772796967) (lf 8855401018067335692328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 12818677780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 6272640659568023879692) (lf 16443662549) (lf 16443662549))) (node (node (lf 33537050976269) (lf 954855490918711336) (lf 8560172056890246201400) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 1564780) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 1044912086612508684) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3408145) (lf 127554355527716) (lf 1335443)) (node (lf 56628003282983) (lf 6715371526736136437776) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 8043744299713359953998) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 1044956072647655516) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 120957688315946) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 123155772080156) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898670224) (lf 747674510333100044) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911055) (lf 127552476479496) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 3416479) (lf 127557442535506) (lf 12013723795)) (node (lf 135801968418983) (lf 954865381221548076) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 936838888822538276) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130791) (lf 101164465455116) (lf 16712130791) (lf 16712130791))) (node (node (lf 990895282853224602) (lf 136350381572140) (lf 8560172059089269456956) (lf 990895282853224602)) (node (lf 139101174472891) (lf 9150449853951027707962) (lf 139101174472891) (lf 139101174472891)) (node (lf 794719) (lf 1099000916571226162) (lf 794719) (lf 794719)) (node (lf 1153060609606779068) (lf 1044926379994693652) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 828752498637864996) (lf 11074117765)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738765) (lf 8265123247394833252438) (lf 6241738765) (lf 6241738765)) (node (lf 13282160193960349040680) (lf 6936606350433440595976) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 85771370446980) (lf 3178841) (lf 108863597101106) (lf 85771370446980)) (node (lf 1071961176664260750) (lf 819747494782402600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 1004418175020449804) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541456) (lf 8117414143935113560072) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237127) (lf 756694357259911184) (lf 7674728338052042227762) (lf 1237127)) (node (lf 12953526455) (lf 16643981356) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 1004410480183771174) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 801717706734059532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269911) (lf 1008908582051905594) (lf 8117504248913009967172) (lf 1269911)) (node (lf 1564855) (lf 119859653066816) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 936856481008582724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 882803388063301652) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3457325) (lf 93469628776486) (lf 13355835527)) (node (lf 101716168319113) (lf 8265105194513416765456) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 12818677855) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621449384) (lf 891787497707831304) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892968591) (lf 3195235) (lf 108864268189756) (lf 13892968591)) (node (lf 12685090995) (lf 102265856147496) (lf 12685090995) (lf 12685090995)) (node (lf 46734814781461) (lf 122607894986772) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 738667307118788620) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 819744752848519196) (lf 8560226096787239862322) (lf 1269787)) (node (lf 1531963) (lf 1135043453861691436) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 13289119814) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 9002893890470824935436) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319069) (lf 14228676692) (lf 9003056051943247773766) (lf 1319069)) (node (lf 614467) (lf 119860592590926) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 990900776048754758) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 108858899480596) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 6567806592340562624548) (lf 1106053)) (node (lf 24741763391493) (lf 1008923975214694486) (lf 24741763391493) (lf 24741763391493)) (node (lf 98531217821735768159698950) (lf 131956428636256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 114356457824336) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3277117) (lf 7305757421183091310630) (lf 5033271307)) (node (lf 129205167022219) (lf 9150404801462079504412) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434513) (lf 990866691188293640) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630630956) (lf 7305676339897124077576) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 720655664502898824) (lf 3195253) (lf 114362765934666) (lf 720655664502898824)) (node (lf 30239992635415) (lf 11677319212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 860280998322323492) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 7748380185467472363532) (lf 16712114389) (lf 16712114389))) (node (node (lf 85835946946058649289785356) (lf 1134999476013858856) (lf 8117477220718175928376) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 117659958689846) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 16376389748) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852565098911132447113276) (lf 11006148628) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 7453286336677250744356) (lf 1409359877)) (node (lf 100617059377319) (lf 9150341744470226436112) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 9150666037728258162766) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911015) (lf 1099000919389798492) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3260743) (lf 6789203553321033809962) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 7896134290838605381660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618231379) (lf 9396019212) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 7231925392399170682888) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3383707) (lf 14764834908) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 927847081589604396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967255) (lf 990896932388569124) (lf 8120967255) (lf 8120967255)) (node (lf 16577880247) (lf 111060070252556) (lf 16577880247) (lf 16577880247))) (node (node (lf 270363) (lf 13087653934) (lf 8560226102284798001212) (lf 270363)) (node (lf 12953559197) (lf 131953878499386) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1004411580903374904) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 11945787412) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8560172045895129923620) (lf 1105927)) (node (lf 57727112241161) (lf 116557896908816) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383245) (lf 9298167937122211463254) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803303) (lf 7748263089678137262088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301739535) (lf 3342681) (lf 127555295051826) (lf 5301739535)) (node (lf 32439284424723) (lf 954855485616783400) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929188018558074372242) (lf 105012756578316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 7748515291257270468616) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 864780748316999696) (lf 882803390747803698) (lf 14429642899)) (node (lf 136902151184567) (lf 1080977167783411756) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 801734198536060970) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238713) (lf 8560117989505461846028) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237135) (lf 12886237248) (lf 945863681135755332) (lf 1237135)) (node (lf 11806492703664705601592) (lf 138551351017536) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 1044942878508122180) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 945857082320945172) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 97867675353126) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 756690502258327580) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967751) (lf 74773166194696) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 990866690986377224) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361898509) (lf 3342691) (lf 120958896275516) (lf 44531361898509)) (node (lf 16443220147) (lf 9298023796645367906344) (lf 16443220147) (lf 16443220147)) (node (lf 6241820693) (lf 108864469516308) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 882782497342128140) (lf 2007157) (lf 2007157))) (node (node (lf 10537361555) (lf 13087506460) (lf 8560235103986494619698) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 13556768842) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 7748542315054057996300) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319057) (lf 15033720928) (lf 9002956974950468698186) (lf 1319057)) (node (lf 1663171) (lf 138552290541646) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 108858899685446) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 1098989367538040852) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597573) (lf 3457287) (lf 101166076067876) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1135026963804553306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 138554572243056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547813) (lf 1004423677276291154) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3440961) (lf 1044926380263669798) (lf 10403029131)) (node (lf 1053944578863022218) (lf 105563585773596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 74774039224328) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 101164197019656) (lf 7449927727) (lf 7449927727))) (node (node (lf 936836693155217544) (lf 3252619) (lf 13556875338) (lf 936836693155217544)) (node (lf 93696104730989123407855638) (lf 837769590141796396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 882810541331480612) (lf 7986667591) (lf 7986667591)) (node (lf 16443547861) (lf 93467883945996) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230797) (lf 1335340) (lf 8560280143281303289912) (lf 121506572230797)) (node (lf 35738221912093) (lf 136351656640566) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053717661) (lf 891817741525762098) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067049149) (lf 891802890870751252) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 8560090981101837107236) (lf 2483134469)) (node (lf 127005875314855) (lf 1008885487811002384) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432453) (lf 9298122900026426048596) (lf 5436432453) (lf 5436432453)) (node (lf 9076870068535266164902) (lf 134153237332076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3020136461) (lf 3408207) (lf 7231970447087142141994) (lf 3020136461)) (node (lf 11142328850567594852390) (lf 8265105201110486532124) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 882782499154460684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242064) (lf 8117369107938839773192) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1243039678521843730) (lf 3539327) (lf 16375513196) (lf 1243039678521843730)) (node (lf 1515577) (lf 1116998268757737516) (lf 1515577) (lf 1515577)) (node (lf 189124053745748) (lf 105014367191076) (lf 189124053745748) (lf 189124053745748)) (node (lf 9150697582724241866934) (lf 127552744914956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 778267) (lf 981884785264377910) (lf 1044938474891575356) (lf 778267)) (node (lf 1135012671898730652) (lf 8265105217603160948794) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1843297) (lf 882808887433527356) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 13288128532) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 9002920925262728740900) (lf 4764803079)) (node (lf 57728185999369) (lf 131951059927056) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628101) (lf 9150593986731289870426) (lf 7315628101) (lf 7315628101)) (node (lf 132506789388457) (lf 9002641686692668473352) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956875) (lf 3293533) (lf 107764488110136) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 1080956277062205480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241820755) (lf 1099000914021089292) (lf 6241820755) (lf 6241820755)) (node (lf 7986896947) (lf 891787500258377736) (lf 7986896947) (lf 7986896947))) (node (node (lf 12416376969) (lf 954852740864573456) (lf 9002902918560800620594) (lf 12416376969)) (node (lf 12953526441) (lf 1135023662652096556) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675210) (lf 1098983323848310826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284664) (lf 8117414146134136815628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826959) (lf 963875884313002048) (lf 9003002007648207601732) (lf 1826959)) (node (lf 141300197728441) (lf 9150539929242110165056) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 122608700719172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 103361341259796) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740061023700435124228) (lf 3309875) (lf 114360350015526) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 92369446043676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 12818907144) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 6272631650169745866760) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 3309929) (lf 111063828348996) (lf 82209907356971112272592904)) (node (lf 16443187365) (lf 119858042454056) (lf 16443187365) (lf 16443187365)) (node (lf 64327672045637) (lf 122609505796116) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681444) (lf 6272631652368769122316) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 990889781804892210) (lf 12550627475)) (node (lf 138001394393259) (lf 123156980039726) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321693) (lf 14094426194) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 8117504218126684389388) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813457) (lf 16643981347) (lf 990906274479308880) (lf 15100813457)) (node (lf 125908377182341) (lf 131955623329876) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 1004417079669555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 990907372917112852) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 90117) (lf 17248821441) (lf 1099005860212703252) (lf 90117)) (node (lf 352291) (lf 981897979403911246) (lf 1044956067077619804) (lf 352291)) (node (lf 1026937276495052932) (lf 131955757547606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 111057922941002) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520455) (lf 3277113) (lf 134151559610406) (lf 11342520455)) (node (lf 90068884532267570048622626) (lf 9297915703657241051164) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 891787499385962504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501035) (lf 7674584199774221926408) (lf 8389501035) (lf 8389501035))) (node (node (lf 79724190736521) (lf 3375473) (lf 134153572876356) (lf 79724190736521)) (node (lf 134153036513444) (lf 8265096200508301541416) (lf 134153036513444) (lf 134153036513444)) (node (lf 134705007206611) (lf 120952655151124) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 8560027917512914272268) (lf 16712114419) (lf 16712114419))) (node (node (lf 8043618171440365453450) (lf 864783498371137576) (lf 7453367412465659838520) (lf 8043618171440365453450)) (node (lf 9224227824150620029098) (lf 8265105211006091182126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 15570821224) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 9002956940865608237068) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204363) (lf 3326217) (lf 114360215797796) (lf 1204363)) (node (lf 1026913085091496068) (lf 85771570872336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107553867) (lf 8855392031758801862734) (lf 6107553867) (lf 6107553867)) (node (lf 7047274535) (lf 122609640243282) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3178821) (lf 107763548586026) (lf 11476885643)) (node (lf 33538124898317) (lf 116558702215196) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429430990) (lf 122604941901836) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194287) (lf 114358336749576) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3219847) (lf 13959528528) (lf 5570207763)) (node (lf 101717107859607) (lf 1116992771199516716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 1004411579561197604) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 765688909715030028) (lf 7986798679) (lf 7986798679))) (node (node (lf 121508719730829) (lf 123156241842220) (lf 7453367414664683094076) (lf 121508719730829)) (node (lf 11658900734477227884572) (lf 8265105215404137693238) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1135028616763703452) (lf 1044940128856637490) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975708) (lf 90167201529876) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 7748461263454904713252) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 9150666041026793046100) (lf 7315480645) (lf 7315480645)) (node (lf 66528037642281) (lf 6272523563778688778248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 702640716170477700) (lf 3277139) (lf 101167015591986) (lf 702640716170477700)) (node (lf 131403384971407) (lf 9298239962830412316700) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 1004413776973873164) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731804368) (lf 7231970428395444469768) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5838659591) (lf 119857706909763) (lf 8117414167024857743410) (lf 5838659591)) (node (lf 1405158271937331240) (lf 14630469676) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 104576584825608357357961242) (lf 12819152934) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 7748434228663000907788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319055) (lf 13087752250) (lf 7748542345840383574084) (lf 1319055)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 141302345474209) (lf 1004411581708681284) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105583) (lf 15570108436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 1044925280752042020) (lf 11208302727)) (node (lf 101716168335497) (lf 8265096187314162008080) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 107764958093380) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992019110461608) (lf 828737101985120264) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3490145) (lf 12348915768) (lf 13892706443)) (node (lf 16308986035) (lf 100066832859176) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045651) (lf 1826836) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 990866692060708872) (lf 16443662547) (lf 16443662547))) (node (node (lf 12349259912) (lf 1134996725959720976) (lf 9002920932959310135346) (lf 12349259912)) (node (lf 2039993) (lf 1080987063388209196) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 13154902084) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 8117450174931155845132) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346513) (lf 1135012670153392192) (lf 8560235114981610897478) (lf 4362346513)) (node (lf 1153027620231119008) (lf 9298276011418640646208) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 945864786217418822) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 107759387836436) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7231871364596804927524) (lf 155659)) (node (lf 1400995) (lf 981901277938794580) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 131956025983066) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852564549) (lf 945870277333106768) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3473723) (lf 8560118003799113007142) (lf 756683911430455428)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465169) (lf 945830694914506760) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930605) (lf 91268592222216) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 3506545) (lf 127556637229126) (lf 114908697043081)) (node (lf 31339772796951) (lf 8265123222106065813544) (lf 31339772796951) (lf 31339772796951)) (node (lf 120960574963908) (lf 7248535572) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980582645) (lf 91268860657676) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237020685) (lf 981877088682983464) (lf 882806689282687032) (lf 51129237020685)) (node (lf 1548349) (lf 7822284278442500816950) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 884831) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 9003056020057410568204) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 11006738468) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 7084306408210998558736) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416439435) (lf 9150548944137946316878) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 1044956066809110620) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3342661) (lf 127554758180906) (lf 1155085)) (node (lf 59927477723173) (lf 131951865233436) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670224) (lf 860280996711710732) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040911023) (lf 9127690248) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3506557) (lf 14093746258) (lf 14161207443)) (node (lf 135801968418967) (lf 1116994970222805036) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 945860936114782244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 103363488743436) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939724) (lf 136352529055788) (lf 882808888305942588) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 116560715481146) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 882806688410271800) (lf 778331) (lf 778331)) (node (lf 1139548161054572732) (lf 91266713174036) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 7674692301558441803812) (lf 13221601413)) (node (lf 57727112241189) (lf 8265006115321614434320) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480589) (lf 8855419057754612645974) (lf 7315480589) (lf 7315480589)) (node (lf 13282196222757368004648) (lf 7231754255613330292744) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 85771571798148) (lf 3211609) (lf 114361155321906) (lf 85771571798148)) (node (lf 1071961176664227982) (lf 837761893560320040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 990868890211549196) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731804368) (lf 846751503984590856) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1499287) (lf 89619861700624) (lf 7748515314347014651954) (lf 1499287)) (node (lf 12416639145) (lf 16912449580) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 1004411579695415334) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 7231952416195958210572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269903) (lf 1080966176089964602) (lf 936856481880997956) (lf 1269903)) (node (lf 1564847) (lf 123158187999296) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005126304) (lf 945863680263340100) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056431) (lf 909824986230177812) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 6567806593440074252326) (lf 11208417415)) (node (lf 128105521160357) (lf 8855401004873196158992) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858300615) (lf 860264503768612872) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 909801896485748744) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 111063291478076) (lf 7600842263877932630150)) (node (lf 12416606373) (lf 9297996775047603634216) (lf 12416606373) (lf 12416606373)) (node (lf 64327135158293) (lf 105015977410580) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 747674506507747340) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 837759151358033948) (lf 936846586276347954) (lf 3959660571)) (node (lf 33539064487979) (lf 100067235512366) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 13288333382) (lf 8389369947) (lf 8389369947)) (node (lf 16980599027) (lf 7453376395475658784780) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805813393) (lf 14362632278) (lf 1098987168515063878) (lf 10805813393)) (node (lf 680003) (lf 123159127523406) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1044943978019749958) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 1098987168514752532) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 6789167521225479897124) (lf 1138821)) (node (lf 55528357437477) (lf 1008923977362178134) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 136354475212896) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 122609506025552) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885902347) (lf 3350935) (lf 8560172046994641551398) (lf 2885902347)) (node (lf 837765199679471754) (lf 102265050841116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7584096337) (lf 1044940126038065160) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 7453250292487068925960) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 3277173) (lf 115462277578826) (lf 936828446616682632)) (node (lf 65424633258023) (lf 954858784151683116) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184283844) (lf 12819136548) (lf 134155184283844) (lf 134155184283844)) (node (lf 139104664461525) (lf 8560036924712169029644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280084) (lf 100066497314860) (lf 909828287046959160) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 119858981978166) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 860290894866645042) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 801730896981164052) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 7674647265562168016932) (lf 2483101701)) (node (lf 96218610196615) (lf 9664036880) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 8265105231896812109908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781959) (lf 127556167499880) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 3342663) (lf 8117369126630537445418) (lf 1946296333)) (node (lf 1433647) (lf 9150512887853136592924) (lf 1433647) (lf 1433647)) (node (lf 63227757764691) (lf 860285394758287372) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695761) (lf 7453286321284087955464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 945853788618670227) (lf 3408255) (lf 134155183489116) (lf 945853788618670227)) (node (lf 9076653869361651925142) (lf 954868679756480556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 990882084351082532) (lf 8120967253) (lf 8120967253)) (node (lf 16577781975) (lf 114358605185036) (lf 16577781975) (lf 16577781975))) (node (node (lf 270351) (lf 837769597188259894) (lf 936852083834486844) (lf 270351)) (node (lf 16980123837) (lf 136351925076026) (lf 16980123837) (lf 16980123837)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 12348489748) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 882795694166409252) (lf 1006706695)) (node (lf 31338833158153) (lf 117657408552976) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315628113) (lf 9150666042126304673878) (lf 7315628113) (lf 7315628113)) (node (lf 132506789404841) (lf 8117197971152999383048) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3154239499) (lf 3391835) (lf 11946262578) (lf 3154239499)) (node (lf 63225878470707) (lf 963862685005742120) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 76973062479884) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 8117450172732132589576) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159239) (lf 10939924496) (lf 7748524321546269409330) (lf 12282159239)) (node (lf 12416639145) (lf 963886874261880876) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855819) (lf 828755796300333098) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 828739304498331660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564823) (lf 13087801408) (lf 9002956971651933814852) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 7896134310629814681664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 1044942872669577284) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 1044936275599491092) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122313) (lf 3522863) (lf 101166210285606) (lf 1122313)) (node (lf 1044936279962468516) (lf 6715371533333206204444) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858267791) (lf 860277697908342792) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 74774038609928) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3178857) (lf 127555966140476) (lf 44531361898505)) (node (lf 16443138213) (lf 113260972589096) (lf 16443138213) (lf 16443138213)) (node (lf 7852433477) (lf 108858027065364) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159701) (lf 1044912086343385100) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537361547) (lf 927831143905607708) (lf 945853785531105330) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 116559910174766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 14966931530) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 8117477196528920117260) (lf 16846315739) (lf 16846315739))) (node (node (lf 1581217) (lf 15033983072) (lf 1098989367538319434) (lf 1581217)) (node (lf 1728707) (lf 117661971955796) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1098987173548294214) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 1044949469739221012) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 103365099356196) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1080987066810892384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 138555109113976) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369543845) (lf 1044950575089516626) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3473729) (lf 9003056034351061729318) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 7822284264148849655836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 1098983321566609416) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 103363220307976) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3449251) (lf 134153975529546) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 864791188308672556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839052823) (lf 882795693293994020) (lf 5839052823) (lf 5839052823)) (node (lf 9298276040563618513108) (lf 6567806579146423091212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730843) (lf 1597484) (lf 990893080339775544) (lf 121508719730843)) (node (lf 68723839311917) (lf 138550679928886) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135030266232520916) (lf 1004411580500721714) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 909817289648668692) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 9002812838871671652388) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 1080943082922672144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241787979) (lf 9150566961834990714964) (lf 6241787979) (lf 6241787979)) (node (lf 1908841) (lf 134155384815724) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 8560136020396645777450) (lf 80999653353768227677749252)) (node (lf 11142328850567594852366) (lf 8855401011470265925660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1004410478438940684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 8560090965708674318344) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1243039678052057092) (lf 89619861889040) (lf 7231970451485188653106) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 1135012667535654956) (lf 35737953558569) (lf 35737953558569)) (node (lf 189124053827668) (lf 90167202013220) (lf 189124053827668) (lf 189124053827668)) (node (lf 2039929) (lf 9396125708) (lf 2039929) (lf 2039929))) (node (node (lf 188431) (lf 1008906383028650038) (lf 1098981670956924988) (lf 188431)) (node (lf 1564735) (lf 9150566947541339553850) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 990895278490615868) (lf 6510321745) (lf 6510321745)) (node (lf 974943) (lf 13556596756) (lf 974943) (lf 974943)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 8560226089090658467876) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 136349106503696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6241689613) (lf 9150666047623862812768) (lf 6241689613) (lf 6241689613)) (node (lf 136904835899561) (lf 738665108095533064) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956871) (lf 3318163) (lf 111063023042616) (lf 9731956871)) (node (lf 12550856883) (lf 1116985074618040360) (lf 12550856883) (lf 12550856883)) (node (lf 5704933445) (lf 105014366601236) (lf 5704933445) (lf 5704933445)) (node (lf 8255332403) (lf 909801898767892488) (lf 8255332403) (lf 8255332403))) (node (node (lf 12416458889) (lf 963859940119330832) (lf 7674755359649806499890) (lf 12416458889)) (node (lf 1581241) (lf 981902372551442476) (lf 1581241) (lf 1581241)) (node (lf 8191345281055680184474) (lf 12819251250) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1121531563521933496) (lf 846753703007846412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627507527822) (lf 981890282822516800) (lf 1044942872938086468) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 9298113881832055013440) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892581) (lf 1098986074036666436) (lf 1892581) (lf 1892581)) (node (lf 9445859000902036996286) (lf 1098981670956531732) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1188972292462395396) (lf 3326259) (lf 115459861659686) (lf 1188972292462395396)) (node (lf 1044936279962452104) (lf 7895963154052764991516) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092566125297862) (lf 9127583752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 3342697) (lf 114362363281476) (lf 10035389073414974177288)) (node (lf 16443220133) (lf 123156577386536) (lf 16443220133) (lf 16443220133)) (node (lf 51132995510293) (lf 115461539381268) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681428) (lf 90169349013516) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 9003001997752602951730) (lf 14698111123)) (node (lf 102816351084699) (lf 131953073193006) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 14966997074) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 936825695555420172) (lf 16846119099) (lf 16846119099))) (node (node (lf 15101075617) (lf 16644333688) (lf 9003056057440805912656) (lf 15101075617)) (node (lf 125358554259650) (lf 136353669906516) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876069) (lf 945866978798223434) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 115455969345556) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 155653) (lf 9482761497348356702400) (lf 134148204101652) (lf 155653)) (node (lf 417827) (lf 1008919577168183374) (lf 1099005860212736104) (lf 417827)) (node (lf 1630279) (lf 136353804124246) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 122609103372362) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3309881) (lf 6936777503711955402790) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 10469343260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 909832137216704520) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 8560027915313891016712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697059469) (lf 3408241) (lf 114362497499206) (lf 114908697059469)) (node (lf 134153036562596) (lf 8855392010868080934952) (lf 134153036562596) (lf 134153036562596)) (node (lf 134704470319301) (lf 127556167467028) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 738667311950757900) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286173) (lf 11275624488) (lf 7748515317645549535288) (lf 1286173)) (node (lf 9224227824150620029082) (lf 102266795671606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983196) (lf 15570108511) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366077) (lf 8560280119092047478796) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3244301) (lf 115459727441956) (lf 1335435)) (node (lf 1368103) (lf 7822122127965194256400) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 9150539936938691559502) (lf 7181295691) (lf 7181295691)) (node (lf 6912794663) (lf 1098993770618060882) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3195205) (lf 114360618450986) (lf 13624369291)) (node (lf 59927477723179) (lf 117658213859356) (lf 59927477723179) (lf 59927477723179)) (node (lf 123159329751184) (lf 860277698176778252) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040943823) (lf 115457848393736) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 3375485) (lf 134154378182736) (lf 5570256915)) (node (lf 135802102669479) (lf 864793387331960876) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 909832139095752740) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986667575) (lf 9002776796880513089548) (lf 7986667575) (lf 7986667575))) (node (node (lf 846764701413228684) (lf 123158389325868) (lf 7748515319844572790844) (lf 846764701413228684)) (node (lf 12953559227) (lf 105565599039546) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232471708) (lf 122607492759602) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975676) (lf 1098968476816801812) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 8117396144929766834212) (lf 11074084997)) (node (lf 1384489) (lf 9150404794865009737744) (lf 1384489) (lf 1384489)) (node (lf 5033730061) (lf 9298239993616737894484) (lf 5033730061) (lf 5033730061)) (node (lf 13282196226605860044900) (lf 76974940848136) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 79174300680324) (lf 3293523) (lf 103366038880306) (lf 79174300680324)) (node (lf 855780147877691534) (lf 9298275991627431346204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361361107) (lf 945860934504169484) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 7453331357280361742344) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5838921751) (lf 138549404860483) (lf 8560136024794692288562) (lf 5838921751)) (node (lf 1405189058262908968) (lf 15033172012) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 104576584825608357357895706) (lf 14966636582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131065) (lf 8117369110137863028748) (lf 8121131065) (lf 8121131065))) (node (node (lf 1564833) (lf 927843788759089210) (lf 909834884116725828) (lf 1564833)) (node (lf 1581247) (lf 116561118134336) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 909834883244310596) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105567) (lf 884756) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 128105521160359) (lf 8855391997673941401616) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806791) (lf 122609640030271) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425576) (lf 846751500763037704) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 3514795) (lf 134152767569976) (lf 11745222791)) (node (lf 102816619585683) (lf 7822239234749645635624) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 97862910623764) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 9003001974662858768392) (lf 16443662515) (lf 16443662515))) (node (node (lf 101165808402568) (lf 756694358065217564) (lf 7748569357542543196210) (lf 101165808402568)) (node (lf 12953526441) (lf 1117015860944044076) (lf 12953526441) (lf 12953526441)) (node (lf 6510321755) (lf 13154115652) (lf 6510321755) (lf 6510321755)) (node (lf 8389615675) (lf 8560172032700990390284) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830161) (lf 13826023502) (lf 8560280150977884684358) (lf 6509830161)) (node (lf 565315) (lf 116562057658446) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 1098986069003108372) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 286739) (lf 3260675) (lf 747687705345048612) (lf 286739)) (node (lf 1466531) (lf 1008922875703066708) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 136354072559706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852564517) (lf 1004418179583852624) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3506491) (lf 828753598149492774) (lf 1138699)) (node (lf 129205167055019) (lf 7084369465202851627036) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 1004418174752014344) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194605) (lf 93467615510536) (lf 7584194605) (lf 7584194605))) (node (node (lf 114909770817677) (lf 3539313) (lf 13288439878) (lf 114909770817677)) (node (lf 31339772698647) (lf 8855446054063609479208) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184283858) (lf 134153237331988) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905641205973) (lf 6567788564747913576460) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 51131384569877) (lf 1008898686447255592) (lf 7748524324844804292664) (lf 51131384569877)) (node (lf 35738222026797) (lf 113261912113206) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053766869) (lf 16376127604) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 1098955282677858316) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3490065) (lf 134151425392676) (lf 1089541)) (node (lf 56628003266567) (lf 92368640737296) (lf 56628003266567) (lf 56628003266567)) (node (lf 129206509461643) (lf 9298122896727891165262) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257831) (lf 120959097733212) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3162439) (lf 11409391658) (lf 15944059559947)) (node (lf 59926403915789) (lf 136349911810076) (lf 59926403915789) (lf 59926403915789)) (node (lf 131956429430928) (lf 765688908842614796) (lf 131956429430928) (lf 131956429430928)) (node (lf 16040714415) (lf 134149546344456) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 3539325) (lf 134154512400466) (lf 12013756563)) (node (lf 135801968320663) (lf 1135009369000722476) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 945846088077295652) (lf 6510272597) (lf 6510272597)) (node (lf 16712130743) (lf 107761535320076) (lf 16712130743) (lf 16712130743))) (node (node (lf 990895282651873420) (lf 138549404860460) (lf 9002893916859104002108) (lf 990895282651873420)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 1004410481391730744) (lf 778327) (lf 778327)) (node (lf 1153060609204125884) (lf 11408850964) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 8560136017098110894116) (lf 13221798021)) (node (lf 31338833174537) (lf 9150449830861283524624) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241787973) (lf 8855446079352376918102) (lf 6241787973) (lf 6241787973)) (node (lf 13282196226605860044840) (lf 7305541231908302716936) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1171471) (lf 3277145) (lf 115460666966066) (lf 1171471)) (node (lf 8781505959233624260750) (lf 864783491727196200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 1044912086343737356) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663492304) (lf 9002857859474782650376) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1761431) (lf 819744752043212816) (lf 8117450195821876772914) (lf 1761431)) (node (lf 1515703) (lf 963883575726948396) (lf 1515703) (lf 1515703)) (node (lf 121510733439131) (lf 990883183862710310) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 7453313345080875483148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564827) (lf 1116994973108994106) (lf 9002947964452679057476) (lf 1564827)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1153045214564843680) (lf 1004418178778546244) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056415) (lf 1044932977064558612) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 6789167522324991524902) (lf 13355901063)) (node (lf 128104447385737) (lf 9150548910053085855760) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967755) (lf 630578720997998600) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 936823494652624904) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3260771) (lf 114361826410556) (lf 1187857)) (node (lf 16443187379) (lf 105564391079976) (lf 16443187379) (lf 16443187379)) (node (lf 6241820741) (lf 107758515421204) (lf 6241820741) (lf 6241820741)) (node (lf 16846315699) (lf 9395404812) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 864780749122306076) (lf 9002947954557074407474) (lf 6107144219)) (node (lf 32439015923739) (lf 102266258800686) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 14966898758) (lf 6241869853) (lf 6241869853)) (node (lf 16980599019) (lf 8560181039900245147660) (lf 16980599019) (lf 16980599019))) (node (node (lf 12953329821) (lf 14362894422) (lf 936859780415881290) (lf 12953329821)) (node (lf 1614019) (lf 131955220676686) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1044943972181205062) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 945866977925742612) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 7674611236765148987428) (lf 1204357)) (node (lf 10773096719422698307588) (lf 1008926174237950042) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393151111) (lf 138553498501216) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241445) (lf 1099000918584492112) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033517067) (lf 3375425) (lf 882796793678037030) (lf 5033517067)) (node (lf 1053944579064422562) (lf 8855274910680699322396) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223377) (lf 1044909887320743944) (lf 6510223377) (lf 6510223377)) (node (lf 7584211023) (lf 765686710691774472) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 3309941) (lf 120959835799626) (lf 936836693155233932)) (node (lf 65424633258007) (lf 1008901980485435436) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 860285396368900132) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 747674511205515276) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663781805736280076) (lf 102265520603180) (lf 8560235107285029503032) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 123157516910646) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 882803389875388466) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245789) (lf 828752495148040212) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 7748434241857140441124) (lf 4630585349)) (node (lf 127005338443943) (lf 927820693310373904) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 8855401042256591503444) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781927) (lf 127550597431391) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020038157) (lf 3162443) (lf 801734199408476202) (lf 3020038157)) (node (lf 25841409253391) (lf 9150539909450900865052) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 1004400582834143244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 7674647250169005228040) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1243008891726479364) (lf 3473791) (lf 15570141288) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 981890277923356716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248956272724) (lf 1044940127917113380) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16577781943) (lf 115458116829196) (lf 16577781943) (lf 16577781943))) (node (node (lf 778273) (lf 864791194952532022) (lf 9002947960054632546364) (lf 778273)) (node (lf 139101174472861) (lf 138550948364346) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827031) (lf 105015709368376) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 12616957972) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 8560181053094384680996) (lf 1543577607)) (node (lf 57728185999397) (lf 119856431841296) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241787917) (lf 9298239994716249522262) (lf 6241787917) (lf 6241787917)) (node (lf 136904835915945) (lf 8559919828922833928200) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154239495) (lf 3490139) (lf 134152364916786) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 981877083783659560) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8929206034056095482002) (lf 122604942622732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 882780301003620360) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 13087408144) (lf 8117459203021131530290) (lf 14429642887)) (node (lf 136901614297257) (lf 1008922871206674476) (lf 136901614297257) (lf 136901614297257)) (node (lf 120410684874907) (lf 882798991828877354) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284712) (lf 7231970430594467725324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1826967) (lf 927847087293972544) (lf 8560280149878373056580) (lf 1826967)) (node (lf 11806492703664705601568) (lf 8265096213702441074752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 107764958199876) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 882808885621522452) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9740061023700435124228) (lf 3162419) (lf 103365233573926) (lf 9740061023700435124228)) (node (lf 1044928033423917192) (lf 6862945485923151052828) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717255) (lf 738665112055087112) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 1098953083653881864) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3211625) (lf 12617351228) (lf 44531361882121)) (node (lf 12685090981) (lf 116559507521576) (lf 12685090981) (lf 12685090981)) (node (lf 5704818709) (lf 111057050353684) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867093) (lf 1098955282677137420) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550643867) (lf 981874339434151964) (lf 9002956961756329164850) (lf 12550643867)) (node (lf 103916399648939) (lf 117659421818926) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555767837) (lf 13959299135) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 909804097791148044) (lf 16846315707) (lf 16846315707))) (node (node (lf 1843361) (lf 16107462768) (lf 8560235120479169036368) (lf 1843361)) (node (lf 1613893) (lf 119860995244116) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1099000917913403462) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 114356457701396) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 107763145932836) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1117015863829921888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 7896161339924160348238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099005867796758692) (lf 1044950569250971730) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 13624254603) (lf 3506497) (lf 97867943788586) (lf 13624254603)) (node (lf 33538124898341) (lf 8855301932278463594524) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573265) (lf 1099000913752653832) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 107761266884616) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 3473785) (lf 115462680232016) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 12214255660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1004410480049553444) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 6789167508031340363788) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638221) (lf 113260637044780) (lf 1044936275868319800) (lf 103914654638221)) (node (lf 68723839311901) (lf 7896134305132256542774) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008927827197329564) (lf 1004417078058942514) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719037) (lf 936838887815544852) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 7231952429390097743908) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 1116971880478507024) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315529803) (lf 9298140914424935563348) (lf 7315529803) (lf 7315529803)) (node (lf 66528037642343) (lf 630578715964833800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321394720907) (lf 3539279) (lf 7453367404769078444074) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 9150566931048665137180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 1004411577950584844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132188991568) (lf 801715507710803976) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182981046450943836164) (lf 89620667195420) (lf 7305757427780161077298) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 13825065004) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 1098983323445657636) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 134149814779916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 7453376426261984362564) (lf 86441664369572614215221262)) (node (lf 532543) (lf 8855446063959214129210) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 1044940129527726140) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 13959299092) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 79187223900077411688054791) (lf 3162411) (lf 9002947946860493013028) (lf 79187223900077411688054791)) (node (lf 101716168335525) (lf 138548129792016) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315431437) (lf 9298276037806919712880) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803241) (lf 765686706262409224) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239183) (lf 3375457) (lf 114361557975096) (lf 11745239183)) (node (lf 12282388627) (lf 1134999473395957800) (lf 12282388627) (lf 12282388627)) (node (lf 7852433491) (lf 122606686879764) (lf 7852433491) (lf 7852433491)) (node (lf 7718199347) (lf 9002920909869565952008) (lf 7718199347) (lf 7718199347))) (node (node (lf 101165808402568) (lf 981874338628845584) (lf 7748542335944778924082) (lf 101165808402568)) (node (lf 16711688377) (lf 1008923970718318636) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 14966734898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 7453367388276404027404) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214830097) (lf 1008911880586788928) (lf 9003056050843736145988) (lf 2214830097)) (node (lf 1153027620231151800) (lf 8265105220901695832128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 909834881834975252) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188972292932182022) (lf 3424567) (lf 120957419880486) (lf 1188972292932182022)) (node (lf 1400875) (lf 8043537106642709839900) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 860285394489851912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1126030764498567338) (lf 6567779555349635563528) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10035389081661512728588) (lf 3178861) (lf 120959433146436) (lf 10035389081661512728588)) (node (lf 103366442500260) (lf 131952670539816) (lf 103366442500260) (lf 103366442500260)) (node (lf 64327672045589) (lf 115455096930324) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 6789140486433576091660) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627467) (lf 92369915838504) (lf 1044932977333436466) (lf 12550627467)) (node (lf 138001260109995) (lf 136351119769646) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 14765514844) (lf 8389369941) (lf 8389369941)) (node (lf 9298289549712696230074) (lf 9002947933666353479692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1335331) (lf 16644595832) (lf 1098992666073202768) (lf 1335331)) (node (lf 116561454579844) (lf 138552693194836) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315726437) (lf 990902975072010314) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 1098993765584617492) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 6272640672762163413028) (lf 90119)) (node (lf 1351843) (lf 1080977171206242382) (lf 1351843) (lf 1351843)) (node (lf 56630687883271) (lf 138552827412566) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693637) (lf 1098989372571549770) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520453) (lf 3359035) (lf 801732000385220646) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 954848888547016732) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223439) (lf 909801897895477256) (lf 6510223439) (lf 6510223439)) (node (lf 7315742765) (lf 738665112927502344) (lf 7315742765) (lf 7315742765))) (node (node (lf 114908697059465) (lf 3457393) (lf 115462009143366) (lf 114908697059465)) (node (lf 1499191) (lf 9150539916047970631720) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 127550328922132) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 9002749775282748817420) (lf 16980549875) (lf 16980549875))) (node (node (lf 33537319477269) (lf 13087604776) (lf 8117450199120411656248) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 8043618185729653817398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 15571083368) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329235005) (lf 990868891083964428) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3375377) (lf 120957285662756) (lf 1597579)) (node (lf 30239724216359) (lf 7895909104260166680592) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 9298113889528636407886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 1099000918718709842) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3260741) (lf 115460130095146) (lf 13624500363)) (node (lf 59926403964941) (lf 119857237147676) (lf 59926403964941) (lf 59926403964941)) (node (lf 131955422773392) (lf 738667311078342668) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040943791) (lf 120955406614536) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3391869) (lf 120960372670546) (lf 5570453523)) (node (lf 100617327796375) (lf 12482723884) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 909817291058266148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130803) (lf 97865930522636) (lf 16712130803) (lf 16712130803))) (node (node (lf 990879889489084556) (lf 131952334995500) (lf 8117450201319434911804) (lf 990879889489084556)) (node (lf 106115557187741) (lf 8855301948771138011194) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 1098983324385181746) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 11140382740) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 8560118002699601379364) (lf 13221568645)) (node (lf 31338833174565) (lf 102264245534736) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628107) (lf 9298276022413756923988) (lf 7315628107) (lf 7315628107)) (node (lf 108807751488355205487820840) (lf 6567671468958578475016) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 85771571798154) (lf 3342675) (lf 107764085456946) (lf 85771571798154)) (node (lf 1071961176664260774) (lf 783718697226567720) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 945832893937762316) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124957392) (lf 7748479262460251439112) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237139) (lf 734172510832263184) (lf 846774593728774194) (lf 1237139)) (node (lf 1405189058732695592) (lf 16107044908) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 104576584825607806998102042) (lf 882796792805621798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 8560090967907697573900) (lf 8121032761) (lf 8121032761))) (node (node (lf 1826977) (lf 954865386523361338) (lf 9002920942854914785348) (lf 1826977)) (node (lf 1564859) (lf 117660629778496) (lf 1564859) (lf 1564859)) (node (lf 1013431976714698912) (lf 1004413780731969604) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105535) (lf 16375513108) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208351879) (lf 3391789) (lf 1098968476817391652) (lf 11208351879)) (node (lf 128104447402121) (lf 9150539902853831098384) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465358) (lf 120959097626716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621465768) (lf 882780298318872584) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706439) (lf 3162467) (lf 107764756545596) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 7084387486198430908456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 122607492284436) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1098953083654602760) (lf 16577880275) (lf 16577880275))) (node (node (lf 12349341832) (lf 89620667007004) (lf 8117504239017405317170) (lf 12349341832)) (node (lf 16711688377) (lf 1117024657037197356) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 14966882372) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255332411) (lf 882782500026875916) (lf 8255332411) (lf 8255332411))) (node (node (lf 6510092321) (lf 14228414548) (lf 1044943972449714246) (lf 6510092321)) (node (lf 581699) (lf 117661569302606) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1044943972181000212) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 93469494558756) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1117009268907638868) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 138553095848026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 990906273606893648) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3178813) (lf 7231970444888118886438) (lf 2885787659)) (node (lf 129204361715851) (lf 100066027552796) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750412305) (lf 990896930509520904) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389500973) (lf 7231889363602151653384) (lf 8389500973) (lf 8389500973))) (node (node (lf 114909770817673) (lf 3178869) (lf 134153707094086) (lf 114909770817673)) (node (lf 65424767508519) (lf 9298239969427482083368) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154714497220) (lf 134155384815636) (lf 134154714497220) (lf 134154714497220)) (node (lf 16712114405) (lf 7231871351402665394188) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569869) (lf 1116985077504344104) (lf 7748542339243313807416) (lf 51131384569869)) (node (lf 35738222026781) (lf 116560447045686) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 16375513183) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 747687700647411732) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 872488965) (lf 3522833) (lf 7305712384087305895972) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 8264898028930557345808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 9150593980134220103758) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911047) (lf 120953527591004) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946263563) (lf 3211591) (lf 134151828045866) (lf 1946263563)) (node (lf 59927477723149) (lf 138548935098396) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 12818939916) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 6936777487219280986120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 3359103) (lf 127558113624156) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 12885426220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885333) (lf 1004418176631062564) (lf 8120885333) (lf 8120885333)) (node (lf 16577880279) (lf 108861046964236) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282853224588) (lf 11678277678) (lf 7748569363040101335100) (lf 990895282853224588)) (node (lf 139100906021021) (lf 123157785346106) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 891813887665029176) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 882798990016725012) (lf 1056891) (lf 1056891)))) (node (node (node (lf 882795696314450053) (lf 3260709) (lf 7748515306650433257508) (lf 882795696314450053)) (node (lf 57728185999399) (lf 113259361976336) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529797) (lf 9150593984532266614870) (lf 7315529797) (lf 7315529797)) (node (lf 13282196226605860028456) (lf 7453115184498247565320) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 3154255887) (lf 3293529) (lf 120958225186866) (lf 3154255887)) (node (lf 1466419) (lf 11274649640) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 1044912086343999500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 7453367386077380771848) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 837759150552727568) (lf 8560172053591711318066) (lf 12282159251)) (node (lf 16711622839) (lf 1008919572671741996) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 12819185706) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 7748461250260765179916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 8117513256112264724548) (lf 1826971)) (node (lf 11806208975238779568160) (lf 136352327729216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 843877) (lf 990899676537126980) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 882806686598234132) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13356032135) (lf 3457327) (lf 765703203366191142) (lf 13356032135)) (node (lf 128105521160329) (lf 9298122862643030704144) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858300559) (lf 74771018711048) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 945830694041583624) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3309923) (lf 115461338054716) (lf 9346855575561)) (node (lf 12685041829) (lf 7822284270745919422504) (lf 12685041829) (lf 12685041829)) (node (lf 7852499029) (lf 122608700391444) (lf 7852499029) (lf 7852499029)) (node (lf 16309182643) (lf 801717702841499660) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 10940022812) (lf 8117513246216660074546) (lf 6107389979)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 13557555274) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 7674755338759085572108) (lf 16980599003) (lf 16980599003))) (node (node (lf 15100813469) (lf 14631329882) (lf 945866979670638666) (lf 15100813469)) (node (lf 1630403) (lf 136353267253326) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 108864469827654) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 111057922768916) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335429) (lf 3408135) (lf 97867541135396) (lf 1335429)) (node (lf 10773348923201055662114) (lf 1080983768276009050) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1035945575865442498) (lf 136355548954736) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 990907373118521426) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3408193) (lf 945847188461338662) (lf 9597722763)) (node (lf 1053937981793255562) (lf 9150422815860589019164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583965201) (lf 105012488142856) (lf 7583965201) (lf 7583965201)) (node (lf 7584210991) (lf 97865662087176) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233928) (lf 3342709) (lf 127556905664586) (lf 936836693155233928)) (node (lf 65424633159703) (lf 1116988373152940076) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151175) (lf 1004400584444756004) (lf 5839151175) (lf 5839151175)) (node (lf 16980549845) (lf 9002758782482003574796) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186381) (lf 105564055535660) (lf 945857084065988664) (lf 103914386186381)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1004410480989077554) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245757) (lf 882795691481792532) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 8117369123332002562084) (lf 1409392645)) (node (lf 100616656707719) (lf 954842291477250064) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 9150548947436481200212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 1099005865245966440) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 3359055) (lf 828755797172748330) (lf 24740957888517)) (node (lf 61026049810471) (lf 9298113862040845713436) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 882810539720867852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488510992464) (lf 7748434226463977652232) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 134155988795496) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1080969471201902636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189122443133012) (lf 1044925280483532836) (lf 189122443133012) (lf 189122443133012)) (node (lf 16577650871) (lf 120955675049996) (lf 16577650871) (lf 16577650871))) (node (node (lf 221199) (lf 927841589735833654) (lf 990895279363031100) (lf 221199)) (node (lf 16980091037) (lf 9150539925943575281722) (lf 16980091037) (lf 16980091037)) (node (lf 1827023) (lf 101162318291000) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 13153894420) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 9002902910864219226148) (lf 2617319431)) (node (lf 57727112224777) (lf 123154966773776) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529741) (lf 9298276023513268551766) (lf 7315529741) (lf 7315529741)) (node (lf 136905372803301) (lf 630578721870413832) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3178845) (lf 103366441533496) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 1008898681950535720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1744981) (lf 1098983321835044876) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 9002893888271801679880) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429905047) (lf 927831143100301328) (lf 8560181060790966075442) (lf 14429905047)) (node (lf 16711622839) (lf 1117009263874179116) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 1044940128319766570) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 7674692288364302270476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1564815) (lf 954868685058244672) (lf 990899677409542212) (lf 1564815)) (node (lf 11806492703664705568800) (lf 8855392024062220468288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942115) (lf 107759388057668) (lf 942115) (lf 942115)) (node (lf 1958111) (lf 1044938474622779412) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1188959098322862084) (lf 3227955) (lf 107763280150566) (lf 1188959098322862084)) (node (lf 8560118005452542083208) (lf 7084306414808068325404) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813078204559) (lf 860280996443275272) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 6125057697579801018376) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035172900632860393480) (lf 3260777) (lf 134153036005436) (lf 10035172900632860393480)) (node (lf 16443220153) (lf 117659019165736) (lf 16443220153) (lf 16443220153)) (node (lf 7852433429) (lf 114355585286164) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389332) (lf 6125057699778824273932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698127515) (lf 1008895937198424092) (lf 8560280139982768406578) (lf 14698127515)) (node (lf 103916399583387) (lf 119858445107246) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402717) (lf 13959422032) (lf 8389402717) (lf 8389402717)) (node (lf 16846250203) (lf 9002920912068589207564) (lf 16846250203) (lf 16846250203))) (node (node (lf 12953329809) (lf 16107724912) (lf 8560280156475442823248) (lf 12953329809)) (node (lf 11953940565910645915652) (lf 123159530176596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1597603) (lf 936859779543466058) (lf 1597603) (lf 1597603)) (node (lf 17249050817) (lf 1098992666072973332) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 108862657576996) (lf 1335431)) (node (lf 11342749829) (lf 1135030262339436640) (lf 11342749829) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 8043735292514105196622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 115461539594322) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3522881) (lf 101166478721066) (lf 11476787339)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595473) (lf 105012755857420) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 3539321) (lf 120960238452816) (lf 1812111379)) (node (lf 101717107957927) (lf 954863182198259756) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 891817740586237988) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 116559171977260) (lf 9003056044246666379320) (lf 121506840682637)) (node (lf 68723570745373) (lf 8265096208204882935862) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811344028) (lf 1004418177570586674) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 945846087204503572) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 7305739405685070168100) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 95667175669776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436432397) (lf 8855446078252865290324) (lf 5436432397) (lf 5436432397)) (node (lf 66527500754985) (lf 6051162634893771505672) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321394720901) (lf 3162451) (lf 8560226092389193351210) (lf 86321394720901)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 909832137485139980) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 9002812823478508863496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243039678521843716) (lf 102265520676922) (lf 7674692309255023198258) (lf 1243039678521843716)) (node (lf 66524279136297) (lf 14227767340) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 1099000915631702052) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147449) (lf 7231925394598193938444) (lf 8121147449) (lf 8121147449))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 891820485607211076) (lf 1319067)) (node (lf 516155) (lf 9298239979323086733370) (lf 516155) (lf 516155)) (node (lf 141302345474257) (lf 1098983325056270396) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105595) (lf 14093533204) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 8560235096289913225252) (lf 9597689991)) (node (lf 92919941079177) (lf 7822347307946563190800) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315628045) (lf 105012756471820) (lf 7315628045) (lf 7315628045)) (node (lf 1117024664621465828) (lf 9126969352) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892722831) (lf 3408225) (lf 120958627840056) (lf 13892722831)) (node (lf 16308953267) (lf 95668786282536) (lf 16308953267) (lf 16308953267)) (node (lf 5704933397) (lf 1564692) (lf 5704933397) (lf 5704933397)) (node (lf 16577896691) (lf 945830695786921992) (lf 16577896691) (lf 16577896691))) (node (node (lf 10738647176) (lf 1008895936393117712) (lf 8117477217419641045042) (lf 10738647176)) (node (lf 1515689) (lf 1117010363385823276) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029609626) (lf 12819300408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410180968632) (lf 7674728317161321299980) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 4362346525) (lf 1080969474624847936) (lf 1098986069003436100) (lf 4362346525)) (node (lf 9445602264933595545760) (lf 8855401031261475225664) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 945863679390810132) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188972292932182020) (lf 3178809) (lf 127554489745446) (lf 1188972292932182020)) (node (lf 32438747504683) (lf 8264898035527627112476) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 882780300131205128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 7305649318299359805448) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035389081661512728584) (lf 3244397) (lf 127556503011396) (lf 10035389081661512728584)) (node (lf 134153036562610) (lf 136350717116456) (lf 134153036562610) (lf 134153036562610)) (node (lf 64327135043605) (lf 122609640030228) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 7231862344203410636812) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698111115) (lf 819747502097350696) (lf 9003056040948131495986) (lf 14698111115)) (node (lf 138001260044443) (lf 138550143057966) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 14764728412) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 8560235083095773691916) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 16912769148) (lf 9003002015344788996178) (lf 303139)) (node (lf 125357547602052) (lf 119861129461846) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852597349) (lf 1044946171204460618) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 1098999263142838292) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p36349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac8e7535582fe03640ed4841914221029a9c771070510060238400a6a318b4332534f8d3e1a742fc4ec98792052c1974e719d9239c40c6818f1c7939c673881891ca54bde31686609d933994724818b1d913dde221845d1eed47fe30d92f6a3b33ffc8ec84e923fd4d363e087c90f452cae1f2803f02764be41fb44d18dde1342544cb2b153e2a5c1c68a88a69716d47bd93370e6614a29a4d1031f8e13a4896534783ea0582268c13109a14cbe1f8867b0bf12cae9978b39071e2caa010c5e9004209029a2c5b103ea1fd42e44385878e0e129a1c1f50b91218e4498862a6830134201533fa6624cf60f481c903514cee9999336a6730b9c015828b02fa0e1a99bc06304814cd62d985b509994cce31a86310fb50b5e10282d6a66307a40ae532f87260e645d44ab5956a2edc1c78bd8a65b0abc77d532b8ee20e12956c7f325594ca63fb83dea64f0fcc26848f991f2208646d8820a64b052c19a5323841218b411e48b5878a07cc1d983de90d722d44355321819e0af21c3c3c7070d4c7e1e38771070d4c7633d80a705314c6e2cb84ac85970f2c1655319878a07b41ed53179e323cac1528f3aa62b18043255313858e4c4635586a70bf14c3e101808f050d3dce55680b916910f8e40183e29ebb3d747b98f6308863e1a7b9cf5d1ee611047b3530d8c020fda7b9c4471ebb3dd47b984591eb94c2e3e487bf0eb94c260a68526a60f06fc982c1c902bd4c0e1018095050d22a646d88a8a60306fc0e48164a5ff048c01e84eb24e24bf6935813aa5f7236c41b52f9915620e64498838a5ef013406552f58bca179c3be4f7b8c6e3dea23fc5b1093a037c23f52f3878a200c0fd83dea5e3200c0fd83e0a5df1a5c1e180cf05752416493892912094bb606e8114a5d70ed4974c7f707c14b9e34b868b0d714b963f183d2a5c716a43f584990b794b860fb83e0a5bf18243378203011e49e4142885d10914b7636b84f7024204ec16b92db823220c296cd1ed0fe21f6a8e5c1f92395173640185cc8ea71d343a987da90eb13dc09d4119924221d2089c1190386044a2e6c5b103f617320b3d01d049241da0b1c1630382059a96bc13109a90c661e08318a5ab185406552b3877a4aca969c31f1ef54b4630a92cf8092032a966c09d08614b2e0bb817308614b262da9235005605c40ed52c7912a4b16498886aa5873e441248fa6a583237c41dc929107548be0a68164a3db1db43b585f8a397037408b4223a04641e41248ea28197081c11140c7818e004c065423f841208fa8e0c09d08653dee104922e9edf448c221911086a30f143fe835107c53d7e7b791cb1ebe47027b7cf6f088a110c7bd4f6fa3da11747b752bf8cee10cc21780250ee617e295ec3c507c54aee0db80fca57305b42a24f5f8896110c7af52598b6e03a492c51f9813a10d28e4d1c92396116c7bd51c988b2117c7af4f799ef247e422e91c8a56f16a40f392b30b7a4ad644e88e391ca238a959c1e707ad4ac63b4816f06e14abe1e38779255b1a743ed52ab8b6216542e452a98b660f1c3bd87daa54f07ec1f141af81ba07dc08841ad835a06fc0d752a589fe048409e421b8c06086a951c62500b6103a950c1f102c94a7e425881d9246207294ec10b01154a6e35186c8a5330aac10e52978216030a94ac1850b454a4e0ff884904351d7e3b887da8eb71d7c3e0875aa523068c064528f8fe61e8a946c1ff04354a2e12b8218a513202445152878bc2176c20d52858f0613f437f527983fe00e493c528383fe0a7410e528183d2058293fc37703b523fe48c88fea4fb067408480c0a4f71e1437f480f901e244c37f5279855a087293bc73702ae0cca1ffc02700260ffa93ac5f30bbe100a939c4eb024604f2938c60d043949be39b81570a4d49b609e926b909e20d64808834a4d31d2c3a787daa4cf012c1ff52658d421b22931c1c303820b2c3e88334a4c31a8c165525f8136030292ec5b10b99496e1f8925a8d9b18b4132832300d60902363c6c70f861b3292dc67b014e10ca927c8751242243a42ac64b249e215292cc6ad08fd495e1f6846b07fe1774219525587960b223d6c5b70d5a120a3d5c7ab0f7e1eb2929c14b069a057242cc5b708fd205640a8858a4a31ef435d892f116b24c448148ad924222d2404c8091159493e49088f290bb248442e524d888e43f2925c14d03b542f6337866d2179491e479890f248d230e40788c2a493188420648f58c96202e40588f4a48f192c2e986f6915f202c457524587da186c1ff52438e823cf2920c7410c9548fe1f6861307fd0b161e582c4a47b0fb41ff523b9242215243bc87710bf246442f5239820248de470882b921220aa91ac15102aa00aa0a9c153029e00aa919c149028e00aa1f0c3c507c148c606780fea45f01bc120522d874e07b41f0522b910e24c449243d5877a0f52914c0b101ed489e78c82ad2159489677d902b054e403a911c2ad1e7948860b981770869487e90f919308ba460a90fc44b088a462a10cc1ff043148763e387bf02ea0e1290dd0f50d6643ca90cd215242f304424a8a58a42b124c2448beaa4271f1c3e2921180ce01ac0ed520f86a6052c0b1520d8096100a774c4db09da3fe2017d20d241e00bc0198ee8a41f483472d80391c7948360188037007a38fa905c2af054a3c62904c2a50556403a903c1e707a5) (ReplayFast.packedGroup 6 0x4f2e3e885288d7b0dcc13e92548d6f1af43d886b6a793077c9e3c7ed07a94f16416889ca787037492a53c18b2e4e8a9dfc7ef07a94ef60c58fc2a77703749cb53b98fde0f5495ad2b50b794ede0a58160a76b034423353b3920e1aea9d8c043275f027406453ad889e3cb2960c195258216f29d5c76f0abd4ea63d783d4921b227c48653a783f217229d2c1f924b94e8e0f785c8a74306dc1b9539fa6aa022a9cec5bd2737238c4855399916e209a9cbc6a324a94e563569254a7271a6c15e535d8c5619929a4d35d26914e4630983faa64b03fc99286ba907b20ac41e538f9186229a406c90110194e363b18542920b24143c7538b83a205929c4c78f1226237a9c3c25120510f8e1e283e2a70b22a4421486390c621129b8d0e321b21174794536183da4af291cc1e5092a02d491c85bca6ab017c03081daa69707cc95e533b893248e49715339837a23b2996c0fd0d724c96417890ca6431a8424053138c164dc2986c6a10d854bfe06880fea5cf4074305902ca5cb1a8c16352df84fa0dca96ec20d26714a4e30592928593082416452bf84124d2a95cc3c926494ade1e59312a55b082499d52a7840a4b72923c5ff248d21d60188874a54b1f7c97352858c0a4a12941c60d24f547261de92b69ef347247bc522983ba48a293ec5b126c149c62d99354a4c700d498652498eda4ab2903c2ab265924e61e19320926f0ef4972493583fe4bfa499c2ad25bd24c62d592b8925f071493149298ffe4a9a493c3e72491248e01e927092431834941421b83fe086a48cc04324f924261f892be91cb00fc95248db80864a7216ac20505a908560ff821487af0ef41eb42bb87860aea141c20305050a1e10182868513080c144428584060a12213c3e9084d23560f192308b7b16a42de440987ce1022207c3e7081d0c6e1e0831a845f080411742bd87860af218ec3c106390ae61e182b8842f07fc10b421d83fe087216cc20505b122861de920687a70ef41e943d1877a0f421e7c3bd079d12e61f584b888170f9c205440d87ce1032208c3e7082112d61f584b4897b0fac25e44b787d612da2a2c5ab0a89119e2d78466913f228444f4873914221ca417c8a1105d06f647281bc907f239441f48bb91ca22ea449c8e511a920b6472882c801f224c00748539126214a411c893104521ee449887a9023236c40848d991b62362467c8db119d231646d88c49027242440949079212241a437c90910dd21a64848868922724a449348d39252234a444c9291111219e494886691d724c447548179262205a45bc931116d221e49888869203240448948cd92022332448c9011121220e4808882904b246441248cb9246232a440c9231101211e4908846900f248440348bf924222fa3dec9350f7923c649c87bc91df24cc3de48ed926e1ef2475c92f0f79176647685d891d323ac2ec48e791d21762423c8e70bb1211647885d8908723bc2ec41bd908e06f240cc8450379205e42181bc80bb205c02e481390320172007c813001d2046408800e901b20340074807900e003a94cc1ff0c0a4a621b8c3bf06e10dce1df83728a8f16ac2a345438b56150a234c5af08d112ee1f584ba9dd313d4774535984c24d629a9c3c726a510061f68400a6530f1499443e383f60f8a9a1c5b126854cde1049336a41b0fb4906534187da4d02984c5b526114cbe105932ea6570f1c995538386b622d2969c63725a54b8e0f292e2a5671fbc95953038ce24c0a9c0c1f725d94b2e1f892caa59b0fc496652d78dde4b5a8fcc3f123f149e63049278a55707bc955528780ca4a1a958c3bf256147061f891c0a5470f9c9515275809649d2933c3ed24cd49861e59260858f0f2c16342cd87960b32241c5b709050a4e1058292852f082c14b429584160a529b1c3f1241915662d9855887fb0fb41fe440387da100a1fdc3ed07f510de1f8843688630fc4218442f87e210ba23ec5b708f911ee2db847a890316dc240433187920cc219ac3c906690cde1e48336899b0fcc2664389878e0e221c1c3c707050e061e3838084830824120423d841208f2121c20904850a66105829889ab0fcc26a44cf87e6133a11dc209047510761f7841c8a5716d429545298b6a14a2293c5b50a4d0cbe1e4832e86670f24199522d878e48b2173c20d05cd0a6e105829a88370fbc20d441787de105a20cc3ef083110ce1f88432886b0fc421a44d387e6134a291c5b50a4514962da852487bb0f141ee43df878a0f7a1edc3c507b517262d885c88ac316cc2b0455d8b6615722adc5b30ab5157e2d9855ea4430fc491045c78b62171a2e2c5b10b89172e2d885ca883f0fbc20f533586ae4d8a98ec3f3266917de105931c804317dc01052eb83da4baa937c5b524dd49de1e49276a6ff012c91f46cd84121b329bec11700ce08fa164c23b048218c4164537b807e0fda9bcc13d12374be41fb483791b620dc09d485b9236216a9a5c14d2696057a43ec91b10f94dde92782d6a6eb1a8c362537383e2045a9b8c6fd26df0fdc4548914a6db0484595536b83da0f829b4d2fb1229107e0378637083d1dae10687710ed60b9a9b3c0e501c200aa1fbc3e507ed4d9600c85e101954d8e1e4872d02960cca9b0c5930b914d7e7e090f103123cda9aec4dd09ee13cc7ef44d187e613429adc3cb01ba49829acc2070c5a4b540088240a6af)) (q (ReplayFast.packedGroup 6 0x1072a9cc6dd024e12e2a9bc7c70faa1d62a9ac21d0dfa54ce480884eaa63011c91e552f8c2e1002a96c6d70df954ae3098400aa531f1c3ea8754aa4f0d8c0b0552587920f2ca91c0630475548634b86b8a8c7126ca315321893e4c821dfc3bf0eca23aaa8fc7ed27eb078c9fa5413a8260862a8ec20b04120b1aa02c8012809546e3fc865d0d891ba637686e8aa331d943c74215807a0852a8bc61724cd54560fa814d0b921f04294551383f21284a31551183921582a27c0d7289d543e0a6815eaa1b4c24a85c7c10fa21b121edc1f307b5542603d9507a53e4a32a82c0d901b600aaa81c7fb274553fe0b9817129eb0214040802aa78b4f141eb54f182d61d941b854db8e6a0cdaa16c7e10ace16f2392c7fb07c3129c92e431b83ca123ca3541458e4a051418d4235873e09fca1641af83ee0f1406e81af046a495416287c307c24af41d8835929b508d61ad8234a9af094c8144235835e082c04d823503ee0374a7a92bd0f820f6c1d282990bca17bca7f83b129e2535aa80c60f07ed535ea6b8240a9ff010c03194f7266d535e0a594d6a9fb0d743fe92bca9f740ac12a9134a9f33a64870825720314fb61cb93eca9ef054c01582dd066553d616587c307c20e94a0b54f3a46a14a2a78c011019153be04d80c8a9db177432f423583ee0d6495e87fd07b606bc04d8801076203743e182cb046a0e9414c85dd0112032432f94eb809209eaa74c48d155506be06e93ff035d539e390831aa9cb3ce41569028a9c73ca41569018a9c302e479d54418ec64e22911d02d244644e29c0c171034904ae097812b03b52da6346868916d12afe2bb85790aca2afa1a4c4bf0a4506be0d781f701ba0d249c085f7074a0d6c1ed538186b651044019381100203743e182cb03ee128c24193b71ef5537e2bb85790ae22adaa20c1f706b64af27aed4411eb90d2692a82c50f861aac95e835906924cdaa6ec3590f864af2974c3b325d1536e1a482c929b3004400d80c8a9af0d6c0ae54d582ea0eac0d254d383de16542e354d1878e05d40ed54cf82ea0e1a618cc3118b54efe0f38895277d533635680e90901532e80d8f2b053e4282a64c38d27d709fc9f554c786e621a41ea54c584fe0e343b4816f277e0dcc434c889112d219634b838d04fe0ac44328869258a226c15d81b3278d51761d7945ca987079c9df54c184fe0e34158886510d24b1444d82bb0f620f52a5fc487092a293aa5ed4bb242a316aa5dc4931863121c61854b983c64bbc3f692c5112a0f5aa43c0b11df550e63b494868cd307743ef80b32871199e33385db0cd14aee0ee882d107e4aeaa5bc0b303ba1254a5954b581a2077424794b3a86252c691b80fca8cf1fac0f294669033206407e54af80860302a56c4bf0a4d52ae02b822ea92f1ab4a4b54a9858a529e0e88336a94b200c2e454a38cf20a62a50c7630f1d4fb634493eca93f053c197549d82ae14a29c4c7e12711526e9b382caa9330fcc1f8855aa92f03a4165548784fe4bbca438372a92b05d40d45493a4b217dc9ca549182c6021c9198160a91f05ec0ed548d80e603faa45c1cb10b152264208194a90f222443653ed82d61d949f681948a8b0dcc2a288931119521640588e6a90712fc937539581d24e52a40c80b114950ae0f7942aa89b0f1ca26547f8396045aa3ec04707f951ee1cc946ea8f318cc20e5477907606520d5c1770b1606aa9dcc1e7277151d606c81149edf3dbc87d547383f21fd492e46b7920e1adaa38c8d311bd51be1ea946d832a20fc44e546b81a203f2a34d41307ed519e34a80d12659519689182ab204550e63449438a8c71ffc92e52e190024b829e0c7f527814b2605f92c8a8c305c40b9802aa8bf053429452e983ee4ba240cc82b103122e646988b8a8bb05d498f545b83d24c1c0d254598f821f243d454578fc60e6ca104467916e119aa2ac4452201514e39787daa8a3108ca27c69b08cd51363ba83850dd31ba43ed41ed83da512e40083e0a8931a6c15d54478c965116405884aa88748842415441a882116c22490f8a88343f42229114a87f1de41c3543d897e15743e48526a8771dbc2c487a8a873033c34b932ca86f05ac1c78194a86b0e743f183d4a8030774a188397280150ce06780fca86315ec3f085bca85f1f2c1c3542d82d61d941b9542b8ffe172a925c5b5249550a63f1942787aa50963c794239226225aa10c1e3016a4fd2a0fc27f06e5507625f9308a83702c4a08541980960ff29f8c7ed27e1505e16282cb0d4e0a62a0ac1b727e9504e42988aaa823033c13f80fd25de503e9628826a81b02240f8938b27fd502e3b484230a8911a606b8468a81312142e254078ef61582a02c1f306cb0d9495e54038ac2157c25f85a4a80305ac2bd81e111be20ec0598194a7ff02249fec1f102214fee24c93b8a7f3052c19953b58d2a4ed29fbc0cf27eb0f549e280fca7e71a5c9f8d3c927df243435c53d18d121f7c2c1816d0ec6108c3c793d10a894fb63c78841908224b2790c2ad1e414fae0b7876906e54fa612480f6a7cf20f407e53e5838607440af53e380c608fa9c4d3890b794aee95d8194a7c318b411f53dfa78a0f529eec1ef24b94f6e0bb855ea7b31a5423353d78c6e10729eac16d0ade4f4e3b18544a7a3224c49553cf83d2069a9e6c765254a1a5c13f93a192064b1444393a10575) (q (ReplayFast.packedGroup 6 0x90c0289323048a099c9468851104201ec63c4c6b824627e61e383c92ac60b9c3728e2490c70104635429b9a8627e414d46718ce2218c98140af815e201a4fccc8f190209744fc4c8f87920f2c2ed8221047932061e483cb047631f600880ca98ef0f1c1e483cb052a560c14949f993f2074c0e2815c93f3097ca92429b903e0a6c4fc86030c0234624fccdd10c1e34d214dcd43103e0a6a435c6212481210ea90886b12711bce19d8ba08d0313fc9b644b380b201ea14dc29b1ac51096a228646853712cc37989f91b060a6c69c8041084a325ca928263048a36d494687431096202c98a44258082188436b820507ca016412b8da71aae202442383f7081a13e42738461084a38b470f8e010a92561214dcd831a261b5c1e383c907961a041228257047608f4a928c8100361794337829b18ed1bce25988431a6a368c02095630de6386c1228c7c90870f94ac488431a3e36646f781ff0082558c3798de3048a1b54273928d1092214442788a91202498c37f8c930d071a0c42348439ab6558c3798245108634e470f804118fb139c635d4692519210e37982452ac618841f283c707920f2c3408d2b0daa139c42182430bca179c17380230536336c688803f040619bc9c283f690870f941e383c90796014400d801d00c60b9c63985ed24c60a6c4518d11040631f2379c3c707920f2c11d823d003a56a2340c04103fe18841f2928d2526214442588a910160fdc98a86490de61a0442344b3ab120f1c1e483cb1086323c6ad84b3003a018c17385e70dca08f46ed8df3193634f412280351bd64a32259cd5b1ac60f241e5823b048a558cac48d050966347c6f18c6b19e1341669c8e1f1a1231ae020821b09d251a2259c3c707920f2c12185e705ce008c30f85e50476091468983e503fe010410d884910a2212c6f588091152202c22183f70c9235bc340843318d6211c23084b30811323e6e88d351c6e38cc6d180412ac6386c1788d051b7a13a4155957a9087210c6c14c8580220312421c8431a26358cac48041190a325c6f7952504c609146da821b1096202c3a39314990b110c6b78d59190a19bc6a74c85888635bc64086cf0dba0f241e58c6b048a08ec11e95250036179464484350a9211646474c6b9ab201041e483cb190a31dc64482a10432214445483f708b2117426b8c8f1c7231aa642c3c90796018c12185e51af2116422e8d7d2aee32ba640c44300820f94649820511ce211445788531902091410d4c81ab120f241e5823b047a5494028801b0bca32046428ca5886611844934c93ab120f241e5861f0c42090c0318c8090870814ac483c707920f2c421824504ae08ec11e8d191a3e34f469c8051003617942f3861f07ca0a6c688866f088634942198461124e22bc65288e690875624649884313f356246b448439c0e346469c84431a4a18841f382051ab2344433789f910861b3c652c6dd194a34aaa42c82300f532961e483cb08b211746988ca50a0638e62a4809d09a610d400e85e5048527e601a805913f137ae01a8dea9c0f0164019959b0435355e0198d569bd70164acd4da78066212410d4d59878e0f2c66bc67b014e0a6a649c3c70796376c6f98d3d1c7201046498d5908ba110c66b8e07013a55326abd5af1155324e02c8da698fb18841f38c7c903f350cac985fb0c36184c30b83cb0792176c11e824300c60f1c2ee801b0bbe007417380510022207c1fe4c7d9012211c49386710cde11842198e00903f0f1c1e5829b048a562440f8c9b192e32046498c7318ee31f433783e70c421d040ff86d7290a192a40fd5890faa074c29484d7078e0f2c14d82451bd6207c6ab87411b19355e69a8e331aae00cc6d3c2a11a2b566c10c49f9904201ea40fc7c70faa1d5426b83c7079230144fc8bb31732145c68a8d351b4600cc40f8d049a2b0f9c1e383cb0536188432588f31012249c23084331a2a369c71c8d5905a619bc4234d158c42192c47b89012b6634ac6928d391a2a140422395911a0156ce310864b11f6214cace4deb9bd6347c6cc8df300661b5cad8c7410dfa54cc10d55af90a6086aad6c015080556ae2f28432ab53179c1735593ab2648f2ad3c1212b2256969b48874ab2317fcac855a3824204eaad0c40f0ba612e2acfc8c31161511e301944704355676019821aab374a7c03d55998fde15948e45597a53e0862acac5af01ae06f240fc12100f6207c41a813aaa8f0484aa35593808e563aac8c6d72ad9563e0e981c502bd56364048926a97f52fc5f5848b14ad562e1738300ab130f241e595878c6e01bc121558587920f2c21784312b07179400d8242ab03006c061557f8082183cabd557d88d6496aabdd469043955e63108408aaef15248fc557580ca1072ab9c61707f555c630b9530aadf068c1e383c50f420ee2ab6c74109ee1bf2ab5c7410df9559630b9564964b0e5c59255698a0e0feaab3c6e30e355596283920caac70f1c1e4956182621bbc173555f8c2654c2aaec003000a0a1c43b82d8aab7127c08b5559878e0f2caa55557809a186c2015555809a48faaa9d3690275554636b81212aa20b5c41b8878aaa30cfcaa7c13b26d21bf2412c8251099553633d829aaa97026c1495549807a551e09d926b04355516310954380b2103aaa0c03d2a7f04ec935928caa7b1f1c3ea875ca62b188498a553b8c56) (ReplayFast.packedGroup 6 0x398a42fc5e50cd60fac430885f118a204447484b90a2a101c7314dd185b221dc6e84e63883a39fa729c0471d593936315841a9bdf0aa46f74e3d86ea17da71cd26d24f138ce45f88309c5b10747344e258552087270fc3750531386e29f83fa9c031d0429a4df38ede15626f7c18924da08726f5c6f71bc71a243224dbd8e82191268fc29719a3179411f46858cf610d229fc04b008e013401680130022185c1fc86130506137c668853f09ba39d229fc5dd0bf6176c29f86851a3e13747d28ff104ae0ab4219821908c221244048de31fd611ac22b8ff69b6b166c2d28d6982ee158268fd0051f463fbc36a82570c7e10d4219884910a214f42308809117e20846f18fe9083a11ac28a8ff5097a03d400480788d0b112c26e90048c7f095cace453f89ba3bd2141c02d0026347c29f82831dda17ec31f90051f46095c36a95b08c7f17742fd84570c7e3e947ce86851f32323c2258f9a8d0b1b542258f9b086a10cc29e84611bc622c44618517096918fe22b8257055a086442488090c7e3fdc2258ff1086611ac2308de31fd518fe36a8257055a086442789012ad50a0e2ee85fb1ce6396c73a8e3d0daa49e4424884f117e240437e92830e86399473182e91cc20a0c29e8435089639aa29fc5dd0bf6176c01680130022048c6b486d51b6a14fc7438e3f0c7e22fc4878dbc8c7f12ec29e843508963a0229fc6d502460fac0ff8deb1cae18fc25c84bb0a2a14f420e84351c9a393c310866d0a7e17647298901106a1bfc939877f252918fe0ff88c7118622fc429890f0436248c37f86fd0c7e1a142ec4deb83fe37ac463883910a649cc05c89229bd737ac36a81230972145420e85171db137ae36a9279109e2404ab64db58bf636d26f1c6211bb701642064db58daa36d448a956c9b6b048c6da4dd59a0a062448a92fb24e5374633782a7261d36f636a956c9b6b4bec43a4da7907221d26b7c623295535a62fd802d1ad235bc72c4d998c42192a6b7c1231e0e095ca9f4d69824635a48338ee704ae55226b4c5dd005a004c6b48e8924f2212445f8d6f1d7e0a0c29e843508963b726b7c1231d1249e442892fb027a062476682e91d82095474482ad04f62b426abc6210a2e355c2044d69824617ec01680131ad20ab412b821910a24bec410807f016604da6b4c4570246177482e844b20b210d42198c8f0a7a118482b851700b235664938d57ab3e12da69ec68917f1347e2fd85db005a004468f900120063e847798d3d0a2a107428b8fe69a7b1b5493c8849109e22fc48084b90dfa4a0c09387451fae3f341748fd29a3f347c20e85151ab2355c69e92049ab334f47c54d57824634f48328d43a5fa49e269ec1230daa12e4695c8c7107204ea68fcd1f1eda41548f391e91a4b0ab449a4d1f8a2e12bc5f98d0d829a1492668c4df09ba400a65bc7c90f8232ce38a87a4993f02940538386991f17742ed846b0836006c21942b7824e0b6415b821c98bf008c06448ff80825402426c15f04de058236dc90105b223941cb86fe8127024c6b146d98c1a1b5c94682d7056f046442440938126344c65782b709da0adc27a8d012ade13cc68643bb83be51ba15bcd25056e3622141c12705050e86307804104390ade150957e85071b7425d40939ac2344c40f8283196e32cc64f80410c1e0adc10e884910a2213c42692fb11fe0bf4668811910ba317c0498443191d0ade1558cd08507344c68f8d62830f0c241a240939122048414d836b0cde024c16a8283044e34aa049c12105360eec1b5866f05060a1c16c83a107460b5434882b7056a024c36c86db0fda061c18893389a3f347c27a8cde9a73002c16c4d2b878e0f1409a839d06be2b9a68fcd1f1a4b55646a74d1f8c1e010414e957a923f227c48f4d198232223a688c7e907ad2cb61ce8b2c9a1317742f6871a99f74b6c16b4815902a22aa4fcc5d305ad207e40f89f91a253316403883093f333141778d8913f2558c6b18cdf1af2358409184ff007e554c6824cc585e636324fcc9f90c16358a4fcc81f13f2363430382f31a7127e668c82f31bb5207e40f860f0c123752490c4df0275207e6b1881f195e337c49084e909fe27e4635c023002a0312490c041124231ac946885125f6031c0c2813e997f006c0624c89802a008c0614c6b99f60a6a490c2ed1b1a0104ab182e91af2048c09d88352ab2213c6a789211ac1207e66f829b1a22091c0768d63008232fc9468851109e4bec41089011a12331440f84f518d60a6c02082472a7d31ae08d8c6a903f558c27f8d1f103e322268fc4ff2ac6349436786fd0e76347c40f8e1a9a4b13fc1e383c905ce046c09d4d1f82161f643e380890d92199a662c29b0082091c946885125f6558c662812309d204ea688cd6319be32bc6888d8d05da357a688c0412ac6347c10e8d111af1347eaac8d4f1abe0a741748d609a2313ac09192fc9a13015c03a4d0589d61b5493d4cfb848e357a678c7430df932fe6b19563197e33ec26d80410536092c66dd469043532fe6b180410536092c10d8851115232ae27a83f699370ab410c464980f223e43244c978e8e192a649c36b2ab9323e6558d59197d32063108648842b4a7c10a4c738dc64c9a40fc12302750a6e6a183c90796207c14d932304c2099c6b18c81008200d46394c8187920f2c99182611a26183c1e483cb0c5a)))) (q (q (ReplayFast.packedGroup 6 0x217e30b885ea9e30e5ca78543583be50d20d5c1ef035550c60f09430ab3707d491755978fea49f2931c3e524c524a61e28928924707fc49148a18fde2282a34c04528d14c8606f9320a7071fdc9c1559386b20ee2ac4c1bf03960452ac2c1750711560e02593aea52b13ac94a557b8c160fdaab7c549086955b6a0b8292a93b1cdca4e556b8c4e18a43ed4187848e061aa15c58b2855557604d809724a955360118015021a067c061553f82ee1572a9cc1ef0b8d54ce0f4815eaa1301b420c5501839207040d354e98c5e106aa6bc06903b55296a7c948f84b2535aa3dc1eb01b6076aa37c121184551a613692d498f30a6c1248c78a8934ccc9088240a88b16dc06f81daa86f16a42d68c4ea84f19ec05385910869505635285f8a7cf1f2c42c52e3819e1264a5892e2a7af07843f7947aa3931fbc8e453b383f652929cdc0a50aa210d29c2c09b05314dde3e187cb0f454d063f88754a67707c493894f5263b16cca474c6f8ffa31ba987c1e9281a022405f80bd2466057235ec16903961af2731c4df09ee13d46ee8e631b994bf60b681e103294b5e0ef9436a563077c05880d127ce50da94ac03d1f454a4e36b82d6991b323493dc6172a6249b60ea81c702bd367e28b9538991b338c6b38601191a00fc1fb88ab10a6367c74882f324da048c697821b04aa0bb46d9526d991a18045954d9f9ace32343008b2b023649b409181211b3d49b62da85b31cc31b8c26a4c23807a49b49464a65984630fc2478a649c63097c0454e1980020fda64ec1210dae4ddcac84c8d991a327427a84f71bb9327626f8c8d09ae398c27a8dcc991b351464e861b09ae177c98e86171c323c1ca3e8c8c993b135c20084d71a8a16d42d99293252a483464695ad099d32367188c8d09d6398464e4e31805e38c426f8d2e9c63180c12b84b3103a212c93d4e19a56238c42758e18a56313f42728e26a52b135c94a8e6309e213dc718529589e2137c70c529389ae4d022cfc1a50f4a167a6a2c5b50b6e35b420f8d44a517180c27a8cda9243048c490528389d61bf293dc25725194906a99928c9a97188431192410c3e07540e3815f06be0d3477a93371a9549ce26a811b1655491601e813a99b7010466d524183aa071c0b051e784c64cda833c09b052d417641188b299ff015ca844ce799fe39746734c3789ba30da82cc7410ded415e0f2933aa00b140c7315003809a48f233fc67f0c893fde3c186f69fdf0aa47f74fe99fd222927d2c603251539862d885b30a0e3e947304ff5955a15a46094ff18496086a7f7c603007208727f5c25504353fa640586449faf16cc2db92cc9f9b202445f84b9096e174c21184089cc355942d881c7039e16cc7304fa58f42166a7d1c6d51d0e49ca7cdc10b09493e662ee82989edb187c4234f078f9a1f142d885b30b3616740d187a49deb16d42db8e5a901f203c4534edd8b6a16cc2db8431085e008c76cc5ed09a93b0602692449d7f0edc3d24e918b6a16cc72e4e8982763a1e9b486fe9cff1ea417b87a29ce7035ca244e6b9cd639cc73f4e818a6e232c4524e7f8b6a300a73cce6907ad39de3f5849925c64e6c35d4e738b6a16dc2468be69cd716c42da8c009cd34ecc44d4e65ab2e01fa731c6e3263939860d2859c8db71b5c09083f7114622ac453811910721b6a72ec3f325ad396e03284189ca7160c24b80b303ba1f7c1ce941528dd38b63bd8181070d387e2e783f69bdf1f8c3b1942698df07cc1b392bc91d301bc9eb48c5875a4caa430d4e91541217e282840090271fe43ae475f8fe61d7a391c35306691c7e09086d702761a6696d82d8845b18040a1c747049e192a02ec05d009a011c73d40918bfe55b202ece1b0122050c02e84d7005a350a02ec22d005a0244729860d1c36135c0a18def00ba011c00986990c1a21444748e1f1d951a6626b8836845b00b40488e531c36050c02e8047002624d4156860d09ae1b5441b885110f23af416c88e906d20a620a1c0471cbd024602381231cbd01767298e1b008e017404881231cd6112c73940919c36394c02e86d509ae011c026802d0022050c72d8e6b03fe18340488699109208b234cc5e50cd60fac45f8847100e12e428a84071c5908b693c8e728287386c72985e50daa135c01681431c36135c0168d43008e3aaa0a1cd2b09ae011c026801110c212e2092c2ad1245017633586d509ae011c026802d00220fac33d8813059e049472d8e871cf2048c30282a70406023c6ea885f261e0a140a1805d108d050e02680471cb6135c0168831027501761f588bf100e12ec25c814301aa08b420392b111120172092c813059e00b402384d70cf619ac36a83eb03fe183439188e902460494424884f18e231bc7398e5d10ba211c48082ad250624cc98786ff0dfa1a643b287dd0e3e23bc44483709027011c4628723024e048c730472389ae1834008802d008e1b5433d88e9109e240437e86ff0fba07fc33583eb1092211c45f85e5097612e42d585150ec6107473187230a2e3a42391c72303fe023c499880707861a640a180d5045a101c40987bc9cc73a5476c808f080e201a474d279043a0a7c74a48c5802200b4026804709ae19ec2f2866b0daa0fac72d8e871cf239f40918605054e080c047885f050a0acc43084b9118e230c43d800f0bb20b5c1168307048639da430c5150a2e) (ReplayFast.packedGroup 6 0x4f1ab40d3532d024caab60cbaf181253245bc540b954e2a4c54594c915092af6098850e95675b041734a97912620fcb6e8ab3152e502c55e56dd97760652b6dc70726212f06a5685a0958b2b141c8839d152d2b16562838f1781593e24286c69ff7593c7fd56d9839207440549232adaf19cc236842eadab16343d152c183ca4b02b69c58b27454b06059857925815b462478bc2ad9f016c11756cd8b164f6ab65c27b04e6020c12140f981f216f2b64c13109a55b1e2c487a2ad8b5a8c295569b82965a6ab0dc05b2c355b0e00b8025018513063e885232cb21302b22c7cb0fa25912a44c39d29115b063ec87d702523d32b5fc1f901be127408a56bd8fd20f4ab5dc39115255a6e035969aad731844b3455e1a74e128a5f0c62f082d2e9e0e095e08d5f176c3574a9d97c22a741cb8ba6a9e75964a79567f838259fab4ac6e52d295ade4fe89f30a6227b2b5ac35f04f55ace3f487ed182d5ac65e38bcf0a5e2f125bac53116e95abe298848717cd5ab62988bc6ad572f342498bca8d5f17743574bbb82da05ac5dd47138e264ddab4dc7d90f961f5c3e1969aad5319cc21956a78fb21f5cb52c099012e076a93fc7d90fae5a34b24927ead4701a420d56a18cea0a5aaf8d5bb2be15a7e05181daad3b14bc5fc569ba666090ab4cc69f0d421f441af966082e707a41af933f0352021c041817102e600ac103820d05f95a5e2fa84d2a8ff06fca3f5695acae143ab20d64117955a4e0e58388ad23082c10689db2c062702b3ec1c12cf95a3e00d841a898313049a7568d8cea0a52b45c5892765573e024925e85c70eac17195cea953082c104820d295126664cd89990bf15a263138662ad0f2d2459f853316895a160449678ad070824103827085bf0d3416f45978b2e0edc3d44b358bce17b43574b319662108c59a4d199a320e8ab3ac1752ce95a060be8296acff074408b567d83a20452b3dc599099d064e2c08192acf30d7c0b156778e161d62b3ac7cb0756533cb3681a4ace7161c2e4567182ea0eac16d8384abbf1c5caef566f84120834198566d8cea419ab35c7cb0f861e9275fc7cb0f863afa477c3bf0eca0e5c492878c91a7234c47756698c4e197aa0ac6a92829599e17183849ff759642fc4fe39ff6136c7f156658032009c064566396822d242978b3eacc3517cadd959aacbf05d4462565d85f21e92b2dc5270a46055420d565987e60fbc2915657841a0fcc37785f8916b2d142468b3c86b30d6445a49ab935226ac2fc49a5934626942fc5655869a4fe2b29c3630eb10b7e16f93f8aca3082c10495ccac9f1304984564d82ee069ab25c14d2a65588e29496230a45592604f8296ac8f502c45c9450ac8b15840e4852a90832de42438b7083271e344208192ac87004400d81eb019159062438bc2ac7f419c14b809f0221308e0918c22ac7b2d142438b3ca6fb4f8c9be470d8f861f44386563b8b224f6a51aca35090e28e2494c359125158e61ba8294ac6f12542458b4eac6b20b4446563381662a12b18c2db24ed58be0ab8336ac5b0ec40f655e586b64d2aa0bd5e5282d58ae0398274ac5312642468a34ab170e94ac55627837e1572b12c34b0609588e0a884d2a56b157c2ac817b264d22863f792b5114124de49b942329411e9eaf781990f4d541e1ac95dc80eb541c03a56218c42511a47cc05911f23202b0fc37b03b5587624e93a49ccb00cc7324f4d825a076a7a5d21f1ea63d2c2218f4cac371894208561982ae0cd291bc0412519187638a861c81f348dc07c561783be0e7449b55fb822257ec089470d8e1a1d52b0ac8d3112d584e09584d2a91305b4a4494a0ac23121492e4cb38f961f0c659536b87624daab07c41b01ca0b12b06c3750601582e12095ccac1301ac12056078b0e4ecaafac0992be9581604e80c4ac0706041c456018d1e3062affc06f047d57f6aed93a3018d579607095e4abbf1f2c3e195deabd3072caf482c48a1312fc28455fb83f2128aafcc7c30fa21d72afbc6cd03b556060089580902b2054ad455f5832e0302af9c49d0b9957c60ac8528abdf02640cb80c8abdb129caf5c1f524b957a61bb80a3282d579e1bb8298abcb026c16255e38346144aaf0c1d1022123e647c8078abbf164c3d155dd83ee4af2aedc1a3018d576609584d4abaf1f0c3e887548e4708c439155d588da496aae9c0651c9957465a3868916952d462478b50ab9f05d41c255cd81ba0b12565cacd15ba0e4456555cb81ba07ac08b55c981360312662ccc50279571e0df81cb022147ce8ef91f3088a3e32ae2c387299e05f406455c380860312587cad90d1e2c3aae0c46d238156fe01f84ff2b7b1b5c98955bb80ca106aadcc11905b156de36b812105b156d61758384a52704849494fa389d63e8a15bc6dd056d38e601c8e389a8700e46a1467187d219c2678c5ff19e13fde3028ff699b7180466d4dd58c0a3752a20c5672881551e01e954690871a5c42155b3a9ca44d2a33c49128cd56c61a693b68cd3125c33453f38fda4fca9e6c39527994fde0f193f6a55b549495655af89e655ea971c1e525c54bf62b492fc993700e464d55ad807a4a32ad4c60126f51d7e1e3875e824b07fc092422d8c4608b2acac3c32b29514606b9450a81705bca0553fb83ca4feaacec3992791398e26b8e629f4b00cc7d24d6f84a235ba391c14b0e45)) (q (ReplayFast.packedGroup 6 0x24329cec63104791ae63f5939d0d715b8e280955695c72bb457f833d15c5243648696e2ae733a64870825120e55cde5a293b9165d404e80982a71df922d645a8b469e432bcc57e8afb091a5cc2780cf0105423c82780cf01054e4052b9ac5632e672cbc8e48b44ae632bb48e48afa97635c6c5d84ac9959a2b6c19e8ac8ac7f07c408880dd2c7d42de8248f53053e42dab97d2250542489ab84d72f226959763e587c305ea5972b40c7cb0f8619d4b4683ad2e125a02b97ceab04ae40aab96c1211a855cae56691c915ad30be2448c2eae4f2e9c950572583e25c865d3815eae372bb4567839914f15b8648693c6ab7b1d04ade490d921a5b82b8ccf0304923c4a994c1f707664ca2720ce4104963952b8bcf0304a23bdab87d23325412c6e1a0833f16355bde1298e8aade7048c2748b2aaddf0c1418f8302a53f00cc03b929f04395bb63069138accb181c3009062ac47180c304860f23b54b9e318823e9dc344e427f8fc49ceb092ca234e6fa5ce183430791029ccf3b847338e6f09ce39d2770d62309fe13a477056239dae13ac768560b84925c3aae0c6d70dfd4fc688184f71f6d4e1e9c38ea927e239ea9c3d5c1270e4022ae0c257049241faa47d4f9291e3aa412a8e7a98bf005462f53f184ae092c74553d78daa1bfa9d3c363254121067558e7b05423a32243c841090e1afc974d67f1ff707c40af4ac18e16199254bc58928be1332420c4872d0a199c38587c30fa2594a260d12305424292243c4870d8e043425084850d461a8497480ab2d0a1f2c3e187d12cda21045608ebf0f4a1e8c26096ed0716158ca0c858d0a024d042918a972de52b06351966d0d3e1a7438a8707259e2664b7c83b72cca502cb8e44c18fa24d043e187cb0f465a1405592e9090e1b1c24284a1020a043434e95c110821a843518ebf2cda5bb43d2838b158216342b1940b2de65c6430e84c1152f56c48e593b9152e2aa2560c5632e5a1674b7796b127725caa420c6a12e4253a41db94d8890f121c24292e901565a143e587c30d261f44b98884124ce545ca0c8cb31d7e1e8caef850107160eb42b184a32682148c5d886ad1582472a420c4872d0a21041db8ebf0b2e32cc38384a3259e1ab435286a92cda2196b7c89989083121c08696852cca502ca6c88410d4e1aacb6d83ad270a5734ad882409083502cb328487021a5cc4082848525d202acb4286932cda210425196ed08da5bec5d896f71cd21f2c3e187a3274e5cb443297190c3921962b196fb0d521a9434987d11ff6058c19c971b10ca472eb978bca90cb21949dc91caa74f158cb7d86932e5a1674b7796b1158321949dc8ac123972ef4430c64318252106b3684872e625a143e187d12bbe127435792cf10821c2ca2f8861170d2ec6b8b93f0970f5be4b3148618f424e9a420c487093a2cd4aef810d2e624ba405587cb0f861f443d287a3075a158c2c493412c4656c45c396b0890f5cccb42848703d60edc2cb81172e4a0374967966d2e725be4b1e4487ae4e5cccb3f947f25d202acb4287cb0f865994a0594d92c164b3cb9a83ad2e72121c8e593112d5658f45d68bb10e0e21840b587a30ac64f5a243d6852cfe5c9cb9994d92c164b3cb9c92e928fe5cd41d6966d2e6e58f45d88841090e5c0c13f900f04ae3a32b9cd1231d46408c89082572e2d5cde3e181f90b9616249668f6f9ede5bf6b8096fcae6b502cb3287cb2db659b4b7c96e9168e2cf4b7d848921d9582eb4287d10bb6177465986af0c3a0eb417a82ef270a0cccb05573381be4dcab98c471094653a42cb94d8ae4f5c9c933448795e6121c57d572fad5a2f3a9f8caed15fa4fc453c572d8fa24d02b95cbf718265ca62978c00a15742ac879829d20515c9e0f89725acfe51fc3ec8117288a0374357572382960572b90c6a107de53a400f971eae3b1c54b8e4a9783be2a5c1a0833b17315bce57f8aed14f25bcc574571f8f961f0c3d28cb32e3b1c1c9a74bb1a42a2ec2b8dcbcd2392304257bcaff15f614c457b571985ea058ab8bcafd0d1a2b3ab8ac9f513ee4c42b89c48717d95c4657f8af50a662beab87c05700e95c3616096a0acef1f0c3e8967680eb00cc03a570b807e13fc989570985da1e92b64c6ef2d915c1e304928c97770bf43d0830095832eec5605705a0460ab479956db8f961f0c3d28cb32db55be690496f8ae0740a485582a122695c0621e844f21f15bfe85182a120395bf6880843922315bee62d8a99165e0e4c5d25209a41242b414e902aa143428415390f4a4170a8c90590acadf3428487a82a1203539a63e587c30f4a32cc7344e7f8f961f0c73f56f78e2a39a63839414977b1fb473493c897772d8c05c8bbc970f316c43281df152e5bd43f683bb17760cf45c356f5982e0cf45cb486595162aac54288651525316e62d8399071e2c9a62dca85071a2a4a5decc5b177a5bce3f4816b07755bc6103821f00555bbe3ec924b0a9a5912b76c7cb0f860eb471687a50f525bae38b859cadd30eb41c356e78f961f0c3d282fd0e0e2aca445c88b10de39cab72c12b099d21963468864a817005c01280c8a5af09fc73945978f961f0c2cb4bada42a304254bc3cf113a225441f8a97110e1fa4a0583bb25ae05b45d64ff99ff2139c7f056e38fda0f5a5c3c16d02d62e1a5ddcbbb15595b863f686b8adbf1fb435a96dd921a) (q (ReplayFast.packedGroup 6 0x14a2a51c37929455e9e35192612f4e0b1abd8c5e50bba1992a9ac60d2a6957deafb9260af5f006c070824124c15eb6898911508963cda373c6eb0dce1f6abd5c72f0fb61bac29557a981c24952bd3c0e105315e96726862b2d4601bc93057a38c5a0902915d22b06e55e8637086df0fb55e7e0ee839f01620652bcec7f925355e6e0f1838d07a95e66628839117714e4e06b9392af2f1a6c1138938af2b1ca439385f886bb1ff41ae9360af13078cbc45793829607d41ab8160af23078c06887ed0d2a1244992578f86c60d7c333578d86ae4ae2bc5c5930b895e269e280feaf0f126cbc2c6a10d971ffc36557838ffa5772bc0c42b09055dfe0558092aefb147cbbdc06d08395de6282840280ff1cac294407d80fe000403e57778c16239436b8e86aeeb0eaca675215965e0d045a44ae3a42a2b8c12a824f20115dce34a93eeaee318cc3ed5759aeb2199abb7d307034d5db647482cb0d5a2f82bb5d51d00564d9c03182caaed308241665767802e007c045576583c65b82730c5131cc2142abb1c06908315d860f183d4ad031a6ca27968105795d7e9e280fcaebb00f4946975ba4d604d2bacc2710c5a197aba8c5e70cbd4f7e9ef8100ae87179cb515737ae8643f489984ff1f815ca617e86e505cd5c56045805f00ca1202b81c4912a3d4856870921520315c06032808aadd344a487f84e91f855b9e33b842eadb716643d556b98f961efc36256af8f7e1f243aa521ba43643b2b55c7cb0f7e1b22b53c6570ca247b2a63c38d04fe1fb434b96a7057606cc0db94c6ad4f21b49628889112a0dcc0d893c6ad3b39cca279681917621c2b3ac6530cb247b2646cc8d1b0d59960fa965d8ff649729f7c7ed27de0f4209fc60f09d204e60919540800b04fc0028138ac7718ac331514b824604848a54a75872229d29dec18b031e3ed27bad3bd1e712bc61f78f7495cf29dc578839715cd2b0e1c88ac2ac330b04ba555ff89fe55faaf4cc1517960e7455455dfa1fe3ce42229116995700c465552958c1a4a52682c6051a09375601b8dd4a98b079ca6255af8c1e5992a74c7712dd10d663fb8358a4fb07d493e44698d3611a2973c0352b5d326e3048c9a9e0f559478342df8e620b7a171c77505c548963b7963aa38b1cdcb0c4f5f8c6e57fa318c123106d165e3e587c30c4e2b043d244878b2e5a14b3b86310cce1afc2438cb383e252f2243c48703e21f44b4285970c6259dc33386a32e964ae4313866528d2040c91246318b2e121cb4281f1276e32cc8ff8631020e3d7a54bd759152e304c2968c049ebf4894a98463183e218c42cb94bc9967165c0f893b72cee4ca4b4289870b2e4dc4318c48701021f0c08593a51cfe0424081859726525a14b3b8631013a5a9c0a589871ebd18c6021967701920edc6598161019618c40a591c52dce4b9c356967495831c545604ae3a0fe091c814498795c653a419f8341171118c63e587d70f861f4410492ad0c624f8cb8682df29ee1a9c4cc9715130e27f43219702a9d32e6419d8bcea5cf2b8c9739740a97b59f40b052e7a97a0d04b55522788e253a2912c5df0e2a0c1418083ad156548561259072a38b43748709019238a41cc1259752a38b43743e587d70f861f4410492ad25ce53dc356921513ed3dd631785f89ebf438c86e8f21887a436a3d3c7450e8e44da2cbd65d0b2e1a7c351869d2d023c843d34e7f82161b1a3d3c3630b2e121c3e587c30f4a1e9ca8986a10d3e02140f8838b0d465a0473f85632cba5a74b42890d1ebe1afc33281150bc2178ca82811b2c7a3ef4892912320463ccc27b8d429ebf243436384852e6d1e9e24387d90f961f5c3e18043020604240ac96a703b61e9c0644bb1889a10ec87c4597acba165c35686a50d525a045d88f218e2a1c1c17b88649763165c0f887d9090e0564a2287c32c3a1ab49c196811cfe158cb2e87cb0f4a0e2c5d8808503e2037caf7811497631214085890d2e6d2cd67af97011ee92436912972f244e0a7c79d46af849642022cbd65d1cfe0ce424396850f861a4c3e897510d5e1c5438387170e160bdcb5c938328be24342cb93a5090a042c5d88b8704165a04b6d9715133627f432195b2921b158cb588a97182652f48e446af890e5a143e587d70f861e941d6890d008e07c41a692ad0d5e577c1fe46af890e54c425186af01ba471254bd7590a665ca2486c7cb0f861e941d98ebf090e5d4473f85632cba0ce4b4286930fa257a4ba586af166a5a04b44836328be3c84aef93a5152e12140859349121a5cbc59f4f218f961f0c3d283b31e42128cb579740aeb32fdc5fd853117e557a606e87cb0f861e9424396850fb21f5c0f88159069a076c95695e8a7e34fc427984f51f8d24ce8528f331266408ababc25b10b7216c44c57558ce610ba8e2d75502293dd67ba843f08a247127bacf6708723dd2baac0dd282d5d4e57e849315f55cf63a0936ead5f52f4b578bac921b2434b9e575180ca53a2ba7c15903b55d36b7d973eae97018c973574983921572ba3c0a50aaa060a9b7c60b007e13fc9b78700ae8b3ce41258f0aae7f5cfc8795743ae863f1c27c8fb6ae8713f427d9102ae83408c890824b20f15cfe80d824b20e9404e80990b6890f121cb92569d87664b82572c33d15c92436b4e890d2d615a7660b969d18055cf6551973b955a14bc552490d83be) (ReplayFast.packedGroup 6 0x4f742c489d112de5fe44ff44bdaf421b8c25e42178d4a121442c8d3d08fe113c10b44bd8dbe074c293421790b2120426b83fb08260fc42d38c632f42314c997820903fa081c1068d551a8e346c6ca82a10cde182410b8dcb0a3a154c3ed42178b4e318cbd084d70b5616b41f584d90dba049c6e784bd0a9e231c46187db10a6176439586230e36374c10b8ac09a7b11fc2d484850c2e184436184ed1a7a374c35995eb182134f623f8617089e13b66eb84db09da38842a48e2e8d4b11fc2d484850d4234f435286170c2214242a485c51822315cbf48dd698af113c3598dd28d4b11fc2428d3d0dc61f44b2c86a50d52315c2fc450988fe185c2848e030872375a69ec7d1284a149c23a93e698af1f4426b8485002e100cc1193a527ba4974b6181c10a5211d459a4c538ee61f6c42c872f085217e261bd26517f111fea88848508fe57aa284c43d089e371223fc4852ffe544423f87c10c8a14243fa87fb1b1e16bcb228be48c8b161ca5681c10b8d142623f95112ffe35fc28483fb0b0e12fc286450988fe5444bff86450b0e1422322c4851afe5ffc23f87c12cb2289ca8887ff0ff6197c3224a278bce17ac20998208c8b35fca8887ff2ffe1fd42428d8f0c8a11fc3e187fb144e38d4536cd3d17f9289e26b97f708f6104c1fd865f301911fea8897ff1b1e16bc2d68485144e600c3e187fb0ffe1fd46158c5718a6125c3448a6d03f211fc2e385490b0e30dc7105803aa2230d624295ea944f5444bff8d8f0b5e16b42428c35144e1bd4c0185c524ba16240e18c2d2fee2162c01cd8f144e1bd461a95112ffe16bc2d687ff0fea30b4c0197f708fd289ea8897ff090a601c2c3978b0b8a54e42e387ff03f216b451384971805289e2d68a6f14d6289c34485831c5d601e2d68bf2986b1ceca8897ff1b1e16b424287c30b8a4e942c48587300e1a8461a98038e761bd4c01982d892e3152bfbc4ef2fee1524bf1582b82f600aac14c4ef2fed60961b18162acb71fc4b2955118b5e16a4a888bea89931324397965aaa235ffc6bf8d8f0b4e16a4242951107e6601425f84c913e22fdca0a98210a3a104c3b985f9085221640eb80df0fb6295cc129827892e3042c12c5a70b5249243fc8c150dea304ac10d41508f6120421481d12f6617e2a88c5ad0b52544460053e7839207449f38560aa235ffc242942530421f443e584752a22149ac10c14d3041608e2d489f0b0431214a12841307de5ffc6bf85a90a4e1f24397981f10b210a44f885f8b03f072c23b8560a84b149429181d10fa212021e9d42507a56076242981b8fea57aac0ac5ab0b5a2ffabc5c7f52f155ffec0798150c8a35fc2d785ab0b5a1214bff87c30ff61ffc3fa8bff17d2302c60784810d12104c32f8e34afff5ffcc0784850b9a17149d293dd2f16158cc0cc5ab03721ecc5e48c0f154e2954c0bc39d01660eeabffc5ab090a363cc0797ff2bd5604ec098c0aafff1fec3fa97feb02b12140e1925d0ffe60462d785ab30222fa406f9813892e2952c08c5ab1815603e2d585a9181160362798dd2a91715642ad87cb2915501e0c09406b00f16bc2d69806986b298424b8c34ac8b2fbc37a8bf08eef591423d47738ee61ddc2fc580b8d1238bac04c0df0901601e60e8c2b0dea30b2acfd59f0815139e30584e6b00b16b42d48c00b00729bc37a8a6cb003029421a57ff97ea303c37a8c0cafdb18a439785f89b57114c22b84030096332a322cdab1b1e1914bf1c4f709ba33f2322cd8f0e82362c35985ff2fea233446588f7122219142e986fc9b57362c3598d8f0e82113c2ff97ff2fda23344658ced11ee244427b97e30c8a564468d85d31b2a33c41758daaafff362c22b84531afe5ffc665850107f55ffe6bf9266affb012406057fb89de373abfcc39d28515fde27b8d02afe3115466957e38bfe13dc01e97f511922344465880910a62444abc97d5251a56446e08dab048a092cbf157ef83d60452bf3c8530c7d35febf38613090a1b1c6c785dd2fce5fc4bf78d8b0d66114c21e8d711afe47e4bfb858728315fde2d48c10afeb16b42d48e00afdf186cbf78d3b08ae329abf7c5fb2fea334c35997f707fa011c63682572fde18fabfbccd309ae5fdc45f97e5198e14042298ccaafef135c2d685a911923802bfac4571b155fce2c59538afe35f9c3098d84afdf212c40587410c9d5fb62d685a90e8214d427b8cecafcf3594bf3844d2fd7113c71757e9889a38babf3c4511b1e17ecbf384e7007e113c68557e78ac6177422784392fcd139e27397e8a71f4e3c1fb57e987ee4e3cbf257e79c5e334c70195771c415f962d585ad0daa12d210bc245042d5f8e6ca92d31a8d5f8604e802aafbf16b42d484df2fbb14dcbe888bf11915f6e46688b0afb3025c04e8858aaf316bc2d69578afaf233429b57d584aa56b2be9c4d707f95f462d585ad024612dabe7c05908155f3636e82d68fef1fdc1ee44cf8a9a134c267872f28bd5f2e04092a0af931fec9a157c78fd616f2348c7850c0a1a42b40c0d72d0122860f388a09c6301140318e30af8b5a3466b8858af870f2439687daaf831ffc250929a8d0b029c34257bf893e037493097b580de5ed2bdec1f50b8d5eee1db87aaaf73195c32885f88b971ffc35085cb03861202bdbc017004a0312908d211048558ce05a9632af6b18dc20d57b38e66))))) (q (q (q (ReplayFast.packedGroup 6 0x13b609184eb09771b5425d417b82f604ca264c8010d8912f6395852288ff0bdc0b042e38c56105a0c9c19308fe0b8c23cc5072ae506d637193088327064c2d785ab036a2fa2171c4852f7a13b20dac1b50bba064c28491c105c506d624284ed08fe06d42f38478836b121427697f30c8a17340c9847f0f7216bc0da87b30b5a1ddc37086e309922f4c55884bd0b0e154a25ecc2d183a1bc42c0839d2cca30ac16f84bd067a2e72264c19309911dde24284ed08f211fa322c7f50b12171223cc1f524ba171cb2e879b0b0e1c6a171c2e308f2375a0bfc17f305515f602197e089db16a42d7819317d50b8e22b844f1971085e179838483732024204419388fe12140dc86110d8e06e423f86110c2e064c2be85a91822085c62b84ed0eed085e28481b9842e1f040dc9659090a064c2be82e30f8616a4513864513e217e4214885901be35fa322c2170f8206e42be82e308fe50741aec7f90fe61c6a0dcd805032715f410b87bf08fe12140c985870b8e06fc2ae85051a35064e322857d042e200c3fa87ff0ff60b8c23f85ad0e36185c30885091a36162c0c98c3906ba31520c9c47f1a36152437887b9037206d43d985ad300e13b4344844f15762f7c6e5839d09be064a322c47f05c6085c3fa87fb090a15f43e086450e365ef498485490a111a9613386668afb603c2be98150672170a2bec5ab0b523024c0a82170ffe16ac6058217100615f423f85ab17921e3430b86190c221eec6eb8d3b0d4a38d43218cda8f7711fc37887bb036a1ecc359891e8f1b11fc17182170fea15f439d871b09ae16ac2428c0f0ffe6044c098689158207e432f85c71b6e38d428382f90c86375c66d8d3a8b8705349a3457db01e085c2d587fb181911d60fc85c685c70b8c23a9814897b1e34a1196bc85c711fc37182170f7e1f042d685a905c61574a9f81c9097a15f42938c33157215fc70b84df1a0515f610b84850f7e11fc37182e30aa715740df85c6897b1c2423f42e388fe1c2410b847f0f361ee40da87b30b5a16a423a85530b4a12f46288c330de21fe44008c4f17ba0b8cbcc857d125a227cb5e833d05be2e8a25ec5ad0b5231346288c330dc61a2425e455388ea085c23f879b0ac61b8c3e181b90f6616b424287ff1006162c2a9848101be170c4ff8bdf1576605c53549ff8b5a125c34484bd14c1170ec168a6e8aa7085c23f85c308ea1b8c2f387c70f861efc2d38485303e21642a8977b03b512f671084df1a1511d610b847f0dc61f04984421788fe12145088a13042e1b8c36f8475301e4f9c293447588fe085c3718a130b4e121425e84752849085e23f85531422085c2d487778e322fda2a9c485142627fc3bb8a110b4e16a44f885528eef0fcc1f883ef0eed154ea0a8a2730421dcc2fc842910b2075c2a987da97071dcc2fc84290abd284ec028a11942203b4a048563090a17349ee8a130b0e5e2cc0c4a13890a284410b8497186d2846a0485ab090a28442c393a514a9284610b8485274a294210bcc35042d0d7662b84ec842f0d7439d821709ae11fc2d585ad0b5212146248a1114262e0c55c8bb90e36185c68d4bb98dc21b8ca9f4b838b5a16a462884d70b4e16046338b830d425e8469e871a970716b42d48c5130163132509c2170b5a16a45088c510b56312423f84851706185c308930d189a284c2844b8388fe135c508835d0e761c6c2b185a507f616ac2d485ad042e312423f86e30dc235a436f8a1118a2318c6aa86a1189a284e34484ec942316ac2d485ad042e312426b847f0b4e12143b78b831772164463485091422216423d81d701be607cbd09327002a32242018b34942316b42d484d7170628445098e6898d311fc63486170c32184430e4c698b5616a42d68217189210a423f84d717061dbc5088a130e0e39a42fc95730b5616a42d68c490b4e12146318c692ad618cc3618481189a037c24b8a68977316ac2d485ad18921dbc3d44b838b5616a42d68c490ede11fc24287a11706346c30b93631b565fc47174b83a56a1b8ca4543dd83021dec1c2436786ce0f721aecc350b5a085c2d4835d157250dc23f870b06c631442c08b8317720e741ee8bdc9773085c61a94370b5216b41ae8ab908fe1c2c62885811706135c2d28dba970716b42d4847f0e16314437887b903721ecc1c5878d12562494496883f110e227ca1a8bdd074a2d745dc979f046a29a40d78b8286bb30d42d482170b5a50dc23f86f10f7206d43d9870b18a20d745ee8d950afa24b444f83d49ba738842748dd68afb15f43c64d958b5a16a4628839b16b911de3159574842f11dc2d585a9042e302269ec6110d85085e10b81c32c2111de10b81c3090a497423b447988a2334a23bc21703ae169c23f84792f4216a424284770aa611ec1f889f11a7a608248fc3d7123e1d226bfd82714ad154e3e4851d303d11de0eb81d10b4e12143ed855307de104c23b85a913e214243b945538a56154c23d4479842e07443e884790a51351e2f185f50e35346e6bf8d1a98d3169c6bf8d4718c7318c2278c689aff11342298dd69aab169c6a3c7db0a9e346ebf58dce98a7184438d4ac18d52104c2404217842e27fe2d58485301e4e9493298128d4b375c27a8d0a842f135c23f85a7090a1a9442c848107e210a42098d3d07f6085c25e85f91aca1ee40da85a9090a11344f885cd0b8a) (ReplayFast.packedGroup 6 0x557c101866f0bb2188481c40af898a0a0c1f5850107ce04dc00984d703fe0494424884f109622fc480880b0bae1a0c09186d5015e14fc20384b88d0748fc8b845d78c0a490229fc6050daa1a0c9eb44c585060fac28390d487d704dc009845f07d645ec1fcc61724790fae22f828309ae18141f584c50c36184c81b9177024a1884427884b1202202c3a08de287d7117c09b844b22be029c85982a70506135c29f41378506135c22b844b08be0fe42f28927026e1404282915f22ce45ec33d90b3054e0fac8aa853f80b214fc76090368a7f181465243eb9ab2495a09bcd2b219a249c1fc85dd0bca0a0c26b844b08be284c91e8011001e399420d846b22be141c8b1400f82460fac01b80590a2e14fc2eb85d3081e22cc41c8823001e04dc05680769ccb455428391589427249c09183f90506135c01b844b0daa350c7328ec1142514fe091803700b2145c25c853f118d284e818902f0cf64044101808f142539962ee85e51d8248f48188d598022355e235841a9a570a0c26b845722ca048c6a18ec12065284e1f580590a2e003c46384b8924f0a0c22f83f90bba131428085072a623adc02e923c898b54c475c43f98506117c1fc89272a62131475c85011d6d13164938283098a140486644c588be112c22b892722b60fe414184d722be45bc21a84330a0a40ec262846108d618148aa8059142640dc1568ca5824a4a7c42880b325f60012509c059006e0fb410385f90c3e10344598839104601dc0598004924f0fe414184d708ae112c22f8123124e457c8b38435086654c429e846108d63ae48aa850980b2145c28444bb9a5612ea493c2830246135c22b8ec1124e350c81949278506135c2838ec107f248f402e892708963294692916314264562652d031142640ba493c1230896016465280af124e40c2652c05922c6249e21a84330a2e14f42308509ab3e12da1fcc28309ae0fb422b844b08be178c30b861307f2355c01580510a12458c8b6917f207610d42198c8f22ea14f423091590246145c6ac450987da0a0c1fc85e31aae00ac02886130c36115c225845f0a12456c732812510922024493850122be45dc6529204924f184c8ae91710866323c230892722a548168af8c8f22a9399673290348a130fb414183f90bc6355c01580510c26185c30d84d708ae112c25780af206240cc21a8433191e14f42308508815f048c1f5803703fe049471c80af1091355e14186130c2e186c2fd85db09ae00dc225845f240a355c8ae903122c249368b191fd8daa0ab43a095349aaf007408d8435086614f40bd846102a21074284924d22ea45fc6ab91588a1340e481790350a12188428b91fd118149360928849109e212c45f8901101612ec8b8915324831d043108de2a40b1404263843522bd40ee8b1956f22f5399681b956f20610a0e141801507f90a0e920903b050514fe41c8823026e02cc03b42838a7e01ccaab80ab27220fecab983fd050640d47329170a07740ec92092050a7e555c2258eb320624e447329160a07714fcaab845f206e4934092884f120240ec9c89176a4834814225845f09ee137c920924d1d6655cc8b1524daae645ea920d57322e948162ef83faa2b7459c8ad956f22c939962fe8037055a3e9412b88511cca4bec41080b300f6002409b453f8896117c29f51fd915e10226f1cde30e0147363718eb38a92134a29fc3fb28fa0ff42ee8eb91d66004c29f956f1d6d40ee12b803d0e8202442e994469fc708c41654f9b8e5a5e327c9c1e3073202c49ef4f8d85b64cd27c3c38f27913e0e0b5839703293df635084150901150e0f085692f8e51c42a14f678526038cbe24f4d8b6a514a734c5e70bbe1992712c6e905cd388624896e09b7702e41dd4db78a2655bc28741b38daa048caa741018c1a389207dc0fb03660402277c4f109de3f1a6d5c1c9070936563f1816d0ade0eea6bfc0d12e051ff6221924c8f6b1ed41b843678ffa0d9a6b4c7752ccd355624a92c09a7b2004aee46ab81ba573492a81db0d56582268dc0e90dce584a634c293013e5a7a633c24704923a62631d6f720e53176385875a98af0774a0d4c45988a3e347b4844f1ef9315622a84531ecd313e09397cc988b3114228845d23f931168ef8457239930e63e8974b066930de32e86c6986b195432d85f89423113c5084c3388622cd2615c12f2d2e51825e9c6070c02182c902482589b613cc7c140bb8072087441280ba96d31a343478c4490cb2da45b3868f18b917be2f285dd0cc117a62f585e30cc1008604281ef24ba1f1c3e195390b622f4c08180bd034606649aa81db0112051c0a58c2b0bd217bc2f085f326ca0084165906710c930ae0158c1d841617ac2f885e3040e17d44324bdf8bb610725e9c1ef2fe62f4cb5f947508612f762f294ec97a754e42ca947d16692e8e1059768973b0f2c3ff86a30fb52b0632e87f906aa1d7255dc3c9029e3d34396833295630b741974a6f8c264d72535d461034929869a786c4944f11acae94a1388d610ca508c3f51ef211442268f8693ff3f8c27a84df23a124b61a692b8923f1c2cb2d489f86761eee11390728f734ef4776818d1e551ece3118309049e192c479923b023208bc00482d685c716d42db82e28f1b16c42db810b09511dde2d885b71f351916306924127ad154e3eb87c50d8914267c9903b206a)) (q (ReplayFast.packedGroup 6 0x641f797c913e50fbe4f68971003250921f6c9ed00320fb41f9852d0a620fbc2858a0e87df0fbc4f644d99dd23f8426f91ce87e31a54710402789b23f7a00cd3bd00325adc4f6802707df14b47b0402793e6006641283f12a264f7c9de89ed004e00640618185271227bca3883ef13c90fc69de89ed07e225c42c984d7004e209400c85e10186266c055856313ee2804a38868923c224c421189d32be627922f0c3f10be617841f683f30b2a4f0438d934913d1266e1f893bd13da27bc2c38971a91627f21f8d3bd13da209401380190ff60fc42c985870b2a3dac061493183be1fb4a4443f193d20fc44b88825004e00640618c6f13a6077c3fd961d0156158c4f289f70fda266c4f789c312624fb4500499ba77a27b429e84230b461c2c7c143f1a77a27b40c2938913de27a44cd83ef87e20fcc258842307de13d47f651bf83d2069481bc1c902c13dc625184ad01be120a412cf71104a27ca7b8d4ed104a145429696b71ec351d44f449b186c62b8a4aac7ed0d7524ae0f892ec91db1fac246869511d92096a768825125626c47b083ef13ee25543448a0093633dc4a7683f3237e26c44f48445206d25563fa893113de108c4aa961d13c946fe8f094ec9f070fbc1f883f3096213cc8f84f71a9da209449583ed07e2164c2c38b350b7e25547b5d61d13de28044fb8f7113c90fbe1f683ef07e20fcc8e14f6188ba110c7b549b187da0fbc1f991d10a2e46fa495d51312a920964958825133751c44b889e527824f7c8f78a00904b24ac412859313ca28049e493df136219a44fb4825a9da02cc7b5882507da0fcc4f789e909623d842219036904b14f42c38931271225c40598f6b016607742b18824925753b42b1899b0a7a161c498938912e207740598f6b104b270c4f48a01072e1d947c18825293220fc378844312561e424cdd4ed13de108c7b580b513353dc6211868923c13dae1f783f107e63dac28b8f7091db23b44718e64a9db4ef44f65471a8e227a2a4cc3ed07e63d8426f8ef0a91714bc4f451ef87da0fcc4fb868913fd47861f783f107e647bc28b91e0a8eb0fb41f987110a1d20961f683f3104a3d8426e8f68a387470c28b91bca8e316544b8545384923a5aa1bc25310c521a643494f0877702c41dd5303839e1f6a91bc60f246d0cc6396833090ef0dac16c887726054a5e0d1929686870f041de8342a84b0fcc1f6850a9b570b6c198832f0f9236aaa11c50f0f42142a560c72d1581507694483f6a8371f243df8758a8271894b6754098f921e929f3c0ab2e5d4f7e1f783f10d42126c23d49318b1224c29eec7e5264b034424886950c864c924e1c3f107e6270ca0389eea5fb5c5c12b9718907b20f497e53d985ea24326f9c3b30fed24c61f883f31be522e69ec88b912613e0e0598f82a713162c9c453c98d5a0fbc1f880e909054f0e3968812a77b0fbc1f98d0ca74b09fc9b2538982ee52629b2c31b281e39ca3d6c0e90f594d8e0f481a8a647176c2f3865114c14c660b881a8a58350640d352b589261a2435c52579ef6525a35ec3910eca1af2926d60d060949060f494d0a41707a4b264bc1978216921a8c1f706a1481e2998c10a40b1c3c3ad4de382d6378a8fec8012bc9473637384d2a2ff1ffc9d1517ba8c656ea8bac49f0d8d45be31987372ae9422e113908aa2db123457946cb89421b2a8b3c3912a31458e06f849f022945860a68160a2bf15ec0f09388a2bb19e414b515b8c661cacaba515583f259725dfc6e306052b0e3079154864f0c9cb0f4a9d8fe21d7254aca9d15862a541ce8bbe95870e3c5614b5194762d445b146a7a9460f643ed428f851e1a9c9e1515989ea218a8abc6e309a5028604f80a10cf9414eb1195af20a617f482851558082504c1fb515385e61d6a859c7c10a4d3f6e0e181609fab42cc7ea84f31fb542ce27a84f7235940eea4b925aa0730becaf1503789b63e0281ac67907090cde3968336a06716942d090318a92143a340c60b0d0140be16e927694570ec498c4a2994560cf45145011823a4912318c4df0c6134e61b58d39050d218e30788629e0307ccad84eb981ba0b2a70dce1b07f93ade06f86a1093e216273ec72b0a4d150e0b685429ccb07842b485bc9bd718b46954de38ed2150a6acc7f326e934ae0a596088f671b5c3d9491b92360012668c38b24164c5a652d20720560aa479d4a138e6e58ba0a1c6230285003e26f800e815f117405790c6924f58cc51948e78a06473237bc61901951a0e21a853f19a119fe3a386468bb319dc2a784348baf195cbca453f8d0a4e5421844c5afae22c2207c0a108de10c2203c5e70bbe197a1f5c54f2dcd0a0e120932300ce4952057c0af1f61003628b862107ce1d0426e86d5080e0034004840f11622024457890111e6239c33f86f6826f323c235923d0022004cad5841a815f115c2258137002602bc141923d0c26455c8b48c8f22c10a0e22f844b08ae0a0c09b8013015e0fac26b803701563b0491e86170a7e029c2eb8c8f22da40cc78084c48baf135c73291fd205d14fe01b924d206113163a086d52a690fae91e83eb0a02454c8b28c8f22b90fae9029166815f02bc76083ea880f1b5431086050a2e1d0425c88c1117e202c4878dea87d71314302828307d614041f3813709ae112c81a903102461b5428b800f014e12e473e90111186) (q (ReplayFast.packedGroup 6 0x1214bf7499f933e271a981c1cd260551c62f182450bd61994b2786dc866f08341048336a4ff177c93f43918fc60e428b3c7e322cd255634b8954a52f010c94b529d808e4a726cac39d1b2928462428a10a8cf1dbcb6a543b80e6529263ccc791a253df60738f7c9fc71a8c7f1410180720402a1cc6032fa92e760a497ca956316c45ce414f829e2ac22e5c49b0b954fee04d94a299ef064c67b4d77832635da6e4c1931b91383e0c98e0e9a53064c6944e11832638426fbc1931bed382e0c98e0aa6cf0064159822326cd03e60f280f8a4ff179cb4a46718cea49fa101c2030ce128362fa8029264e4d244f349ed8dba12140f58999acfe057a36ec999183a081c1048a0d03464fec08586dd287227b48049019049a39eaa1cd42927e2144c4f3542985ee3072a12c57713c54fee103820b098313048114a0d9332081c105890c94170ec44cb49d789ea246a4cfc2231416275c50694c5133d4fb60b79438a7bf02bc79f53c9840e082c80753bd81be21629bccf19053a3bea9afc497016a1a3499653258bc617ac33152fd8b124d12846c7f528750c56438886f037a0c543de5015938205ac4b641b18eca1f8c8b381b12851324e80a857b192540564ba856712ed324e2b78a14941f1d843b187652d210c5e44a92c5113a0f0c06781e312720c5c0de49998bea178c2f885eb133127463ff95ea86ab1ffc9554331841a08241aa8330937b108c4ce49bb82ee163c9e749b7892a26bea5885bc8dbb178c00b923c856f1b7464982b68bd325ac058894e87e3092474d4223935e082410595cd04450f8601285f1086615942bc8577142e25e49128a2087033b244bf436f869a0d9610682091d9101fe0a6807e862714644ad4223844626bc9bc83e10bd212a2111c9af06de088cb28908d1376123c2f4896084470dbc11189af06260834104820b2ca2547497282c512921a4c3e187cb12c2072c0e1838906ca253c103820b12a2079c4a5838d214a408c15096e086270c4c0768223135e54743e183811306081c012820b002e4dac060890d12f90e064d7831313a254741058209058a070ca6e431386de079407685a9135e4de4104820b070226f4507919d07e2547416287d10d260334a548313136d283e50783809aff0d2c1974a0f841a082c865836b214926f62f489f4870326bc1b78381041a0824105951d25ca0b143e59693139526ee9bc820904164b94503438183ca4de4106838127720fc44e28f61140615a42b389732cbe28221f8cd7f08be0fc21c0d37907160e044e28995040e082c4dd9467054a0aac80a49bb840e082c15182a920290dbe1f089af26f22814111898d0bd2286c34a85af041a082410596512a3a0b144af908d0fa21f0c3e580cd0396070ca54838913762724189836513b90c4e1e0820d0412082c3f681e32196429483c836d06de0c4418993388bd3082410592e4844726bc104820b25ca26bc9bc9651264a088c8468961091e281a111c9af0416082416281c3048a081cba085e929fa4c944d7951d0fa252a41058209058a0334b288207141e25844ef89bd0fde0cec11180732f11283e99287eb040e0824ba0863b135e082c16280cd2ca2088c811907900e6091c86e8a0f2f124bf2992c9af2ca209141f09379040e08245028a1b12be4234111902320f25d04039824b0bd231bcbc889dca5fb0f844d7937912a227544ee87eb03ca0d8c99289e0941f0f844d7937912be255c5078950a11b0f844d7937925fa42344af52fd87c226bc9bc8499092228128ced3fb2772423624689569c8315ec9dc4e3fa11a46741259048974708341059584923b005c01280c10bea178c2f885eb12a625bc4c28999016238fa35bc0d126bd0e0e35b891c8703083410583810706072c3e58ba29c7f081c10492fd1c8238fa9d0c7f50bc6005c2c4876f1eba1564bbc87a287230e44bb053898912125c4ab537981d21ab45d143e1935e5944a8e8209292e082c97282c503861f0c1f048b9884622e29a9c20704165edc48647b58af24ee218cc7b506314616106820706013d860c08f609fa3083410583ad26a5351e1b18d469f9f3f4426d84df1f9d3f467e884f523094d7e3f497888f2707bc2ca81a68f231e4c3d78790a5db09fc34b93a10d6949f600c80892e1d4946307960aa45718b41339336a3e700fc3059550a3e30e141c0867920cd283e0f3848d0d2a283a8f7c0df2ab5478660a858315514746474916fa2de4ae28e7c4df2049192e31186030496192a8e3c4ef1f81470e1259546a22b248c01e975a9fdb44748928fbd126a408a31cc7290c713f8601f812326f13e0e023808a97633e0c5d89115087243f27c1d111223e110487d4f778186010ca874f6b80321dd43bc97b88f731ee49af4f6989365992525c1e103be07745254f61841a082c3bd83889cf3077c0ee89509c4307842bc8495016603e26ddc1d102c1319e79890f908ba4462507c7ed1cf128062b891c893fb226c1e749f78ff219743ab49e98d2e27a24f9c0b113df09fc78c49ed98ce318a440c881109527a611282bc93cb44c43fe911493a7121c36449c382da15b41cc8dba933747cc7bb91c708963da20d8c1b1245525c634b92509263121c36248258d421b122f9c7f524f9178684f90190542438a1f9d09f20320a7c79443ef875652521f6c7ff09421b2200cd3bd07da) (ReplayFast.packedGroup 6 0x79460e8223075e146c058943310562384a1885410766273a2a0cc1d1ec20ea450c451b932a3d844d043af983a0db41d2899486db079460e838b044602c441e9432862b08d418981fb183a251c4af894f1ec225742b483a5183a0e2c9dc8950846b00941898017018207ec11183af06da0d9418a89a312ee09fc4458234862b088c18a827f2802259a18ac2231ce60c5443843af862607ec60e838b0446251c4ab895f129607840b5827f2d3a39cc210887110da238c45d9595111211a4a0f87af0ec21da42de895d0ac615d428d855912b212fc4ad436d862607ec111836d140a268c4bb827f03ba02c4739940f28650db611180cf004a0c4c00b80c1183a0e2c1b683af12e627544ce87ef2c250ebe60e838b075e259c4cb816b07c31fbc6aa43af983a0e2c111827f26ca39cc05892c5277e25b21b6cc1d04460ecc1b2897b137a26b21b2c223041625cc4f9899c862730741d88312862b1f840f288e30aee16f2189c3e103f630741c58223062a255c4af89510b5e1a6c3f794c32772227444a85631176513c234842106ca258c2b9856712b225740bb8f610ab6253c25f8313077d0d9660e8223075e48944a7894b298a257218acc1d04460c5418b8365143e28141d789c9134609fcb4e8e73084221b49128889299228521b2c223019e30741c587ef06ca50844ce4365844630741c587ef27ee530c44e88bb27721124a274317983a0e2c11189d513c60ebc4e0899704fe5a74739842110da489444493eb13b50c5618a89f1062e26d4104820d142627641b2853106ae278218bcc1d07160c6a18acc1d0716088c1e1831513ba28143f185af0d364fdcbb0889d112a225c41688bb258a244c46a944f1ce65e5c039898d06da27245d18f6113461d8450a82a711d652842a0831686db081c10483bf0e42287432e8274862b30741c58315063715dc9dc431583ca30741c5822313aa0c544e08f61132e276ca16944111ba2384962882b1ce60a9c18d431584461a6c50787e103ca16a406783c3041a0824105896113c224a44c182272f2e41a4838836d06292586111869b141e1f842d483c30e4223c443992d7132d24a63f081e50efe197449494250b7924a6103820911c220acb1592fe87c307ec4948979183a0f841d889de87c3286c60e838b07c124a64b081fb1436281c60e838b1252288450b89df07c30f849dc4a17983a088c1d489a7139626f605893a4925352d405889a683f759140fd8929144225844bc81dd044630741c589bd142e3d844e5876502d6269c058941f2c6a50ca4dec96112f2088c0678c1d071605b43b1856f137a277c3f19613134d26f660e838b04460e944d389cb0162507c95d888c925307ec4b0964512f207745038c1d0446269c0589433104e4b14739827f075a272a0fdd64503f6005c2f1923d004a03042f880250866081c105890d18ce26749d08423134107eeb2281fb123b307410385e3004a17c4105801701820ee47b08437247a243463389bd134107ee0fd94fd12525d9caa7891cac8b081c10597b7121a59144a5899d132e459c9e089aca2cf088c60e838b0fc64fdcbb0889d112e22ec4899451289e268422584491ec2459c4ca564587623072b17d3cd129d50461119433282220b44e7890b2549588e919815ea9af01b4a6b561f81664aeab09c0b127e95846a3081a6ac1b0e9497055f3814e19ec14b446781a2078c05a9421084603f43d88467104d57960f493010349578e34a868d2dc156e6073802aab3f0edc0bb859126c556161cc93b8aab707a40e481a5017a02fc91955518b1e05dc9b149378fc61a3c1cd8936a71b05b49c696152c2d000600080090275553e2f585e30cc954fe3b787a4aa6b161c2e481c129594ad62bb92b4aa3318b410486110e9e49a4bd086790bf1193e31682670cc5193632785cf0c994c8e018807a8c5f18bcbb8401980324c8aa4dc0192935175e00c85d6985700646154c35803230d22bec0190af92e0e00c8b828ee700643b9551180325fb2530c01914c105fe00c817e94d70064535550580325daa964c0192591518600c9460a9ff0064b3a54f780325a9aa7ac0192f2953c600c97b8a9db0064b8754dd80325c72a58c0192e3d52a600c96d8a94b0064b784173803205caa0ac01928294cee00c933aa61f00649875499803253d2a4ac01929fd524600c9504a9170064a7b531180324c42a44c01929214d3e00c934ea5bb006496e52b780324ada96cc01925b147b600c91ec82a700640a95233803248ca91ac019246900ae00c802a8bf300642fc43199132225443e8887063114fe92d853f2eaa5ea2a38c6eb0a96135264ecc9d040e51c41048fa6993b51d4111820d2912089c64e803d049643449539136993b08341039029202e327481654898446083410382090416402483f907120d2420c01e86d7024256443a09013121e09fcadc5475840e0824a148ae2a8e33e441258fc2a0271b5ca9a49fb876626b24f6c36f132527ae4fd89f10a6227aa4a0cc1d0716088c13f89b312820eac7b083a512d226e44f689b49e2b0a841568f0892873bdc1539006928330744d983ad137d24f649e89411b2a250a5d8d06f053e3c524f6c1df0ade36541538dee938f081c10590128dbb27b436e8485183a178c2f894710ff2271c0d1953124ca47045d849c7a8e20d8c0f58dbb0dba)))) (q (q (ReplayFast.packedGroup 6 0x64479282b1007a2034942430b83f60c5c4b18c1d12960edc05c8946828315bc1af81fb183a0c5c4b183b7128e3f444a7816b0766252c3ef822304fe25440ef83c3041a08241058141129a0c2c8358d5121620c340de430b84460f0c104820b076a06f4188830b20d90ed6104820b1a820c246a9414183f6307418b8963076e251c7e8894f02d60ecc4a587df12a2077c11183c3041a0824509832f12b605042d681bc83f7307441483b703f625ba198c27f019e21c444e882e83f715bc18b8c1d10520ecc7e883b7004a005c060883d1076088c067838b0bea178c2f885eb10da26540b581fb10e2223444e9761079e1ebc3d887e906e20af44d583090662264a0fdcfd1132a05ac60e83b3076e20ec0fd83e1076a269a1f0cc1d071617d42f185f10bd622241f089a491131fcc24d80b3107e30741c581950ac61712436c56f062e307441483b31fa20edc0128017018220f441d81fb10da222c444889c911730741c5976129864f1c3f489c913963da44e648898446033c416922900e60d7cb41486d8162307441483b7004a005c0608223041627ba41ec83b0446033c1e1820d0412082c334901512da2704058827f0fbe32b478d8f09037a0c440a08d7f136920ee0f181dd12d920a618b8828905f0aec3d8979a90534d4c4d647df844609fc60e838b10e222343c0c2bb0f6e507a334cc1d13f6265a1d3ca0b18390c5e4a9856f0fbe1dfcbdb866910521e041d38497062d1e0660e85e3004a17c400b923d166a10d47b0942b077119a60fd866910024992334cc1d04460e9c334849707621e023efc48503f60c4c3ef849b2f6e5014414cc1d071617d410385e30be217ac105890d134a0c6c4cb47df8fbe0e9a3f5c0b30fc64fda3efcc1d0fbe1e041d8831784461a5c60e838b26a60c5c4cb4781983a0ed41d287808fbf19a411147818446259c9e6896a876b4d4c4cb83b512cd15ce05894b28adf25f41118c1d041a081c104820b06de25fc2b789650756260413f8fad201e41a484e812106125d7484f860d05ee42ba2b7c36f12fe15cc4c8897d12923074111820d004a08241058017030a02c4060856f074a0d6c4c0827f1e363c241848f1c8ae725f44a48223183a009410580171fa20edc4c080c113e625922b7c1850efe30744c183b91b2a3d844c5455b84462524113894c88d3117c880440583ea518a18dc49506350ed63f68c1d0716088c24b80b327ed0ebe3958758870308341048380875312b424043a7a6a6269a1b2c1e9206e4f3a18ac07302c508d62b7938c83f70c5411a81fb12a6122c5034315862a088c4a980cf03f630740128017074e3f441db80c106ca25cc4ea89c5133a0774058827f298200942f8820b086610f478f43a7862a254c0fd8c1d074e0eac1d4822312a607ec242836513aa27144ce8391112a221ca648a032856125450243a9891628221d3c91d062b254c60e8025002e0ec41d280c1062a0d964a9848b03f50c561b289c4846b4e240fdcc1d0716088c0fd8697046a0c4c06783a7062a5d94a8f845f23390e9e0f280cf0fd622f445b882f11ba240c07e85bd08be548218ac31303f60c541d493b5046a088c3f583a712165484223844b25c50ea660e8223141227541da83a9133a25cc62b89c4874f079411180cf183a20b407e83a7141227541da899d016225ca1d3c1e5019e20b407e87eb11c616f422493b486db12fc292431583f608d43f585a904461a5c60e838b07860db44ab8315233a530c0f396e10ae6159c3c0889d112a25644ae88eb11761c7423484050a320d244ad43158446254418a89472862238448392a512950db611a81e503f6088c34b92b4862f1a24bb24235846a0c5c1899353133a26b48b38996846b08d460e83b1040e00941058017018224344b3431784460c4c0fd8235183a0e2c18b83b5075225dc4b3896b27da5a2c4ba431784460c4c06781fb0d2e30741c5820704160c5c4ea97652a3e4f9c4ce431784460c4c06781fb046a1a5c60e838b062e0db44b643178efe088c06781fb0d2e30741c5831706db1fb4bb2951f2ec2227445d844b27690c5660e8223074e58bc4a54313a6a6252a11ac1fb046a0c4c4ab895f129e252c0b58223183a0e2c9e6827f12c639cc43692c5111222541b98f870ed22544b45895c862708d40fd81dd06260c540589410862b0c4c0fd82230cd226b2189c1fb046a0c4c0ee8223019e02cc07e8827258a4bbc18a899704fe270218ac3b318390c4e11180cf183a0e2c1b64235844607ec11a8313019e30741c58315135a0ea44cb836d8166547a18ac1fb046a0c4c0ee82231ec202c4a198827116e3f44504945114310c4e0c28c1d0716088c10380250416005c4b183a90182252c4a8972f27e508d67b081fb046a088c33481fa846b1f7c60e838b044625744a587630ade1a2c48292a483f7088c18a80cf046a0c4c0fd8c1d07160ebc2ad836d12ce25b43f7942086db079460e838b04460db428d80b1286620ac470889b2862530c4f189c10ee25a421b6cc1d071615a41b693b9132d156e60e838b140a268c4e489dd1ec2119c50a43af862a08d418981fb183a088c1d789a3139225dc0588f6107520774a198a15143e20a40b68c930a8320ecbcf43af804a0c4c00b80c1062a08d460e838b040e082c0f283af12ce25ac7b083a912ea25ecb979440875f) (q (ReplayFast.packedGroup 6 0x1f7c936850f095e0c2c6778339101a16dc2da8e5b1b8619a46ee831118c207540e385b32a4e0d6c5f78c0d180a2f3c18c86fd0c0a376218cc7ef02420a042d3890f122a046497d82d9000a05bc1c7876906322282406c7c50b621f4cb298c128be31f7c3e285b10b6a1f4c2f88759152d1f7e0ea81c702c20a046c0900524f6373417c8d1d19de048c731803d248a20d442787df24f649b46778e6305f234741408d81200a37340919245106222fc2db95d31b86367c1768d968fbf361c7f88c8c87230e44b8547cda00a379a3d8c2811b025bcc70690051d2238543408d9c8cc3177c33046f38b6a16cc67346699cc6343c73184f319dd15be019944685a71cec2da85b31b2215bc36b86d505a517c62d885b506c62a5a171c2e31ad90926019824919fd17a636b83092526493c678459f9ad217e20e7c2811b021f343e285b1038e073c2d9859e8adf359c9898d908ab72054a0943f3a0ba0fca2a3c5072a5d146e0198057049201ea232c62d0cc5118e6a58dbc856f0dac15b443b9fea30321ffc03f12350fce28b92a287c31834ae043b58a62301a1c8c6d50dae0e4469743a78b6a16cc6d28e5d1c450e467488d1685a70b4c6ae421184222aba1a5c3410de506c60d88c20866300f473a43198a2e118c28c846511a6151a169ce5d1af50b460218cbf01150ac600d808a85030ac42d985b7050210ba158c2b10b6216dc25182d285630ac42db85b305a210bc6b942b18b6e16cc168842f088e11042a982b126fe376218bd7e711f50c4e0088cbe8183016406043118daa1b5c185cdcd1d22365a168c7c505020ac4168830b1c0a11046ec430b88b2111c6e342d385a6114c2238df885a7381421d8e1285a317742f885ed26fe2982158c2b119aa112470242b188be111c66142818bba16cc2db92cd08620ffc1408dd908be32ea140c45908b6335211fc08902c508a62bb91c8842f1ab42db83cb1a35084e069875884235aec54c41fd89125dca0fdc0a302b65d3a0d8c48f092230fa0c8d37d2c8608fa0a0c2fb042d03562bb88a081a71c3c38185f88183145c09185371192202445f95a0816f1b5c30287850cde1bfc487885d023234e2012c2e705d238b200fc0d5016e0c4c60e8207004a082410580170282007c06983a5076225ac06085e906b6521c785824707e5007e05b8245003e081c104820b002e41a4807824901163a32069c141062602d40a081fd04460a0406a80d3032207ec0d8821083fb02dc111820d041207f48384211828202dc11182091f4e07f6113836f128107ee0a080d5016e307410380250412082c00b81fb0756030477d8f0b1e7a091c17b83f283f7088c10489c106de26cc44f82272852420a0d8c121016e088c60e8207004a07f410480170dae0b6443c887b25f606c406081a3030a04d4002821109fa409a0d8cefb1e16084c11488448323307449f89451ec20eac49e414181aa0c4c0698c1d135a265428d83ab074a259c4cb80b31b2903561058223016e0c4c06a8025002e061406089f3183a034c1b483b904120504113835b18de41cc19f89a88283082c111831301aa009400b8185018227cc4f640d5816e088c1038209041603540a0827f20d2403c1138247213e0dbc1ad89b482830e9c4b340d5816e0c4c0a08223019e078c0c880ab01ee20ac416889b06620e4406a41418446081c10580730282089c12481b08283088c10682070412082c83490712012318c13f9429028227b20c8c0b7044608341038209041606448349071201209fc4f68fa7113e0b44a1491152105064605b8223040e082c11381910363403c13f89ec832302dc11182270626078c0698c1d0716091c1e78895110e30741b483cd07720e2c111820704160dbc4f689bf04fe5cbca6481b11372158c9054141a1063e9c168911481a7034c05b8c1d044608241058fd1076e259c4b5827f20d2089c1b7896881a702dc60e838b040e00941048017030a0ecc7e880c11cf2034c0b59015129e26542f48141290e3c2c415824713f9034e05b8245044608241058fd101a6252c4a7827f20d20dbc2ad40d38efe30741d98fd101a620b40128185002e030405b8223040e082406780b31df64fa478541418446033c0128185002e030405b8207041226542f494872452092478540d3804a061400b80c1016e30741c58223040e082444e80d3019e0354a4380b10fbe3c2c4e08247079d035660e838b0cd20f3c19d89ec81a722744468c1d0716088c4a5895101a6253a05bcc1d0716088c18b81fb12c60ecc7e883b712a2253c4a3894b03be05ac05b888d113a034e9d4941e816f07ec18b89631fa2253c41f80d3016e0b441b7894c81a707ec18b89631296088c7e8894f04fe0834105909c816f07f40fd831712c630744a583b7128e082c103820d071624ec012801701820ecc4a881df04463f444a7827f02d6050406a80d30562064405b881110f2215c403884904120b4c185928d0ba20b5c85b830920dd0c2e0fd831712c6252c1118fd1129e09fc9e442d3840e082410582ad200e271c18489f9045d064677c8f1b032200f409088071e462124b8342b18446050406980d5037607ec60e831712c60ecc4a583b7128e3f444a7816b04fe25440ef8025002e030449d856f0716081c0fe820b06720bdc1a583cf129a225c18c886705a20b4c1858ef9032a) (ReplayFast.packedGroup 6 0x7c408a499780865722172d067013617941728292932b23b437949938cba1fe49858ac10872090a4c6c75f018926062d380c885cb3074015824302f20b948f8497f80225c8c1214071879207ac05f80bd021604140a9807112f751840ed497992f23c142fe8f0292f3180c3048f8892ef48cc94049759486296c19e8a4892e758dc51a496fae0a448a4b6c17f0ab925aea2f893c92d3408c79982a921d9259e0e281d70229258ebc18d3d0ccd15663b9855892c31f043e886c892bf048c71c495d824243324adc60d2b592566a7190e292af2f2c19e8b9492a748d42924535afb614d24a8c8cd0a69253e24383b8929b4ae47cd86290cc910de33b843692970dfc14c4949844e1f8c19d975707ad096e19d822704b5251eb688a48928b0c2495341838ede060a4a0c3c71ed608b249fcefd208a062c7ca4133822a56240999490927b2d245a08531168924ee2bd8567154d24a60be8179005514862909478923b1414ab9491b82ee30aa485c6c726fe557c0894905893e499247dc1c3271523b61e4814b03b523ae71696c891c70f2c0a681e924960574043946091bb07c406e81da90b71c44c12830528d21d6a12dc25b10b64aca46ad8092e29234e57e8a2d15f660248b648bd869a4cc2445c28b02fa50bc92a454d8c2619922a5c51d0a96153444548bba8fa057a445c22d038e489a444d367059921ee035806703b521b612b886290cf016412c93228f6717fc3d947c58c1e4db2353c0450ded13e6305937a89c713fc47292f92af50c661e583c906320a6a270c6a709c23ff427c8fde89c313842718fe48d4f3fe47ff4327821e041c0a58357266a076c99d87c5064e5254051818283ef1a8c1e281f71a7a0374353877709911a9e9dd8d3d25c21a8c40083c506ee028c353829926ea1d34bd848578146076a422c3610eb520f6ae8883b8d1a5802417d02d105344dc12b8eac8dc31f4431993bd08351b7e38d88290dbe1b8435f86c1045920a6ba8871a902b141c9c841c7838e535a408c1c72a3118be0e3862e83f7071c0fd47db838e47323ebc1c724811a9e0e386a6864f071c19347d3838e31a23e6c1c71c491aae0e386aa8f8b071c55d47b1838e5b923c6c1c72f551dde0e395f68ebf071cb5246e7838e1b9a3a9c1c72f411bce0e392108dd3071c9cf46d3838e5f0a334c1c7289116de0e3947a8b6b071cab545b3838e1d7a2d8c1c70dd1169e0e394d08257071c0954553838e513228cc1c726a9118e0e392488873071c99943a7838e4ab21c8c1c70ea50b8e0e392d885a7071c9344281838e4aba116c1c70fb5076e0e381da83b3071c37395d883ab53d43ac41cf838e535c20d41c783aa073c0e3844f087238120eac1cf038e11442278fd719a9071e0e783f50502360417188110a2e08b41c88d7b200a19a40ec803f05a6073c1fa82811b024014334926d03aa16d40e385b302c209bc73484d502362cac303860b1c7507660e783f5050236046bd90050cd21ddc93687d703b216c42da8ca31a1e1bcc01d86d726261cec298874519d20d34137922b172a2bdc66e822705962de21c8c2e31022145c70681cf050236048028e911c2a36743408cf8845b361c1c8822d19c60e9c67181cf1b0e18043d843a7a4da0a046c085b50b66042c3c680c718d659ea116c391045a073c6c3860105c6204428b83f524da3834697810b0082031c0c28ce31cc6246a1c8cce3039e0b8c4088517045a154c2318d872b52229c48087cd074e34fc3a08390874f073cad488ab10a649e46c881cf05c656a445389011022145cac883a688c7361c1408d81200a32344148d2e845b361c17188110a32145c0e783f5050236046718e632b5222ac45288391016118c8028c8d05f208b46d94463839e0fd46718e63007e361c3e287d30eaa118c7138e912b4636a2231c1cf07ea398c01f86010b62169c2d985b70e825c2c23186d30d9e20542878c65184a310461d88ed123520560e783f51cc616d42d992728f9b0a046c08cc9200a3a4466c959119691e360e783f51cc600fc30082811b0216c42d985a1030a246a171c1cf24da0b8c6c386011a8a20544178de10f9a32f44148d230f1a338c358803f07ee2294405822d08c636c417c8df4905f3bd4936481585c649b477a8d871a8a154c41488151a4520a60e7824b10c520566c38d45039e180401d855307ee2294405822d1b62229c4808ce305f237d4ac882eb1b351dde3bb926c8f9b073c1fa82811b0219a426d87cc902316c42da8c01038e07540b08339050216d41ad91c9178d2036031826727c11f7e11396808aa7073c1fa8e6319c50c2ead882e6839f0c2c2a9926d1dea1f7caaf8d87101a38546f08e13039e3834006c5ff0019073e18587df050236042d885b30a023c1c2cd859d076e073a406c30b24da557c3e287df0fa61d543eb85530d86361c2d885b7101a1acc71d8741297630ba406c30b24da557c3e287df0fa61d543eb85530d86361c77a85b10b6e30c43a08df51c7610f47048edd1cd6145c7134553a4da16c42db955f0aa6128a05dc189055202ea2f8c5e70bbe198a185c7df1bba0c2c3a28dad069a1f7c6ee830b0e8a36b493687411b0e09bc2f8850f0b6616d439d8e6909aa005400e808b0b622bdc333922b1a924d6c1888319972a089c5bc43118a622dd41138b90861707540e381610be2))) (q (ReplayFast.packedGroup 6 0x22474d803500ae19220aac0ed048a281c0448e9a80f3036c1198ec1093e03b412286590ca609ac130826d0d7e1b0403c841b2d46105c0aa93ff04034cc4a6c4079a1ce43d43038e9b006a41d402b820107ca35848748a130c4a242403c822d10361a1c404923b108e4a8ca0986cf137108ce04482330cba0cb2119c243011209d44d680db183a03b435882450d8e45d4b7c8105021a5ed404d970d0d8a09c41409267009617740649067270a08cc2d3921d025200aa140c281205239ec80f8a0720390a061558eab226a0c5c8864271a03643cc74d90e90c0600cc47c4243848609949ad89ad0112036c9708c1d2df259b4af9954b04e251fcb3f86c913e61fcc14081eb934e0b840f580bf2922169a140d0ed21ea10f48754271848609949ad80db2df257cc75b89ad20ce19e42f6966d07da552c04d95590ca604349bf86c113560a0450983530d824b8460e8739142e02fc4d387a90f4a0bb48f881c90302167428185248487022413d865904e226b406d92e12df2026cb8682430d921fcc66c86f3046e08c417280bf134d1bce66c96f901365c3436487f325c2269ca3f8225053607acae586f299b343b487a9267089e439a121c089135a0434b918089135a09ec9bf8271093e036cb7c925b1426194c32c822505360414360810d01365c349708c1d060a0bf43a985f90cf208b439c8243259202fc00e8a1705cd090ea6c82432df5284e87a90eb0886439a4d6c0db12fd0aa66a7829d1a250a8ea65937905520a8c807497f994a406c79582ad21e90cb61b0827a81b70cb44d680db12fe0124af782070d8e1f64b5c8cbd029248cc05e893119b125fe6b480db81125ad4044897f26e6036c4d68a1303e259fc3af947f0ca60cb49dd89050f820d7c68d497f8ca602240f889ad065a4eec082835f12fd33666738cd8921748d465e4905921624146a4c6c90d3a47047b749d38fe6274a52fc6010bfa44024d6c32d121a0bd4a0642a7a13e438c1538f28865b0d7c196935b135a058c1338e7e935b0cb406e93fe865b297c4ca835f2a960dd483385e52ab207c4044832d2a1609e49fc89ac865b026c105832d009249f2196d54b07560eb41bb90670bba1794aac81f1011209c46a487c1065933fe5d98b7d181a591c5f74cbf8c125bb255fcabf23c10cb663b820b2cda552c1bb86c919fe043465e832d197d361e0e88fda9b030d7c1804d7f83a6071404982f51af751a40ae4d7383a21b341654d17af6239a4b248d171adb028caf34d6985ea35726b3d4a724c13576a3481629aab17b49c24d5380460a4a6a8c7730ac214741164d4b8cfa17e26a4cc8106be35163798270985730ac1dc4d4181460a6269fc4c30a4934be08883912e4d348e17a94692e4d0b8e328894105c60ee252fc8012a0d1dd61c4877514bd347604e84828de718b4379499586be50324bfc271044a25fc14d95ef1329346eb4182710de625fca454b6b867a2daa373c7530dce143a68bd24b0e71343e16d83b8986b1f443e187588ef31dd43bc8c3499ff0f1c1168c0585023012121d5110e6e090c14693ba93c348cc4f04a9b820604240219495017a2a6a4c9c27300c609cc40987d5132533e63fc870f0e06298266ec67919b933c6021809d0afa48d4095852699df1decb014ce98fe61b12673c2ef071205f40bc94a499c71d7c0644cdd86f20a52498c7f3126104460e281d7022133661dc95931a7933560e3841c999321ec11d4cbfa7f60ddc65f4cc383d6069a65fc4390de52e463cc8b90997731dc0e18cba997b043408281da997759242f286f2996b180cbae4ca38386494a649c3cb058e49540338c60991b019c12049dd803627724ebc03f13ad32061dc83752ca931a606995d698cb0acc11183cb045a0b2c39886350481318e99b810f065a076a630c439048130fe2998bc498630c9411644fb89f61382617c4e109fe4762615c2e9071130163ba85f893bb00444ee4a639e9a1ccc2fc4a5f8ef217e2246ca5f091a298a5d1c0492b912e56095932697231e7c1164abb86ee065c1dc47358c5e106a398c7350e6217e255bc2b304460f2c1458377153748cc0ed4a438ee628d60bf855e944317b41734a1f8cee08b250ec7390459285683385dd259d1bb630a8c1d26a24d643168a1d10221fe439686d3142a0bfc4a086790ee61bb43be4a1da6a20d3c9ac4a1b879648cc46e4a19a9fe1ea250bc6c1020a043411680c90e7248d42d34a15983a47b44f1452180da1482509c1c503ae045a075c09f01d5283e0f481a48fb31f1c3ec86c494173a1c09e4a09a46a5422503c0350c0223e2502c0b9016a288a501c0b1153127f6afc951a8f671d0c3d949fba4b62cd24f9c09b23e20a4a4f7c1cb038606924f6cc1d0fe652c436249e38e161fc43d249e182f2076a2cfcc1d0442167a4efc24128c2054c0ed49dd803a54124edd7b1053127660e581c30351269e4ea89a7153127561cd8399155d273e0cf819903b5272e4e5839b07322ada4e6d2330b4d272e5ed839f1535272652489c7892a2f2a4e2c1e92495270606e8109266e54140bc88ec937f53d417143178c060c5c64049bd809603124dcc3070a2a1ce24d5ce4d1356073a4dac04b2b9126ce3a985f8935b090c37989ab82ea53624d4c26327c5269e1cf8bd0934b056c0ac875e9347056c0ac81da9343015c3118648933b) (q (ReplayFast.packedGroup 6 0x4b4434386f3089e106a379c68700e2044c968802d09811a1e03881132f62419c9c2935b005a037404d86a30c5a1a1c9b946dd822601c4968837b005a010caa78a9b019202747b7468780862702338d23302c10d4633c829485c7016402b9090840319e41164113805a044cb3e9469121a25fc10087f92f3a1b240f88670840300b40899469121a259cb3e958900e22374bd89649133900b6016820105c60d3c9e142e3805a080439683c900e21afc1a886870de64b44b7c82e3017a02fc0cb8cbd02a61b744c246f3921a036ca348ba70b6d1a1e100802d0ff21afc36986570ca20f2410586790bf216c499a467da1ae406415590e284030804016810b30490b8e32b87f928160b8a2f0c4230fbd08062f082010d0e0bd417580db0cfa00b43fc80712b8e5ae49ba8385052d1a1e2f08201040e00b400cc7f90032542c36287570d3a034a33ec02d0ff201c435395d70d8908062f082010bc201c49ac935b28d21afc103802d052e3dac69745e1921a082c01687f900e200644bf85e10d0e19f4362869d2c7d1a1ea5197af19b919f635f8d2f0059178601687f90416006403893370bc21b1434e8c688c931c44ab945e1a6b6043c08386bf0bc118966578d89055a344a2f0ccdd099255b414a80230bda0d8c0b082e703a60b4c18044c9878e0dd4169839106010e368dd91ab1fb21a048a3437f8bb631f2196d53f0b490a5e14a82930bba004c06541eb8792055c39b81db06fe08b2086d7b5293901e61da8c14805b01e401681eb021a0cb49298296865b20042f092e0852f13249dd8071005a07ac96785db047a0a5c498810d00f21284242838d02be01c401681eb0092132414b96b92b8a01e4250814d15ee0cb48798e9b04a241d21c6c38b05ea261cb9c838c8bc30bd4aee44c9852e1f64016820700e213249678049021a041404d8a150bb6177414c80c926ea4d6c0ba921313bd16de17782f50665132603c8ba72b8e0a5c3ec96b9005a13240f888dd0fa656d4950459f9e52438c15790d689932e9c17a92a0852f00b403886152f624b54968935100264d6c14b82019a46036e66890a1262d00b60f58079094201c410089310fb200b48fe810d24a64824b7c8105090a036ca6c82c9270e0e3220dd6ff22010e364c38aed1602035457d40db820a043405e80bf032e32f492589eb246500b610080db03d608043ec893100f21284038838d020a043455d88ed00590e361c6810d02bd0e3604d820b029a48cc05f89a715ee0c5e80d90f304ae3a6a016c09b041604140868abb197a492c919802d009602fc1dc898715ee0da41ba94f905ee4fc44178317071a095c7c8871f202d0e3687f90d10d023f0a18bce7b1d3a397c3e28e96840307ac03c84a100e21b0435f820123fa0c5c1bdcd4f1b120a846894317a60e5be4734937f020a043465e88ed2496051c4c385e105ee08cc1168a97054f144ca38850e846718a439c420180e25ec4082810d2ab2419c9c2935b26a21844100830506060dec3bb42019ada0dd43bb830083d701e4b9240dbac1a07aa03cc4a1093e01c40858107021e01e48ff9469008a24c43ec80cb0bba036c0fb820110024b8417a92bc8403081c100817982f205f4a4c4201821633440e48107292a4cec1dc85a1262e43d422f90f083ef028c14c829702f21a8ca8240db8fb2076c0ac95b123fa261c1538f2924b6487a03cc10b12fe243403c83c706f20ddc06d950b07560e941d6810f020e076c03881591902261c4ac40db821e041c03886c10d7e16d41168c6326b656c468b4079821624340388107021e25fc03c81eb0fb2082c49883b901b652540ed41eb80e207dcb4684c881b7056406d895882235ebc14a40dbab62261a03cd7b11ada0a541e597a71bd6076a038c0db00f208cc10392e1022201c4044967f28fe5aac4e9827103d60e12088c23300e2044c13686c680e3036c970823300f201c408880490cba1fe4b5c86c526ea59b4ae2832c822308cc06d807900e219743fc820719a21b1400c93750cea5a84b46817d0b3d01c606d8233011201c4088804904025ae460e849f2f7e041408683172b8a01e4970832d93da09c218bc09b2a9628244c04201811201c40888233093e09ac726806d0401044624f97b52f7e01e411980db174e571c0888cd1062e5ae413c95b5052a0a4c2f2968e862f127c03c8cd124b65ed4bdf82331d82128406d8c1d0cb2194c35f86c11c9a5a8c20b801b0b6e3544ab682970cf205043d285a11eb901c6119807901b64b8460e899500920414086807113da269c05e89cd04e309c45e8839517490a063f987a484e30e6c1c68bb480e3036c35f86c104662654329826b04c2012432c827100f20b9460e849f00e20a04970930f134d01c68e0809d121217b4064822d00e24b2c485873885cb353c1528d888503194c32c8c1d29fe1e9433e89b284e34d6c35f8049183a556404d90672a9617b433c8dab142d090e79c82af226901e603c8c3701b601e432e90f30466307407686b1048a127c76090e70c02090c87497b520ea09c474d8035134109c632e826922b633e44fb4243a1e61cec0768245262a281c4798e9b247609a412f90d720ea504c18491532189055630d926680f301e404481130d8e036c32c8cd880f308cc06d80ed0d62091424f8ec121ce01e4879860102aa43a4bda90750c46) (ReplayFast.packedGroup 6 0x22f60a588bc997b594400f4c818a9214042ee84350046177c2694439844a10e20d9c4eb03651aae1e586aa98fb00b4afd43bb87320eea267c12f099d31a60f4976e98c759bca454c3f983a52c2198c623066130de80e9101055a3cb25c5cf911f8a0ab47764905805a007c482434b86962e2c19f8bd8985f20049a541fb813e07ea5d8d22b1733361c9304b658a1e144c2c784d48563004c1584b61a9265334a4b89ab1ef52d7e22c911e89f7139427d91d296bb2d7479d93ad1e652d765ae90fb08ba448a5aec45708a244025a9c50109a12b965838ae515dd2d062219190825b04b40ed4b318d3a084e32887f904252bae6c4845d195d175e3fc87588427175c1094ae794f22c041ce8aec951b2a7c19f8a8c950741d412790f294ef0534a2f87d50f1929d653a8ae7073a0e3c5754a75950629d453b4b2d9f76112c77643d38fc60f4a18cc31915f52c6e61f8bce8fb302ac3ec937f012529f61be830294c717b433c82330459149e91a8526940f08441ce8931871e2ed2482d34f1a9523165768b6f044e2e2244fd4f705011ea63d48e4f0886395a3d4c45d088a3b6a365cb7d044e2e622f0d1d9185e4d5c270450b8a1604ac73044a182561f6a1f8cb49165e0cf458e423f811207deb41930e805b00b411f81f6821b04348e2410f821e041c0ed43ed94c608b2064d4f7072100b6064802d06be2b3a1bfc7f3075a1dc414087a905da1c5c46281810b3907de064802d159d054680d83f120e9032606481f102a209140fb92d12e4107de1f681f102a200b40fb84a10bc20414982837e8bc307c40a8972086ff31e4925893c83ef07c40a88998819305440f885e103ee523cb91824502a207c41bf93bb0d4603749fe92cf2aba0124064437f847a0dfc11d41f7869a0ce42f083ed048a00b47bd81f72f82542c4b540c9963603220fbc5e1048a089414d81f102a247bc016939d199208ec36595c7002257bc97081f68bc305440f89253048a05449c386c7005a12148ff935b03e247bc59e8b11163a089c3ef9081088641da24fc1f124a50fb60a88245165a0fb43288d2b274d0fb6596820900330d8c00c41f794fa2cba0a8c1f1048a020404281510fe6227c1f682092a4a242c40697a32776037447686c903ee0c9cbd843ed87da2cb444f808103e209140169513093e281a1f6c151090e2cb42f081f1005a0fb434345e1848a227c596808103e2127c2f087d10d3e24122f0c89f010209140f88b2d093e544c0ac83392a9e557c9ad81510fe6021401686c90216041c0ed933b048a553cbd889c10fe639343648485127a25ac498949d0f921844947856323fa09142f08c6723922cc253fd77f12cd24c649e896b0f92298a44fc93102a3021404081f1048a054453f889f101a5ec4bd193bb01ba07dc476489f94fe00b4122815112161b2c44f8b41293a24f25a0c24502a2242c3658081113e29fc01682410c6a25aa53fc24502a2242ca92808501021fe453f8651101a5e8c69593bb11ba1b4c33c81f694ff1fe4362489fa2ea5ed20a8c02d26b62cb40a887d10d3e1a8444f8905805a2d4a0a8c3ed165a05440f8802d0d0f458449e4151805a2cb4343824503e2020424f8a071c9a0564bd8954f1cd251a40429687127a25ac0a8949d2a225244015861103b6241453f449faa9e037c75b9321093e458c23b92650f821f1c6784687965a00b434387d10d3e1a845a08b53abe2544c49e4b41a6b600b444fcd3d2572227a343cb2d010a091401686cb0d0e1b1c571849f1682032a343c7d923fa1b2c5968085048a00b434380cb22ea2d06a85928712d51a1e3658b2d005a5a1c49e8b4102b2021404081f10bd61ccc29384c3292200ac0ed817d0d0e5254ba64b41965a00b449e91752a1657c2596cc6f1f364d6c0168363113f2c74588889f165d2c7e052843096272c7c599889f16252c8e7c8824b1f4d2c8605e80bf00552c6e2ed85dd2f5e58242d38298962b05f49254b0b871e2cb253ecb4516222c7459e92b3044e29f242dc36310b52aee3b8828094271f2c3d44a0996960e74542452d941214b45b2852f16b914b6509852d16bd28265ab8a0916a92a0609584d294ff0c0c0be82e694fb4b1c9c94a7396362ce419d8b22832351840c84a17968a2d042968b3e88730a6c21c4a138a6628262988b52940f1f54ac795d312d527cea0c80928bc32c5456b8b21169e17845b049ed96962cbc5428d951685278602189e10055277e5808afb0af629e24e9c5650af229f24e6c4d1269127060bf980093730c0ca6a82e6931332744c44133acfa04ca4d9c425043526b61dc89ab85b659524d0cb0b0ada29fa3c6c78d2f6617e20a8c1511a7d166e287859a933b422481e824b23112656127825520152606054946102fa0ee2485c6a32e952416042924b23fa1a1a47cd7451df523ce81190fb1f7a45640b3d02320f2091c86e407182ce3a72016c02d00e21b1a423ca8114e60cf453b4841976240323bbc12b0a1d1bce85f82a120b51b764d3817504e11a1e0409495032324a41dc41138bb6179c38d407180e21fe4089802d1209054e91a8153046501c6089937f00e2044c96881910de640aa20dc3b905d233ba0c8c41b0d0e4eec038862d022600b40c8441b8dba1bcc343807102264b44076841b24a2420236ec1130d0e01c496888410d0e1b72379c11300e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201283ec2c52b0d10661328464858b4e5416240e5aeda03940748418858b0b14bda85db2c1d41b62819566a0d74f941654cd7a076335a834d217092e124c52b505d8eee2d92822cd8d0d02356a81ecf2b21ce11148755031a92e3ae42535015a72a1a143d65013a03a43fc12b8e9c975b2eb4249971291d70c0c4759348a0173e9c803c1891e15222e2b28579154d0b169ca97b511165d0c1624ac39df62b0c79650059b3a43dc87990e72b7a43126d6ce5f1d3a3a5c2718eac9263408c89082571d451d269b392548423084449890051b590e0e3f2864307061d22802c369072e08427ffcbcd18320e745554ffd9ebe08ec9ce806709053fe607195b893a704a43e649a193a626827fad5e1094d280e9cd8a02926324c45e843ed8f821f243e883ec825f04bcba34f99816603ea5dfd4cd1ef63212475c8eb2ac12b96b648bbf09a516960d085a4830708f421c8771044a0a6c11e823b199210e400d801d03050e4e1c9839f1769129601684a50d8d252e051894a92af00540118f990195211e4ab8c128f1b2cfc5e28a5117fa1e345f24825951a211a1a5c34b15c9129641284a4971b2fbc19e8b8c9523542c95c4a8d951a0d0419d8a909e4b2a3c19e8aac8ae707942b94b0f8e524ee45874c419e4a2b3a5eac1f50ffe17225cfcbd5173e0cf46204ff1ab0254ea7f4c1f52e453f968f687a49bf315d454241cf838e076c0e780e300552ea63f98c3f0d9128663f98a188e631cc495c4857813e215a2a9c553175128164d38df8924f281449340a98ce602a250cc02d003e28627f0c0cf1a453f7e38b928e940711bc0ed472994062922393c7290e4d2c9e5428397164d3f6e2358f5c9a3b025c68e4201aab208049c24fd98b621d4c17f4b41850254fcb73444188823f6422c8b408883462c8cd844123253f668c3844723053f5e3af80c29fa31d4c6294cef8d4633ba7e6cbcb15930d046094a7394e62b2202ece4500ba3a927cac34711024a32512c0b9016a28927c3c7a715fd3de617d87a69ed70de4bd38cdc9ec71ffc01695fc9e9b110488c4f25945a02c453c4f23874a0a5a78fcb0127a22be2578c02d0ccd105ebda84168f1b0344a2b41b5829a0fb43c687d1036a2bc21efc1f310020f7a78ec52109053c6e0a6949d2f660902784c7a10b493c1e31584829e0b082c53a80d29df300b4a5f4ef5805a1292393c7c90e4e2412514ca2914613bc69cb93e09dd3120407393e09dbb408c751825321b93b6621a8c669d6f16d42fc4eb38c264bda20bd1c5082e54243198334990b1ab46424e91945a125457d4be3883a006c5f14e8d805a031a642c0e905992f8e0168c8508392ea6a1f85f8961f295c0588aa8850718b41414ac5806a01da54fc619259d2a567d990d921ca1a048614a758cea19e4169495182520b9a380c8a70e82254237dc7010ba21bea503c68d161d231650388c489b329d454a8ac50c8613622aac5550a19136654f8ba9072e2f8a013cee909b213c40134e878bee496262acbcf0c862f32317c62f0839159e5e88bcb0ace2f22562ca75152a190c5624b598e121c649884a119ef2284462a91d708ae3d8a5aac17f163d2cce59991c916a90cc63a08330950f04a496e49cb93962d64599839d150d2a7e5628a9e8c5f4bd431741c1839207020d0c1a10336076a73fccdf1b1a138c6ad45e1812613ee0ce819703b504b61e4949f025304a409644e18bc2138427e84fa998705dc2c78cc29cf72b3c5a48643168d39e6339842e9ceb55bc2f68eb29ce73544ae64e6b8a1e144c6db85491db1398e2d08e6088d3398c796846921f9398e731845908b63cea731d1311c77117479b4e27a4b6319a6eec90d06ea25fa633cddd18cd389686c84f51f65287e81885128ce719cc50f4909ad5224226cecd9d007e00ec7764e239cb655d435493bc9c2b092c8414e1380c658643698c609c1b404c838498f8f4e263a3c6d3cb0f1937366e695f2887f3834709843f1e75384e22b843d1e61383679991110896448a704cf2908ae438a21fc43f2231371e0208dc69c0b15e45574df994122cba6fac46b2b5656ea3aac7fb0ea937ae0e184829bbb3774a2a8f3a921324241164ddd888637726f3d327269137762258f2c99e3377487f91371f8633c48684de1a72a17dc3d64d9b8082366a6eec24f20e241dc7d38cf1210537662f285dd0cc53736a66925a9a1f0c14687830094fb19e4a518a7d0531234e24288d29b8f00e401e8ef09b873ce47e1913721a243fc0c4878519b136f63e5848718551abe357902a9b672e2c27b92229b6357cc48646618bce19826d6c39d174913a67d3907709d241ea6d5d1cf1f2113be27791c709ee44ca6d4d07d225e092c8134d919b2243fa6cbcd9721d91e9e3d390e10e8243926d2d3110595367679680371f6d366e01d8efa9b2f3ccc7de818921f6432c89284e31f79364683b824b203935a627190169aa35494031952301ba0b226a5c5130a1e161c26a49cd89ae273200cc02d003e006269ecfcd106134be3008fe907ed07060e081a492831fe44a0456f84ae15ba691c3992c25119e24584669a371224af149378ad624da68bc4e91fc129ae60e8a6a847f0d7c11f4cbb857e32ea271c03f09c533e660e955a99e313fc8f94cefaa3a526a66cc4ff2eed33462f6927e911732f495b40e181c2222a46ec3cb11b9) (ReplayFast.packedGroup 6 0x459c28947d5a756142a0eccc2b1b7a1e7c2c681d88987157c28542c98c3654c2012cec1004a462c26180892abe1d6c3ea8103010a02040f8898b2b6205840e9923301360b245718f8693171d6c1048ae3131d1f562618ec1004a462c18095310bbe176c044955f03e24814ad88161266e051c57182e71bba1e9c56d46e1a3323f4c0c58f5089b3396cadd87332611130e012816286f70dd45109638804b462c01284c302b20204042955f09b2040c08592670fae534c76085dd0bc64e1454d8b210faa54a41bd8527127913662618085010200940f88a6b05d21364261808503e2009404095310bc65844280813289b3130c04281f1004a0204aaf8159231654c476085e3292a584408787930a021f54a948625261224f2261c0252e4a02f405f81f12c46178c933441d8bfe416220dccbf205617f4814429d8cde0a721f0cc5523922182012c4d926fe0d7c26c841b07c2462c8ff81f1183a012cb11809b02be4f94983830323fe02ac0f888ed24ce0d6c0a385db0bbe34ac173802529d24e1cb7c8add14e22b346ca8ad488370bd41af81f107c2057c016978f083613649c38d2b0bb6499a20dc35b06be07c41f0815f260e543c9f284c309b236f4ac1838b029207c401692670bb6107424181170946565c20d899089b30f84b9244c383e2082cb92804b0136588a1f0cec10986557c1f08501010a05648c581f12a6217742ef84d92b2e32dc98486e10f8e1f3c3d246e183e2338c37044d986060d341ad8363183a0224040815903e200b426c898b261234343e087c90fa21cd4a2280df02f2274a26cc3c71ac213646c1498b86060d3460e808502b207c467186e10b0e5afc217843f020e043c094817905cd1b861b1897f1279130e17a808907c214042b180850102056419c81f106b6130c9848d0d0f821f243ea8735288a5874a9885dd0bc627043708485253a35b4486973289870ba41a683632abe0f8426b84c30f3e121c3cc95310bb6177c4c18a1c89870d6c26191cf05d20d6c1f0850102b2262c1dc499195e62bf478f8a789317021404081f1233a04cc0bc810e8987178ca9843e1810a05648c581f10a1a0d341f08c1d1322130ca4894991316558c58a95609323462c286896513173b041814965aac6471a1f0c02d2f1e0d341ad836323161434257808902b20ce426b82f505d20f8425f84c3131625941d68991193a26124c8c983010a5244a4c8d011321260e4c1829a9a0302240f8802d24961d7c051890d1cf640a48688fc31eea3ce489a81211c7126466a8912f204e433caa38fc092cb022411a896493175ef424e9515250e54c24b2cabf12c9260e6898d5b19be470c6c149659a02350211acc9d12ca260c4c582351321340614d8d311b4234048e18e289a830214a48808103e2064492543e185d20bd4016978f069a0d8c8c5850d02b2474c8e6877f075a475c6a089eb07c135063e387cf0f450f8604484d7005a46f41f0443b811235021f0c43b10c244dc81490d107c23f0a8ebc08915ee35460448da91a83548c99b8d5111ba17946a051d383e25ef42e49531020e1f1c2ef85e302564cec26a51cd86b647348e7c3c70771473617a802d2f1e0d341ad8363231614340ac91cd13d646f455f51cd93d60224042808115ee064446e823b1b510f861f08121122a4bec9224f619ec246f28e3c20d1cba46f60f884c724e252628cec1030ebe27828c8cb430ad62d2a5dec6971779218657b8861182110ee21d85310af22a928c5c61724ce54c4b924d1b83be346a8c4d1012272434c2718fc4a30f4404431902a9b8744d46e190f2a307103c58f924a9c7744c471d90fc889b1134880517ba7b2036a6dfc5df16c9364e713890c99d736fc6c9868119d53b9677384591dc945d676a8ecf0896392a7cfcf9f21f5149e01184c30a4d45b6063819f13190aa61548d6087a70e6c1e94d699ad240747db946f218d35a64318d69205932369cb8c8d058d459e287858d19a22af426a4d6990c635a47c843e587ca0f9c8de4f9f89ea3ef26d2ccd1060132ee890902304aa4372644c7d124a931de26d8f9e987b078c9e280f6857f361c9cb40eb857e03aa5b1c821001201ea15bc5650aee30f2060c4df01810a7614e82b696a356046444b4f997a369205bc2a5016d2a0e0fa917a94cb072c65d4a638cea2d8a508c563142127d600f802d13e9260600d89808ddb31dc37649e1878e27824c9c65d13250c9e1938f9a947319d453146df8c221b7a504c4f51655275654190d690332754504448d81a220620d8ca6503621232248cb512c5228e42488b4e836312640d84bb797022edc62393cd188522261188888987306a40b8817709a92ace61c8ab2946f02cc51b49b9a70226e28b1c58d09a9456663580c728ba0b9a81dd03b2be52d8e161964894772d8c249849514752d8e51c849716c5454e11891c4a2334d9c88ad31124a944469b486fa94830d0419f8a4090b3077424b80b326591aa642c847d0d52107285fc6ef026242fa875d29522393ff60318f828f5b3dec3d68ffca17f3fe4a0a885886633ef4892902322420cc483c50b783ea543a858d2431e714286879874121ed427ea3a8984a13b1a5cbb25005a7e24012475c4d711d542460329226a11343fc7e191370d0243427bbd24b0ebe51847bb464397f2190c5fd4c89803e32242be43d987b2)) (q (ReplayFast.packedGroup 6 0x2834b1140d981b22cfa3eacba711751ea63d491748f9f4374890824f20f11e7e2fa834b21c104a624180a502524c0a3bbcb8f06762f122f0c2090bc1190e1e489871abd17f6440821a8beb190c57a45e1840e2b8c4be4557880624342ee964889873a1c5df449f804a07c499d8a8083fb351413d40d981b22f145fc8aa317ca0e640fe447594f22bcc57e8aed2e36346c56743d9a2f639ec6e14381978a2e3c19e8bfa866f306c5e8833d17350cceac5830480df0824037802a8253155c21a40d9967e1a345fc40bb967e2dcc5d58bf9279a2ff2012c0bb01b204a40448085005a009405e83d912ed009606c81f1297a04a404081f10176021453580d922c202240128161028e0ccc17d8dbf01950cce05d80d9145604a40f880bb01b2458466183650b2a00b4251812f02c2052c0a381c9004a11d43888da516c904be072901481b304a40ac80bb030a009406c80ab020604bc60e8a9b1ac6024c40f82f91cfd04be05590390bc103660948159017600940f88cc3025e56244b38115288a0364619412f805a5e3c05d812902b2041c04081f1010a29ac17a802509ae11fc174851313060682094c1f101765c9405f80bd2c4654cc0a380252a1e33e40b185f505ee2d9205dc02503e200b405d812f0792052c3af849f01020214044810302160cdc3338381040e00ac4f0812912ae0ccc17c877686670ccc64484c2866f052c1ab83370ce10e0605d849f020604bc0a581f107921d7c1a6812d810a07c4338820901120c1c0f8812d15c60e04a4c449f893e04be09780bb021600949d88f6e8bd7056404285ea87c32f4c1f091dd0c0a476a1f0c5fd0bfe477a097c16303e2266419c812f183a02ec01281f1005a12141af879f00920be496a80cb05d6588c1b1835b0a26177ca8780230ac6352c1f090888f3f07c4a87812f004a00b41ad898b140a1e6641e90f48c6b5bec9958a048bd707c46714487940e2b3a0ecc02d01da23cc57188d2827f44ac8159101027e3f12097c12f03b202ec044802503e200b40b08147054e0f662f585e3230a198c84f42a7821602042be8f6e846b042caba8e230bd615f20ecc163025f02ec097810303a23fea097c0bb015600940f8812f02b2021417a809319c504be05d812f05ea026c04c8023015600940f8950f01260d6c17b8513054e0764287412f817602ac01284d703e200b4a87835f05ea024c0af9307028e05241b1835b05ee144c28782a703b239ac097811707b23184016866704690f662df83d8846b00b49c38634825f0eb46aa942322c61f5205dc1f1025e36ec09781f1276e4ff40448085025e2e7411a802503e200b405d86a70196216c17f850f0bbe058455e9563029a0a9c6a58a8707b60c4205dc12f046a0f6c9fe8089010a08d460e812f004a07c401680ed12fe216c0b086671cf629cc9199053208e3d447e99181011a02ea1d3d0ff1e72117489a4393874e0e4c557839515250e9e5938b4a846b0e9c11a81070f3108d611a81f111da04bc24383a707c617cc04480850102009426b802d077205842e181470d561f3c3cf86670be21c446a547cf85f6032c2ef8d4a8d5707c44768ab70d551e7e11d8ae30c6b20f48c3456195c62612261c32f066618d49be4487825e121c0f893b6890f04bc0f894bd090e06bc11a8487078a0e9c0878085005a0224637812f03e2041c92589eb246657743df814726520094731898f0ac2130ca5485031e460dec1804487874e08d424383c90296043c3cc4487890e1e660978cb2890f0e9c0448085046a04bc01281f1005a041c2438711186a1d6ca9b8777230a17c4087924b2466143c23b84d52f02128a243c3a70112021411a812f004a07c401684a308ea32f446e86ab292e48cc05387ac88eb00b40448107010207c423a924b0623199c11d898721c241cc57b886106221b2a23acaeb1ac50e9e0979726846b072409781f102c106461239092826753ec871412f804a07c4b928159011204cc17c8513032204bc46e82352b2e161c1ad834d05d611d41d38d6288eb076ca2280d90862319a11ad72502b204bc46e819102660be4044802503e20d6c1a682eb046a1f1c3e78d630f4a0e9e14d83c7118a33aa11ac02d021e51145d68d96825f5c940998207004a0be42878179025e0094633419185ea04ce1ad802d2f1e0d341d381912e4a135c24382ed13065c941d38191090e0bb460e80850102056401296bf0266140c23a8f5d16aa043a099c085010200940f88133021e2d546334191805a07c4b9295970112021404081590672009426b83b92f1e0bdc1e385130a1e161c25782350322043c5ae43a7805a5e3c1a683a72e4a135c24382ed13065c941d384870e2e0bb460e808502b207c43cc810f0266281428191bd157e43c23ccc3a7183a5c9424387190e121c5c042808102b207c40e5817902fe10ec5a787d305462a142d087b8890f30740428159004a07c4181850f19a22af417389652ac652440bc924a874f00b4bc7834d2e4a056401282f70a26143c1d385a107720f1c7b043a7804a0bdc28982e906c602240ac84d703e200b424383ad0f3e1e641d389831d721f4c4868e7b211115462a88b1e87c30f8457b49c191d20b346428be0901f182c407499193223d947c484591f0926464c891db08b6480a4c8c45f08ba47524c7c4a30856398a4c5c7170606) (q (ReplayFast.packedGroup 6 0x4172044d0ef21ea43a4879800d21ed02165928b3a8103188c11740279c8e02bc75e4025865a1672010c021039a028c0c28025004e283c0559685010251f46b18093103e1a9c73f4081ab1e0082013c02103a600940f88161004e02ac17a89f2804f00840e981f102be02240b0802d05ea1894bc783631cf6360a010c0810146009c05e80bf004200b40b1897701124c92013c1f1004e52f4040c02d2f1e0082013c0270042028c0f8802d264a17c46ec86672e4a02140839495021e4f3c4768159141e48ac0be94d5076e1844069874b0e9e5a245a7822d052a4bd42a794a8804f02245d381f1109a008605180d9011200840138a9b0412081c2b0402783e2009c01094bc804f036408380210112021404080a3004a07c40168a6b004e0ec41db80dd292a23b492580e1035e31cc3538103261604fc57186690ff6285c5c58959186e13d43bb4103835e31cc4c38fcf0f3d03860f8810701460224040808514d60374a4a88ed004a1d6c4698089004a00b417788c481bb082c103890d0bc1009e012947c8043036405181590042040c54d84fb1839008601380d902b2021404080a303e229ac1b1847f05ea0ba405180210112021401281f1005a045406e88c50aae5a1a013c0d902b202240428081014600940f8810b020e043c53587d7034205dca4a891b0bc610040138d4709c22622013c0a3004a4bac9e08027133d036607080252e4a506405180bd017e07c411f86f702f25c9405180bd017e0364a47898529d9038601297252832028c05e80bf03e203840bcc85b183a588a070c0252e4a506405180bd017e036499894ed19f226240d1973681b307dc051c1f101b2074c0b0802d2f1e028c0f880d90f8e4974012802d01c201cc04481792a7a07620bcc0e101b2028c01281792a520be4a978a7e83b35c4414d83c907960f1418c86cb0a66096a0bcc0e1011203640518025005a259c055947d0126207c17c88c481b305e406c80e1005a022499280252a5607c40b08147054e05e40f8816103a2028c08a41af828e05820bcc0d9005a5e3a06cc17903e2028c070808501b20acc1118671011256c406e8e73022a0a3c145938482f30384012947d01c202240f895b12a4603640b0814d028e0744042808101460094016823503b256c4a918161029a051c0bc8297035e173454b4297939a0c0211ad5230d4e032c3ad85df172a4d240bccaf517f62e3c19f817883b34554afc8115046a07620d7c1612b620534a91898718e63f3c0bccaf516e617d48458b8e81b303840ac834d01b20acc06e88dd044605e418780a31256036607080a301b217acac440d9805a0094070808906c60d6c188834d02b20ce40f8944503b6040c0d782ed05ee18d487980d9054639ea0d7c103011200b404280730146009414b9473035e51f49f8429784b60a5c2ab93f086231a9c8ff82eb11890c3e21d9416852f22d4430425b95ea2f145b985f517ee096c5c741af95ea2f145b98aa30bea2ff45c781df1291038605192e881b3592481a87d2814707c405181d302c200b4bc780a3078a00b406c808902160384a9e864281c30f2c6c183c701c218941b18e7a81c31a9c8ff82f5052e0d8c1ec40d9ab1e028e242802503e200b406c8881010a02240858107014618eca9586670be2376499289630e76038423b8b9525aa06bc308874b0e9e193cb448731169e08b43b0830f025a243466e897e861f36746d58e2509d227fc1239707109e220c1a18345068e061c187831112fe2b4c56c8ac70b5a1fb44b8431187160bc43ea90cd0a2e43220d7c8810112028c083802d0cce4c9408580d9186a05f4406922b064e49520becc350112258c0f88085005a4c9433892d5004a17c40708b95004654ac7cd8eb906024d241738ddd025b2c4c56840e1829a127c73e40a381b207c48b088810146042c04280251cb611ac1fe8c66814703640f891611102021401283fd1102041c08580d903e20e9c070814b025a23b405280a302fa3c04b7d81af08fe40f20d7c75b0f4e24345a440e181b222040858107074e02240428b9d004a07c40b081c9028e234c63980e12bf24c2ca7e92050e161c0c0d78c1d05fa19c454382e72a460e1c31c82910bf106be0f8816103920224042802d07721aaca918ae3027f121c09f40e1804a036444080890216041c1d381f102c2051c46981c9010a2e740d7831108ea32f450d80e12e5106be1f181af2a462b8cb884475804a036444080890216041c1d381f102c2234c0e48085173a0c443558cbd14360a3c1dc894f0c3a1e743cb8c64862300b4a91831115c6127423a48d3805a1d6c18089cd0f3e0f8c54b43a78112021401281f10d4e032c2ef8b950eb6009401693490bea0e9a3b8c7710fea1e92440c0d902c51f5653d8ae1177a2c2206cc02501b251f401280d9283207c43ea40d9805a5e3c1af80d902160564440810e87b30bac1ec488186b60094016888106c6234c60e81792df625fc73d90f291a70bdc17488c5a1124fc42fa4881840e1a9c17a817905d65bec80240d9805a5e3c06c4861968a5ccc6fc8b3e820b54542678d0c81b30d6cb92810506be2184440849d18be0ce401281f1005a543c23a80d920264fc426d84f518e63efa440c02503e2543cc128a9690c300940f8802d153e4b3ca87836305d6177c5ca93490bea422242dc2f72a1e) (ReplayFast.packedGroup 6 0x248c50e8850936b01a450d82a105560084aed89b5217512e627b860902461b541ca84b9124622fc347890f13d528ae93385db28320f04aba4a21aa8209141684a1da5f621dc0024075aa82002403a4a1ba22e111c8974069a22e110c223806923aa3b0483049cf82421b5c7444069a22e110c03490fe92c716642c896c88ae315c488b4877830a031a318c1210dae21da2b8c44321fd01a688b843d00d23b0482d406d824656946824069a22e112c50d80691d8201b428084d72aca3e8474290651a6a417c085953102461b542ed83c12aea415428b84b9117e243c68295db20990f0608585011a1a0f044b88963095901b6aab947d1d0901a688b80691d823e82034c44b1436288430d857120aa559483294190a02417c36a812309ee34d403485150c6101a6025810700da01a44e794d88ae3112c50d95651442186c50e857120bd287683284f71439288622592671435287609180310a2e34f409d4a1b9d823c0a4f5c4dd27ad18c625c8da7118d15c62809418872b214401e863082df1da40b741d7983a0e520cac1d70329149e00a8526856f15c415b47338fea27aa243c0211f050f2e17c83ca83f31f4424340eb8e6607e2071c0e32f01019e03380ea942f0084ae443e587d20f9211dc2410bce08242ed91150475260600989808ddb098437644c986f213222a9cc1d0aa5284e3f98b40941b32f488c420d841a42fa505cc1d1fc9281ea928e1293e7125c2458bec93d71dbcb6340f9815603e24f0c1f52ce52706b388ba4933f1a841d84705ad7200b400f87f30f461c145304999852a0a646b988569207031c4814995a1ae43cc12a901a806700cc01e8e6c8fcf26543f387e91795265660987ef179d263e5e58499179906460c890509317135c6f34989808626161af808a93070c049269560825755dc2a485ed081e134caa6812a92fb11acadd497398061a2460349718216007c0238065020e11cc0a681f51eed259e0248615047e032a4b2c02d1465258e280950c92af027400f804316a248cc4e7495580c6022a4a7c39102c525264ee808a9257145c5f9492980865812492c9250b0615dc55449259c0a305248dc0c71e552466112829b2b02019c03589ce9207249c79948f384e610e4b6548dd835a2a12469c8e9190a5d8c4e048c5acd23c1c32f48b588b23d3244fc021018d15168138f37055a44c20b7c16f0a8921562e985d104b2325a128c25110aa35ba440c2390e6121ee39d865e90d34da4a96472583d20084392476582c61d948df486192e63fb242dc04b2c091e2e04386628ef31de43c583ab304a0d8ca3483048ef31e2c0ba83c703d2008400f875102c6535402195c92eea1de4374478b83d20d8c985977502c653543b2c021132d065604f81948e7b0124182447d88f6298c23e46b5921a04b21dfc99513390e1e30586fe8657076c1c3832b04590e56494931e83274f340c9868b0fca1a5c1ca8765077e1cf497643bf8eca1f941df8903124a1ad43a1878a899b008426984cd0416543a0ecc7c90f8210e40ec484d8daa4a0a3eccc1d0e16227a3eac02109591f1e0e8898d00864f923c6ca5117ca122c3c647ab8be624f23cfd55f02c5148e00f948887db0fb4291479d94b6294c2988a568eef274454b474f80125d7227cc4ff09f11c0e0c48a848df313c40c680048d87183401982532519191601882570c891aae1a691e68c9f0084b80464384ce18f603186398086022a11ec60304ae016411e46259b0e0b2a30ec5490d0917ae13592d0874313d41d085e1a4d600122e6c0432bea0ac448c86e88b8f21ecbd143978eca0e5c8af45a78fe61b0a2b0d66b19d1155e3e094088a9f1e6c3ca87531d6d13860f180f6847f09ac11f44d9ae6e35a2251cfcb08863f2224fc04302161ba20cad4a314c608b2078c1b701e20652249d4f12d5d121e0e88f1c88ff135c99384e086570cac4e9447788ee13d463b4477a09e137c7cb4475a92e5e9221dd01728a641c21ecc02d01890f2e3538162878b171c2e487ff094d0f0626c8d0c86ab0ec41aa84a6877b499ca988c6887633bd425143a786a60d1e1188fe3029e328c043936686871b5c0908a0a867f19bc143432d85a63f42193c86928690c66b6e895486231c5ca33430f8f86284a153c63d0df10a8e00d801301170084045428f8c56355a145c12b11cd096e2c384bf2a6a17243e4962681530d7c32e8a970ffe07d4145825b0cb200b400f86530bf219740b08163039207440e9814700c2052c043802b0e7228e4054425b8cba2a5c4e8823f0ffe07d435f825b0ea616c46c0428b8cba2a5c7b1865d152e4e440fa87ff005a007c32c8653051617e4151823f051e2e1c055809302c2052c51c42a38cb200b400f8653051617e432e8a970ffe09ac1a9828f170e1f6451c428b86be0a2c11f8304851f25fcb31428b8cba2a5c4e887ff03ea1afc3a9825b83a6213211fc26d02c508f60198d14846b296c0588aac8417005400e808a83f3104c29441f7a1a23a5c12b901683e30f041de8b8883b30c9411e417d9df6391412b8f3882f3525c3568c30827f12fc55f41178b261eaa08acf3d08ba440a087c1f901be127408b410797be48f2081cb4709262d12070caad179e30346ca8c1a81bb2f345558c0b1b2a306206cc501080502fe0e087d30382169a05ec00d2049028e28989cf246a)))) (q (q (ReplayFast.packedGroup 6 0x3d02152c20305d60be486a806d0f0a4dbc39d804d040f1854135935c81b30bac17c90d5040601b4026861504d6036431582a50f0a4dbc095c73b0cc9036617582f5040600c417c90d500da18144eb96f309fe0fdc4558839000221d408d90c50a2a0bac17c90d5040613fc036860507ee228c40483f50f0a06340c483dd0ba61b3c06c8f431e8a3d0426a9327081a161c50f846107622cd206cc5eb009901b6175804d0c2a01b4801915080db0bac17c90d50c16080c175804d04d60bd44eb92d10fa5013617582f921aa09a410182f500da121406c82a5025645f475e85ff006201348a884ff24c6228c45588a710ba20e44118901119a1d044eb887501224dbc00080770a761f4c1cb839f001617540768ba3050e42d2095cec105d60be415280d900da09a410185a71d76453c0188021025611747a3412b9b4643543c28605040e01242b8809d018606140518fa322e1028e0cf809d0a9255dc095840f0bda028a2d3c2eb218e0bac17c90d504062864152c2eb05ea431206cc2eb05ea03648a391431d82116489d40d985d60be486a80d90f0e1e148bc40d985d6080c17c90d5054a3b04b9e80d922990a968bb917d0c0a06344eb8ec1229d01b617582f921aa080c17a806d054a169c8bb845322d1169e175806d219e0bac17c90d505ea080c03682a501b244fc2299142854b45f48a3917901b31e1c27e87410df64da437c406d85d60be486a82690406282c036915122fa3af4026c04d0c3603642ff8031101e45ca036c2eb05f243543028a0b04d2080c17a806d22764514757804d0c3603643a08031036621b2036c2eb04d2282c0368ec11d6101b617582f921aa1e1417a820304d2282c50d806d054a013450e42a5a1aa453c3598741054a59ac2ab85a72682305a50ec2eb0c3603648664a1ba29244fc75a804d0c360364036916494170bac17c90d504d2080c17a8a0b089e44fc8b48a198f0a5cf2505c4f9114e233448088ab104620e427f803f22fa3af48b58741012214ec00085d3158a1264697495580924b3404e810f0185245e27b8031139d23f668c95b6854b1d041b18c1a812b0a941b58095067d21b68a095a71d8d203e3a081b28fa7451c0c48f488d3333641a180311d3912ee09184ba8d23062479945178c0a182c8d544e39b3e145c46088cb0a6d04f60c4803702421b5c1b58699027909a60ad8159004209a402280cb0bba47fc10182eb05f20b441588b5d18ce11a42198a03208a358a251cecd1d86138c75743dd901e55ea153c1891ac1080e7e282a708ba080c77642a79d823eda131c68507ba17da101c2f91f8e21b417582030c36483441484d704c5080e2f5891705f23f1c43687d305d601a425188290dae1e143028a0b1fba3ebc85e836b12aa080c47e890f054e1a42505c4431f75255642e81190dae34e248bc09d0092008406248ad80924eba131c2631f6121b617a8fb48fa70bd47da82af0fa63bb4414c02117451f4e17a8fb5054a3eb2325cec3054a3a3a05fc9ef017d00ce0198f9d00623a0a277c57915091236af987d306a25a340fc822c884f286432c854f141509062f382df0481098e05b8fac8083098c7db85dd0bb613cc7e28041122a22a4973957b0886397c6ce8459089e3eec7e08fbd2aee25f47df800d1f7101060208fc50e82098c7db84f30bf6109a020c74104c63edc27985fb1f2223fc45388a51202202c3258fa7091a01044368e5e84c73f1430b8fc70c363e4441482631f821e0c27787410bc6177422f8453088e3bb47de8fbb0096506404e91f92382323c28684c708c23ee401580512b1a491a414c24504ae092c72f8fa708a3011c4aa42639f8a098c70d94191f7e3bb4640844b1f75098e30b8fc71f8a18ec3a082631f7a1b1c3598afd108a305a131c6171f8e14047df86d50e82135c2fd86fd0c2e3f1c3a0861b1f223f142fd863b19be245c48888531016326c7768d991f7228ac31f8e5e80831bcc7c8804107ea1bc49f888ff1156214c7f58fb304c64b4c2288fb88de70084718445188a23ef431087411f22010447f8d2f114e1ac4466853b0b721f52228c0630116010c2288eec891b54b47d84427aa5a1bec7d8878505de3ed2057cf3908be02bc213847923c9109e0348f3908ae02bc22f813708f247da057cf3908ae01a43798427091a117c03484f7105204dc8f291e32dc6152428080af20a920a622b845f00d247dc8fa96e30a92140482d80afad92350c09080ae8de747ec09b91e8891b13ac091845700d2350c760905b026e4152213cff3026e3f9a201cc810a02100c00980151ce90a76304829c882310442e9928480d301a410786f32b66445c221844b0de63d9450d80690c1210f43368ef3084e11e47c54427999a333c49184f7072a21244288f7f115a4bec4678501202251f472a88750002002c08f81211e8e1344b6485150a7a109c29b929f03ca1232379d117088643fc88b843d1436559441491fb009601a410794190a023fcc8fa803d072a248c94c86f32362026c94849b5807a256caa08b6310a112e628b84b89053286c0348609136a5594a0c8fc70a02480426f882893d7094caa04829824627acaa09565105127aeab28e37009651f408584d70a023f1c900812313d6467c0ad81591fae066424f82452a8127aeaa08245048e3ff484d49b5804201a47e189b509ee) (q (ReplayFast.packedGroup 6 0x6249b3804311f10bae06582f715c50b96b79895d16550b8e0658b231f85032e02680ca808301047e142439e5a062487340cb8196525c1268045048a0084121820b19de0b92157c6c72431090e065824d008a09141218021041633ba121c0cb292e008425380cb2bd61f0c31240cb849a0b24122824d05c60134175830307b6275402280cb0bbe1d6c3d38243151207a40d7830a8487009c122804d055e0bac126804501960c0c1718243142a4fc43d3875b07b6177c01082e105b638b40e685130a1e13540a6916c84871e9c3ad824507b6275401091bf15120b6c1a1827d0696090c2cf8041049e401c546434b94e62c5c59c8a3d29722d9a1a1c0db14e64dc2171c04d05d60b8a181c2ef05c50bae12286a704990b9601084ab24321f3a157c245049a013402282af0dee0b8e6788a94855f093412282f323fa01340228021003e01cc15892330f4e1d6c4bb816114b62df455681f5019e1f9c7108c12855311a40138c6714062d72020c0411f8d0a9e013898c850f07a4535424da70e0a9c1438259049a41fa153d3871d163aa41278287809a5ce2001c36b0c121e2433783a3111e224442e884f050e000c10e42a58606013417f429ba99a57cc23e42698d42533477442519576276a115c26125ed081eb6b846d0b120ec2102c021124d0576041815c8407289451b8a8483a72f6c3448bd6839b0d2c5838ba10f762e020e2c56d11710696311825082df009c0258fd6827b182430191348257091468f938680df40bc03740f583d2549a06cc99f095902de42789011099024e30689b4811f18241244027811e357c026829b1a26009c12580b71b05009e0478d5f0126363417b8d61012636340138d1319be023c6af82ed1ab600f407a8d830436214497d860302425d7437c80d91afa559465740f5804e074c0e2955f02bd024e6898cdf0c1a13dc0498d83016e256c1ca8d792ac6356c0909540816f009caaf8c788127344c66f803d0536092c10d884f072a24046bc95912ac6356a047c33903a607140b0402785360f1c1e48d63016e009c6af808f103e32bc0498d5b2ab20c2466f8d4f00ee363417d8d6106d60b9458c40279ac6009cbbf8aea816f04ac05b81c5039a35846a795591b1232bc15780f4825704ac6c1804d03a607146bd412b84fa02dc0e281cd01260aa405580f5834a2a1406cc2a719bd030e0418087005502de6c18d7f011f358c0558aea80ef13fc2f4406d9e7603d4891404d804e023c7609100804f01b403b8203004e013401884ff0c161b6a047c203004e013403b860500da1e1448b408d914613e203bc07705f23b04881407780da080c0268031004e048417c83f500ee3b84595813b0ba2173c1f088311012046416c836b218217ac4cd8c4524b655f42308ddb23d501de3038203004e0484504406d85ea0be403691bb1d8246b43038203004e04847ea8b2a80db0bd41018027009a3b0428b868100620be409591a904d61854036862b04d21992036c0b7084201dc17a8203004e01340368ec10a2e023434080310242081417c91a107ce01647ea8343198a1e0c047871f234e05bc85c861d018502de76082f50406009c036808d0d02112c8d1407785ea080c013804d1d821a0405b806d01663b0417a8203004e01343408031024209ac43a92a710660c1c40e807d00ee08ac02897a3211d030e25d91a4811b3b0417a82eb05f20e32036c04d004e080c17a806d011a569caaa91b8811b0bd403691ab004e1a04101406d81b23b04135806d030a18140138203009a00c409082f505f204f4134820702324a4c1838ec10062048410280c315e20232134c1210e763f54434813a827b20c47ea813a81871a047aa408d8092030cac0808d013a5e8c1f282e3100d04ae02680272b4e080a06ccec1004e080c34082f50406009c02680b7ab4e46a2036c06d1d820bd4873406d8c0a275c101404d827a0bd402682691d823b0c17c820305d611742218e491d8a01249d781850945013609e8203004e09a417a82f900da3ab476086050f0a036427f8cd9016e01340c28e430092110c9d78e9281b31e1436b81211d1e192c05b836b0c62135c27e8e671ba223f47678ed30a92392c0c289550b3901b609e8ec10406009c13482f505f204ac152878500da336406c406d830a01b473842a59dca3b5a095c13d1d8209a417c812b1dae20a422e8e58825704f401382030dae18143c2812b121e13dc37f412b827a3b041348203117e20a41528e4b1baa04ac76842a588ba110c72786850c3a14f42768e50827b3b04013826904060bd417c8ee71d963b5409e8e95054a3364472878710623b8c45f88290f521a1430e853d09da3b7a09ec2f904d23b9c1018ec11daa13fc01386d705ea3b2c1b5813d2b6e395c43c811900924bec48788e5070e06141cf8631275e3b6a152c185031201b472b412b8c3a1ea206cc7850c0a009c13482031da613f434c406d809253ba026c03703120d0a013c26905d601b4026826b25a2009a036c0d900da01341758ec10bd64f7a06cc20300620bac17c90d500da1814026861504d60bd427f83f7114e233406c82a5072e18ac0958538872f13fc018860507ee228c404913d2546550c84285d32e161cec9a842a584060bac17c90d509fe00c4036860507ee228c06c8809009a09ac3c283dd0ba60a94aa1845d25a2) (ReplayFast.packedGroup 6 0x1b6e01389508657009c19546cf804e25c2365c02712ad1abe01388568d4f009c3e3454f804e153a24fc027093d0fb601383ec8b8f009c2e3432d804e0cb2145c027051505e6013817883fb009c0fe4699804e460a341c02722d9169601385a48ce7009c4e9466f804e280a334c0271fa1073e01381ce8c97009c7ec462f804e18ba0dac027036919060138f048343009c0d04631804e2e5227dc02709f5181601389088bfb009c33945eb804e39e2250c0270941032601380c88a17009c28545e1804e2e422e6c0270dcd16f60138cd48b6b009c39a45b1804e33222d3c0271389152e013854a8b3b009c4df4591804e1b7a0e3c027038d15c601387da8aab009c3e6453d804e1ec229dc0270ebd146601387528a2f009c37444ed804e4c72267c0272495128e01386688923009c2da447d804e16c2231c0270a31118601384628723009c1c842d3804e0b4a116c0270459076e01381da884f52b425f97488847019431c42c1804e0b04408440d9cd2314a1abc33d151d0b7e0228948846b08d45a441ab83562d1a109c1d12d8906ae0588aaa81eb02d451f40d398de1cb416f8f9b266a0d5c010801f0356034c3fc80f51c620bcc47d875713ee195c96a934f00221bb477840f5804e1cb41ab80d30ff206ac4d5814b1f36008400f96ef0e16204c0b18ac1042603d40318ffd0c7219cc108903c81a70b7c99a82dd1f361034211862d101a034ca34814b06ae1cb448f92811a1d0d2e1a5874881a7009c010801f0e1e034c3c58a751419108e0d5872d1356052c99a8357060e1cec54e875b05e603d410890d721e63ed44ca901b068a00f42fe440d86ae058a1f2c26702c50f8601381e90ebe0a1a0d5c35702c64cd41788f9b06ae06ac406875a83574cd417883570eb606ac7cd872d0e460acc031814b0b6e26acbc980211bb218e41588299121a4e5401084911bb218e415884ab053224cc89141ab8e5a4cd417883570bad0216716908d03562a14585808487bb43d4795845d21cd0f26b988b010aee2bea1e3cc5515d90c2e18590288747009c4a743a18f9230121cbcef917590e363888c348697009c42b86708687009c0f4897a8607184c9a842eb83ea56c2172c1f524a50b8e3ff89e0849b009c329802d003e1fcc2318426826b25fc3dc88dc821f3aac0878ea3089e115c74e94191c89043e0878eab17fa1a3c59f410f821e04d4722802114a202d459f410fa7822a8c1268ea70b120b94171810f018d0b8e5fa8be5259a0b8a172cbf51c8a02cc528810f18fa2f9420782e388463a82126c24d1c8a117c755424da8320b9474e4135826a506474e848501562fdc0108a5101f6079441588e1049a0b8c172c4591d550b8e7538591018d09365fb8bf50aca3a9c2de859d0fde4bac5e241359d46506474e844f1d55032e06580692269032e7e180cb21fe02fc1228ffd226a04dc8859029026a44bc2018479225212e44174135819643fc89a845f10b63ce2065d1352b5e02fc122845d08b23ce48978919013a1a0c7e185492de644a205fc027048a093401080cb15c6056c0c6913500d204d4ba082c31b22117422c88f91b52269494b80be8587009c023953128fa0ac437485dd0c2e10d49cd8554826b063489a80cb08ae04d447c41fb804e173205fc0cb049a0b8c0c69029017e0084b9f90ab074206140c494af11f10636065813511f206346c8845d0d5d0636065813511f206346d4845f0d5d063601380cb048a09345718343031a1d04023864f026a23e405f815b004224340fd84870dd254c41fe805f0bba4e6c161950b05ca0ec406c848285cb1ffc9558755150a02cc51e42c3894e39ec386848283f7032c09a86af11f2115cba04135804e0934021802101962b8c4d280c4817f009c065824d017e010c571802103f60312080c1890bc2040205fc0cb058640a447c82e3017e063427b8135226a0bac17242c385c6032c47c8037017e063427b87410bfe04d435782eb0586405ca9681212aa50bae0658ae3049a0d3447c82e302b60ba4377973f12fe26e438142e5ae5a4342161c24b055a38320c6c0cb205a385489b413585c6032c47c8037017e106c09a818d226e44a4ad98934831b092c841880f20f504d6814902d101e409205fc2e3017e00f418140bf804e04d417282c301960bacb9f824d15c60b8c0ad90290696063447c80bf031232945424387808e193a0c6c0cb2e7e009c126804301960914571815b00425c04374818d2a2e40720c6c2e3019613d41ff96f3031a40946d48503099d0d2e320834d0d950c0e09a80cb05d65cfc125830b027a0c0a185c2ab22690c0e06582eb2e7e0b8c126821d10a24bec45486f91b52151c17180cb1b2213d447f413581960bacb9f8ae305c6402483f803d0c060c0c10e885125f604d409082ed20e10c0e1559080826b0b8c0659009007a1be409d81351b5213d4805956520ed0b9606589b085870bac122824d05860b944ee848706050b96065824d15c60b8c6d484f1292e056c010801f0f861a8c2e48b5909560d2a161c02701962b8c1769497049a008400f830b0d460b0c4d1834316b2032c12682e31b2213d482987c30696424426782e48697032c01097412bd606c21a1c54704990c0e16580cb06065cfa185c24d13ba0b2c065824505d65cfc2438303819609341718d9109ea414c59583ff0236))) (q (ReplayFast.packedGroup 6 0x163c2c685bc8c1704dc1a4860a8a6b16b49c8947d1c36387429a8c8a86930d243e0825a8c171ccc6c585af0b5a182c616868f1699182e2d6849b12e517d62d785ab0b5a16a42fa8c491852126c625868d16b517d609b8d0c8b933b0445988b110a6230cbf2845f0a2e049467e45bd98a22ae434480b3189a00b453445978896362a2aecd8f3052362c6c797e309e613dc6768403089633d229fc5af0b5a586a29ec44b08ba371229ad5451bc914862d685a90e8214d4abc45179a4e34cc2018d2c8a170ab47d244e389e6363a266ce1908150f4e2d685a907a512362ff8d2d08ff095c4da44258c1655ec98988a50ba623d2206d57b080f4a24abc43d38e0255ea1e3c8d90b090ef61d883eb0b7e16d21c1c5af0b5a5f3a196c10b1251074ebd88e69183a314c30885970a9d072619c816283434f9424041718e8610947f54113807a5d6c10e40e783c65d7a05dc0e70176013401081e9278206840b885950b1607241ad834d06c60d7c097811305ee39bc0c293f1167e2e2c1ff8c3682270ac4026897f022626e42f68ed88227044c20691e7017e2b2c1ee41c9834202ec0ac81e900421f5c35394d4825f010c0cc8516825b1ffc36240bb83d236ec0d0817103a607a40b081c9065a283c097812d01160f8c2e180bb0296162c2ca853d01ce4f04010878d26923f3c17d838313261c921c1cd9307e10cb6097817103a60684096808b03d205840a38021003e00ac1f185c30176162c2ca853d0ac6039c9e081a30d96026c19684850b7e129c054878d0d8a5ae4afc96e91f9e57143a38cfe865b039c7b7412f83a604b40f48161028e008400f802b017604bc04d955d272e1f0caf6412f817605c40f481a102c200840a5812f0b7e129c351926124561b12097c0bb02e2162c29f812d0042007c0f481612952039c4fd412d834205c402180bb0b16004c21880e718cd02ee0f481a102e205840a5858b0b2a170c29e80e7080a02ec0438043008a162c09783e30b2a4f0463395231b620e0c09640bb834205c40e985c301ce008405d86a90d962d7205dc17103a606840f48161028e008400f802b080a052c2c585950b8614f407393c1090a16fc9b0832d025e0ef48df876501761de4a6787cb1a3a54ecaba811326921e9c5b98bd916ae311c6218a6716d20e6c84e40bb85ce1b949a480ba877b068c1d5837b13025b5c339432d82e216fc0e981a1011607a40b081470042007c01584050296162c2ca85c30a7a039c9e0812f065a09b41de85210c5e55d43ae83ab02260bfa1dec5b9107a27fc88690d309c644aa196c5bf26c2162c2ca93c103d2008400f830105fa068c1d5848d13025b5c21685190efa0cb44794383907a27fa0e9c021003e0e0a0b8c021003e05c40e983838022006c4bb41d3834207a401083c502e2074c37797bd090a17243e187bf2f9245fc07393c1003e1bb40b083650392051c99e8043093e15f401596cd0906026c29e88e92a7655d44698113269209cc3d3966319ce2eda0e9c1e91b7505c60f481a102e2072c02f8989034d05c60d081592f7a07a401083c52f9245fc07393c10dbe05c40bb81d308d64884a8a85dd0bda2f74285871b131609042fa82d113210906010801f010e020c1a141d383420564bde81e90b921f0c01083c501ce120c0e980431eb9039e0d081e9004251f4023859529a64aac37783c50f8605640e982410106039c1618482848307a40d0947d0b2a011c01086ef003e2624b0841d38042007c2398065068506860f481a103a60904b259307077a176c2de424183d200840d083c52f7a074c235917f278220f488088b52261074e0f4802103420f142e487c32a2a058ca9993e518d2051c99e84831a3a581402581d305ee39aa0e9c1a118d207a42e487c300420f149f284832f7a54ccb02804b009245fc0a393072a2a1efcbe481d30aba31cc26886311cde101ca99814902c606141af8241270e13620e9c5c90f860f142419605009612148bf93c123f217b4684847f202a0fbc05d41a1ac9660940e981a10b1616549e0802102c60ce4b3183c70a5e303452d838318350f1e6038a5317fe0e0e0f1893683a722f4c1285952782162c0d083cd0ac60e041e6802117fa29445fa878d167e078c3b1840510760f4a0d0c1a110064daa0d0c6ff0b1616540f4835f06c65ac4b258703034218ac5418666834307a42ca858b0dfe0d7c1b196b10e06592c0a681d303424c220e9c1e900420d7c105859511760d8c2c59157099a5b242f38a83078e42220d0c1e90042165437f83632d62592c2c5835f0e0601944c494d50416053445d834d06724f0438e87c10f921f44319851d2bd616d42aa897d1506121423983c703420a94378870d17b22bbc0e9838317ad1c3603489fe8e07053429285290e5e133237fc58b0b2a4f040f485c302c60584a3e81d10a7a2f145e889ff0d1e2cba377c021003e07a42ca92ab22c20d943df87c302c605840218149028e19c42be96cd1cc20f140838d1c8ddb05349404105829a07d4235846f020a076a35cc6a10ffe1b22265c02b099625b2322c68b0d710efe89a8eab1f8a44ac815864522710dc60b58370832326741df81908dd31ba4123825521310f061e0824704aa3c4a374d063049e40321e0cf03049e3bda013c02707811b9e0138998891b009c24640a3804e028a36fc0271345) (q (ReplayFast.packedGroup 6 0xfc2d685a918ea19940518537048a0144a4288d0844f058c0c7c18f1b0a06e6670800909ea00fc2d685a91d020492046cce1001213d4046418f802e01940048d77051e35c42218d8a8147005c0048d291a760a3c2218d26802f005c6b5408d8b5a16a474088fe8077157c3df87cb01c63fd200bcce1001216bc2d685a909ea14dc0dc822680133594013861724ce02341de80a31962005c01d85af0b5616b426d818f096e12d400485d1283a102a0c7c017077a028c04684db196200ec2d785ad1182230c45788a71c3e1022046c3bd0146009c6bb83ed07060db42e0828b002e33f427a808d031e38721decd7707da0e0c1b685c10b7e11ac2a883eb0779028e0138d7707da0e0c1b685c1051632c400b803b19e60f1c6f284f5014637b2145c549081e0a2a1e3c01719e613d4013818f8c220db46bb83830b7e32c42d5818f17ea4aac1e3418f86da0e0c1f680270b5a161c2c4854913ce063c5f943ed802e32c4222845d1c050db6658836d017216a45a2436d86da16a4554436d8706603c2c7801707ea32c42d4844508ba380c68585491ba62fda12dc25b0f820db21e9c55107d617042df83bd838e16d21c1c0171962117422d8e2e86db1efc21343498c221b0416984910cc90cb623580650779005e1968cb10b5e16ac2d685a9002e2ffc6008be7093a294c0598aa5024f162c0bb81ef034d005e00b8cb10692049c6e743498692005c676832d19620e0c1e380210b560f4c0598aa706da2a8a1e9c5ab14aa0db452843c78b5e16ac2c38aa717d212740598a5487070d2400b8ced0b5616b42d48c090706135c25f97dd1b950e0e2d48027002e33b46588aa903123c246dc4349802e33b465885ab0b520d2405d8c090b1e2fdc1b6c4df1b96152429e8dd68693005c6e78cb1024f117c6eb4017865a009c2d785ab0b5a16a430b8017024e158c1a4836d18122fac60089f1177205dc5c19415034e104c6f5436d802e54040f781a702ee009c30b85ab0b5a2ffc1fd891d21664aaa1a4c0170ac6540401385ab0b5a04dc1a481ef034e05dc5ff891d0a490d2609b80170ac6540401386170b5616b42d483fb18120db46004127804e11e4093418f87da12f468441279a06009c48e8382802f32c401386172a6211e41fd923d123a135c00b8349078e31c46818cfd031e3ed409382f119c9049e2d785ab024e14246798137089233d21e3c18b07075f7c70b4349804e11e430b85af0b5616b42d48aa115522a945538349082604dc2ac432d9b92009c23c8cb11c1e117c70841b98b9e06e446441258c020fda051c601271e5f42046c4072b51009e0928cb1011a012cbe9808d00960ff404680270a02028c1968d8f2fea2344429808d1aee18fc1c1813702aa349c69d84471a650e0e6c797f51196244446888530c7e1d0446688f70a4237a46f88d211fee013442a8dae865b363c04680270a02028c2908741065a023401385011aee04dc1c18c91190e111c64c4383811a35dc93385db26fe012c2d585a90c9e4a1caba88450d9e12fc62c432d9aee363c2d585a9190637a46f8810b0f06111c6ef8b510df606141e38914814735dc046937f1c6a38ac2238dff026e37b4051832d1929028e2d685a9098a0e0a013c08d26fe363c2d580270146341c70e80310975028e0468d8f2fea232445f81552fca123467e40278a1a35dc046937f1b1e028c70e8c8b0a4254c46f285db004e55d2051cd77011a4dfc6c797e5118222fc465890f01460b2408595310bf65fd46838d3702462882051cd8f0daa02349bf8c95012231c2046cd8f01460234bfd84e3011b028c1e9808d1b1e14d422c8d0287a7008405181251b1e16ac2d48cb91bae373c3c183d311ae10321e9c1251972363c6eb80a31b9e1e0c01085ab0b520f4c206c8770b090f4e46c89151b1e20246bb8dd70146373c2238dc50f0602342d785ab0b5233b41e98dc108d6144c6108c1f0e66309a1e9c5af0b5a0164208408d8042028c092808d1972375c6e78c7f088e24a46e2408d9b1e13cc26680a307a6324468180a31c5e35dc6c7803f088637f404e8df51bd2103471586431a9a14fc404808c87a70f4c22cc4591a151336051812519a6116466540a39aca363c0518c7b09e6145a113c5af0b5a16a429b88c9119a202445384cc81470f4c68580a3088633d2051cd8f09e635dc113810b003e010c04e8b511bea028c679850f19fa254c49543d39b1e13cc2d685a91d0213e2113cd77024a363c6698cb9194200fc27f844319820f4c66784e70a921874b6b840f195a14d46368227194e0a84aff453589fe145e2d685a91d024b9a113c615024a16ac010826d009a38c44a68ca9059a2e4c57c822716ed139e0928d8f1972328401f84e7198d04960928e110a2e117c7074517824a363c708851708ba372228bc5171c16100c2258df68a2f11746e48cf71a4a3b0469441259b16117429a8d650b2e15746c58d8f0b1a049422f8d02824b363c6c5855d0b2e359476085350b1a16f425785c90a2e04944248809026e37a42d785ad0a4238acaaf97cf1921172622f8d8a8b7b117c6fe458d9d8212bc2d685a90ac6100c280851719ea4e440928dff10a2233c70045359aca165c2ae8d8b1b1e14d46fd97e5118e214c7608cf5024a349a29acd650b2e15746c58d8f026e17242fa85350c16343428685ad0b52) (ReplayFast.packedGroup 6 0x91422880be884f008400f85db0bca22021a4c05d0691104e181906b13ba121a1d0c7f90cae19441d18c8d074219e408844118f3200b4493891a8253072c09440178e9617f400b440f805a007c3848719269d10363ca879b0459102e0b5827f0f01102602e8ce90e261c12203c05d0d8d0fde01084a687df02cc07343bfa2021ff487c41bf837e40da1b5c5ff08fd02463a0803d12b6511c42785d312020242195c05d04e908ee11d80be849b5604030824c85ff0bfc02e89fd06c20bfe01683630626236c0b1423f87620ac405d94ae83a71554152411182220a620e0c05f090506a65bc81a914ad03061df889480bb0d7c0e080c100ba196432e8653005a007c0b1955f010e020c0e9846916ba319c36086bf07620cb42e685f90bfa10b40a9802b1a7e24f20e0c05d0cba058c0e99686818359e402e865d04de074c74680a983d21a1a02ec65900ba499c20287ff05fe1b245ea865d005a576c0638c6b03da07041aa96d30ae216449a4878c80bb2f543ff823f0cba194c202805d16ba319c6c986bf0b8215441f5822d018209bc0548587085e103c2f688ed099e1ce2054c0a90656152434c40c1847e101402e802d17aa2d742e08d930ffe091406080a906be48ba060c4d72556249c561405d880a2f542dc823f048a557c91f93910a0e1404008801309ae161c726843100ba0dac8868fc5018244aa1b5cb2d06d60304812912d0c1226d21b5d01f221e3cbc69291068657197432996870152566c5418d0c85ff1f0c35f86a11a910a8689c82a1215d0a463ff85870bd5084e29584730425093602f84fa83a7099c11f81d3121a40ecaaf8c6683a7557c11f86590ca600b400f80431252031c1898c6b2b920314a3096f9012e576c2d38a431cc202a2052c09b295d02860b1824d0c22307461f82ff28b2153c31487c90e2e1fcc32587d9005a074c11f8083010e0bf40018ba900560284063897f014a24141488555238a598a052c67b014a10b419581f507610bfe0b1824d0e2e18443ec8c3f0fe63074230854f002e4d0c3158a77152d093661f802d0aae0bfc126820a85ff0bfc2ab8281125a1daa19ac18b1f790a7630884910cc5080612093308353033c0734199805a007c9a740159f223f141558fb48007101c00a8707076e0fdc01081e900060bf40cc81a90eca45620ccc1e9076e516499e89d907de4cfc29d86db0086318c031833480070054176965f069a567c0f484070e2e0edc1fb81c1030a06643cd933d13b24c6429d8ae500064e14ab685e5266e54ca0ccc01505da597cacf81e9080e1c5c1db83f7030a0664187945913b212841008003adf20a741b5902521de44ac8668003214d0daeb7c840b08123e4480d900f06d6405a205cfc521ea434c856836b89ca0dac59444098c1210247d88fb500063eb2204c12302250a768139127226242a4878829d219d06662038021069a07040f493c107ee0edc00a870b0e2e0bb4b2f81990f2a128c35384cf282e552cb7c852c880f005438b870b076e0fdc9e0897f2d0d0fde0e083cb00290fb699f933d13b20902004c00926710f1e00488ee837b00240de43bf8012205a1dec0090f790abe00488f0851b205463341fd8e0e1c54a0a41cd890a0aba0e0c3b702e607f400a87a103d207044f781cc83fb0ef41af8d5d004207a41af81a9002a1e6c3ca83bd092218440cc8c6b003e0efc372915905ce17e4ae4828d008607f21dfc0150f420bf21dec35f077a010ca7543bd804207a42cc801527820a9c0a6870b152d087e10f9123089a44c210fc21f21f6114c87e421f889e2d7a0d8cfb71f76110c7e2401580420efcbdd859903620ef4aab8015043e4f042568f6f2c0a2d721dfc015076e0a2eb35855705150ef61db8304870707a40d3950103960904980436d876e05ca1a1c7f325350a3ea8081e902be069c0e58240851709342b041cd8482057a0d8c35f002906a6b91814b00861a0a0c6c31303d2007c4ec933d03520d0c0219306802b063400a83b7237d06360268339002a0edc97593c1035a0a942b1859912c606344bf856117524e442429349166506361db82a5002a06b44b1804d00424f043bf818512fe28ec98d828e802b0edc01093c10efe061414581cd002a010c0258049054a1dac1b697bb2db6278c0cc819f12c64d240c685c70cc217bc8ac9067292e12a40d8828e831b00849a485572db64f043bf8185077e4c2429696f9284e5bf414784a90d1a01a43d6818d16090db614581cd002a0edc152876b0501073614583b7039a0a94bdd819f06da1fcc1db80211d7e155c55d856108fa1184373915886db0edcbdd8599039a013419c828b00424bac9e08563054a5724b7c9159147649d44758b32851f408c7de90eb2249073614583b700424bac15283052f765b6c75f8ba30332067c4b1955728ba0a3c33992550db61fcc3f885b10cc24d243d381cc851f5eec01081d10d050a2e1db80210516072c0e181d1051e1a0c0d4428f808622f2145c3b7069a1cf4010801f0372089e0a5834283730084189418f94962c3cac28bd1149250c42b988df036e51da051cc1514ae2aa45e58b450fc6023669181b707750146a6f8c15155216045fb40279a3a0ec200bc6110a3217e2004c02703720234113800905f234da004c227004e0be401382270ea2005c3158611011a063c670800909ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4bec427891512465644890937f12dd0b667de826d204613dc92242c189ee0daa136cec121f63ef402690dd0e8a1a049b790cb05de09868768785224508be010960483e70bcc09d8121219501de65d80771f7907ae3a184248103086c42789012a5a01ee17490ca80ef408c87d928b2241015e8658121048a01dc811805721f6183c7cf954080af0ce403b827b0c26015c83c862d00ba408c751803121960484122807b060e0204ad6954110a213dc4109125096644141609758810301dc8118609224501ee8118031048a01ecb83912280f7184c02e8245109e220c43d834480ef3a8c02b9079219604841228261224201dc3a3834510fe220c08c88f710aa0b5a03bc05720f2098403b91211d4600c48658121060e555c26b813b1066207443391052b0e015c83c80312196048426b813b1066207443391051196202c41881190e8e215429c82d90a2a0da4a49841e80ef4484865812103e643ea02bd0cb0242091418480771d4600c402b81eb103601ea03bd0cb0612089419c8121048a01dc1399023007a1b6489280812a56141488e8c4f25b62482040c309024243ec91b884910a248ec08c92fb05ae174c1178f9f000101de13691210c760ce4112827304f2432c040912500ee0b2487d40818c760ce4112827304f2432c1848245069e1d1c1a2887f110a48ec97d800101010d3e30c84d708023e7a0a1c1432902049219fc06308ca06549f0406b80d601749f086cd01490cd6366862d07ca34aa194c55505f9096e2c3825a85bf0cd479942158bca177414641a1829a50f2093c4910519016e3cf861326fe0fec91e8013042a06843338021095a129c09384d7124e016a093c28d0bca049c3c98435039623120d0cec126fe068423c826b85ee04d20d0c2150c260fec76081a0842b184ca989824812700f410a807a80b7184c146862d0c563c2c79780931dda4e4412285051e6a0ca402d83f32645024e1228f3d05be09acaaf8efb1c8a024c77642df82c609b477d82df1dd90ca6aaf8e4485bf3cf4306820f03fe09144ad82df10922144793885d24764bec45484f72a82000400581231e6a0cfc3098329051a18b4785433f91fe3cb2194c2450c260a3430f822f060e55840a8836906ea243478c833f1e750b7e4ad88490c1a048436b954109fa13ac27f8f371e6a3cb420186131e623cec14683e90cda3db2160d587058241f2162d55f1e72013477d82df00423ff405f82c485bf0914aaf8f39009a3bec162d5711e7a024477642bf89ee1be43c3911085372f0c2458a48853301a49014295aa62176caba424d94522904126428d8cca017432f41a180ba557c9bf802f14de184c332862928be189c9a897b109ae0544010828d053214040b1906b13a20684174886122f62e2c9118af7052a10ec1b4871e85330a3402e86130cca18a453797bd12d65ef49bf896f121a0a6c1cb428d8c260174332862926a25ec4537815100424dfc3608491051a4d0c4b58f6b12190a36309805d0cca1b042488a6f0c52189c9a8955f23fa178483593e5247e3374009890d0bb2120c1d8835505c608ce10289ec82a34dfc309823300ba47f4aaf866523fe29bc9a8897f0c524e44a2f945b0f562b3c50281508467199caaf967883d748ec08c89f92955065602e86a313ba0654aaf863916b90656052834d0222017473497b10d46277446d82a30d8207ac052804d2f4608cc165949725ca5e9c1168195255229f409a8437051907ae052805d02221a8c4ee955f05321b0446d97b103d6517ca4e8f1b0f92324ca4b8e2683d71b0402e815b0d4627747268a27058a11d407487ad03d61b9a14cc0a500ba1a8c6b98961057d029602e82990f821b040b180a5029a0afe2948b612ba5029602e81631aba0a643f988010f8200b45cc862d1a5648ac94089ad057e25fc05296f8857f0a643ff811112790a66351805d05320b7c0b1429985320c0402e81110d4618449a8862485330a645d8816285331a8c02e811102c60a8c0a597b102c2070c4979397065208b41be829882d705ac0de888d06e5044622486a3005a007c15f83910ca201741a78c8d0cf21d344a08110869f0d3c15fc4490ca20e8439685d70c820afa1d0c44900ba1a8c016801f074248ac31244498ff24dd2222ce6b264d0f261ce8e40872b3c54420424d9462293419d8a4483e71804504410b8a0251f201dc03b2ae2439201dcfb30de200ec085824d1d8204dc4ac81f282171bc4242810a849b1bc401d8fb328fa1404760953112b217ec126803d043a0e547a791970896463a126d0492082112c77e41f3aa6251f428085fb2abe3b040f99043207e411c006904883e700f410e842f10960e54405918d10d64652085c03b28fa439428680212a62178ca3e84d72abe3b040238365049a48cc9a38161076203640e181f30792042c2418245070d0f26aaf80d9095a33a4a9885e30bba51f47608047086a131c015806301062b8c1e4424d9d822564aaf8fb305620914542893f01221b82085d0190216466c7a984492325042e7d9803d2e0e214442792fb1202001437087410df61e0c86f403b808e4dfc16492672832042c2f18445049a4a74139844d0602042c28681bf026215f401580970076113c474403b860204c40158097037e00ec72e844f8b4e031a01dc03b2d7228d2226c10b2bb611161648304885f) (ReplayFast.packedGroup 6 0x5994019c017004201ec00b85f100420ac4105955f06c600cc1c687110a1e1d641d7844522b6352c7b8403380420d8c00b85f10562082c019870f053a5a24232963b1f3601fc9938d8718de01f46ae82cb22ba1ad203ec29d1aba557c23b8fcf13fe0084158807d0c4a457203ec4e92e5e091c567403380420d8c61a941b0da648ac00f80171bb2075430a85f10416557c0198d8706020c14199855506ea0b2c35a403393164d24b9b807f075e134c0ad854a802f0d8c6ae802100ba034c9158033037e361c158820b2abe19443fc801f18de0444598807d01021554180801718cd020632b805d0ca2007c4a087750e561d2c39389cd1cd61ad203ec4c92ad900ce0198d5d0ca2190418240339aba008402e82b1006606fc10581350102008402e82b12abe01f2040c0d30cae19443fc96650d7e154c194407d8cae19443fc801f18ce176403e874b002e1a84302407d8f4a40ca03dc7fb095901de6e38eff006e3e5a03ad2c5110e102a037d1c500de53ca033c7e90fca2cda032c30b21e5007692d867b0cdd001eab880212abe019400386c706c601da003d47d000e045c00e83550821001e032804d003a557c0e683b1000d01960238ec1247a185c182401d804254c430b8ec1060a00741af82b0803b54c430b8ec1060a177400e8065008e3074033815b0042011c23782c3086a1b7c041817e80cf01544c2401daa62019423887c30fa251f402385df0c2e184c033808b0042007406c945f13c213540444067848a184c30d86171f6a43cc87b809120350196033807500ca1a8493386132bae01de90d90a1182d019603397d928fa011c60e95310bba01dc0328295005648d403d80df277a042427691f880f7011c062407788f660248fc955116a101d6a8b80679d8251f4a9886170c261b1c03385011f6a01d403b91b31eae46d48258d25235d01de4bf810280eb54c430b8047060a0084af587c306be5c52033c00b00ce46dc22b8f5880cf114c22a8f5a80b302dc4ad40578c220a3202ac0650381014e34b80cf2462503c15d403382c630748df804312ed002e005912500ae0f2c003c033224201d400591251f7a408c301800700a6135c282911d02460bb465d954080a7002c89280750c2e100401991211d463ef449880072046180c005912500ea185c178920d21da25a4799809303121d3a003d02300ae00cc890800b224a01d430b8fbd1aea432c090805920f2082403b807b1d4624c4033863f196a137c703884910a24474882885d0232208490686e30c6e3d7c7bd932300fa3ccc2fc82b3060e001c02a805303ba02c40c4866b050a0b5416b876702d501ee865807b00ef3ef4811812100ae01d4005912509ae141488e8067070e44146cf8e332489019e811803322423ef4498954680b300cc890824b00b23ef40199121007a092c10d8851104201ec28d8ea280af00cc005912500ea185c033805700ee100413a407780ce555c03a4057801644947de807704ba097c02b90dc80ef019c12280332242002c89280750c2e3ef4811803d0c060204751807721da086c428882126461d3c90686908103019c03dc00b224a54bc03a40778066002c89282f704f5019e0198fbd0016449403a8505223a048c26b82452242019c02695492045019e03380331f7a002c89290dd04f6015e179805680cf002c892957100e9016601991210c063ef4005912500ea141488e8507223e135c30b8c2324ce0b7a019c0330f3e01d2019c075001644947de82f90ea2557c8118ea3006607fc03d8a6f220a0f9c02c80771d660cd4176802d04d2432c89181210c12019c10e8113253e2124428880725f602b49228f3309e2559488f406780ea5194260896f21da019c02584fb24bd01de03a955f1d46002c89282f900ee408a03dc0752abe3a8c005912505f2408c1328077a0f2023c8914075a1f602048118f9f001644947de807505da01ea03ac0812046002c89280770c2201d47de90fb007e3e7c060883502762484002811b0242447486582f121da1be40c4911f1e66140c473804309a20834ae9949d10c648ac0b340c1909e48dc122833f02cd020603b946900e901de7de90fb007e3e7c005912522420494455883903e63e7c87d8fbd204601dc03dc7c5219501de03b800b05da449203ad0fb00ea3ef403d90cb02422824303912280f7002c179912480eb3ef47518f9f21f6002c89290230f8a432c176943721b9002e010800b21f609b4811860d1f7a13dc1ff81851205002e136807b00ea002caaf8cba80173ef41369023007a01ec86e860d0e8a06cc88e86f106020b3c27b8d7512b63e54aa0884910a2213c005811f023a217497d89011106001437d86fd068a0c9c0ef94350baa1b441838899113a260c43e81bd214a0c7415a828880eb3ef403d90dd0e8a09b4811860d007a13dc6ba8ea31dba0b0403a86c313d63e548908851109e047c08e81e326fe4bec4808f33000a1bec07780c1286901ee7de826d20460afc122895b10a24bec0408ea3020221d4876812100f5020613690230c1a3ef415f824512b6213c480803d09ee557c89087410102098437d42bf84da408c3068fbd007a1bc416c90cb05d243b40808ea32abe0d34890815b0e820cc40d982bf257e44745a9911e82033ef4136902309ee0b04890937f02023cca16cc26d20463ef409082d9106a)) (q (ReplayFast.packedGroup 6 0xb41d8812d0ffe4dd40fa80bb1d824d0c23c815f2d360cac05f80c718823c2c722841b04923bea04fc09f014e120a051ca05124a028cb99818f23922a620e1c1cb288505460108188812b05444f2407b832a00840c4809504de01ec3334095832a02543e180212abe57ac253846d18cd02560ca81c3004202ec063955f012a40c4163949713f5070e91597930d49025601081950176031c0fa83e3038651a400f955f16ba319c04a84a71b62021c338842b0465070ea3481950042007caaf93c1018e070c04a84a704ce525c04381f50be6319c0828db10ce2598c216865b0caa16720e1d81b032906ee6c38480832b008483487d50015054645a83be82271fe425241038af6040a088c0c71e6d03e61d992f281ef0714a1a40f38ac603ae1c593b8818b158c07c40b789321fb418a8f92810b2274044882d291901fe5e7839d155901e65e88b4b0fd201fc1c589a70dba4d8c05d80790ac63054039923880f302ecb25807880ff2f443f48b4b2ec202dc44c8073010a21f4580807f019a06ec06880cf17e22dfc3508fe305962e6c112833d29cd02de5e887e916965d8444e882d03c602dc05a80f6816f2f443f480d117e21a842028c15076a14cc5fe8495029a03445f880eb019e2dfc0668bd116965d8444a8887113a20b47c980fb27722abc05585632a6605543eb8365181e2ed43b486ab018902165e88341169601cc03f80f301a22fc42028c15076a22840a69533124901fe3f4807f182a02ec4e88aaf090a348a03fc7e9076a0534a998aaf092a348a012c02d003e1d344a0401b822200b4063815100b611a40128c6707ba006c978849b0b26161c10883eb0225006e0168111018e013403f815100b607fc2348c67016e006caf983dd0d7e02142d08e2d07250216016801f0192155c4b54025805a0444063804d00fe054402d81ff08d21b0400d8025093602145098c66810b031c2d192f118ce0f74af9808482a306541b18150832b00b408880c716b90446026807f02220d8c0a680bb127904461a6953303d2044429d8111005a570a088c05d2abe07a4026801703fe39a44dc401b8d4635cc0ca953323fa006c02e820102221a8c20983dc8037070c100819502221a8c02e81fb20d65e8c209801b03fe094450241fb8386082436086a303f60834190822d0cf20df4bd3420d83f649840e582010d4635cc088805d1ace536c3e4854d070a07fc140821083f71a8c0e182090d820c9418f822d03f6047a0e1c20102221a8c02e82c724aa0a0c18181cb03860c7ca2589ef023e0f72104c04d00fe002cb558961156258f402e94cd272a525c92c92d304c501fe4bf96f900fe419c100c6a31ae600b40ca9533018d01feb7c807f042907fe308875103fe1fcc1008795024d0806026826a83ff0bb4308875105ee013409a906d16ba1b0435f866909ae07fc80e8fb71e5a090c8a58e39220107fe4bf957f2056117477d41fb8cf2252a0f9c6b3182d07b64c1907c83c3160cb0f41d58f961fcc18782f10f4507460e68003160215dc57d80bb039b29e40e685831601073653c81cd03a2158c4d0857f1606008406381d50ede3f7a0eacad7145e02cc586868d1e75074653c857f0be62bd20e6c57914f10716b0a93d48363091411d41a181762f2a0c6c021031a06b207cc0cd01f227ba0ccc5832c2e0e74a364177817e3e1a0aac1770341031606681b725be0b3204ac0330ccd01267fc83b0804f00b4063802d0092031404b801f062651840cc8967025a07140f484cf012a179c5f18026812b0124016801f0626031404b822703d2518426789672d725724bba8c6b033204b4b16804d038a581417f815505ce07340d88095153d06c600182a503464f6cb9b84d50a222e7c15b89e4812b08840168c6b12ce5ae402495c92eea007c18980c5012e089c17381990d8a0614b02815506ba0bec26b81b1000a20c442e81d1214643e486390e7012a44020e8c005106a229c01f81d1024a44d20e8c60707fd073686c90db0886438a0e2c9670d8d070687f8fb7220641dc2f490c6833f0e5c005419982aa071474681c10d4659b402682a50332067c1f692ce833f276499e804d0f96533c35185df044207a4559933e833300b40e281c1054a1f2c351966d1d1a533c0248683033e07440cc85df02961b6a0ccc02d1d1a07140e082a5000607b434e86a10d3e0664b2b934919a21e320e2ce8d000607043e58049005a186454f8199009a103c371960507da02ec6da41c1809200b435087cb0f86259c3638e8d05fe5814aed93db033a0becaed97370716013495e87a70a262d5c61d8c2517b2119c53341bd854240b20c4c0bb018d05761af8200829305240ae417f80420b4203bcd9b00ed05ae30a822a805300a4293416786a6109a0a1ce6f09b1047e1c58634823b1ba471f40f183ba03c208dc02103f5046616d832e822f3ecc08b8255049e3e3a08bcfa1048e3ea2089cc9f0861042624b869501a207143d78858820715cca1881b70a82237a080c463011503be1cf81e10af61a2c32287b722bd037e0638f3a81b312b40054061890e01849a340c18f3e19243ad40b788d60f4c1d840ad8c02050a049c6bf0691022606781e30fda5d8418c88950c764b144f48276810312ac040401d803a11a2040d219001501fe33a8679072100765ae801d18cd01f602e827a80f7) (q (ReplayFast.packedGroup 6 0x27d40508049010e03ec05580a100ba5ae4005800902ae1cdc35889f506725274937810d00de11c4235809919d2500c5e0813f01c21d1c14c40fb80161ac44fa804902ae1cdc02e949d24de0434238846b19d22f0409f97ac8093471411c81570e6e49dc05d9331010e0904005821302620122050c00902960ce40a3807302061f9c01680a1019a03ec242816103d2052607e8f9301e5051e050800902960ce499880fd02061f9c01680cd01f612140a381cd0af22b220a3c08d01e5042657483411765040e175800881fb29e41a08aac814300240a58339268e2f2c5e796ad01f600245e78bcb01fa0ce458d87450e8e52748b0948308d607a40b183870846098caef80a1133503f619c8417293a5ab207dc02d001603c452489d1138d03ce90a8ace81e303bc01080f1019a03cc24a8c1281e703bc0788341031d03c60778021013e41a2077c021303a03c40778a5a81e30024c0e80fb0fd202ec010848501e22974511839d286a077c2c18897122603f40798a590d121e3c3c887b70e865b7a07ec021090a293c244840714b103c605d80fd01e212142b197bc81fb121424b848b15562a84079c05d2f0903c605d8a0503c61fa405d802106720f5444e883f105a03c449380f281f702ec010981d00120ce406680ef06822c0453c8ae7286a227441f882d0b0602cc07880f384121382077cc1b01762ab42428e530916305c35c8bee819b28b41a08a5a813f12142034009930e00844ba8009013e033424280ef108e1fd424b848b2dea2e3402e930c81df121424c848f2dea2e3402e87f32619033604f8009019a000c79240cd819a00844ba800901de1f9c04683f081df027c077858900120614010824301f630340fa80cd12ea0fc41cc808d08ce5acca318b8c81df033404f8009004225d44c3836d1e4a03bc1c583ad27720fc41338847011a4ac43fa96b3171a126c2e240ef819a261c04f836d0042090c0048f2507e2031c1cc8f58819b027c00489870ac603341b68f24819b027c2bc857f108e17cc1c0409f804225d40048337013e03bc06780cd1e4a50d444e882d0672090c18a84e081df2dac5be409f813e0336004802112ea02ec42383f107360c6a04fc009013e5bd40108975092e002404f96f5004225d40668e53155903360048021048603ea04fc009130e017435186c7025a1214423809f00fe0cf41e48a8e80ff01fc7208aac813f261c02e86c7090a002419c80f30d4655740f480210a4500260108975003e261c19c800916de042419b80ef179a0174351812d108e040c54c81e901fa052406680d102ba238c9cb8bc3028e039404f94a5018601f2081cbcd00ba1b1c2428103165d03be010897502120cdc0b68a9901de2f2c5e783f104da1a2c0a88f3a81df12640778b2e82db04240048b6f179e008400f8987067206840f480fd0292033447196ac821300245b7802112ea261c19c814d179a04240d083b707da05bc2b180ab02d904264c3800916de05345e6802112ea085c084934501b1085e242849706862f320a6c05d1ab104260848275108d04260048b6f004225d44c383390fea17cc2c4838104862cbc5e481f51532008400f868d018e04245e186ad042e09dc0a6959b010e06bc1a54277978e12c47c0427580422f3c4ba833907e209b42b1816d862a415a07ec02101fa25d2004c02112ea033c00481a1000603f60f2833703f602d45974009930e05b45e6805d004225d40678bcf153200243f983f104da03f43f3884703e207fc2b4857517920c441c041f1890a4c344a340fd80422f3c4ba898702da2f341f8826d03ba0174bc380fd179206065e1829b28a24e6412340fda5fa002654c802112ea07744c3816d179a01740678bcf17121c840f88339066e1f7413a8bcb2f0e2f0c34d800917920b8c1c086f50b020a6c12183c701fa2e94413877b03024b1445b82bb289e09f42108389280e170c268427595320cdc0108975019e52da0b6c69704ea068405d816d000600844ba8bcf0ace1d1c73b416d804225d40f286972b3e4ad419b40098ec605b40044275804225d40ee8697179e1f94067935f07e1002606782af001221cc186893881f70cf407d83f107320e6c5478003066d03ee3f4802112ea078c4c383d5113a20b407d826f80e659e2079c987067202ec0b7838301e6211a136c72901620d5a0eec1dd03c62a6211ac75b0f4e08d2135c0cf01a22dc2134c603136503061b180c080b3183402c4267974a2ecc19e8b8484c70ec42d08fda84c312144bf973284b35c2412c804d21c5097e180924d1aa60dea12cd13504b23aaa12ed02104ae3a8209fc13f00a1019e3f680671671094642083951285093e309828c849709ec57f42498ff200949864247891651aa121c97501663c9454c423b8eb605da119c1d12e6108aebc7822785ee006a105c7ab2cc5028604987970036024c3cb821d005a0174308935102c6082c050421d8d7e00b400f805d05fe03240198162841b07741e7889d105a20fc0598f9901e230f2104c0731fd108061b1870b18ba59dca0d807b074507fe0f289ae83f71f842bb89b683971ebc3db86ba833f0ec40cf41c59f22095c7e1418f9d2200b4ba9416f83d20524af2808714d5057e0b7815f0d8d05bea9886c72a165ae42ed83b1156226a405f835f02b2056c016947d06aa05bc62082c482bf) (ReplayFast.packedGroup 6 0x174b5c88f280671ffc019806101ea3b0402d86c504e607d4b4d816080670f8c044803300ba02da019c49b005a08fc15880c3006601d2061c08907c602dea8588130091026612f8304811300b486c90e308ba06247944087805a01cc48580bf15fe2bcc57686b7145901d610a806f8866319a009c02100263044834806f0f69004e009806f87322d1a009c06f2d66008452c80b327ee4fd45bd80d100262fb2037cc170042296405981df079a03bc4f98d1100de004c44e8afd16f620b4067826f09c1004e1e680130042296405996b303be01d40db808680eb008452c80b300ea30f40399497216e23a2037c02114b207d4b598c17079a09141a0806f01d202240db816900ea23b492b40898042296405981df010f066460c85f317f215fc1dd8b46810b02cc1234075a99a12141f7406f982e2f340ef83411a22226443e82450cce5acc05f82251ebe01bc0ec945f180605141a68b9680df2dec5e681df0682344444a92c5004229640678245017e089415e869327262fb47af818500de02cc0108245017e29645bd80cf03ea2f3406e8c3d0fea08240c1406f94b2061407180b3187a3ca4bfe943a80a7014c033c02114b1014e0c2877f01da06ac41e80de8013004c0248009067200840a5836f01ae014c0798b11168e28cc597806702ce03c4037838b2c4a0bf402b82db05ba09cc13d8c5b018608dc04383e080df078c067808507a9014e0108013009201bc0c28053179e2dbc5e68a490fca1a5c06781dd26bd014e037818500a600240a5802101ae004c024833901e25acc062834100ea059c0448b6d1fc2291a044d6b303be0e641ea889b120e0b6c17e8301075a015c13d80731f26296451f92a514b901be02980090296008406b80fb0026012419c806f011203c4b5980991556288c54982db02320bf411283ad10861a2c5574099811202ec0019671175e09c4066408993822a62029c0090296008406b801300920da407f80b700de014c5e78bcd1532064c0018bd080a7004c02480210012052c06b836901fe02dc037827f067203c4066808905ca02ec0398aab1446078c029408981e2012419c809914ae304404481e300e6014a066c02103ce530c44e81632b6220b403981e92462288a037cb6f16fa2a2c1a080bb15be01bc5bc40b7804201240048339019a2dec5b78a3f01e25acc7c980b700e63fa45bc40cd804201240668bcd14b203c4b598fe0819b00840668a49092e315a066c69704fe0ce407881df2b3a0c6462b88950c7603349628273044a0ae207dc7610f92004c02480090672008495c822501f62c445a38a331692019c1e18697127221bc39f83bc81f7004c3e4800913560d440a5802101ae0ce49fc80fb05e25be207dc04900261d843e48009135603ec010814b01ae0d443a281bc81f72f3c60b8b7d298e2eca06bc009067203ec07e80d701fe26ac16d81190f921bcc980838481fb0ce4004804905de16dc93b832f0fa223a437988fb1fd20ea404040d786720024024801f020643cc06b830706723b2483a82f321ee03f42ff8743034a3a6a081c21502d6185439840fd860e51a4379916f01f903feb7d800304e103f605f800721e643a483a90e71f6a3f542ad40fb80120ce40798b4902ce088414680fb05e61e9a07dc32f01af1bcc0b140c594b62df47f08aac80eb2bfc5168aed18825c6c56f87e901e24fda009c33902c6004c010804900e601d406280bb010103160108049018a2f3c5768a49179a2f0c0ee93dc818b008402480f1019a5acc0a4407580120bac0098009067201d4b188099018a520c58d80092906026419c80f102121bb407e838f2e224ee41a0857517f50316009833900ea1bb404c8009067258c4010804924de12bc0628a49179a2a645e48ba5131e378a062c09901e2042407e838f0f6902667e68afa80eb1ab407480210092002419c91d10751004e004823100420acc0248075067200241118231029e052c39181f50fa2026400986af11110266118814f01860b92037c06f001208c42dc8049004201d6a4b808080df16e43f3804900120ce45bd8b6f16fa00840788a3f00de5d8444d80990e8e14cc483926f0dda072c5b984af097e2a2c2a18b7680df008451f814b071601bc998824102e601cc062406f96de2a2c1cc8b108093002419c80a1009201d4037834701332dd45be406f80ea01bc0508009074e2de203ac07500de1f9c004814b009202840168339019e026406b91cb03c6348c07d8073010e48c4415889b07aa0e2c07081e9054e05ba07dc07500de1f9c04c80d7019e0ce402480090296472c691933101c32ab455285311551035e04f80a0813301bc024893c80eb01bc024802d0f3901be004814b01420174016833901761ffcbc3809901ea03840378a4914b6288c52787e903be0e6406b869b07aa22549628075057a291c112811881c3038451f40f580ba4dd2070cb6f16fa2a2c5b880f501e21fa41cc80d127e90266050800912ca02641d38b1081330ce400480a100df02ec0ee80cf00ba101c242950b025a4ae43498225057a21c4416820901fd012605080090672471411c873700ba02643f3806f2c9e00b4524915316de033c02e8737238a08e404c8bcb0d6227d40248a9901c215e40ff40e1953200b40598a4881335e1cb30406f81e201bc004920f014101be19c80090d62)))) (q (q (ReplayFast.packedGroup 6 0xd340a58061010a47242b180510b72002c03e809f28b21cdc1c587b501c1027e2b187f327f20754116876f1115021602883cd004e002c19c80a100fb08749e1405180a2052c03e833900c301fc9984051810a00843f78067079216e41e68027014201848e4853100a224eca418aa4810b0f3401087ef00ce021449d93b91f1a0842042c07d0672002c17f80210fde019c1e480270b72007c054809f0e5a0212054c339241601fc2b180eb2bc9027e1e6808906762a3a042c7f90eba175c32b86510d7e1dcc169407d80421fbc114806794ba00b4033807d0016599403c407d80ce01f419c80c3304901f603382ff090a078c01683d7113a20b403e8c15013e28048e48c0f17fa26ec492407d9ed202ec5f88085155d019e01383cd014200b4033807d181e02ec04fcc1500f2566203ec0671836009c1e680a1005a02ec60a80790a6647241da8bfd0ac60552033c1e3004e0f3405083d7113a20b40168aaf010a2fc4033807d0ac624942bf85cb2f0e126c5fe8a6f04b63fc4508407d80ce078c01383cd01420f5c44e8aaf183600b440c820d2c3e01cc03c90b705c6301c2978bfc80cf2abc60789c31695009e0168067016a01f40138c1b14ba1fa40544027804e1ffc04f89e117aa158c05d80b5005a1f8c0548a2301be2952054c05d004e5e1c00c950b17aa027c14896b90d8e3b04558848500ce02d41e6804904d6039c0558c66813f009c02e80bb00fa542cb5c8ab10d8e121405a83cd005a027c5fe8b7314a2272c3f58aa2813f009c02e812d2d3202ec03e86c72a165ae45589787090a019c05a83cd009200b40548c1b14ba1fa404f40a9804e0174096969901761b1ca8596b915625e1c2428067016a0f34024802d0fc6027c529852f14b5027e13580e701665cea046c04d046a3ca203ec01900ba1b1c0138ec1025a00b403e828b26ee576c1038c6680fb009c02e812d0d6227d4a6e402780ba006436384852a165ae403380b5079a012435889f500fa47242b180270fe610249478461152e18640da4027816a019c1e6804900ba1b1c242802d0146019c05a805d00321b1c242807d079a01248e48563004e0a3a03ec07d0032000c60a80b500ce0f340248c13168a0e6c02e804d1ef2435a03ecaa900fa249405a8067079a1f9c024802d14ae05340d480b1168901f605a8067079a1f9c0168a57011a2d1203cca5d092a305200cc09f00f21dfc03380b5079a0124016801914662d240f18d11113a0d7c03e881903c22a1203ec0bb015100661af801900f901e603380b5079a00b40638e8d0006297403c8c1a818f0d7c03380b5079a012402e802d12b209ec7948a3300fe58ca05cc0c7165e2dbc06780b8816b02d4a028b2f17a2019c024868f06be438a063c1e50342077205ac359165e00b4524814d16de017405a9787278217cc54c872903ba2f1406381810afe2f242c48f36816b05345b7805d0fe6019c0168a4917961f9c0f880cf179e02d40ff8b1b2d5a158c2bc8565153205545e440b9816a07ea033c7f900ba0d843ae805d2a15004e0098c6f032a004cb32848501762aac0108a59179a019c60c80dd286a078444e40678402004e0338aab0172004c5e640b981720f8c60b8053240e2fe2033c067182d02e61ad8363179a305c06b806780a62fe405d920680a7014c3ea806700a6304424a800a80a7036460580530b2a4f0460c883d0ad644c2029c0d9168e302c55580531832164c010856d0172044206fc1df1b2a03dc1ce844b1bdd036606c85872f92581c05d80d7179903660338c11092a03b406c40dd87160d9c7ff40d780262aaa068d605012903367d38fc30f663ec2062d029205a40ac3a081f2816f183c4eb408995f62bb44ef8ae7277101fe00c80c3006602a2030cbcf00fe304a00cc019019a01840448177011203740624061811202dc17d8061121a02dc06b802d01be0ac417d80d100c200640628b9905260e941d5824d290e2092044c0cd0111037e05b82fb0032033413940d781ae083c0308b8a81bb501402440d7841e018406695b3041e006406680dd055a047414f803d01a20314358860301ae44e43a1817100b2188c84b898320dd035e10780d681bb083c06880610032033406283c101ba3c4c12880d7041e3c5c4c1874300b23c4206ec0cd00c2083c4bc80c500320f0406e95ad1096202c35886230cfd03760668061041e56ca06bc0b705e2018400c80cd018a035c01e80dd09ae13d4a979053032256b4427888301de0ab406f909501c6476a077cf0f1eca3cfc071c747030d035e358811701ae25e47758eef1de6188c1848747068a191c44188f681af1ac415680391f56035c80040dd807a0374156811d01be551c09090992a8204ec18485d119f5037e358908701ae45f206ec03d0d620f044bc954102423c347a380d78c461d1c13440d18032033454840b787be033405b80c480c3009c00c80cd00c209cc08d96f880c300b44cb4019819a031403180610c72501400c804880c31bcc068890d01a61fe437980cd2d72018450340d1818a47f402440cd818a033400b8c2f0091033602e817e818b00b40688033019a067c49495db018a00ec22040d192b20b249b840cd8cfa009c2cf40c580861a8401684072e29030e019819f0d420224061805d05fe010c21188d48187005c044c113006700cc4e8406181ea) (q (ReplayFast.packedGroup 6 0x13c50f808d0eee3df4004802b0c3a0b840bd4017802e00760088162802f005c03c917a802f17dc00b801d100248b4102401d803a005c92d80110bee1a14aea95f32076058c008877b004e00cc01286c10c5a39a495481790e72592c10240338936121467480150145007600881c8802f00440e4925b0bee126c8fe80791e523cec347806100cd004603c807d0066011c008937123fa00440618048802301f4019804700f2319c01d819f02b2056c03e8033008e01e40088017042a0aa2008c03b033e009c0ac815b23fa0ce403e8033008e004403c86c7090a11bc0288233003a06c201dc03b004e101403e8033008e0a8c03c812d2d52319a01dc027080a01f40198047054601e400b80748067009c045806323fa00ec36380bf090a015c02a86c7090a542c01391fd0066126c09687550672021a02bc03b0d8e009c045806300be01e41fc80570ffe00cc24d93430dbe154463340578d8e121405f91fd004e015625287f3011100ee013808b0c9e0a8c03c80172abe00ec02b822b0d3e00cc0cf80550376024c2ec8468807701e4aaf8b5d2abe009c1518079002e085401d849b00dd00ee36086bf004e00ec045805f0dbe01e400b82152abe193c0cf805502524e6c9a6807e807701e400b91fd009200ea03fc079206611a203cc02700f2010c15183d880fb005403f406797a230543f7806680f3058c00a889e807701cc03c803b07ea4dc203cc07900f500ee01d90d880f301fc44f403b8076002c8718e991c12011c79093b1013a02aa01dc03b1d3101160598689008901c61af8afe80cb00640b1406180060dfa014c6a1049100860638015867202ec8fe80710ac600540cd819f06be0eac01084852e665cc401480e90b4e03946f0402986be0d3402681a3033607a42d8806100b602fa010c01507560edc1af834d0176067c03881a3071647f400584c31ece008403c917b168a0c6c00f401583d20d7c038808101b202ec0cf834d009a158c8fe8339030a06e403e84852e665cc400d83172df2019401480bf2026096400a809b0256297c7bd87ad1a2e0aac06f9014810301f405d804d00e2158c8fe833904c101f600d86c680e3063405d83b7003247f419c804d00e201f42a2973280fb01c48fe81e9034e05d41b187e7069a01349058027090a01f404a81a101022f44b2084c3017102560d6838b02d20ce41e88067113a225c449891327a610f4a50407d8a8a2d0a038d1fd035a07a40d3817506c61f9c1c5920b0672159c1e88067112a01c42dd888700f901c60d6838b067247f40f481a702ea0d8c3f3920b0ace0f4444a888700ce01c403ecb452d822ebc35186bc80e306b41c580d480d709cc003827880c336c4633405d8006227a00cc05d00c21b1c3588019113e065c0d1819d030a0bdc03e82f5093e0ba46d68143038a20bc809868103ed018617b889f0032000c0c2883d05d2462202ec05d113e00640d1822b2e6e000c1c58339032a144ca8193a32a724ecc5fc86670f861214132903116e61a5c5e28a6d27dd017644f80190456013402e81a32e6e39bc0cb819d030a144c8bf819f012a087c237849f09f601ac57a810f00e2275c9614029817e012c0568a170192025c19181b08033012c44f8197034606747609517003200a40ca819f0d4201840544029913e06740cb804b03464b04a8b850d24ce176c01493a3019e1f0c68e80ac8033065c0ce81010032031e05d81948053071c083851d0a3e00a406340df8a924092010c0211391019e010806680f3008403c40d180420342051c0210145002600484ca81bb00240fe40d9804204ba065c0210195035e0108202819f00841e240cd8012124a064c021054d031e00481ce816b002406440b18012054a056c021137902ae004897681530024b1140a580121dca050c00928c1027e01095da811b0024919402b801200aa041c0090bf102060108a48808b008452e401f804228ca004c021003d001ea34804d008a1bcc00386f70475001e0268045013e1bcc0038083010206fc1ed80088103020c6c3802100fe02ec1f682870dda020436584ad0d51001e0038fb520ea43cc86b90e709ea00fc0564009809a01140108a05023e5bec62e82f303ae0024ae7808c813f013437982ef05f60b24a3487a7013e3ecc86c90c32b7e439204fd3f10382027c01f80cd1f8d027e05f809f1f8641fc89b894521a1027e05681eb2105021630182552a8101f60138012805b37cc03e8227005a007ca6e8ce880fb01f41d9856080fb0ecc00d87f680c314ec9609267033e14342ed977d1a390146028834d01550146028834d00c101468fe805117962a6403e882b11c2034c3f38bcf1cca2c6cb569483179101f60288a9900fa01cc1a6816280fb00847cc8a4880a30d340308027079a01f439d80a10fd2027c028800b0042052c95c93f90152089416781e31a22227444a882d258a221c0428afb155202c405a8beb27262de40528d59287657a42db90d6816b078c35080b301ce06dc0cc8c150fe616cc1168baf0ec20e3c1b8408589360212058cf99155101f602880d300f902ae0198fe880fb052c03e409f80a20084396814b0152027c03ec07d182502a60a5807d14ad027e0308027079a1cb405080510016078c0428d1109362274554882d062a3e62030c14b00c102160a5819f00fb07d4019816480a3) (ReplayFast.packedGroup 6 0xc0129223121a0004016802b0f82009c05d83b9135a0ddc017955f29ca00143a0835f0dbe2bfc53280be805f00940008ddd00660da40019223171636cc017871e805b00440018025000217cc6d9802c805700944bf4003804a25fc17b8001006a000c015403582c6005401280391df6256400094e5006a1d1c62e8f72807300945c5800105e200cc090816312b20054a728035010a2eec2788544806b00ac0004033a02e0ab4793402d8d1a00ca009c02d000100260048012806700245fc403180125d62016c009107900ae004883a8053002443240278012201200ec00907ed005e00487d5003a1e842c486852df2005a00ec00907ee000c456801d040e103401385e50c524e6c01587a101b600a2015c01d0f2a050466b4029817e2b3c026806a804f1864001879b040e1464041932f08525bac3d08003113e036c00bc70b0b26005a00ec01d004b01340038162803b1e6c3ca8439040e14643d0840d196e4cbc38b96f90e16005e004968707ee0414105400f801a3cf48588f2d2b7e3c9c02682e91df625fcaff400d800200a400e8027004a003400780171d823bea00bc02521623cf40158e45002e042c01980591e6900ae79e82c11dd90036014801d004e009400784570896002c0158039001a095c2858851109e212c4108901101612cc0168403026e441c88787410daa13743268689083900b688d82c11f750036015803908ae002c2258029003a009c012800f001a00b408584031d41003601584570016112c0148027003a00340188d2500663a8409b8e9e80670104a9840319d5a443c196911a801b00240158029003a009c012800f001a3ab4a3e9531032a014c26b8593008201144af402da25a3a948898741002e04dcb1091068057115c005844b004e00a4002801d004a003c015804d205a02f48108137203d00ae20196e3204100a630b956900390096ab28024801f009c00e8069080644a479c80af005600a4164800e8057009c00e80af1e7201a420191290a8e003e7e1800f1d5100a60139029003a02bc0348403225244dc25c8fc2804f002400e807b00b6184c005845726fe3914776843f0062100c79a812309be3b0477d860913d63ca41158f3d136a06cc04782450e764bdc785401d803a016c005845708a64dfc79b401d803a012c1fc8024803b3b0400e8efb1e723cdc22384531e62002c09b8f2f004e185c77681352a6239140be84f1047a551c4868e3d1e4d009e00e8f3708a6002c2238f31026e3cbc7608f39000a0b1472290b10c4215bc77d401d9d82115c22f800b204e1514bd6912f026e4424013801d1f82117c1608ea7002e0242013c6172a6208f47534025800a0024025819507fa48f400c85dd0bbe227c2ca89d9267a07bc955850d019e076c61c87c3014210540e1400580121e9c3ad80050002011c0ca83fd0be62192002c005041e1d6c3d38026800b3b04004800500161d6c0624005801200947609019205a1d0c3ad802700020014813947d0faa164c4324005804a3b0481680051f21009ea47824a800b40640028efb00960004223822f2041001627b87430316001497d89150df61e0c00040259d8240a200ecf3d08be44ca00dc0090ccd004600481948003000400d80111d55000600e804d003640ac0129709226a3f1475580310436214497d8821004e44e4991800109e211e48984027a056006c7558fc5004a0b0489a4025801200741158cbf0c26006c755805b08324dfc840806d2c1500760b1801b80120074003801b00f604ca00dc009003a006c8808fc500f613d41228007205600fc89a80bf024a18f445587c51e76214c8698fef05d243d200ec0072056006c8808fc509ea005466d91348037001c815955f226a3f1400d90e32872212c405884f1106214497d8017027a00f43a389211b320d14895910d060e217c1c381ed00d5006e00b955f226a030400d91390e8201c200dc0172abe001c815813d2a5e217c26b81392255005eaaf842e802b002403d4011a2020044815860f1f8a32ac4558853002e02dc00a94e0802f40ac307803500e60864aff970904a644e411590e2802b02dc0c2889e802301cc02681628013004400e8027009a002403c80170d8e00543fc802512fe56cc17b92230e82006c57f4025802a1ffc40080170d8e121400e8339004e009400e80170d8e0134004807900375c240be80cb0896097200ac0172a165ae411686a1003a057c00a4017802a002403c805b087d0056004807918cd002600e801700365e1c0048029168a00ac00a84ee80570ce4019401b809a00ac02d80170936121411583390022002401d87c90092006c0169735251d012603c804e803700ac00b849b090a0ce4004801b232200ce8fe9732803700ec0138017006639a421580b1002e08ac015849b00b600cc10a8079003611a42378db70b4900ee019802b002e11ac24d800912d500ce015805b002e126c11586a1001201e405a83910ca2195c33b80cd014a1bac2cd91911c7500ae00580090052101400b4029803e12545a2402583a25caa00bc009167a005c2428027001210845678051163a1f7c588819f0ffe496c00b848500a24dd4351802705064b9200bc0090016007c2458b3c80130024026801c8013005c3638079121a00741158011002e496c6e685f70c5600a412786850ef6496c01480a700f2))) (q (ReplayFast.packedGroup 3 0x10340fc8160800b17ccab940038016000c0048497003d000e00680030042010c002800e8043000c032800f804a25fc44f80bb0021001604f80d080070094001890d000a034c1b1875b186a058c6c3809924560b2a002c02d000200a401280050006488c000874506b6538a002c025000a30dc6cd8003244613cc000802d0056003c3a294e300420ee4174836917161c7c019400f800200b4014400580060014309955f004a003c1ad8030801f0094486802d0056009c007955f0c2600bc1dc8379024d00be0108162801f000c002c00500020094a728003244600ac1748b8b1b6600ccac88121001e245401b8836804f) (q (ReplayFast.packedGroup 2 0x3bb400089cf022900262f99345000e0d341af938306c616243fa93c10ee21e94b3581d30eda008c62f8435003640f4aef899b0e822ad2003c003268a17042f987f501f2002400581af2b62058c2e18007002a0c145dd829718ba0eb42aa8381013e081c7a5400ba8fa058a004d3450006005c2e0801d01ba) (ReplayFast.packedGroup 1 0x440098001268a000c02e801718ce0014000c00d27e2001c0268e6f0be64f043bf800900320ba403b80d71e4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36349 : (runProg 6 (evenMask 217) (s36349,get4 s36349 0) p36349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h44 h74 h76 h86 h88 h90 h100 h102 h108 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3299 127),(R (R Z7170 u74 74) u118 118),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4588 u36 36) u100 100),Z7841,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1762 u100 100),(R (R Z5775 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6622 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3582,(R (R (R Z7318 u24 24) u88 88) u118 118),(R u76 Z172 76)⟩,⟨Z1027,Z5071,Z1027,Z1027⟩,⟨Z2028,Z5994,Z2028,Z2028⟩,⟨(R u38 Z2756 38),Z6756,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z379 u24 24),Z3823,(R (R (R Z7529 u24 24) u88 88) u118 118),(R Z379 u24 24)⟩,⟨(R u90 (R Z1338 u74 74) 90),(R (R Z5276 u36 36) u100 100),(R u90 (R Z1338 u74 74) 90),(R u90 (R Z1338 u74 74) 90)⟩,⟨Z2167,(R Z6154 u74 74),Z2167,Z2167⟩,⟨(R Z2991 u26 26),Z6910,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z660 79),Z4206,Z7640,(R u79 Z660 79)⟩,⟨Z1494,Z5492,Z1494,Z1494⟩,⟨Z2367,(R (R Z6388 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3185,(R Z7025 u118 118),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7207 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u90 Z905 90),Z4726,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R u49 Z2597 49),(R Z6667 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R (R Z7400 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1083,(R (R Z5149 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2076,(R Z6031 u74 74),Z2076,Z2076⟩,⟨(R u127 Z2840 127),(R (R Z6798 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R (R Z7549 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1371,(R Z5348 u86 86),Z1371,Z1371⟩,⟨Z2235,Z6199,Z2235,Z2235⟩,⟨(R u63 Z3025 63),Z6939,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z713,(R Z4294 u86 86),Z7688,Z713⟩,⟨(R Z1522 u26 26),Z5636,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2398 u102 102),Z6434,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3222,(R Z7050 u74 74),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,Z7230,(R u1 Z45 1)⟩,⟨Z967,Z4827,Z967,Z967⟩,⟨(R u38 Z1929 38),Z5848,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2662,Z6715,Z2662,Z2662⟩⟩,⟨⟨(R Z294 u86 86),Z3699,(R Z7488 u118 118),(R Z294 u86 86)⟩,⟨Z1168,Z5187,Z1168,Z1168⟩,⟨Z2112,Z6071,Z2112,Z2112⟩,⟨Z2902,Z6828,Z2902,Z2902⟩⟩,⟨⟨Z512,Z3931,Z7582,Z512⟩,⟨Z1412,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1412,Z1412⟩,⟨Z2304,Z6235,Z2304,Z2304⟩,⟨(R u44 Z3085 44),Z6962,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z743 79),Z4470,Z7741,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5707,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2495,Z6535,Z2495,Z2495⟩,⟨(R u127 Z3249 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,Z7287,(R u65 Z116 65)⟩,⟨Z1000,Z4883,Z1000,Z1000⟩,⟨Z1977,Z5914,Z1977,Z1977⟩,⟨Z2695,(R Z6735 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R (R Z7509 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z5216,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2141,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z6873,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4038,Z7609,(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u90 Z1435 90),(R Z5408 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2347,(R (R Z6358 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3124,Z6995,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z762 15),Z4546,(R Z7774 u118 118),(R u15 Z762 15)⟩,⟨(R Z1656 u88 88),Z5751,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6576,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z7133 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R (R Z7174 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4646,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),(R (R Z5779 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2548 49),Z6628,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3591,Z7333,(R u76 Z184 76)⟩,⟨Z1049,(R Z5086 u86 86),Z1049,Z1049⟩,⟨(R u38 Z2033 38),Z6006,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2767 38),Z6763,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z390,Z3830,(R (R Z7535 u24 24) u88 88),Z390⟩,⟨Z1343,Z5300,Z1343,Z1343⟩,⟨(R Z2183 u108 108),(R (R Z6162 u74 74) u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3001 90),Z6917,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z688,Z4226,Z7649,Z688⟩,⟨Z1499,(R (R Z5598 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2377,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2377,Z2377⟩,⟨Z3197,(R Z7034 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,(R (R Z7212 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z924,Z4771,Z924,Z924⟩,⟨Z1911,Z5823,Z1911,Z1911⟩,⟨(R u113 Z2622 113),Z6690,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z244,Z3639,(R (R Z7407 u24 24) u88 88),Z244⟩,⟨Z1093,(R (R Z5153 u36 36) u100 100),Z1093,Z1093⟩,⟨(R Z2080 u102 102),Z6039,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R (R Z7554 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1382,(R Z5356 u86 86),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z6207,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4306 u86 86),Z7694,(R Z720 u74 74)⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6448,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7065 u74 74),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7236 u118 118),(R u65 Z67 65)⟩,⟨Z973,(R (R Z4849 u36 36) u100 100),Z973,Z973⟩,⟨(R u38 Z1933 38),Z5853,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2670 u36 36),Z6720,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3725,(R (R Z7492 u24 24) u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R Z5195 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,Z6080,Z2121,Z2121⟩,⟨(R (R Z2909 u88 88) u118 118),Z6835,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3982,Z7590,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1421 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,Z6256,Z2326,Z2326⟩,⟨Z3093,(R Z6969 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z747 79),Z4498,Z7750,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5712 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2503 u108 108),Z6543,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7097 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3531,(R (R Z7293 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1010,Z4890,Z1010,Z1010⟩,⟨Z2002,(R Z5947 u118 118),Z2002,Z2002⟩,⟨(R Z2699 u100 100),(R Z6739 u74 74),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3767,(R (R Z7513 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),(R (R Z5248 u36 36) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2145,(R Z6124 u74 74),Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R Z6884 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z618,Z4138,Z7615,Z618⟩,⟨Z1447,(R Z5417 u86 86),Z1447,Z1447⟩,⟨Z2352,(R (R Z6366 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3140 63),Z7000,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4564 u36 36) u100 100),Z7795,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5763 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6587,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R Z7143 u74 74) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7189,(R u65 Z19 65)⟩,⟨Z876,Z4678,Z876,Z876⟩,⟨Z1791,(R (R Z5783 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2569 113),(R Z6647 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3602,Z7344,(R u1 Z201 1)⟩,⟨Z1069,Z5125,Z1069,Z1069⟩,⟨Z2040,Z6015,Z2040,Z2040⟩,⟨Z2775,Z6784,Z2775,Z2775⟩⟩,⟨⟨(R Z400 u88 88),Z3843,(R (R Z7539 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1355,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1355,Z1355⟩,⟨(R Z2187 u74 74),Z6174,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u90 Z3007 90),Z6926,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z692,Z4250,Z7663,Z692⟩,⟨Z1504,(R (R Z5611 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2384,(R (R Z6400 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3202,(R (R (R Z7039 u24 24) u74 74) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7219,(R u1 Z37 1)⟩,⟨Z948,Z4782,Z948,Z948⟩,⟨(R Z1919 u102 102),Z5835,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2633 113),Z6700,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z261,Z3647,Z7411,Z261⟩,⟨(R Z1100 u24 24),Z5166,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2084,(R (R Z6047 u24 24) u88 88),Z2084,Z2084⟩,⟨Z2859,Z6808,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R (R (R Z7562 u24 24) u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1389,(R Z5365 u86 86),Z1389,Z1389⟩,⟨(R u44 Z2248 44),Z6218,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3057 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4332 u36 36) u100 100),Z7715,(R u15 Z726 15)⟩,⟨(R u90 Z1538 90),(R (R Z5669 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6460,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7254,Z88⟩,⟨Z980,(R (R Z4861 u36 36) u100 100),Z980,Z980⟩,⟨(R u38 Z1937 38),Z5859,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2678,Z6725,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z309 15),Z3732,(R (R Z7498 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1247,(R Z5201 u86 86),Z1247,Z1247⟩,⟨Z2133,(R Z6094 u118 118),Z2133,Z2133⟩,⟨(R u49 Z2914 49),Z6842,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4006,(R Z7595 u118 118),(R u79 Z551 79)⟩,⟨Z1427,(R Z5394 u86 86),Z1427,Z1427⟩,⟨Z2330,Z6299,Z2330,Z2330⟩,⟨Z3112,Z6979,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4514 u36 36) u100 100),(R Z7757 u118 118),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R (R Z5716 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),Z6558,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R Z7112 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,(R (R Z7307 u24 24) u88 88),Z139⟩,⟨(R Z1017 u88 88),(R Z5057 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2009,(R Z5959 u74 74),Z2009,Z2009⟩,⟨(R u49 Z2719 49),(R Z6744 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z357,Z3774,(R (R Z7518 u24 24) u88 88),Z357⟩,⟨(R u90 Z1321 90),Z5267,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2149 44),(R Z6134 u74 74),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2965,(R Z6891 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4152 u36 36) u100 100),Z7620,(R u79 Z645 79)⟩,⟨Z1470,(R (R Z5465 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u38 Z2359 38),(R (R Z6371 u24 24) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3154 127),Z7010,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4574 u36 36) u100 100),Z7807,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5767 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6595 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R Z7151 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3345,(R (R Z7203 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z887,Z4706,Z887,Z887⟩,⟨(R Z1813 u100 100),(R (R Z5787 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2576 113),Z6660,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3616,(R Z7395 u118 118),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5138 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,(R Z6023 u118 118),Z2050,Z2050⟩,⟨(R u63 Z2824 63),(R (R Z6794 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3854,(R (R (R Z7544 u24 24) u88 88) u118 118),(R Z405 u88 88)⟩,⟨Z1364,(R Z5340 u86 86),Z1364,Z1364⟩,⟨(R u44 Z2197 44),Z6194,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3011 90),(R (R Z6932 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z706,(R (R (R Z4274 u36 36) u86 86) u100 100),Z7682,Z706⟩,⟨Z1514,(R (R Z5615 u36 36) u100 100),Z1514,Z1514⟩,⟨Z2393,Z6414,Z2393,Z2393⟩,⟨Z3213,(R Z7044 u74 74),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z7224,(R u1 Z41 1)⟩,⟨Z952,(R Z4795 u86 86),Z952,Z952⟩,⟨(R u38 Z1925 38),Z5842,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2645,(R Z6710 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u38 Z267 38),Z3682,Z7434,(R u38 Z267 38)⟩,⟨(R Z1151 u24 24),Z5179,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,Z6063,Z2107,Z2107⟩,⟨(R Z2883 u24 24),Z6814,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3886,(R (R (R Z7566 u24 24) u88 88) u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨Z1394,(R Z5371 u86 86),Z1394,Z1394⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R Z6226 u118 118),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨Z3068,(R (R Z6956 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z734 15),Z4450,(R Z7730 u118 118),(R u15 Z734 15)⟩,⟨(R Z1550 u86 86),Z5694,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2454,Z6495,Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7271,(R u1 Z92 1)⟩,⟨Z990,(R (R Z4865 u36 36) u100 100),Z990,Z990⟩,⟨(R u38 Z1941 38),Z5864,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2686,Z6730,Z2686,Z2686⟩⟩,⟨⟨(R u79 Z328 79),Z3747,(R (R Z7502 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),(R Z5205 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2137 44),Z6100,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2927 49),(R Z6854 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u76 Z599 76),Z4022,Z7604,(R u76 Z599 76)⟩,⟨(R u90 Z1431 90),(R Z5402 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2342,Z6346,Z2342,Z2342⟩,⟨(R Z3120 u108 108),Z6988,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z755 79),Z4530,Z7765,(R u79 Z755 79)⟩,⟨Z1645,Z5736,Z1645,Z1645⟩,⟨(R u49 Z2524 49),(R Z6564 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R (R Z7126 u74 74) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3560,(R (R Z7313 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z1021 u88 88),(R (R Z5063 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2022,(R (R Z5974 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u113 Z2744 113),Z6749,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z375,Z3799,(R (R Z7523 u24 24) u88 88),Z375⟩,⟨(R u90 Z1329 90),(R (R Z5272 u36 36) u100 100),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2153,(R Z6144 u74 74),Z2153,Z2153⟩,⟨(R Z2987 u26 26),Z6902,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),Z4178,(R Z7628 u118 118),(R u79 Z656 79)⟩,⟨Z1482,(R (R Z5469 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u38 Z2363 38),(R (R Z6378 u24 24) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3165 127),Z7018,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4581 u36 36) u100 100),(R Z7828 u118 118),(R u79 Z793 79)⟩,⟨Z1758,(R (R Z5771 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2540 113),Z6604,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z7159 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3300 127),(R Z7171 u74 74),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4630,(R Z7849 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1763 u102 102),(R (R Z5776 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2545 49),(R Z6623 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3585,(R (R Z7319 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1045,Z5072,Z1045,Z1045⟩,⟨Z2029,Z5995,Z2029,Z2029⟩,⟨(R u38 Z2761 38),Z6757,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z380,Z3826,(R (R Z7530 u24 24) u88 88),Z380⟩,⟨(R u90 (R Z1339 u74 74) 90),Z5294,(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨Z2168,(R Z6155 u74 74),Z2168,Z2168⟩,⟨(R u90 Z2995 90),Z6914,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z669,Z4210,Z7644,Z669⟩,⟨Z1495,Z5495,Z1495,Z1495⟩,⟨(R u38 Z2368 38),(R (R Z6390 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3194,Z7026,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R (R Z7208 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R Z913 u86 86),(R (R Z4758 u36 36) u100 100),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u38 Z1873 38),Z5820,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2598 49),(R Z6668 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,(R (R Z7401 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1084,(R (R Z5150 u36 36) u100 100),Z1084,Z1084⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6032 u74 74),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z6799 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u1 Z415 1)⟩,⟨Z1375,(R Z5350 u86 86),Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z6200,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3035 63),(R Z6944 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z717,(R Z4298 u86 86),Z7689,Z717⟩,⟨(R Z1525 u26 26),Z5639,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2399 u102 102),Z6438,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3224 u118 118),(R (R Z7051 u74 74) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,Z7232,(R u65 Z62 65)⟩,⟨Z969,(R (R Z4828 u36 36) u100 100),Z969,Z969⟩,⟨(R u38 Z1930 38),Z5850,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2665,Z6716,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u102 102),Z3703,(R (R Z7489 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1171,Z5191,Z1171,Z1171⟩,⟨Z2113,Z6072,Z2113,Z2113⟩,⟨(R Z2906 u118 118),Z6829,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z3955,Z7584,(R u15 Z530 15)⟩,⟨(R (R Z1415 u12 12) u26 26),(R (R (R Z5377 u36 36) u86 86) u100 100),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2318,(R (R Z6238 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3086,Z6965,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4476 u36 36) u100 100),Z7742,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5709 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2496,Z6536,Z2496,Z2496⟩,⟨(R u127 Z3250 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R Z7290 u118 118),(R u65 Z117 65)⟩,⟨Z1004,Z4885,Z1004,Z1004⟩,⟨Z1978,Z5915,Z1978,Z1978⟩,⟨(R Z2696 u100 100),(R Z6736 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R (R (R Z7510 u24 24) u88 88) u118 118),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),(R (R Z5237 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2142,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z6879 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4046,Z7611,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5412 u86 86),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2348,(R (R Z6362 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3127 63),Z6997,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4550,Z7784,(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z5752,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2529 113),Z6578,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R (R Z7135 u74 74) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7178,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4654,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z5780 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2549 49),Z6631,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3594,Z7340,(R Z190 u100 100)⟩,⟨Z1063,(R (R Z5092 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u38 Z2034 38),Z6007,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2768,(R (R Z6765 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z392,Z3831,(R (R Z7536 u24 24) u88 88),Z392⟩,⟨Z1344,Z5303,Z1344,Z1344⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6163 u74 74) u118 118),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u90 Z3004 90),(R (R Z6918 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z689,Z4234,(R Z7650 u118 118),Z689⟩,⟨Z1500,Z5601,Z1500,Z1500⟩,⟨Z2378,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2378,Z2378⟩,⟨Z3199,Z7035,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R (R (R Z7213 u24 24) u88 88) u118 118),(R u65 Z34 65)⟩,⟨Z925,Z4773,Z925,Z925⟩,⟨Z1912,Z5826,Z1912,Z1912⟩,⟨(R u113 Z2623 113),Z6691,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z247,Z3641,(R (R Z7408 u24 24) u88 88),Z247⟩,⟨Z1094,(R (R Z5154 u36 36) u100 100),Z1094,Z1094⟩,⟨(R Z2081 u100 100),Z6042,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2850 127),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u65 Z447 65)⟩,⟨Z1383,(R Z5361 u86 86),Z1383,Z1383⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z721,(R Z4308 u86 86),(R Z7695 u118 118),Z721⟩,⟨(R u90 Z1532 90),(R (R Z5665 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6455,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u118 118),(R (R Z7066 u74 74) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,Z7241,(R u65 Z68 65)⟩,⟨Z974,Z4855,Z974,Z974⟩,⟨(R u38 Z1934 38),Z5854,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2671 u36 36),Z6721,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3726,(R (R Z7494 u24 24) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5196 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z6087,Z2122,Z2122⟩,⟨(R Z2910 u88 88),(R Z6837 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z3986 u86 86),Z7591,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u90 Z1422 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2327,Z6260,Z2327,Z2327⟩,⟨Z3099,Z6972,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z748 79),Z4502,(R Z7752 u118 118),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5713 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2504,Z6547,Z2504,Z2504⟩,⟨(R u127 Z3254 127),(R Z7099 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7294,(R u65 Z128 65)⟩,⟨Z1011,Z4891,Z1011,Z1011⟩,⟨Z2004,Z5954,Z2004,Z2004⟩,⟨Z2700,(R Z6740 u74 74),Z2700,Z2700⟩⟩,⟨⟨Z349,Z3769,(R (R Z7514 u24 24) u88 88),Z349⟩,⟨(R u90 Z1316 90),Z5257,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2146,(R Z6126 u74 74),Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R Z6885 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4142,(R Z7616 u118 118),(R u15 Z621 15)⟩,⟨Z1452,(R (R Z5433 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u38 Z2356 38),(R (R Z6367 u24 24) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3151 127),Z7001,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4566 u36 36) u100 100),(R Z7796 u118 118),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6590,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z7144 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z7190,(R u65 Z20 65)⟩,⟨Z877,Z4680,Z877,Z877⟩,⟨Z1808,(R (R Z5784 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2570 113),(R Z6648 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3613,Z7359,(R u1 Z211 1)⟩,⟨(R Z1070 u86 86),(R (R Z5128 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2044 38),Z6018,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2806,Z6785,Z2806,Z2806⟩⟩,⟨⟨(R Z402 u88 88),Z3847,(R (R Z7540 u24 24) u88 88),(R Z402 u88 88)⟩,⟨Z1356,(R Z5320 u86 86),Z1356,Z1356⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6178 u24 24) u88 88),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3008,Z6929,Z3008,Z3008⟩⟩,⟨⟨Z694,(R Z4262 u86 86),(R Z7665 u118 118),Z694⟩,⟨Z1508,(R (R Z5612 u36 36) u100 100),Z1508,Z1508⟩,⟨Z2386,Z6406,Z2386,Z2386⟩,⟨Z3203,(R Z7040 u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z7220,(R u1 Z38 1)⟩,⟨Z949,(R (R (R Z4789 u36 36) u86 86) u100 100),Z949,Z949⟩,⟨(R Z1920 u102 102),Z5839,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2634 113),(R Z6702 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3651,Z7419,(R u38 Z262 38)⟩,⟨Z1129,Z5170,Z1129,Z1129⟩,⟨Z2086,Z6050,Z2086,Z2086⟩,⟨Z2871,Z6810,Z2871,Z2871⟩⟩,⟨⟨(R Z455 u74 74),Z3882,(R (R Z7563 u24 24) u88 88),(R Z455 u74 74)⟩,⟨Z1390,(R Z5366 u86 86),Z1390,Z1390⟩,⟨(R u44 Z2254 44),Z6219,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3061 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4422,(R Z7716 u118 118),(R u15 Z728 15)⟩,⟨(R u90 Z1539 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7255 u118 118),(R u1 Z89 1)⟩,⟨Z984,(R (R Z4862 u36 36) u100 100),Z984,Z984⟩,⟨(R u38 Z1938 38),Z5860,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2680,Z6727,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z314 15),Z3735,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u15 Z314 15)⟩,⟨Z1248,(R Z5202 u86 86),Z1248,Z1248⟩,⟨Z2134,(R Z6095 u118 118),Z2134,Z2134⟩,⟨(R u49 Z2917 49),Z6844,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4010 u36 36) u100 100),Z7599,(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),(R Z5397 u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2338,Z6303,Z2338,Z2338⟩,⟨Z3115,(R Z6980 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4516 u36 36) u100 100),Z7758,(R u79 Z752 79)⟩,⟨Z1629,Z5726,Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6559,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z7115 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z141,Z3543,(R (R Z7308 u24 24) u88 88),Z141⟩,⟨(R Z1018 u88 88),Z5060,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2010,Z5962,Z2010,Z2010⟩,⟨(R u113 Z2738 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z360,Z3793,(R (R Z7519 u24 24) u88 88),Z360⟩,⟨(R u90 Z1323 90),(R (R Z5269 u36 36) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2150 44),(R Z6135 u74 74),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2968,(R Z6898 u74 74),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z646 79),Z4158,(R Z7621 u118 118),(R u79 Z646 79)⟩,⟨Z1471,(R (R Z5466 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2360,(R (R Z6372 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z7012,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4576 u36 36) u100 100),(R Z7817 u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5768 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6598,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z7155 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R (R Z7204 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),Z4710,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1814 u100 100),(R (R Z5788 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2577 113),Z6662,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3617,Z7396,(R u65 Z226 65)⟩,⟨Z1075,Z5141,Z1075,Z1075⟩,⟨Z2064,Z6026,Z2064,Z2064⟩,⟨(R u63 Z2826 63),(R (R Z6795 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3861,(R (R Z7545 u24 24) u88 88),Z406⟩,⟨Z1366,(R Z5341 u86 86),Z1366,Z1366⟩,⟨(R u44 Z2198 44),Z6195,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3012,Z6933,Z3012,Z3012⟩⟩,⟨⟨Z707,(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z7683 u118 118),Z707⟩,⟨Z1515,(R (R Z5616 u36 36) u100 100),Z1515,Z1515⟩,⟨(R Z2395 u102 102),Z6416,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3215,(R Z7045 u74 74),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z7226,(R u1 Z42 1)⟩,⟨Z964,(R Z4796 u86 86),Z964,Z964⟩,⟨(R u38 Z1926 38),Z5845,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2647,(R Z6712 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z268,Z3686,Z7441,Z268⟩,⟨(R Z1153 u24 24),Z5180,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z6064,Z2108,Z2108⟩,⟨(R Z2884 u24 24),Z6815,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3895,Z7578,(R (R Z483 u12 12) u26 26)⟩,⟨Z1399,(R Z5372 u86 86),Z1399,Z1399⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z6227 u118 118),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨Z3071,(R (R (R Z6957 u24 24) u88 88) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z735 15),Z4454,(R Z7732 u118 118),(R u15 Z735 15)⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R u44 Z2465 44),Z6519,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3242 63),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,Z7275,(R u1 Z104 1)⟩,⟨(R Z995 u24 24),(R (R Z4866 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1942 38),Z5869,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2688,(R Z6731 u74 74),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R (R Z7504 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),(R Z5206 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2138 44),(R Z6102 u74 74),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2930 49),(R Z6861 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z608 76),Z4026,Z7605,(R u76 Z608 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5403 u86 86),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2343,(R (R Z6350 u24 24) u88 88),Z2343,Z2343⟩,⟨(R Z3121 u108 108),(R Z6990 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z757 79),Z4534,(R Z7766 u118 118),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),Z5737,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2525 113),Z6566,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3263 127),(R Z7127 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3561,(R (R Z7314 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1022 u88 88),Z5067,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2024,(R (R Z5975 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u113 Z2745 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3800,(R (R Z7524 u24 24) u88 88),(R Z376 u24 24)⟩,⟨(R u90 Z1332 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2154,(R Z6146 u74 74),Z2154,Z2154⟩,⟨(R Z2988 u26 26),(R (R Z6903 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7629,(R u79 Z657 79)⟩,⟨Z1490,(R (R Z5470 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2364,(R (R Z6380 u24 24) u88 88),Z2364,Z2364⟩,⟨(R u127 Z3166 127),(R Z7020 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4582 u36 36) u100 100),Z7831,(R u79 Z794 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5772 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2541,Z6607,Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R (R Z7161 u74 74) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3316,(R (R Z7172 u74 74) u118 118),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4634,(R Z7852 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R (R Z5777 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6624 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3586,Z7321,(R u76 Z178 76)⟩,⟨Z1046,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1046,Z1046⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z2762,Z6761,Z2762,Z2762⟩⟩,⟨⟨Z383,Z3827,(R (R Z7532 u24 24) u88 88),Z383⟩,⟨(R u90 (R Z1340 u74 74) 90),Z5295,(R u90 (R Z1340 u74 74) 90),(R u90 (R Z1340 u74 74) 90)⟩,⟨Z2170,(R Z6158 u74 74),Z2170,Z2170⟩,⟨Z2997,(R Z6915 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z671,(R (R Z4214 u36 36) u100 100),Z7646,Z671⟩,⟨Z1496,(R (R Z5588 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2371,(R (R Z6391 u24 24) u88 88),Z2371,Z2371⟩,⟨Z3195,Z7031,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7209 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z917,Z4761,Z917,Z917⟩,⟨(R u38 Z1874 38),Z5821,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2610 49),Z6670,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3633,(R (R Z7404 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1085,(R (R Z5151 u36 36) u100 100),Z1085,Z1085⟩,⟨(R (R Z2078 u100 100) u102 102),Z6034,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z6800 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3873,(R (R Z7551 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1376,(R Z5352 u86 86),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z6202,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3037 63),Z6945,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4300 u86 86),Z7691,(R Z718 u74 74)⟩,⟨(R u90 Z1527 90),(R (R Z5653 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2400 u102 102),(R Z6444 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3225 u118 118),(R Z7052 u74 74),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7234,(R u65 Z64 65)⟩,⟨Z970,Z4836,Z970,Z970⟩,⟨(R u38 Z1931 38),Z5851,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2668 u36 36),(R (R Z6717 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3704,(R (R Z7490 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5192,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2115,Z6078,Z2115,Z2115⟩,⟨(R (R Z2907 u88 88) u118 118),Z6831,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3971,Z7585,(R u15 Z531 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2319,(R (R Z6240 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u44 Z3087 44),Z6967,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z745 79),Z4482,(R Z7746 u118 118),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5710 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2501 u108 108),Z6539,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3251 127),(R (R (R (R Z7093 u24 24) u74 74) u88 88) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,Z7291,(R u65 Z118 65)⟩,⟨Z1005,Z4886,Z1005,Z1005⟩,⟨Z1983,Z5930,Z1983,Z1983⟩,⟨(R Z2697 u100 100),(R Z6737 u74 74),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R (R Z7511 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1273,Z5240,Z1273,Z1273⟩,⟨Z2143,(R Z6119 u74 74),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6880,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4122,Z7612,(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1437 76),(R Z5413 u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u38 Z2350 38),(R (R Z6363 u24 24) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3128 63),Z6998,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4560 u36 36) u100 100),Z7791,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5761 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z7136 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R Z7186 u118 118),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4658,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5781 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2550 49),Z6632,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3595,(R Z7341 u118 118),Z194⟩,⟨Z1064,Z5116,Z1064,Z1064⟩,⟨Z2038,Z6008,Z2038,Z2038⟩,⟨(R u38 Z2769 38),(R (R Z6779 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z394,Z3832,(R (R (R Z7537 u24 24) u88 88) u118 118),Z394⟩,⟨Z1349,Z5307,Z1349,Z1349⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6166 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3005,Z6919,Z3005,Z3005⟩⟩,⟨⟨Z690,Z4238,Z7654,Z690⟩,⟨Z1502,(R (R Z5609 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2380,(R (R Z6398 u24 24) u88 88),Z2380,Z2380⟩,⟨Z3200,(R Z7036 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R (R Z7214 u24 24) u88 88),Z35⟩,⟨Z936,(R (R Z4774 u36 36) u100 100),Z936,Z936⟩,⟨Z1913,Z5827,Z1913,Z1913⟩,⟨(R u113 Z2624 113),(R Z6694 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z249,Z3642,(R (R (R Z7409 u24 24) u88 88) u118 118),Z249⟩,⟨Z1095,(R (R Z5155 u36 36) u100 100),Z1095,Z1095⟩,⟨(R (R Z2082 u100 100) u102 102),Z6043,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z6805 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R (R Z7556 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1387,(R Z5362 u86 86),Z1387,Z1387⟩,⟨(R u44 Z2243 44),Z6211,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3051 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4310 u86 86),Z7696,(R Z722 u74 74)⟩,⟨(R u90 Z1533 90),(R (R Z5667 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6456,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u118 118),(R (R (R Z7068 u24 24) u74 74) u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7245,(R u65 Z71 65)⟩,⟨Z978,Z4857,Z978,Z978⟩,⟨(R u38 Z1935 38),Z5857,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2672 u36 36),Z6722,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z300,Z3729,(R (R Z7495 u24 24) u88 88),Z300⟩,⟨Z1181,(R Z5197 u86 86),Z1181,Z1181⟩,⟨Z2130,Z6089,Z2130,Z2130⟩,⟨(R (R Z2911 u88 88) u118 118),Z6838,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3998,Z7593,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5391 u86 86),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2328,Z6279,Z2328,Z2328⟩,⟨Z3106,Z6974,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z749 79),Z4506,Z7753,(R u79 Z749 79)⟩,⟨Z1606,(R (R Z5714 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2505 u108 108),Z6548,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3255 127),(R Z7104 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,Z7295,(R u65 Z129 65)⟩,⟨Z1012,Z4892,Z1012,Z1012⟩,⟨Z2006,Z5955,Z2006,Z2006⟩,⟨(R u49 Z2706 49),(R Z6741 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3771,(R (R Z7515 u24 24) u88 88),Z353⟩,⟨(R u90 Z1318 90),(R (R Z5258 u36 36) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2147 44),(R Z6131 u74 74),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2956 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4146,Z7617,(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5444 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u38 Z2357 38),(R (R Z6368 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3152 127),Z7006,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4568 u36 36) u100 100),(R Z7801 u118 118),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5765 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6591,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7146 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z7195,(R u65 Z21 65)⟩,⟨(R Z885 u26 26),Z4694,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1809,(R (R Z5785 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2571 113),Z6652,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,(R Z7360 u118 118),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z5135,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2045 38),Z6019,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z2814 63),(R Z6791 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3848,(R (R Z7542 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1357,(R Z5323 u86 86),Z1357,Z1357⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R Z6930 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z695,(R Z4266 u86 86),Z7675,Z695⟩,⟨Z1509,(R (R Z5613 u36 36) u100 100),Z1509,Z1509⟩,⟨Z2387,Z6411,Z2387,Z2387⟩,⟨Z3209,(R Z7041 u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z7221,(R u1 Z39 1)⟩,⟨Z950,(R Z4791 u86 86),Z950,Z950⟩,⟨(R Z1922 u102 102),Z5840,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6703 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3661,(R Z7421 u118 118),(R u38 Z263 38)⟩,⟨Z1141,Z5176,Z1141,Z1141⟩,⟨Z2104,Z6052,Z2104,Z2104⟩,⟨(R Z2881 u24 24),Z6811,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3884,(R (R (R Z7564 u24 24) u88 88) u118 118),(R (R Z480 u12 12) u26 26)⟩,⟨Z1392,(R Z5368 u86 86),Z1392,Z1392⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6222,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3062 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4426,Z7717,(R u15 Z730 15)⟩,⟨Z1542,(R (R Z5671 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6486 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z7262,(R u1 Z90 1)⟩,⟨Z985,(R (R Z4863 u36 36) u100 100),Z985,Z985⟩,⟨(R u38 Z1939 38),Z5861,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2682,Z6728,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z317 15),Z3739,(R (R Z7500 u24 24) u88 88),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),(R Z5203 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2135,(R Z6096 u118 118),Z2135,Z2135⟩,⟨(R u49 Z2920 49),(R Z6846 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4012 u36 36) u100 100),Z7601,(R u79 Z556 79)⟩,⟨Z1429,(R Z5399 u86 86),Z1429,Z1429⟩,⟨Z2339,Z6311,Z2339,Z2339⟩,⟨(R Z3118 u108 108),Z6982,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4522,Z7763,(R u79 Z753 79)⟩,⟨(R Z1630 u24 24),Z5734,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6562 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z7118 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3553,(R (R Z7309 u24 24) u88 88),(R Z162 u12 12)⟩,⟨(R Z1019 u88 88),Z5061,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2015,Z5963,Z2015,Z2015⟩,⟨(R u113 Z2739 113),(R Z6747 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3794,(R (R (R Z7520 u24 24) u88 88) u118 118),Z366⟩,⟨(R u90 Z1325 90),(R (R Z5270 u36 36) u100 100),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2151 44),(R Z6139 u74 74),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2977,(R Z6900 u74 74),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z647 79),Z4170,Z7622,(R u79 Z647 79)⟩,⟨Z1478,(R (R Z5467 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2361,(R (R Z6373 u24 24) u88 88),Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z7014 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4578 u36 36) u100 100),Z7820,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1712,(R (R Z5769 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6600,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R (R Z7156 u74 74) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R (R Z7205 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z889 u26 26),Z4714,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1815 u100 100),Z5817,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2593 u118 118),Z6663,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R (R Z7398 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1081,Z5145,Z1081,Z1081⟩,⟨Z2065,Z6028,Z2065,Z2065⟩,⟨(R u127 Z2834 127),(R (R Z6796 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3862,(R (R Z7546 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1367,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1367,Z1367⟩,⟨Z2229,Z6196,Z2229,Z2229⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨Z711,(R Z4282 u86 86),(R Z7685 u118 118),Z711⟩,⟨Z1516,Z5626,Z1516,Z1516⟩,⟨(R Z2396 u102 102),Z6424,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3216,(R Z7046 u74 74),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7228,(R u1 Z43 1)⟩,⟨Z965,(R Z4797 u86 86),Z965,Z965⟩,⟨(R u38 Z1927 38),Z5846,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2652,(R Z6713 u74 74),Z2652,Z2652⟩⟩,⟨⟨Z275,Z3688,Z7445,Z275⟩,⟨(R Z1154 u24 24),Z5185,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,Z6068,Z2109,Z2109⟩,⟨(R Z2885 u24 24),(R Z6816 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3903,Z7579,(R Z484 u26 26)⟩,⟨Z1401,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1401,Z1401⟩,⟨Z2295,Z6230,Z2295,Z2295⟩,⟨Z3080,(R (R Z6958 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z741 15),Z4458,Z7733,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5702,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,Z6522,Z2478,Z2478⟩,⟨(R u63 Z3247 63),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z113,Z3517,Z7277,Z113⟩,⟨Z998,(R (R Z4867 u36 36) u100 100),Z998,Z998⟩,⟨(R u38 Z1943 38),Z5872,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2691,(R Z6733 u74 74),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R (R Z7505 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),(R Z5207 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2139 44),(R Z6108 u74 74),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2932 49),Z6862,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4030,Z7606,(R u76 (R Z612 u74 74) 76)⟩,⟨(R u90 Z1433 90),(R Z5404 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2344,(R (R Z6352 u24 24) u88 88),Z2344,Z2344⟩,⟨(R Z3122 u108 108),Z6993,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z760 15),Z4538,Z7767,(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),Z5739,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z7129 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3575,(R (R Z7316 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨Z1023,Z5068,Z1023,Z1023⟩,⟨Z2025,Z5978,Z2025,Z2025⟩,⟨(R Z2750 u118 118),Z6751,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z377 u24 24),Z3810,(R (R Z7527 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R u90 (R Z1335 u74 74) 90),(R (R Z5274 u36 36) u100 100),(R u90 (R Z1335 u74 74) 90),(R u90 (R Z1335 u74 74) 90)⟩,⟨Z2155,(R Z6147 u74 74),Z2155,Z2155⟩,⟨(R Z2989 u26 26),Z6905,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4190 u86 86),(R Z7630 u118 118),(R u79 Z658 79)⟩,⟨Z1491,(R (R Z5471 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u38 Z2365 38),(R (R Z6386 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3175,Z7021,Z3175,Z3175⟩⟩,⟨⟨Z811,(R (R Z4584 u36 36) u100 100),(R Z7832 u118 118),Z811⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5773 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7162 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7173,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4638,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1785,(R (R Z5778 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2547 49),Z6626,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3589,(R Z7330 u118 118),(R u76 Z181 76)⟩,⟨Z1048,(R Z5081 u86 86),Z1048,Z1048⟩,⟨(R u38 Z2032 38),Z5999,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2763 38),(R Z6762 u118 118),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨Z386,Z3829,(R (R Z7533 u24 24) u88 88),Z386⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨Z2179,(R Z6159 u74 74),Z2179,Z2179⟩,⟨(R u90 Z2998 90),Z6916,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z683,(R (R Z4216 u36 36) u100 100),Z7648,Z683⟩,⟨Z1497,Z5593,Z1497,Z1497⟩,⟨Z2375,(R (R Z6392 u24 24) u88 88),Z2375,Z2375⟩,⟨Z3196,(R Z7032 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R (R Z7211 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z922,Z4762,Z922,Z922⟩,⟨Z1897,Z5822,Z1897,Z1897⟩,⟨(R u113 Z2621 113),Z6672,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R (R Z7405 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1086,(R (R Z5152 u36 36) u100 100),Z1086,Z1086⟩,⟨(R (R Z2079 u100 100) u102 102),Z6035,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z6802 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R (R Z7553 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1381,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z6203,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4302 u86 86),Z7693,(R Z719 u74 74)⟩,⟨Z1529,Z5660,Z1529,Z1529⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3226,(R (R (R Z7054 u24 24) u74 74) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7235,(R u65 Z65 65)⟩,⟨Z972,(R (R Z4839 u36 36) u100 100),Z972,Z972⟩,⟨(R u38 Z1932 38),Z5852,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2669,Z6718,Z2669,Z2669⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3706,(R (R Z7491 u24 24) u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z5193 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2116,Z6079,Z2116,Z2116⟩,⟨(R (R Z2908 u88 88) u118 118),Z6833,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3978,(R Z7586 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1420 u12 12) u26 26),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2321,Z6255,Z2321,Z2321⟩,⟨(R u44 Z3091 44),Z6968,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z746 79),Z4486,Z7747,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2502 u108 108),Z6540,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3252 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3528,(R Z7292 u118 118),(R u65 Z126 65)⟩,⟨Z1006,Z4887,Z1006,Z1006⟩,⟨Z2001,Z5939,Z2001,Z2001⟩,⟨(R Z2698 u100 100),(R Z6738 u74 74),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R (R Z7512 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1287,Z5247,Z1287,Z1287⟩,⟨Z2144,(R Z6120 u74 74),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6883 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4126 u86 86),Z7614,(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u76 Z1439 76),(R Z5415 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2351,(R (R Z6364 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u63 Z3137 63),(R Z6999 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4562 u36 36) u100 100),(R Z7794 u118 118),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z7142 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,(R (R Z7188 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z864,Z4668,Z864,Z864⟩,⟨(R Z1789 u36 36),(R (R Z5782 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2551 49),Z6639,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3598,Z7343,(R u1 Z200 1)⟩,⟨Z1065,(R (R Z5117 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2039,Z6014,Z2039,Z2039⟩,⟨(R u38 Z2773 38),Z6783,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z397,Z3842,(R (R Z7538 u24 24) u88 88),Z397⟩,⟨Z1350,Z5311,Z1350,Z1350⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6168 u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u90 Z3006 90),Z6922,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z691,Z4246,Z7661,Z691⟩,⟨Z1503,(R (R Z5610 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2381,(R (R Z6399 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3201,(R Z7037 u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z7218,(R u1 Z36 1)⟩,⟨Z941,Z4780,Z941,Z941⟩,⟨(R Z1918 u102 102),Z5833,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6695 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3644,(R (R Z7410 u24 24) u88 88),(R u38 Z256 38)⟩,⟨Z1096,(R (R Z5156 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2083,(R (R Z6046 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2855,Z6807,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R (R Z7561 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1388,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1388,Z1388⟩,⟨(R u44 Z2245 44),Z6212,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3056 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4330 u36 36) u100 100),Z7712,(R Z723 u74 74)⟩,⟨Z1536,(R (R Z5668 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6459,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7072 u74 74),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3493,Z7251,(R Z87 u74 74)⟩,⟨Z979,(R (R Z4860 u36 36) u100 100),Z979,Z979⟩,⟨(R u38 Z1936 38),Z5858,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2673 u36 36),Z6723,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3730,(R (R Z7497 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1235,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨Z2131,Z6091,Z2131,Z2131⟩,⟨Z2912,Z6840,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z550 79),Z4002,Z7594,(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),(R Z5393 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2329,(R (R Z6294 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3108,Z6976,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z750 79),Z4510,Z7755,(R u79 Z750 79)⟩,⟨(R Z1627 u24 24),(R (R Z5715 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2509 49),Z6555,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7108 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R Z7305 u118 118),(R u65 Z130 65)⟩,⟨Z1016,Z4893,Z1016,Z1016⟩,⟨Z2007,(R Z5957 u74 74),Z2007,Z2007⟩,⟨(R u49 Z2707 49),(R Z6742 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z354,Z3773,(R (R Z7516 u24 24) u88 88),Z354⟩,⟨(R u90 Z1319 90),Z5261,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2148 44),(R Z6132 u74 74),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2958 113),(R Z6888 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4150 u36 36) u100 100),Z7619,(R u15 Z634 15)⟩,⟨Z1465,(R (R Z5454 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2358,(R (R Z6370 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3153 127),Z7009,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4572 u36 36) u100 100),(R Z7806 u118 118),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5766 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6594 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R (R Z7150 u74 74) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3342,(R (R Z7202 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z886 u26 26),Z4698,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1812 u100 100),(R (R Z5786 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),Z6659,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R Z7386 u118 118),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),Z5136,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2046 38),(R Z6022 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2815 63),(R (R Z6793 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3849,(R (R Z7543 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1361,(R Z5325 u86 86),Z1361,Z1361⟩,⟨(R u44 Z2191 44),Z6184,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3010 90),Z6931,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z705,(R Z4270 u86 86),(R Z7676 u118 118),Z705⟩,⟨Z1510,(R (R Z5614 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2390,Z6412,Z2390,Z2390⟩,⟨Z3210,(R Z7043 u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z7223,(R u1 Z40 1)⟩,⟨Z951,(R Z4792 u86 86),Z951,Z951⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6706,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z264,Z3680,(R Z7432 u118 118),Z264⟩,⟨Z1142,Z5177,Z1142,Z1142⟩,⟨Z2105,Z6062,Z2105,Z2105⟩,⟨(R Z2882 u24 24),Z6812,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z481 u12 12),Z3885,(R (R Z7565 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1393,(R Z5370 u86 86),Z1393,Z1393⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6223,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u127 Z3063 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4438,(R Z7728 u118 118),(R u15 Z732 15)⟩,⟨(R u90 Z1545 90),Z5691,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6487 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7264,(R u1 Z91 1)⟩,⟨Z986,(R (R Z4864 u36 36) u100 100),Z986,Z986⟩,⟨(R u38 Z1940 38),Z5862,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2684,(R Z6729 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3742,(R (R Z7501 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5204 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6847,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4018,Z7602,(R u79 Z557 79)⟩,⟨(R u76 Z1430 76),(R Z5401 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2341,Z6338,Z2341,Z2341⟩,⟨Z3119,Z6985,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z754 79),Z4526,(R Z7764 u118 118),(R u79 Z754 79)⟩,⟨(R Z1631 u24 24),Z5735,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2522 49),(R Z6563 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3260 127),(R Z7125 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3557,(R (R Z7310 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1020,Z5062,Z1020,Z1020⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6748,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3797,(R (R Z7521 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u90 Z1327 90),(R (R Z5271 u36 36) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2152 44),(R Z6143 u74 74),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,Z6901,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z648 79),Z4174,Z7627,(R u79 Z648 79)⟩,⟨Z1481,(R (R Z5468 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u38 Z2362 38),(R (R Z6375 u24 24) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3164 127),Z7015,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4580 u36 36) u100 100),Z7827,(R u79 Z792 79)⟩,⟨(R Z1736 u36 36),(R (R Z5770 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2539 113),Z6603,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3294 127),(R Z7157 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,(R (R Z7206 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u90 Z904 90),Z4718,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1817,Z5818,Z1817,Z1817⟩,⟨Z2594,(R Z6666 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R (R Z7399 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1082,Z5146,Z1082,Z1082⟩,⟨Z2066,(R Z6030 u74 74),Z2066,Z2066⟩,⟨(R u127 Z2837 127),(R (R Z6797 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,(R (R Z7548 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1369,(R Z5345 u86 86),Z1369,Z1369⟩,⟨Z2230,Z6198,Z2230,Z2230⟩,⟨(R u63 Z3023 63),Z6938,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z712,(R Z4286 u86 86),Z7686,Z712⟩,⟨Z1520,Z5634,Z1520,Z1520⟩,⟨Z2397,Z6428,Z2397,Z2397⟩,⟨Z3219,(R Z7047 u74 74),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,Z7229,(R u1 Z44 1)⟩,⟨Z966,(R (R Z4803 u36 36) u100 100),Z966,Z966⟩,⟨(R u38 Z1928 38),Z5847,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2656,Z6714,Z2656,Z2656⟩⟩,⟨⟨Z284,Z3697,Z7471,Z284⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨Z2110,Z6070,Z2110,Z2110⟩,⟨Z2891,Z6817,Z2891,Z2891⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3927,Z7581,(R (R Z485 u12 12) u26 26)⟩,⟨Z1403,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1403,Z1403⟩,⟨Z2300,Z6232,Z2300,Z2300⟩,⟨(R u44 Z3081 44),Z6961,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R Z7739 u118 118),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5706,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2494,Z6530,Z2494,Z2494⟩,⟨(R u127 Z3248 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z7280,(R u65 Z115 65)⟩,⟨Z999,Z4876,Z999,Z999⟩,⟨(R u38 Z1944 38),Z5879,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2694 u100 100),(R (R (R Z6734 u24 24) u74 74) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R (R Z7508 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),(R (R Z5212 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2140 44),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2940 113),(R Z6872 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4034,Z7608,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5406 u86 86),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2345,(R (R Z6354 u24 24) u88 88),Z2345,Z2345⟩,⟨(R Z3123 u108 108),Z6994,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z761 15),Z4542,(R Z7768 u118 118),(R u15 Z761 15)⟩,⟨Z1655,Z5740,Z1655,Z1655⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7131 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3581,(R (R Z7317 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨Z2027,Z5991,Z2027,Z2027⟩,⟨Z2755,Z6755,Z2755,Z2755⟩⟩,⟨⟨(R Z378 u24 24),Z3813,(R (R Z7528 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R (R Z5275 u36 36) u100 100),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨Z2156,(R Z6148 u74 74),Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z6907,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z659 79),Z4202,Z7631,(R u79 Z659 79)⟩,⟨Z1493,(R (R Z5472 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u38 Z2366 38),(R (R Z6387 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3177,Z7024,Z3177,Z3177⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4586 u36 36) u100 100),Z7839,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5774 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),Z6619,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z7169 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36349 ok36349)
