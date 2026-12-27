import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113262784905294) (lf 57349) (lf 57349)) (node (lf 127005875298439) (lf 927841584434233398) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311441748119) (lf 118759201898546) (lf 119311441748119) (lf 119311441748119)) (lf 3473695)) (node (node (lf 1138699) (lf 819749693805658136) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 981902372551442516) (lf 96218744414351) (lf 96218744414351)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 10182981046451145187332) (lf 783712105391308828) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685107357) (lf 111057050501194) (lf 12685107357) (lf 12685107357)) (lf 7449731119) (lf 89619862028304)) (node (node (lf 103364831715482) (lf 8265105207707556298792) (lf 103364831715482) (lf 103364831715482)) (node (lf 8634058124478159274122) (lf 114359142055956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 14020102025498287898684) (lf 107214061338670))) (node (node (node (lf 1335435) (lf 756683904919994384) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 8265069188806141919290) (lf 57728185999369) (lf 57728185999369)) (node (lf 67626206978123) (lf 108864805060676) (lf 67626206978123) (lf 67626206978123)) (lf 3326251)) (node (node (lf 9887652997286160605188) (lf 12214255640) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1499191) (lf 1564684) (lf 1499191) (lf 1499191)) (lf 7986798631) (lf 3228003)) (node (node (lf 31337759301653) (lf 119857237147676) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806208975238779568160) (lf 936823494652755976) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 13577380161132323209296) (lf 117660831105048)) (node (node (lf 1826977) (lf 102266124582956) (lf 1826977) (lf 1826977)) (node (lf 131405532717255) (lf 11408850980) (lf 131405532717255) (lf 131405532717255)) (lf 9445859000902036996286) (lf 1008913531129298998))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 981890277923520576) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133398294557) (lf 118761215164496) (lf 51133398294557) (lf 51133398294557)) (lf 3506491)) (node (node (lf 1187857) (lf 15033171992) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 103360468844580) (lf 35737953558569) (lf 35737953558569)) (lf 1621357445551800360) (lf 3482023)) (node (node (lf 3959660571) (lf 7084324435803647606824) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 294924) (lf 1613893) (lf 1613893)) (lf 7986896983) (lf 1080953531236483100)) (node (node (lf 4362346513) (lf 8265105209906579554348) (lf 4362346513) (lf 4362346513)) (node (lf 132505178595473) (lf 103360267517988) (lf 132505178595473) (lf 132505178595473)) (lf 3219847) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 85767544340504) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 16107044948) (lf 33538124849165) (lf 33538124849165)) (node (lf 1827023) (lf 945863679390810168) (lf 1827023) (lf 1827023)) (lf 3211591)) (node (node (lf 5570453523) (lf 1080987063388209176) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 14497079384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846250187) (lf 92369916026920)) (node (node (lf 1286173) (lf 837761897989619752) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 13959299084) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140753999036632) (lf 11544059948)) (node (node (lf 1466531) (lf 11677958190) (lf 1466531) (lf 1466531)) (node (lf 48933972369477) (lf 129753513033766) (lf 48933972369477) (lf 48933972369477)) (lf 3408145) (lf 15033983072)))) (node (node (node (node (lf 155655) (lf 1008923975214694486) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 100063880314934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571222) (lf 13556596792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195173)) (node (node (lf 5033517067) (lf 927836086473162776) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 123153624596564) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925315) (lf 3178845)) (node (node (lf 1237015) (lf 7600896313666168111132) (lf 1237015) (lf 1237015)) (node (lf 106115557073053) (lf 114355585384528) (lf 106115557073053) (lf 106115557073053)) (lf 16175194287) (lf 1008913528579162128)) (node (node (lf 270359) (lf 7084333445201925619756) (lf 270359) (lf 270359)) (node (lf 15906513093) (lf 127553281785876) (lf 15906513093) (lf 15906513093)) (lf 1007735) (lf 1080971124630487086))) (node (node (node (lf 7158066364012550996100) (lf 6198808649475800924176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 1008908579434659898) (lf 127554691580040) (lf 127554691580040)) (node (lf 138003407855819) (lf 118760409858116) (lf 138003407855819) (lf 138003407855819)) (lf 3457327)) (node (node (lf 3154255887) (lf 864793387331960856) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 882786897200971796) (lf 65424633258023) (lf 65424633258023)) (lf 15638257863) (lf 3211625)) (node (node (lf 48929945329673) (lf 7896134290838605381660) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624304800) (lf 93467615510536) (lf 106115624304800) (lf 106115624304800)) (lf 141303419347177) (lf 819744752848519196)) (node (node (lf 1826971) (lf 8265006130714777223212) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297806) (lf 12616957988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8658067521) (lf 864793393975787578))) (node (node (node (lf 1105927) (lf 8265006115321614434320) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 981890280205271104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725987057693) (lf 118761349382226) (lf 68725987057693) (lf 68725987057693)) (lf 3408193)) (node (node (lf 10035389081661512728584) (lf 963883575726948376) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1405154423445192728) (lf 891817740988891178) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16175145129) (lf 3449251)) (node (node (lf 6107127819) (lf 95668786282536) (lf 6107127819) (lf 6107127819)) (node (lf 11953940565910645915652) (lf 765703198936973324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023639) (lf 864783498371137576)) (node (node (lf 12953329821) (lf 7600878309163263246382) (lf 12953329821) (lf 12953329821)) (node (lf 132506252353681) (lf 1062957271447273508) (lf 132506252353681) (lf 132506252353681)) (lf 3326211) (lf 105564055699520))) (node (node (node (lf 22541129293829) (lf 85770228695064) (lf 22541129293829) (lf 22541129293829)) (node (lf 130304812884139) (lf 131955757547606) (lf 130304812884139) (lf 130304812884139)) (node (lf 106390194929471084095537184) (lf 1062968266563715128) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3162443)) (node (node (lf 14161191059) (lf 6862945485923151052828) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 15570821224) (lf 35738222026781) (lf 35738222026781)) (lf 68727060930667) (lf 756694357259911184)) (node (node (lf 51131384569877) (lf 864783495753891880) (lf 51131384569877) (lf 51131384569877)) (node (lf 58829979639883) (lf 15838576652) (lf 58829979639883) (lf 58829979639883)) (lf 8389615675) (lf 981879287706239020)) (node (node (lf 10773348921001831055364) (lf 102266795671606) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734814781461) (lf 107763548586026) (lf 46734814781461) (lf 46734814781461)) (lf 3522833) (lf 1335420)))) (node (node (node (node (lf 1204357) (lf 1080983768276009050) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287348821) (lf 753720) (lf 53332287348821) (lf 53332287348821)) (lf 3326245)) (node (node (lf 909820593553129611) (lf 1080958476085461016) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12550856883) (lf 105012487553032) (lf 12550856883) (lf 12550856883)) (lf 7047258181) (lf 3408225)) (node (node (lf 5838921751) (lf 7600923335263932383260) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 127550328922204) (lf 516155) (lf 516155)) (lf 16040911023) (lf 107212048400400)) (node (node (lf 221199) (lf 783720901484331052) (lf 221199) (lf 221199)) (node (lf 15839346884) (lf 972858889278521364) (lf 15839346884) (lf 15839346884)) (lf 2105595) (lf 864791194952532022))) (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (node (lf 999919527894007962) (lf 114362497499206) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309875)) (node (node (lf 9731956871) (lf 102262903357464) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 936830092729516052) (lf 100617327796375) (lf 100617327796375)) (lf 16577781959) (lf 3195245)) (node (node (lf 84626873552489231146975240) (lf 1008892084881096732) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 114358336749576) (lf 565315) (lf 565315)) (lf 1153054011731837160) (lf 13087506460)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (node (lf 62128917192783) (lf 13959299108) (lf 62128917192783) (lf 62128917192783)) (lf 2105585) (lf 927848738104918074))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 13825114190) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1826911) (lf 14496268376) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 87970662170760) (lf 119852807913496) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 1564728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315742763) (lf 3391869)) (node (node (lf 12550643867) (lf 100066832859176) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854511682) (lf 936842186350477324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577650871) (lf 13087604776)) (node (node (lf 15101075617) (lf 105564793733166) (lf 15101075617) (lf 15101075617)) (node (lf 47834460741651) (lf 1062977062656868388) (lf 47834460741651) (lf 47834460741651)) (lf 3293449) (lf 105564056027200))) (node (node (node (lf 92918464454791) (lf 864783491727163416) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989961386) (lf 14630748250) (lf 129754989961386) (lf 129754989961386)) (node (lf 1013431976446263456) (lf 7969930296323065118788) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293515)) (node (node (lf 14161240211) (lf 8264898035527627112476) (lf 14161240211) (lf 14161240211)) (node (lf 35738221912093) (lf 909830485197799484) (lf 35738221912093) (lf 35738221912093)) (lf 13429788191944845590572) (lf 878301992559493136)) (node (node (lf 85837127663781805736280084) (lf 119858042454056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519691862294538) (lf 882786895388770324) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846250171) (lf 94568939749420)) (node (node (lf 88859811120682653817520134) (lf 864791192335286326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995510293) (lf 127554758180906) (lf 51132995510293) (lf 51132995510293)) (lf 3375385) (lf 963883583041880142)))) (node (node (node (node (lf 1204359) (lf 123156242071648) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 8855301948771138011194) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101272279) (lf 114361826410556) (lf 15101272279) (lf 15101272279)) (lf 3326247)) (node (node (lf 9887580933094851559428) (lf 927837185984806936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548467) (lf 846751503112175624) (lf 1548467) (lf 1548467)) (lf 6778560549) (lf 3514795)) (node (node (lf 14429642887) (lf 8855301932278463594524) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 666607514057605128) (lf 1564859) (lf 1564859)) (lf 62129722695761) (lf 105564055535640)) (node (node (lf 1319067) (lf 819749695819005996) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 945837291782946836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056431) (lf 927848737836482614))) (node (node (node (lf 4630618117) (lf 756683910557270032) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 927847081992372288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555817045) (lf 114362765934666) (lf 53332555817045) (lf 53332555817045)) (lf 3277113)) (node (node (lf 13892706443) (lf 105561438289944) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161190) (lf 1044916484390510612) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1908841) (lf 3285391)) (node (node (lf 84628054252200188107210760) (lf 981870488995971100) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (lf 1153054011597586640) (lf 981874339434151964)) (node (node (lf 6509830173) (lf 8043708252224643252268) (lf 6509830173) (lf 6509830173)) (node (lf 15101206735) (lf 15570108452) (lf 15101206735) (lf 15101206735)) (lf 17248952513) (lf 1080966176089964602))) (node (node (node (lf 11208351879) (lf 837755296490422296) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 131955220676686) (lf 59926403964965) (lf 59926403964965)) (node (lf 778319) (lf 15838576732) (lf 778319) (lf 778319)) (lf 3260741)) (node (node (lf 114359947894920) (lf 1008923970718318616) (lf 114359947894920) (lf 114359947894920)) (node (lf 102816351084699) (lf 13289119814) (lf 102816351084699) (lf 102816351084699)) (lf 15906726091) (lf 3383707)) (node (node (lf 12550627467) (lf 7084387486198430908456) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 12616957964) (lf 118211393151111) (lf 118211393151111)) (lf 2105577) (lf 92369916493864)) (node (node (lf 352291) (lf 117659421818926) (lf 352291) (lf 352291)) (node (lf 981902380672499858) (lf 107763280150566) (lf 981902380672499858) (lf 981902380672499858)) (lf 3244301) (lf 14362894422))) (node (node (node (lf 756683911430455428) (lf 963862685005709336) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328850567594852390) (lf 963883575726997582) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 843877) (lf 3539279)) (node (node (lf 46731190542357) (lf 6715398554930970476572) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 108858027245638) (lf 12953559227) (lf 12953559227)) (lf 131957302050988) (lf 10939924496)) (node (node (lf 103914654638229) (lf 927833887852838952) (lf 103914654638229) (lf 103914654638229)) (node (lf 14698504331) (lf 9932570644) (lf 14698504331) (lf 14698504331)) (lf 14020102025499227553884) (lf 11678277678)) (node (node (lf 100616656707719) (lf 119858981978166) (lf 100616656707719) (lf 100616656707719)) (node (lf 48934106488855) (lf 8707800044979138199594) (lf 48934106488855) (lf 48934106488855)) (lf 3473693) (lf 1008919579315667022))))) (node (node (node (node (node (lf 90117) (lf 117660831105108) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 8265069186607118663734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311441649815) (lf 12616958008) (lf 119311441649815) (lf 119311441649815)) (lf 3490079)) (node (node (lf 2885787659) (lf 837764092583575576) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 117656066375764) (lf 131403384971431) (lf 131403384971431)) (lf 1925351) (lf 3473755)) (node (node (lf 10537312403) (lf 819740899725983772) (lf 10537312403) (lf 10537312403)) (node (lf 103916399599773) (lf 1044946171204460618) (lf 103916399599773) (lf 103916399599773)) (lf 16175194347) (lf 981874338628845584)) (node (node (lf 103364630364308) (lf 1008898683830009896) (lf 103364630364308) (lf 103364630364308)) (node (lf 14027415749) (lf 115458653700116) (lf 14027415749) (lf 14027415749)) (lf 1056891) (lf 963877534318641198))) (node (node (node (lf 1597579) (lf 774698303697911824) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 927843786141843514) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133398212635) (lf 111063828348996) (lf 51133398212635) (lf 51133398212635)) (lf 3359023)) (node (node (lf 1171471) (lf 100061195714584) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 778252) (lf 31339772796967) (lf 31339772796967)) (lf 6912794663) (lf 3309923)) (node (node (lf 31337759301641) (lf 123155772080156) (lf 31337759301641) (lf 31337759301641)) (node (lf 96718788228421268288241696) (lf 972852292208590856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132507192107241) (lf 123156241842200)) (node (node (lf 1269911) (lf 837764094328520748) (lf 1269911) (lf 1269911)) (node (lf 131405532684431) (lf 936842186350477348) (lf 131405532684431) (lf 131405532684431)) (lf 2105473) (lf 1080963977066709046))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 1080969471202066496) (lf 129205167038635) (lf 129205167038635)) (node (lf 68725718605853) (lf 13959397456) (lf 68725718605853) (lf 68725718605853)) (lf 3522875)) (node (node (lf 9346855575561) (lf 16107044888) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 114355585286180) (lf 35737953558553) (lf 35737953558553)) (lf 1621357445551783976) (lf 3506545)) (node (node (lf 6107144219) (lf 94569274638376) (lf 6107144219) (lf 6107144219)) (node (lf 1459221260487139394) (lf 3758391308) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7986896951) (lf 89620667662364)) (node (node (lf 6509830161) (lf 1008900882853265452) (lf 6509830161) (lf 6509830161)) (node (lf 16175079633) (lf 945863679390810148) (lf 16175079633) (lf 16175079633)) (lf 3227907) (lf 12885450816))) (node (node (node (lf 1122313) (lf 981870486713761816) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 1015892) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843297) (lf 972885277557686328) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 10134659219) (lf 123153624596504) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1564764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250155) (lf 89619861536784)) (node (node (lf 51129237069837) (lf 105564391079976) (lf 51129237069837) (lf 51129237069837)) (node (lf 1035945575395639430) (lf 14496235532) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056315) (lf 13087637548)) (node (node (lf 10773096719422698307588) (lf 8265069182209072152622) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933972369429) (lf 8560226090190170095654) (lf 48933972369429) (lf 48933972369429)) (lf 3440913) (lf 16107044899)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923977362178134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8265105215404137693238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061472918) (lf 13959299128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227941)) (node (node (lf 11476787339) (lf 94563637493784) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 8265123247394833252438) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1925283) (lf 3277149)) (node (node (lf 3691192343) (lf 837755298235498524) (lf 3691192343) (lf 3691192343)) (node (lf 12684992669) (lf 1062963868517261392) (lf 12684992669) (lf 12684992669)) (lf 16040943823) (lf 1080953530431176720)) (node (node (lf 270351) (lf 95669054717996) (lf 270351) (lf 270351)) (node (lf 13960298692) (lf 129752305074196) (lf 13960298692) (lf 13960298692)) (lf 1007727) (lf 107214061666350))) (node (node (node (lf 1089541) (lf 7084252365015470014480) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 113262583201856) (lf 127554691580040) (lf 127554691580040)) (node (lf 138003407855771) (lf 13154091076) (lf 138003407855771) (lf 138003407855771)) (lf 3506479)) (node (node (lf 5301739535) (lf 12482723864) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258007) (lf 891794096455729172) (lf 65424633258007) (lf 65424633258007)) (lf 15638257831) (lf 3309929)) (node (node (lf 48932092846101) (lf 8265069172313467502620) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922748) (lf 97865662087176) (lf 140750441922748) (lf 140750441922748)) (lf 132507057856721) (lf 837759151358033948)) (node (node (lf 1237135) (lf 864785694777147436) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125265038) (lf 13153894436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8657969249) (lf 12483584058))) (node (node (node (lf 2617319431) (lf 113259361976336) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 8855446067257749012544) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 68725718556701) (lf 14093615186) (lf 68725718556701) (lf 68725718556701)) (lf 3440961)) (node (node (lf 10035389081661512712200) (lf 1008919572671741976) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1531963) (lf 936853737262678058) (lf 1531963) (lf 1531963)) (lf 131957033582760) (lf 3187075)) (node (node (lf 6107389979) (lf 783718699776720936) (lf 6107389979) (lf 6107389979)) (node (lf 13222035588) (lf 11140382732) (lf 13222035588) (lf 13222035588)) (lf 2023607) (lf 11274616867)) (node (node (lf 15100813469) (lf 8264961095818015064110) (lf 15100813469) (lf 15100813469)) (node (lf 1080987069898670224) (lf 972891874627551268) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3350935) (lf 981890282822516800))) (node (node (node (lf 22541666230281) (lf 774711497837576216) (lf 22541666230281) (lf 22541666230281)) (node (lf 12617883818) (lf 14362312790) (lf 12617883818) (lf 12617883818)) (node (lf 106390194929471084095471648) (lf 882808887232200764) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3195211)) (node (node (lf 12013723795) (lf 7084306414808068325404) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 15839256684) (lf 68723839311931) (lf 68723839311931)) (lf 68727060930661) (lf 774708755769425936)) (node (node (lf 51131384569869) (lf 113260972589096) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081278475) (lf 103360267517964) (lf 50033081278475) (lf 50033081278475)) (lf 8255332443) (lf 1008900885470511148)) (node (node (lf 10773348923200854310916) (lf 8855274924974350483510) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076869) (lf 114360618450986) (lf 51133264076869) (lf 51133264076869)) (lf 3277077) (lf 1597564)))) (node (node (node (node (lf 1335429) (lf 119857707188314) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 7600923351756606799930) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106603545) (lf 15570108472) (lf 48934106603545) (lf 48934106603545)) (lf 3162407)) (node (node (lf 15944059559947) (lf 94566321848344) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282388627) (lf 860280996443275272) (lf 12282388627) (lf 12282388627)) (lf 7047258149) (lf 3440993)) (node (node (lf 12282159251) (lf 864776895999770652) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9126903816) (lf 516151) (lf 516151)) (lf 16040714415) (lf 94568939094040)) (node (node (lf 778267) (lf 7084369473998944649260) (lf 778267) (lf 778267)) (node (lf 15839396036) (lf 7748515297854340235284) (lf 15839396036) (lf 15839396036)) (lf 2105591) (lf 12215148598))) (node (node (node (lf 4630585349) (lf 756683907872915472) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 123158187999296) (lf 32438747504683) (lf 32438747504683)) (node (lf 1126021967331868826) (lf 118760544075846) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326259)) (node (node (lf 11745239183) (lf 12885426200) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 945837291984273428) (lf 135801968418983) (lf 135801968418983)) (lf 16577781927) (lf 3244397)) (node (node (lf 84628054144109948558278664) (lf 85770229153820) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 581699) (lf 118756383326216) (lf 581699) (lf 581699)) (lf 1085498367919587536) (lf 927831143905607708)) (node (node (lf 2214830105) (lf 123156845821996) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 14093533220) (lf 53331750412305) (lf 53331750412305)) (lf 2105569) (lf 963877535123947578))) (node (node (node (lf 10134560903) (lf 9664692240) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 117661569302606) (lf 1417261) (lf 1417261)) (node (lf 794719) (lf 127557845188696) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 114358941237384) (lf 123151745450008) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550600218) (lf 12819333180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7181262891) (lf 3416479)) (node (node (lf 14698127515) (lf 819747496795750440) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106338197510) (lf 93464662720524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023657) (lf 927848736896958504)) (node (node (lf 1335331) (lf 8265006131814288850990) (lf 1335331) (lf 1335331)) (node (lf 63227757748243) (lf 93469628776486) (lf 63227757748243) (lf 63227757748243)) (lf 3326217) (lf 13825761358))) (node (node (node (lf 92918464454789) (lf 11274616856) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754989961386) (lf 131956428636256) (lf 129754989961386) (lf 129754989961386)) (node (lf 1153045214564909216) (lf 8707908145663846449220) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342667)) (node (node (lf 14161436819) (lf 756690507627036700) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311917) (lf 936856481008582724) (lf 68723839311917) (lf 68723839311917)) (lf 16175177963) (lf 837759150552727568)) (node (node (lf 85837127663781805736280076) (lf 123156577386536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698537163) (lf 945837291111481364) (lf 14698537163) (lf 14698537163)) (lf 16846119099) (lf 878301994572759086)) (node (node (lf 100617059377319) (lf 113261912113206) (lf 100617059377319) (lf 100617059377319)) (node (lf 1761367) (lf 129753781469226) (lf 1761367) (lf 1761367)) (lf 3424537) (lf 981897979403911246)))) (node (node (node (node (lf 1335431) (lf 123158389555296) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 123157785346106) (lf 31338833158153) (lf 31338833158153)) (node (lf 15034163414) (lf 12617220156) (lf 15034163414) (lf 15034163414)) (lf 3162411)) (node (node (lf 9887652990688889487364) (lf 1008901980485435416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466517) (lf 936823495659749384) (lf 1466517) (lf 1466517)) (lf 7047274567) (lf 3539297)) (node (node (lf 14429905047) (lf 864776898684125212) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 81372987424776) (lf 1564855) (lf 1564855)) (lf 111225898279995991999184976) (lf 1597464)) (node (node (lf 1319063) (lf 8264961094718503436332) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 8707836061681529323540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023663) (lf 107214598209590))) (node (node (node (lf 2483200005) (lf 6420241635954756255760) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 7896134310629814681664) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725987057755) (lf 118760812511306) (lf 68725987057755) (lf 68725987057755)) (lf 3359035)) (node (node (lf 11745222791) (lf 13825064984) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 1062930883168428052) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1621357445551800420) (lf 3375473)) (node (node (lf 84628054252200188107194376) (lf 1008892086760243228) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630403) (lf 882780298319167496) (lf 1630403) (lf 1630403)) (lf 7986896947) (lf 981891931620196380)) (node (node (lf 2214797329) (lf 963864884029325356) (lf 2214797329) (lf 2214797329)) (node (lf 16174948559) (lf 15838576676) (lf 16174948559) (lf 16174948559)) (lf 17248821441) (lf 1080971125435793466))) (node (node (node (lf 13355835527) (lf 864776894657298456) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 13825441870) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843423) (lf 129757942218856) (lf 1843423) (lf 1843423)) (lf 3293509)) (node (node (lf 3422724115) (lf 1008926169741606936) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 13557555274) (lf 138001260109995) (lf 138001260109995)) (lf 15906726059) (lf 3473791)) (node (node (lf 14698111115) (lf 102265856147496) (lf 14698111115) (lf 14698111115)) (node (lf 127007486173319) (lf 13153894412) (lf 127007486173319) (lf 127007486173319)) (lf 2105561) (lf 819749701120606252)) (node (node (lf 417827) (lf 119858445107246) (lf 417827) (lf 417827)) (node (lf 117661905731730) (lf 114360350015526) (lf 117661905731730) (lf 117661905731730)) (lf 3293453) (lf 14631067738))) (node (node (node (lf 92368171745412) (lf 1008898681950502936) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142328850567594852366) (lf 1008919572671791182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 942181) (lf 3162451)) (node (node (lf 10182728842672787832836) (lf 7084333436405832597532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115557187757) (lf 936859785985917002) (lf 106115557187757) (lf 106115557187757)) (lf 1957999) (lf 13087408144)) (node (node (lf 846764701413228692) (lf 927833890537193512) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15772246155) (lf 103364025614356) (lf 15772246155) (lf 15772246155)) (lf 14020102025499227553852) (lf 11677491246)) (node (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (node (lf 103367511432038939215151126) (lf 11945836594) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077) (lf 1080977171206242382))))) (node (node (node (node (node (lf 155653) (lf 13087244372) (lf 155653) (lf 155653)) (node (lf 8486322024707362447522) (lf 1008906378532257846) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118211661586583) (lf 13153894456) (lf 118211661586583) (lf 118211661586583)) (lf 3522847)) (node (node (lf 5033271307) (lf 864785690750451736) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 1008926169741606996) (lf 855780147877691534) (lf 855780147877691534)) (lf 1892547) (lf 3490139)) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 945870283775557712) (lf 12953559213) (lf 12953559213)) (lf 16175194343) (lf 981891930814890000)) (node (node (lf 103364831715476) (lf 6715398563727063498796) (lf 103364831715476) (lf 103364831715476)) (node (lf 15906513099) (lf 118757188632596) (lf 15906513099) (lf 15906513099)) (lf 1056887) (lf 981891932828155950))) (node (node (node (lf 1335443) (lf 864770297587499024) (lf 1335443) (lf 1335443)) (node (lf 11342758024) (lf 102262903570490) (lf 11342758024) (lf 11342758024)) (node (lf 104576584825608357357961242) (lf 114362363281476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408175)) (node (node (lf 1140973579) (lf 1080963973643681816) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796951) (lf 81370236092436) (lf 31339772796951) (lf 31339772796951)) (lf 16040927463) (lf 3342691)) (node (node (lf 48929945346057) (lf 131951865233436) (lf 48929945346057) (lf 48929945346057)) (node (lf 11806492703664705601568) (lf 91268592222216) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 132507192107217) (lf 131952334995480)) (node (node (lf 1269903) (lf 105564659515436) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125297862) (lf 93464662720548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8658067569) (lf 100066497888310))) (node (node (node (lf 13221666949) (lf 8855220860888101011472) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498123) (lf 105561438453824) (lf 129204227498123) (lf 129204227498123)) (node (lf 68725987057749) (lf 127557308317776) (lf 68725987057749) (lf 68725987057749)) (lf 3350935)) (node (node (lf 44531361882121) (lf 1015832) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772715033) (lf 12819152934) (lf 31339772715033) (lf 31339772715033)) (lf 16175145191) (lf 3539313)) (node (node (lf 3959644179) (lf 8264916056523206393896) (lf 3959644179) (lf 3959644179)) (node (lf 1459212463387459588) (lf 114354578292748) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7986667575) (lf 774711505823563816)) (node (node (lf 6510092321) (lf 6863008546213539004462) (lf 6510092321) (lf 6510092321)) (node (lf 15101206673) (lf 107758314094628) (lf 15101206673) (lf 15101206673)) (lf 3293443) (lf 13087801408))) (node (node (node (lf 13745036271623) (lf 1008892084880637976) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 119861129461846) (lf 59926403915789) (lf 59926403915789)) (node (lf 106390194929471084095537232) (lf 972892974139195448) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3293511)) (node (node (lf 10403094675) (lf 131949717749784) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 778332) (lf 1548349) (lf 1548349)) (lf 15772246187) (lf 734172510832263184)) (node (node (lf 33537050976269) (lf 864783493069537320) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 753676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389615731) (lf 927836092177694764)) (node (node (lf 10773348923201055662114) (lf 8855446057362144362542) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51132995625029) (lf 11408965674) (lf 51132995625029) (lf 51132995625029)) (lf 3457297) (lf 16107462768)))) (node (node (node (node (lf 1106053) (lf 1008926174237950042) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8855446061760190873654) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 14093533240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260709)) (node (node (lf 11476885643) (lf 963864884028997656) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1008923972597448790) (lf 1466419) (lf 1466419)) (lf 128658297077922) (lf 3318163)) (node (node (lf 5838675991) (lf 8264979100320919928860) (lf 5838675991) (lf 5838675991)) (node (lf 864795044787617948) (lf 115455097012306) (lf 864795044787617948) (lf 864795044787617948)) (lf 16040943791) (lf 1080971122617221136)) (node (node (lf 778273) (lf 7600842279266732589100) (lf 778273) (lf 778273)) (node (lf 129756332376260) (lf 882786895388934164) (lf 129756332376260) (lf 129756332376260)) (lf 1007711) (lf 837769597188259894))) (node (node (node (lf 872488965) (lf 6862945479326081286160) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 12885590080) (lf 127554691580040) (lf 127554691580040)) (node (lf 138003407790235) (lf 127556503011396) (lf 138003407790235) (lf 138003407790235)) (lf 3522863)) (node (node (lf 5301985295) (lf 1008908577555300376) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 909808494965243924) (lf 65424633159703) (lf 65424633159703)) (lf 16040911047) (lf 3342697)) (node (node (lf 31338296188937) (lf 927827293467426844) (lf 31338296188937) (lf 31338296188937)) (node (lf 1153027620231151776) (lf 9127264264) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 141303419347153) (lf 864780749122306076)) (node (node (lf 1564815) (lf 113261241024556) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 13288128548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8657969217) (lf 13087752250))) (node (node (node (lf 4764803079) (lf 9664364560) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 1008911877969543232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12839366271999406669852) (lf 127557442535506) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3473729)) (node (node (lf 114908697059465) (lf 1080977167783411736) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439015923739) (lf 936842187357421610) (lf 32439015923739) (lf 32439015923739)) (lf 1925227) (lf 3219847)) (node (node (lf 10537361555) (lf 8264925063722461151272) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 11408850956) (lf 1630279) (lf 1630279)) (lf 16577781975) (lf 11275624488)) (node (node (lf 12953329809) (lf 819750798014988334) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 1044949469739221028) (lf 50033618231379) (lf 50033618231379)) (lf 3178761) (lf 1008911880586788928))) (node (node (node (lf 9740061023700435124228) (lf 819747494782369816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 123159932829786) (lf 129754989961386) (lf 129754989961386)) (node (lf 106390194929471083827036192) (lf 936852082760745020) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3244363)) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 936846585403932722) (lf 68723570860077) (lf 68723570860077)) (lf 68727060930605) (lf 878297594512916496)) (node (node (lf 85835946946058649289785356) (lf 11274977320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175256455500754599946) (lf 9932406804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8255135803) (lf 1008913530458210348)) (node (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 51133264076821) (lf 118758665027626) (lf 51133264076821) (lf 51133264076821)) (lf 3293461) (lf 113262784577614)))) (node (node (node (node (lf 1597573) (lf 119859854671962) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 864793388674187322) (lf 31338833174537) (lf 31338833174537)) (node (lf 53332287348761) (lf 15838576696) (lf 53332287348761) (lf 53332287348761)) (lf 3227943)) (node (node (lf 15944059559941) (lf 837765192095219736) (lf 15944059559941) (lf 15944059559941)) (node (lf 837769598262853778) (lf 12818907144) (lf 837769598262853778) (lf 837769598262853778)) (lf 7315693637) (lf 3473761)) (node (node (lf 14429642899) (lf 8043645193033766928412) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 882780298318807048) (lf 516143) (lf 516143)) (lf 8855513644349823500462) (lf 107213926793240)) (node (node (lf 188431) (lf 100067101294636) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 882786896999645204) (lf 1695823) (lf 1695823)) (lf 2105583) (lf 13087719478))) (node (node (node (lf 1409392645) (lf 8043537100045640073232) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 131954281152576) (lf 58827831894059) (lf 58827831894059)) (node (lf 1126021967331803290) (lf 13288308806) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3359031)) (node (node (lf 13892722831) (lf 1008911876090232856) (lf 13892722831) (lf 13892722831)) (node (lf 135801968320663) (lf 972858889748545556) (lf 135801968320663) (lf 135801968320663)) (lf 15503777959) (lf 3309933)) (node (node (lf 84628054252200188107210772) (lf 8265105201110486532124) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 614467) (lf 9127559176) (lf 614467) (lf 614467)) (lf 1153054011731837136) (lf 927848736091652124)) (node (node (lf 2214830097) (lf 131952938975276) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 14496235556) (lf 62127843434513) (lf 62127843434513)) (lf 2105537) (lf 1008908582051905594))) (node (node (node (lf 11208302727) (lf 756690501989793816) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 119860592590926) (lf 33538124898341) (lf 33538124898341)) (node (lf 778331) (lf 129756868477016) (lf 778331) (lf 778331)) (lf 3178821)) (node (node (lf 114359947894926) (lf 131948912214040) (lf 114359947894926) (lf 114359947894926)) (node (lf 94905178124557991190806554) (lf 13154902084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040960235) (lf 3539325)) (node (node (lf 12550627475) (lf 8264961092519480180776) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 11945787404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023641) (lf 981877088682983464)) (node (node (lf 303139) (lf 113261375242286) (lf 303139) (lf 303139)) (node (lf 102158438002440724053245970) (lf 97867675353126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3178765) (lf 13826023502))) (node (node (node (lf 756683911430455428) (lf 927833887449874456) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15839232173) (lf 15033401440) (lf 15839232173) (lf 15839232173)) (lf 1153045214564843680) (lf 3359055)) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 107758515617860) (lf 68723839311901) (lf 68723839311901)) (lf 15906726061) (lf 878304191582781456)) (node (node (lf 85837127663780156267462668) (lf 131952670539816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15772278987) (lf 972858889278357524) (lf 15772278987) (lf 15772278987)) (lf 138004414546106) (lf 878304193596047406)) (node (node (lf 96218610196615) (lf 12214501430) (lf 96218610196615) (lf 96218610196615)) (node (lf 48934106587207) (lf 882798990016839722) (lf 48934106587207) (lf 48934106587207)) (lf 3490073) (lf 981897981551394894)))) (node (node (node (node (lf 1597575) (lf 131952335093872) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 131953878499386) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794139) (lf 127555966140476) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 9887652997286160605194) (lf 1080959575597105176) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1548437) (lf 74772965220360) (lf 1548437) (lf 1548437)) (lf 7047274535) (lf 3162467)) (node (node (lf 963870385950048390) (lf 113260167282716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 9127100424) (lf 1564847) (lf 1564847)) (lf 13577380161132323242088) (lf 113260637044760)) (node (node (lf 1319055) (lf 8855256905078282829868) (lf 1319055) (lf 1319055)) (node (lf 114912858300615) (lf 11140382756) (lf 114912858300615) (lf 114912858300615)) (lf 1958111) (lf 963870386754863158))) (node (node (node (lf 4630683653) (lf 6715389541134645952528) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 8265069192104676802624) (lf 96218878664843) (lf 96218878664843)) (node (lf 53332555816989) (lf 13556744266) (lf 53332555816989) (lf 53332555816989)) (lf 3391803)) (node (node (lf 13892706439) (lf 688152) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974220062870) (lf 1564708) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13282160193960349040680) (lf 3408241)) (node (node (lf 1269787) (lf 6715389554328785485864) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (lf 7718199347) (lf 1008895937198424092)) (node (node (lf 4362346521) (lf 1008900880974118956) (lf 4362346521) (lf 4362346521)) (node (lf 14027448465) (lf 118753161838628) (lf 14027448465) (lf 14027448465)) (lf 3162371) (lf 102265521143866))) (node (node (node (lf 11208417415) (lf 10469212184) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 14362001492) (lf 59927477723179) (lf 59927477723179)) (node (lf 1827035) (lf 882803388063350834) (lf 1827035) (lf 1827035)) (lf 3342661)) (node (node (lf 5570207763) (lf 1080983764853276696) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 13960208464) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040943819) (lf 3506559)) (node (node (lf 14698373275) (lf 837761895305265192) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442498) (lf 13288128524) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1908953) (lf 837764099630121004)) (node (node (lf 1368227) (lf 123156980039726) (lf 1368227) (lf 1368227)) (node (lf 119860928987282) (lf 118758396592166) (lf 119860928987282) (lf 119860928987282)) (lf 3326221) (lf 14631329882))) (node (node (node (lf 92368641532038) (lf 92367298560024) (lf 92368641532038) (lf 92368641532038)) (node (lf 11142328850567594819598) (lf 963883578277150798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 876647) (lf 3424599)) (node (node (lf 10182981046451145187346) (lf 95667980976156) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106115557187741) (lf 936859779543466058) (lf 106115557187741) (lf 106115557187741)) (lf 7584211023) (lf 927831143100301328)) (node (node (lf 87971467575444) (lf 963862685006069800) (lf 87971467575444) (lf 87971467575444)) (node (lf 129207314800843) (lf 107762072190996) (lf 129207314800843) (lf 129207314800843)) (lf 14020102025499227422780) (lf 13087653934)) (node (node (lf 100617059360903) (lf 131953610063926) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311441748167) (lf 107764085456946) (lf 119311441748167) (lf 119311441748167)) (lf 3522845) (lf 1080977173353726030))))) (node (node (node (node (node (lf 90119) (lf 981902379597906006) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 1080963973643927606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798002144061571270) (lf 13288128568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178789)) (node (node (lf 2885902347) (lf 11543085080) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176664260774) (lf 119855089664084) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892515) (lf 3539291)) (node (node (lf 85771907383428) (lf 102265050841116) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 114362027835472) (lf 12953559197) (lf 12953559197)) (lf 16175194319) (lf 1008895936393117712)) (node (node (lf 270363) (lf 6862972516317008347180) (lf 270363) (lf 270363)) (node (lf 15906463941) (lf 9932865556) (lf 15906463941) (lf 15906463941)) (lf 1056863) (lf 1008913530592428078))) (node (node (node (lf 1597587) (lf 1008885487810838544) (lf 1597587) (lf 1597587)) (node (lf 15570641062) (lf 8265105217603160948794) (lf 15570641062) (lf 15570641062)) (node (lf 104576584825608357357895706) (lf 115461874925636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440943)) (node (node (lf 1140973575) (lf 100063880069144) (lf 1140973575) (lf 1140973575)) (node (lf 30239992635415) (lf 12819005460) (lf 30239992635415) (lf 30239992635415)) (lf 16577798375) (lf 3178857)) (node (node (lf 31337759285257) (lf 10469998620) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 7674593206973476683784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 132507192074449) (lf 774708756574732316)) (node (node (lf 1564827) (lf 864785692092792876) (lf 1564827) (lf 1564827)) (node (lf 8191291231262545068174) (lf 458788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8658067553) (lf 107214598537270))) (node (node (node (lf 107762072748165) (lf 105562780467216) (lf 107762072748165) (lf 107762072748165)) (node (lf 129205167055019) (lf 8265105220901695832128) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332555767837) (lf 129756331606096) (lf 53332555767837) (lf 53332555767837)) (lf 3375425)) (node (node (lf 10035389081661512728588) (lf 113255335444504) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953443865) (lf 12819185706) (lf 35737953443865) (lf 35737953443865)) (lf 15638257833) (lf 3252619)) (node (node (lf 6107127827) (lf 774711503206318120) (lf 6107127827) (lf 6107127827)) (node (lf 1459221259480481796) (lf 6174310412) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2023655) (lf 878304193193394216)) (node (node (lf 10805813393) (lf 100067235512366) (lf 10805813393) (lf 10805813393)) (node (lf 16174948497) (lf 1044942872669356068) (lf 16174948497) (lf 16174948497)) (lf 3318163) (lf 927847087293972544))) (node (node (node (lf 22541129293831) (lf 1080949679992307736) (lf 22541129293831) (lf 22541129293831)) (node (lf 59927477723149) (lf 123159664394326) (lf 59927477723149) (lf 59927477723149)) (node (lf 106389051217826615441096736) (lf 118753430536248) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3342663)) (node (node (lf 12013707411) (lf 6346436651858344083484) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026797) (lf 1826908) (lf 35738222026797) (lf 35738222026797)) (lf 1941613) (lf 878287698908119056)) (node (node (lf 51129237020685) (lf 8265006128515753967656) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 15570108428) (lf 1663051) (lf 1663051)) (lf 8389615707) (lf 963864889196724268)) (node (node (lf 88255274378863047984037892) (lf 1008901982364893230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132995624981) (lf 103365502009386) (lf 51132995624981) (lf 51132995624981)) (lf 3490065) (lf 16107724912)))) (node (node (node (node (lf 1138821) (lf 1008926176385433690) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 1008906380411404342) (lf 31338833174565) (lf 31338833174565)) (node (lf 1777753) (lf 14496235576) (lf 1777753) (lf 1777753)) (lf 3309861)) (node (node (lf 13624500363) (lf 1008900880973791256) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 1008926171620704346) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315726437) (lf 3375457)) (node (node (lf 3691175955) (lf 105563585773596) (lf 3691175955) (lf 3691175955)) (node (lf 532543) (lf 118753631895640) (lf 532543) (lf 532543)) (lf 16040911055) (lf 89619862355984)) (node (node (lf 221207) (lf 8264925065921484406828) (lf 221207) (lf 221207)) (node (lf 15839396042) (lf 945837291111645204) (lf 15839396042) (lf 15839396042)) (lf 115457138689183988937637950) (lf 878304194132918326))) (node (node (node (lf 1409359877) (lf 7084306408210998558736) (lf 1409359877) (lf 1409359877)) (node (lf 15570641032) (lf 117660629778496) (lf 15570641032) (lf 15570641032)) (node (lf 1126021967331868874) (lf 129755526299716) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162419)) (node (node (lf 9731956875) (lf 1080966172666970136) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 936853735786283028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040911015) (lf 3178861)) (node (node (lf 48932092846089) (lf 981870486714220572) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922720) (lf 107761266884616) (lf 140750441922720) (lf 140750441922720)) (lf 141303419314385) (lf 10940022812)) (node (node (lf 8191210140627507527822) (lf 11543412780) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712209) (lf 13556596772) (lf 1712209) (lf 1712209)) (lf 8657838145) (lf 927843788759089210))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 1080969472007602240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12839492372788973043740) (lf 129756465823826) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3506497)) (node (node (lf 114909770817673) (lf 113258019799064) (lf 114909770817673) (lf 114909770817673)) (node (lf 94905178124558541550665770) (lf 12819251250) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7315742795) (lf 3375485)) (node (node (lf 10537361547) (lf 783718702461075496) (lf 10537361547) (lf 10537361547)) (node (lf 56630687948871) (lf 801734195516096524) (lf 56630687948871) (lf 56630687948871)) (lf 16577781943) (lf 11274838056)) (node (node (lf 15100813457) (lf 102266258800686) (lf 15100813457) (lf 15100813457)) (node (lf 63227757764691) (lf 115454895603748) (lf 63227757764691) (lf 63227757764691)) (lf 3211529) (lf 1080969474624847936))) (node (node (node (lf 9740061028098481635332) (lf 837761893560287256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839109290) (lf 131956025983066) (lf 15839109290) (lf 15839109290)) (node (lf 1153045214564909264) (lf 8707755023276515573828) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260747)) (node (node (lf 12013756563) (lf 756690504942682140) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 103360468844600) (lf 68723570860061) (lf 68723570860061)) (lf 13429734148749317144620) (lf 819744752043212816)) (node (node (lf 85837127537679366701088780) (lf 117659019165736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328513094792527882) (lf 81367618846740) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846250203) (lf 1080958479508570156)) (node (node (lf 30239724216359) (lf 864791189650931766) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933972254741) (lf 11409260586) (lf 48933972254741) (lf 48933972254741)) (lf 3326229) (lf 963883580894396494)))) (node (node (node (node (lf 1138823) (lf 1080987068958376032) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 8265006138411358617658) (lf 57728185999399) (lf 57728185999399)) (node (lf 53332287332377) (lf 107764756545596) (lf 53332287332377) (lf 53332287332377)) (lf 3309863)) (node (node (lf 24740957921293) (lf 11677319192) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685041813) (lf 105012487716872) (lf 12685041813) (lf 12685041813)) (lf 7315693605) (lf 3490145)) (node (node (lf 12282159239) (lf 8265006121918684200988) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 74772964802568) (lf 1581247) (lf 1581247)) (lf 1974385) (lf 100066497314840)) (node (node (lf 86441664369572614215221262) (lf 7600878308063751618604) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 8560172037099036901396) (lf 44535523139655) (lf 44535523139655)) (lf 2056439) (lf 927841589735833654))) (node (node (node (lf 2483134469) (lf 8264898028930557345808) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 12885917760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956382669815962) (lf 129755660517446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424567)) (node (node (lf 11745222795) (lf 1080969471201902616) (lf 11745222795) (lf 11745222795)) (node (lf 855784546461073558) (lf 81370236551188) (lf 855784546461073558) (lf 855784546461073558)) (lf 9076870068535266164902) (lf 3342701)) (node (node (lf 84628054252196339615170568) (lf 8265123215508996046876) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 680003) (lf 127552476479496) (lf 680003) (lf 680003)) (lf 1153054011731804368) (lf 963877533110681628)) (node (node (lf 4362346525) (lf 11543740460) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192721) (lf 753700) (lf 62128917192721) (lf 62128917192721)) (lf 17248952545) (lf 1008913531397734458))) (node (node (node (lf 13355786375) (lf 783712100156669976) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 123159127523406) (lf 24741897609229) (lf 24741897609229)) (node (lf 778327) (lf 15570108508) (lf 778327) (lf 778327)) (lf 3195205)) (node (node (lf 936836693155233928) (lf 8322187288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393259) (lf 13154115652) (lf 138001394393259) (lf 138001394393259)) (lf 16846266603) (lf 3359103)) (node (node (lf 14698111123) (lf 819747499480105000) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 458764) (lf 127008023109831) (lf 127008023109831)) (lf 16577798361) (lf 1008898686447255592)) (node (node (lf 319523) (lf 11677630510) (lf 319523) (lf 319523)) (node (lf 119861130453186) (lf 11140530214) (lf 119861130453186) (lf 119861130453186)) (lf 3195149) (lf 1597524))) (node (node (node (lf 79174032212100) (lf 92364614205464) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 16107143280) (lf 1433647) (lf 1433647)) (lf 9445746397715736690848) (lf 3490127)) (node (node (lf 15944596496403) (lf 8264916049926136627228) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723570745373) (lf 936857586962661446) (lf 68723570745373) (lf 68723570745373)) (lf 16175177901) (lf 864780748316999696)) (node (node (lf 85837127663781805736230924) (lf 11275305000) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15772377291) (lf 81370034765844) (lf 15772377291) (lf 15772377291)) (lf 68727732019293) (lf 11677319203)) (node (node (lf 127005338443943) (lf 117659958689846) (lf 127005338443943) (lf 127005338443943)) (node (lf 65426915254343) (lf 846770194608521258) (lf 65426915254343) (lf 65426915254343)) (lf 3391773) (lf 1008919577168183374)))) (node (node (node (node (lf 1204363) (lf 131954482577520) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 12483264570) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133398278219) (lf 129754989428796) (lf 51133398278219) (lf 51133398278219)) (lf 3309867)) (node (node (lf 9887652997285959254020) (lf 95665833492504) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12617924756) (lf 105014769303564) (lf 12617924756) (lf 12617924756)) (lf 7986798663) (lf 3195235)) (node (node (lf 13745439023113) (lf 10469670940) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 74770549080072) (lf 1581121) (lf 1581121)) (lf 13577380161132323242064) (lf 117658683621400)) (node (node (lf 1564833) (lf 819749698503360556) (lf 1564833) (lf 1564833)) (node (lf 131405666967751) (lf 936839987327189028) (lf 131405666967751) (lf 131405666967751)) (lf 1958079) (lf 981884785264377910))) (node (node (node (lf 4630814725) (lf 7084324422609508073488) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 927847084676726848) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725718605909) (lf 115462680232016) (lf 68725718605909) (lf 68725718605909)) (lf 3473723)) (node (node (lf 13892968591) (lf 14362001432) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 12818251812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1621353597059760168) (lf 3457393)) (node (node (lf 1946378259) (lf 6862963506918730334248) (lf 1946378259) (lf 1946378259)) (node (lf 1728707) (lf 9932275724) (lf 1728707) (lf 1728707)) (lf 2023543) (lf 1008913529384468508)) (node (node (lf 6509830169) (lf 94566322176044) (lf 6509830169) (lf 6509830169)) (node (lf 123709085573265) (lf 972880879511109668) (lf 123709085573265) (lf 123709085573265)) (lf 3187075) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 927827290380009496) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 15033172052) (lf 59926403964941) (lf 59926403964941)) (node (lf 1827031) (lf 891820483057057848) (lf 1827031) (lf 1827031)) (lf 3162439)) (node (node (lf 3422773267) (lf 119855089664024) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150620029082) (lf 13959422032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943787) (lf 3539327)) (node (node (lf 8043618171440365453450) (lf 8264979106917989695528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583311200390) (lf 13556596748) (lf 963883583311200390) (lf 963883583311200390)) (lf 17248887001) (lf 864785697394393132)) (node (node (lf 1400995) (lf 131953073193006) (lf 1400995) (lf 1400995)) (node (lf 51133264076883) (lf 127554489745446) (lf 51133264076883) (lf 51133264076883)) (lf 3375377) (lf 15033720928))) (node (node (node (lf 92368641532036) (lf 783720896249823256) (lf 92368641532036) (lf 92368641532036)) (node (lf 91277957943849737030778894) (lf 1008919574550937678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 942183) (lf 3359067)) (node (node (lf 10182981044251920580612) (lf 8855220867485170778140) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685107373) (lf 972888576562495562) (lf 12685107373) (lf 12685107373)) (lf 7584210991) (lf 927848735286345744)) (node (node (lf 846764701413228692) (lf 1008898681950863400) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 120410416439435) (lf 108861583835156) (lf 120410416439435) (lf 120410416439435)) (lf 114852675792889672121417788) (lf 927848737299611694)) (node (node (lf 127005875364007) (lf 12214829110) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804250415315) (lf 114361155321906) (lf 135804250415315) (lf 135804250415315)) (lf 3359007) (lf 113260637421646))))))
set_option maxRecDepth 524288 in
private def p21907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae636986d08d031b4c340463d8da618f2302c6d90c09172636c85c88cff1b6433f46758db219d231dc6d90c7518d636c86348d171ae434546398d7218e2336c6c70cd9176636385d88b7b1b2c2de467b8d9619ea2c7c6db0b1d1a8e36f858e8d3f1b742c746058dae163a240c69f0901180e3518480832f180c0cb46018c02065a2ffc605032d17262ff81968017172400545c58b8a002a2e1c5c3001516f62de800a85ab0c4416a42d186220b42169c31105a5109622a842487f7115c1fd439b88b20e6a1b6c33506d90dc619a837088d3114c234446588a61192233c45308cd2e661f78b9899d7071468f434b86720d2a197c1d1065d2dde0ee8b768d4b077c3524cc9838633aa661c5af199132e624b8cb888c3072c239445f8666330a03fc31d00fd0a1e18e8286875b11841d6424983be0922126c1df0499092e0ef824a885f11742174381867a0e021d3c461074d0e9623083a4875711841d542b986360ae215ec31b05790afe18d82be87af0cfc1eb42e386320b8a16ec31905b908260ee8208840b0774102420b83ba082a127c1df049d0f6619f83d884070774101436386760d8a206c45f0819102e22f840a8813117c20442b786360ada15dc31b05750a560f0829484a3077c128436586760d921b0c33b06c10d7619d835c86bf0cec1af43dd867e0f72203c45f080d0cae18b832a86530c5c194443788ba10da219c45d086510c622e8430886b117421a447188b611c2237c45b08dd11d622d84749a0b077c6824cb388be32ca65bc31b196d34c628485369a5f04d4696c6930be71b242f94d2b84662e82144c203041212bc1444d29807a0d2231bc6c90c6d349e28485309a4b01ac5964d23817602dc014434986620d22690c485003a081a68fc4530b5e11a268dcb87183605945b249ed85d2346a450c9ed114221cc161895091430b1c45049ed916627b416289629a3b0bc468dc4471785346618e80b300fd2f3e0a08170978b06e434d81710bfb194c2fe4bc3838a2f3a5b9c14b0ada0f342124b7196e62f0c5b883e7178911b6229846c8697010c1a54d178a0a140c2464d1588a606e422384689a27053c0bd4bcf88a616bc2348ccd06491a9619e84e509190b7e18c82de8c4313440418481046e1a94322862096ef0154104428f896612bc2d041db83b60a3a133c26716810f6e19f80e907b52dce5e78b7307ca2dda5e7c3f107d22f3a688c33f07b5228645082c11165174634685d09a1f010403d4d0d857a045c03d4d0b867612a41b04ca383ba12ac10246239946188a684c0a904f90aa6250853b055212040f885cb0d490b8618c82e09a0f05440c04d0589ca023c1274d03838e0352145c31d0515340618b81c9065133fe24884be99fb0a1c288c5110a1a12321a2c331068933ee0ec808304710cbe2dd832e99f3186c2ea4cf796f22cb40948c0e99eb165c2c88560990f16942be465b8d1a196a350ccaf01fd17b634685ec8bdf19142f7461d890615d230ac4b5190d17962dd83c508e9043e1db81c30b56114c27f831501520b2c34786950db21b042ff86230dae179435f8cf104fa031c064851f0a4208c424e804b010600b4268848f0472187c30e868d0d8e17143508615001612040f8810f0a86065c2c7813d0ac60b82679c5bb03a20cb2678c4ff062a02a413d46bd8da21b4c35e4cef81660352676c4ff09da147a191c5a9064533ae22985ab076e11aa674c1cd065918be044823681b31b2c31740d381b206740694cc9861e3322673c033068d33963238ce38db2188a670c45308d605bc66fc6910bef1b4c2fb4cdd994619d266dcbb117b60844598420783ba081a643c1dd190d336618b85b5065d335e18b832e99ab06440634cd389fe1482668c4ff03de09f21d4c461017e0ea2667c453038a33242358ccd8c9e1a5e34c869699970c4c1608cc9838a0c9a239c45b08e5331e22e83190ae616820c2c1d1065d060e0c1819903091a76240869d09e1331624981e89987128c02783548d9b079c03685cf8c121b342e74cc18a1214d265fc6b30c1532f601680c5013532ee2df86548d3b1abc365869c9973075401b8cb88d671b1c3594cb984ca07aa65bc55102360aea334c6690d96195265ac6690d96181a294c5290a461682659c55102361022658c1b9032e11a42ff86d90d1d32be30685eb8d7217aa656c09f0cd21b2c2ea455f8aa615642d04557833a066c145859b057901fe284828a80fb01fc006807c88ef116c23b45398aae157c2d045338a66165429c4cab899e13c2071c0e501c606ba1d4c513075132a618e8288994f118428983ac8c3311841d445cb8b961862332c68d0cc932962c785210dae328e36c86ba8cbf1b2c33445bf8b7e197a30dc6cb0c353286330866a993f126c1a946a9897e17062e086a88cc317043304c9d8b8e187a64dc4f1193319a436586ae8ce316942904285863a0a122e3c5c70ce1184e3658612992f0ce41a54c958196324e34a8c918d821792647c1c702f9323608a81190051322e08b811300510cb618b832c991302a40644c8780c20822192c30f0649321603880730051320e5a6826517e532065a08bbb04be2e8263fc19b0346060263ec1dd003a12141054c7b833a06940c041e783aa079a63cc05900ba06ba5ccc3e107d62e6263bc33107de0d1212ec25d04c62e8263ac1c50645) (q (ReplayFast.packedGroup 6 0x377a088c54502220aba6dbc2f7046636da194c1cd065139761e28a749cb7086c5dc4e59982a395e5dd821d18b539565968c13043e2e9a149cc8b00520a4c15d4e5387622492728c1cd19b1393e5b38265177139365ab8265174d392e5da8c5504ca2d8a2c0c4ed0b01392608d840c9c8f10ec4344e458ace339a078c3071a0103b607880ed035d390e0e68cd69c83003c00b807a9c7f07342dc8cd69c7b110c1b84e3b863205440d7437782a60ddc21a4e398ae2123271bc445082e2f0a71ac513017e0eaa719c257157938c65d48b5904ae2f9a0bcc17901c538be1698e2b064938b61698e2b8c7a19226f8cdf1068d38a626d824c9c4f339413d4d55838a3552712cce30c8e0c9a6ebc6051bad33560da85e70bf63352711c0ab036a0ecc710cdbd1c3f324c06340bb817607f414546018c02031a70ec04b03e138462898e109c07380c0b84e1b808201da683c3031a0d386608681969c2b11140df8e149c2f046c2054e15882e363e6c7846899cf169c6734e13867e0cf42184e11817e0a2a707c23319e138360a8817e9c170ea46828d349c130dcc7044c778b4a06d4276809718ed34e669c80c89c1316442ca8e07886a38160d286189c0717ec3204e018b7611d26ffc5fd0af937f611e8ca89bf7069421a44818b8212022e3c39b0732126c2e383709bf312d40308362829f0bec0a74df7847634d605f8d349beb026c2ee865c8b8b08e402585c50c3d37ce24e8df1897e37be2e086569bdb105c6754d999b320c9a6f5c04100a200a26f4cce108d135362f9864b064d2cf60e28d4c964f02bc06a4b21967a2c841098b2682df03e40b74de78d021a426f2c06b0191378e19281731bc317ec3274ddf8156031a6ddcda1069136e662382631761053e6dd823b065a06640ce8db8829b05340a78c849b6b05046da4ddd829a053c0144db585de36d26edc10b027137660a981808c0332443004dd78d76147a6e6c4ff015219e433a85e90c5a1aec6e64dd589fe02a4347869519c6324435f8dcd99e2373406346b78bba1ada6e9c501073137460e485b90659373e280827a9b9b097c28f4dcb897e37262e086088c07193c34b846c8b8f171c3014dc78ae20b826e2c0a909fe31da6e1c2f50b520c926e0c1b51b7a36461778d909b7f02a40634dbd8892169c2354dbb847616442ca82e1034a360a669c6950d7e32443478ce3015213fc66986c9043203226dccd830b320b826dbc1411b6b15a41694db389b6092a6d8c5b71ae136be2d48dad864a15fc6d5c6b90c9136a611982d28baf027c25f85c10bad357e05181911abd35ae0a98d6a9a83350428f45e38be6178a6d3c4991b4b00fc1a18da383d23686308865c9b3f324c2364d9d815208cc0638cf11b37338c2ef4d998bea04e26cbc0ad0735337e2248cde9b2b15cc21b4cdf83720edc04b8cc919be1a540c88c91018d364e27b85329b2315a422485a71b1f1a4435c857c9b1b0edc6a64d8b8b6e350a6a4c4fd1a9136260548d87864a35640634d858166360e11d8ca88bfb17f436a4bf984ca095c1c78d0517f12d461328b509b03052c2b682d29aff09441374d7d846209ba6bdc373086135e612682e299cf339c2354cd599aa05ca6bbc4ab040d35d66ac83249ae7043409c4d71839611d26b7c153086935b60a184430ace109a6b5c373086935a665f84f099bf06e466f4d3f8ad21b4c27f82330d76338c31d8d3f04f5359e36185209acb0dcc6b1c15d0ae610d26b0c0f902e1357e1698231195135760db8d5b8b5a0c926acc5e70c9d355e0598ca89aab16bc1924d5386ce0e4266fccc919be05ca6a8c14302e5353e0598d369a9b16bc1928d4b999a11aa6a4c0ab0731351e35f85209a8b19443624d43839e0f1423a4d419a7611b22fac5f50c9d34fe0c882d29a7b11ac69dc6970d8534e633a85de9a6f14246544d358a2632a2699c50104f9347e0648d0d98ea1482684cc910bf133f62b384248d7b1af42bf4ced88d2339e2bf8ce18d721a42667ccc91997324c0644cc584322ee2197c317065d32c632d8602993f043409a4c958392335a028c05100a606ba644c3b7192a332263bc0c70a3e31d62f486c496e7141c1d546df8156032236ec509050d190e321869a821f0c64087462183b2188236dc45319610a260ee828885530c6c68641d783ae0aa236cc31d19f91b5e0dc8ce08da7169467646d1861e333a365c45516e5099e13182668d930c5468445e588b61792191c30f06451b1e1988ce68c5f134c3174557833e155a0c2c5b703090cce1998c9e8d83075466246998b5e332a0f1c1d503c50c9e187832684f70c5413d423983b208e211bc1d9046d1a360e08c8888d7114c235435186660d421aac33306a90abe18982ae83e3075c0f8427d862a09f21b7c33506dd0b3e18882ce84ff0c5413f4279862a09e20f4c1d503d107960ea81e483d707540f54685861e31d2190c30f06410d1e19883468ca700f463b434386620d0a1eac33707a90d4e1998352884f1154213439988b20e622ffc6530bfd194632986508c87194c321462d8ca618b22f4c6530bd1065e34c81968bf71a642fd46778d3219da322c6990d09179e34c85e68beb1a642fa400b8c8a002a308c6450c21177632285dc8ba719142e946338c8a18ca2e2c68d0b89176e34685da8d7f1b0435f46298d8218a233ec6c90cf9) (ReplayFast.packedGroup 6 0x3af2727ce4f18b516062d285809c2b169c70a4d3f85da34fa6c4c1c11b113c162528f049c3f070c70f4eeb887a3baa359c0370d653c4601d81e89a531244694434980720d22757c3151d5d337e17b8cde9b1b070c6c64cd1862a334272dc1171cb53c3e1788d5c9937086464d4b05807e2c12730c2ef1cc1370e0db8dc29b7b072c6ec45e5837236f20e6c1cd0bc918be0ec862e830b0c5c0c246858b5e1a1277cc3b91df10f0605a83c09e1b12443634ded887237b2770c491007e3b8270bc5511c2d129e25284a70b413c2e0e584709e13017c1af4f078346066c0be4f0589aa1232781c4ad06c1016e02d81ae9cb707e415e42218442396a780ca751dff298c20b88c49dfb071c05881ae8e4306f409a471f8e3e1c842464efb8a16123277cc3731def382423a8199033a10d42cc86189c3f02a41db8e1f19911b462d786d09deb13b42d2851e9de702ac1da84fd073507460e885bb08e53bc61de80b5039a0352777c4fd1d593bae0a18eea9ddb070c1d98e5e9dd706e40b94ee98d3619446614ee780aa01da772ca5d082a297a657ccaf1dc700ec07f4ee1843a07a2360c21f0d81368e01f8da29913070c6444edf8cba177475d4dcb9b96079a67dc39719f53b7626d824e9db707142d78327199a33aa76cc011192d367e1d980ab0386367c0644ed789b613e2766c493006e07aa734ca67076229a267dc04f09460d4a2e1c5c30cda33ea656ccad06e12a267348ec0950f116c22e8933150e10f45444dab811e13941c048df9b5615ea46dc2bd03f61232431c8631d9a236c22488de9d9b10f422188e29b9f02b46e74e27815a14047134ec78b5a13f40e083b51d6b351c1934ead8b560edc6648d3b9a7614822ecc5d90b85351e6a3864c9d53015403d4e9b9d361aaa497c43b125d3a962b9815d05c122a617a82ef115136b62d485671b5939ae1e18db09ca707741134e479ca62472431c8631c8e21926f7c5b10ac112f66f784bc9c9316cc6a14e3d84de09d417f82509bc7152420d4cfb810a33ea6ddc49b009a0d4a67dc4cf06dd32fe268825f19f5326e24e8e1c98fb15447244b15810a133c64d836e960b00dc0188b1495f703643034af79b862b8e2e4864695bb06dc6f14adb893200fc0f54ad9893200fc6dd4acb893200fc1a34ac981b2076a562c4a91d492abe093886c953f11fc0ed4a97809608447354a9380ee0892548c09b041e084454b46b384ca079a305c49b097d13be0f28cbf09dd026e5628ead0c16026c56c460b95222af4562820d043e3b6a04dca9101363b3476b8abd0926079c303860f0c16182432f85db0d66170454f809b1d9a3b7476b8abd1522124c5508add07062b6c5498ae2953f126c28c84bc952732ac2678e3c81372bac55081ad1dba0e241c38ecd1dae2af45488493158a3ab418d831d18fa07740d3809b1cfa0154021820d0416079c24186070c1e197c2ed8a93012200a456380831d1a2a7c57b8afb155e134c0748371160a0dba54fc083158a3ab456c8ed915b52a4e7668ed7158a0c6418e8ea904d20944040809f15c605ac569409b9dba0e247668ed7157a2a442498319063a2a5410f8eb503ce183c2ed8ebb01362a4c0408ec695273b3476b8abd1522124c5628ead153e2b245498acb009a087c06286cc9dbb3b3476b8abd1522124c0f58ed7157a2a44249860f0cb60d1c56a4edb9cfa2a5276cc4d3072e0dba766cecd15793b5e55e803715413b56042836e8d6f027c35b8caa9da7015470d4ed199420dba30fc61f1d9f176c7464a9195222ba2766cac504a63aa4563825715412a4618d8ac5063a12ac105800d192e2a4241ec2c310793b2e18c831d1d912a4656a8abd09320c6c562831d1946088c548820d1b47368c1a34a91807e00cc5484ec984ea09ac763c4db04a13a7674e81e699ff195c2e08cfe9d530c6418d831d04963aa41244ec58ba23b02761cb730c461b2275ec03f1d7a07a2760c04d00dd3afe01d8127043639aa75ec6090b823a1275dc08301353ae6241820a9d6f139404782508d8300c43604481890212fa6e4cdc909793ac6249821d1d612c1e269836e960b0e5c583841f16092abe5838167155d3ad60628adc9d67124c758cdcb0d813abe22c80ad032d3ab618d831d1d5712d4030820a9d53120c00b820a9c7b021471e809e9d3f126401f8e9e9d4f37840b84e99810a3a626ddcdbb03d50d4624d83509d4b0ff4751c05706c53a8604484d306e13a7e0f58e9d8c1e3a6e32d83469d33183c2ed809e9d2f03cc14a4e959d16026a749c62d0d453a4618c831d1b653a3e1e380d49d1b020c04f4e8b8bb2182a744c49b009a0d52743c03b01fe32bc0f44e85893633fa741c3fd07b53a0625483629cff011464b4e7d86360c7473dc05504052dce27f851e87830f045b94e79862215a430246358c6a191a6c3c5ad109f07046c3484b9cf2212c52b83b5109d212e1db83b1109539e64288a59076629ca1a1c03f068636840f34e7783be07741434dfd8ad215fa691c0291a4637f273ac03b03c539ce654828b047e07dc2464e71839e0f242db84769ba702b46e94e6f8b26166c2984e6d838e0602735c06f1cd3173c0f44e6782ba15cc2194d8f8b4e363a732c0af016200a2230c5b308c1398e6ac83269cc305042b482d09c0307447004e5f8b4e10ec2354ddf8b6611ca2a2c1c30766))) (q (ReplayFast.packedGroup 6 0x285e475896905de2562486c90d142d400e1418fe2a00316ac2d38a4e9fff095c5f84ffd892a3c4a28ac4df0a292f4624c8bd0905706ec4154f618a963d826cbc5011b2d1ace24b86b29e73154479c4f29896a3ca21bbc56f06ed2fe61298bf897bf2f7c1078bb89e2f12bc78b4ffb8a463dda6d0c21317ad12b6256848c968730546028b57174e12545a18da119712d0e1a38acb00722d0a76fc0391dbe0d1a641c011003201ea640cc811fe2320c12b8b689377222c4de841513752236208841711191db624687150eda10543b34ff98026006c03d4f19895a0e8478c4fe380aa3f8a6d1c4991b453fde5b3821316953fd605980d09fe712bc1024d3d8b5634f428f4fc79f8e3f2a5d1c4131301146e2d5851b08d51456257851496a32cb4609821917ad2d165a2825916a12d165a2825f17453fc6640825919053d3e0dc80f91e9d3fbe4b58973076225d27f6cfc71ab53dfe7bf88c29f8f35147e34b0781122c1a7f5cb4116da059c5db45cf8b9e078a7f4c21b16493f9e10a8b9c97a312542488bd09fcb124c24b849918e53f8e25782069fc3146459c4fdd998a2cdc7ee8b1c998b3f846628b9c9fc3087c1088bde9fbf3954110c221166e087458e4fdd843e084c5924fdb94c229441d88a5e9fb32c9458e820f16592f8e5998bdd04222ed25e6c8b3082e28b25cfca6708262302590cb21179a086410f8b9e979b2f341088be29faf0a0c7c94fd596ea049c5de4d6984ca35a27cac49703d12fce5d8826516c109767ea825d17e609545dd4a2994523e527eacbe7183e09645d44f9d8b5a351c6ae463f8c7e18a46e74f959f3a3e527e9c2331b9d3f460e281bd11813f3e0e281bd0e453f366198c5318523af45da49eb93d60b0c4574fc394663f0c51a4fcb8b5a0c9a7e4cc291d162ed27e3c5ad0a3d27ce4fe83b113e53f160de8132941b283416188e09f870ec45154d418b5635020b7c1b302dd3f060e28fbf8b5e11b46668d549f7b0dcc1d3451d8b5a14747ddcd451ab5236e7b188da82ef095c0bb4a299f3a06f40db8864921b28a417582f5121928a651482e9127517f62b481410bf93ee62b38143088610922fec5fd0afd190e2f286431b693ede27b8f8e9f6b077c1354fb3809e07c26b0c44b1ac120ae0de81b3105538061dc8e0085c30bfc1704915887624527d8c1c508d909fe118827e8af31ae42bc4faf81e60f727d6c30506553eae2cc859b05fe3e361488f8d05bd3a2e24c8e8a9f53066423a44ef89a213ba7d3c30b020605ea7bfcf7f118137a62248de89f4b0c2c13a4f3182b23cc250bc917142e0bbc5264a2385d2288a7d1c0e9020d241e17589069f4312b41b24f9f816a0e9a366c0310d993e760e281b9037e216a7cdce5b05253e6626f82509f2f12b41ae4f2783363c9a524c91b087a29227abcd2f1ead035e0cd80d69f2b22d40d989169f1f077c137459f85be09422cec59f0b3216742ca8f8e9f27137c1264f91811a06ba7c7c28f04153e360d182ba9f17007c0834f2b83be07843e58f2b0f513cd607c844b0b4e105c79a4f6d83363db27c4c56905da38527a7c417088e3d3a7c3c109057d3e160a181969f0710f40a186da9f03137c1254f7f876222ea7bec417110d3dee03181329ef31d8c3b0848c873f12b41cf4f77894a132a7bac1dd04493dce0e183b308d93dc61838cf29df703e40de82f508960c8c325864f0be617ec77d4f6f8336102208bc2bb0572045c10340d78356035a7b6c1ab01a93dae1e380d29ea7112c7a94f6989aa13e27b3c5691c293d960a8830105220b7a7b1c1dd03c20ae279ac1b308d21a4c34885f30bee3bee79a81349a5b143c77d4467888e03e42338d2d0265267e161899e9ec307cc79c41198812101c08c83609ebf269416189949a5f0cfc19d84068aaf07cc2ab47158e261c54246476d8ed61db42464d15882e06fc07c8d2f1a293d762b6814b08493d6e1d78e009eb3077c0ee8f209eaf32342054115881604542034f55811609327a9c57d0bfb17f40b842cf8ad20b3a6f4cde91bf923de17a88f6827703e409d45d98bb2027a7a8c5e70c813d3e69784669e9b0a4465b4f4b82360afa6e8c3071ba13d260318228978b2f142354f47837e06ec41b4f458762352e0df8f3c822b04541ee46d783e6089a0c7c18f0dad1a162d78d4b0d093d0e2d5846c9d67126c7594f41946a0b0c4fe4f3f81c6047279ec5ab0a3611b279dc15d02aa0f7279cc11b05793cde20c85609d7700fc0f44e9d803201da745c03f1d3932d60db82f506451a0634086488313073c1e280d482ef00dc75d8e8b03cd05d665a8370827705d40c38176826f04ec0c481369e6b063c0b84f179e52018478b4f33946a27f416188c29e6305546424f2f808601da796c3c514e53cae0ae82e29e5301841034f1f80be100c1b14603838a180a1cfc39f00c20d82332c00f1e3d185e30b866508bd3c9e0d580d09e4b33ac66686848c0716bc3018684814312746f8409d83e60af2001c0a100060272791c0571a153c8605982848a371a5435f851a8a2b0a0c28a4f1f802e01da78ec199034a034278dc1c702f53c6602b83609e2f144c78144bd897a0d1a73bc1c701a137c62488df089df125c2774d239cee348a739c5111ce5188612f86209e2b12446d24f1380720d1a722c43b1c890d0e24c83429d8713fc7614ebd8922) (q (ReplayFast.packedGroup 6 0x152475142d789c60b5c128506f89aa135c2d0506d89ea1232835c511091a136c65450698616060a833c4d509b6355a7f2c23f04d92f461f78da69793166c2ca8560978f3f945e88bc9091e2f1a680c3091a014196258854906c924d62d88934993b136c64e4fa1807a0d1a5dfcbbf053a2dd264ecedd0496022c145462f960e32743174e579cae368a7c2c5071f413d2e059828a96d306e421e846a84cf099c5dd826116d13b1e4a1884100d6221a67fc5511e95187e67f8f0c8b7b187c65f43d3825e3b0219bc04d066e16fc2de83d31d113b161ce903299330824651805919510e66762860e812702ac0db830f08b23f2c763864f1f0a193435f864f0cee179c2d681c1203213f4055848f0732031c2678097012613c464c83708197070417880970195418e1748d5ca0c30b0c7e3417382820bbc0b94d7f801e35fa6edc2c31bb53a3e0e38e8ea0bb190c1d780d4a0b716dc27b83c30a69414e1da8feca0a302cc0c4503b808240ea810c313021617fa7f4c1a305bd3ef62d4814308862b7278dc0ab1e35379e0e08d39815634e4779442788d6379c2134e2d85d235740a08e2c865716d419545b98b720caa7c8cff3194614da124c24901163e4279fc20f04222cb2752cfe917ad38262a585609a7713fc2d59017076e34ea702c5ab202e0edc6ea4dff9f5e31f26fdc1371a9b06f46a6453d861639b2070c0e10a792bee0708afb0a79079624981e49beb166c7f182bc9b1f131c2464c659e7e06ba5c8cc6318ca0fa45c84d6b9c2e3ca479c4d03899237ba663c54b05752a3668b8530951716c429a4827837a07044134a65858207bc5eb416b82d62cfc0b48b58948f37d43634a279e5202fc8194a0b889206e46c746cb887e1b2a4c0c19b19ad101e2a48406926b345c29b48d99c5e340a1d0cdfb0741202614c8cb682af056c0ab46d5a0b2412421a43a184721b541d083af1c111b56829904e8747073c23843a187460e842298a5e86fb4164246837d08691a8673a803b01b61a82228c15d0ae60b7a1d0c3a308ae0e84229845111b11b3e36a8651064911461d083a3075e115c2298dff126a20244058455151616342288193031a161c0788a8d1a5a291c5328d6b198e289c70286cf0daa18ec32882d106460a3416382c31302282c81b82b903f64162702c57b09ce0dcc1c74d6b8b2e35aa532c45708a62a34404880b08aa2a2c172902105e629926ffc45708a620244058455151616340c9818d0b0e2a346968dff05ca0bbc17b8a2714cb27047528243203a331a1d1cef90745292e17a8dfe8a1712a475143a394ca0e861d783a1033a0e8c827841908ed0e8e1d183af06e60e941ab833b07423be40d6845108a615242d0856f14950e8e1d081ab08a6166c287850b0746102c206833f0832292e3ef848c874341441d7905b20a241747de83fd07423812506ca0d14953ef61d78fbc9bff112c6ff8d60a0a3414482e505f992e004c246505da0ba417a77bc33d192e004c77b505f875e11bc8275049867a412282ec3af20b6166c697850b0a1e12342298ef90fbd414e77c905282af055c014505b86e618627b7c4710a923dba829d04f1bf737ec1d7904a9def0dd42464dfb9dee11542298a6d20b6414c1d78dfb1dee417422b845307fa299a82ed05b20a638161d78e049bf70e941d385991bf5381621784310b32381282dc45908a63bdc52b4d9582ba3652820c5b308e93bde20c8a6520a60ebc77b8419208141662b7848ca0af141c30c505388ae1164829837314a6106422c845320a60dcc52b5055816a0eaa829ca6520a31154229841914d9413e22a845314d941360098025020d3e2e0078f8aa09716cc237504989b21232823c03906da19a41a350458032041a532c45508ae2992821c45508ae0ff4820837314c9410622c845714a50db622c845506d90d4622c845706a140fe10e8f1086db02141b6503d82ce113281dc0e9005108e6229845914ad021e30d8087047205142de453d8a7a076a1b8c4cf06e140e622482f51b191a160e28684a06f0c6c2a585a0a06701848195035898a123263ccc79041540ce25a8360a0631534205407f8a1201fc81882869c0705047018db4816f005c05b820900fd40c605b824ea05f12ac104502d878614da815c1b505ee025c0b950298382409e1798324a04b16c4660502383820b9c1925021951a0bac5134d33815a34ca80fc50103de1b2280ec5470919406e27f86c8a03313f41da851e9cc707047314d1f838202ac2d684fd076a347a731ce63019117d62fa8fcaa02f16ac80b437f86fe0eb280bc1c3076e11b2202c40500be0d8a6d0c54908152f7e6d08bdf043a085c5ce500d815a403271ac3b91c694056009801b00f1404e0e08feca0230cf419c8390a01f0704192500d89fe147c311827c9d27116418a85011d2609f26bac3b90751032e6ba80ca8ec31d843b18028984f0fc4613500b852a0a7a7d3c48309f13c6e1da8d869b43304c6d08ba6989b313461683e91711312e6158c4b07d22e1a717c19d034a3c6c7d381051cc9062e26b84f8830f0b9c11985ad09fe061c13d818b032238ba0c3c62519c618f432382d3030e356a804cdcf1ba619dc3154101899203f62d88536800b040400280fca00f12a42654b7b85d623a20b5c16702d62dea802c30519e512b619d84ac9427244450982ef147d) (ReplayFast.packedGroup 6 0xcfc3ba802718fa04b43d686fb0efa1f6413f81bb0152115c08685c90bfe17c434381330fae03e439887eb210a1b2c3ee42798d1a366c364412d8efa09e40f68123025a0cec19f802718fa028c3ba87ad0df61f640548457077e1f9c13f81970c5634cc3d943bf815213fc13e862b032e09fe0a581410fba4214398427987be007400a8077079e157411640278df61df405183d10f8a1e542da801d090a082c01382950046122412887ad01e23eb439887630466025c5a782a31691028e38282c30f2a09e40518705058e0c3c19f833d1b2a0cec83d82910212068c0d58ebf0ea207cc13f83bf213e14f41d686ff07f60f3229ed07b03460a4401184890f050f361ef87f50ff23e0c39a43bf9c9241ec0d5833b067a202c37f42dd86760cf41df427f84f21c1416380a30ea209fc72486fa84ff0b2c68482911d7e07cc0f6907b0346042418782cb07be0f3438886ed0e1210ec28086f519d61b9c347830119c609fc16e43cd85223afc0f9907b0346042419f833d1b2a0cec63e8807037a0f3440d83fb0d061cfa1fdc02309120c0416e853d04990f3684f83df079a1ff47d843cd85223afc0f9907b034604240de83df0d261a6c2f98651079a094c5648b950aba03d47bd822e879b008c244824d05ba0b946aa42798e0a0b1c13c86f1067e0cec63e8705058e0b2c3a387d90efa0a4475f81ed20f6068c08480c1067e0cf46ca83df003a008c24480151a66189c671867d0c8e0f3480782e505ba09341298ac90aba01dc11743cd87be16142d483fb102a0f34402470d83da09f2378c02306760cf483d8291034606ac75f87d50ee60eb2341c30f02862bda051c0a30e0a0f46161879481471c1416181bd058e028c13cc2911d7e07cc3a840a38de209e4051802309120cec19e80a901561dfc83d82910f0909e6378833b067e31f40c880a3067a36543c0827921161a0c38684630e6e02b43a9841b07a11cde1ef87368e1b16c43868d430f0d1c36051908b015a1f52341c6ed015a1bfa13cc6f10146008c244833b067a1a0c376870d20a641ec14882790f0b068c1d687838b323eac6bc46838de2200c3c4877d04f316a40c8833f067a365405687f50f0641ec14881a31d7e1fb40f6843f079a33f434186870c52194413c832504620b9416e478180461e2c38880ad20f60a4440081a31d7e38143b9c5991f563f5c17147378f0a1cdc21d8ceb0d1e19fc67e83cd0f011bc63b980a9015a1bc440187988deb0f7c3888bdd0de9428e2a582bca12f169c23447058f8a0be419546f5867a0cfc3828d950de9421e63e87948e8f34843a382911d7d1ff61d7908c8f67421c3ea478f86760cfc3d98c7d0f1d1e263c487fd0efd42560de8fcaa11b0ce419e838aa0a713f427f86ff211a1bb23c4c4fd0a021e22808c3b70a3d3ba67748fb09c1b1bec1d983b70faa421c3f34e0586760cf484d477586220c543ba425997ca2e9c12c8c149a5f070c7024ccd97ca2e9c12b8b56979f070c6654b998b4e40a46668f72972b0bfc148829e97270c04706480788ae1154403480b87720e9a401c33b067a40423f8c2ef179d1e0e19d833f0f3231f43f8473786760cfc3b98c7d0f0515e62bc869087bf103c69783de8e3f13f482943df881e425484b880b08c2425c39b8489090a1c7c0138339002a0cfc401810701f22e645ca83df17254286264822a9f3f0cec19e83af07623e7c3ea509f8b5e16a440d509d974e3a2c602509b816a0eb284cc5ad0a41203e21b880ea12f1c6c20987d69d4f3a9c80750958fb2105438d47fd89fe1ff20b8c1b7028605c2849c5670b5215f2730c21b1b4d38ae7158e6095bb025c56e4fe9976a2fb65f6825716c53ece0d485a09d77126475d4ebf8a960ae2681c4f7099505460a882dc98030fa46244bdd8b4e3e0a087c10f076e334a564cac91d3e2ed2564c33918512a2614882b9056e165c7f443d18a96340a1e7cbb516660ce419d8bdd041a30a40198c33009a0cfc24c8c0f044a3afc5c28a89054231f43ec83391852126419f8c491b4e07a414d83cf07a2181c5648c0095130074242879504161cec1618a8897bb1d44607821517ba348439d82c70e35128e2518fb29fe3139c7f8508787760cec19e9086a0230ef47cf43bf877e3e7a39dc73b1dd739443e24e2383763792709c027003a008c00a87609a130cf419f87ad1b2a1f7260dc2f919e5207e6848eea902f0664196473b8df61f14078873b0f891eee2da8fac8e771cc4808908d0e760cbc27b8027003a008c00a87eb0ec21f543f087b1812e388a39dc33d06720e2c1d7901109ce423424484f9029e0c140da8cf31c261eec3d8881b0f6e1cec1778c1a8f63424c3d888010fea0bbc72247bb903e1eec6e088169c270cf419f8e13085e06642c8832ca12713f469e8449087a20526c8cd910bc91cee39d84430892203a39dc73f08761cea2e6c5cd00dd424611d82709a5f1524697508f8a9210646974dfd85de37f2846c51306760cf405f83aca1170cec19e8507075942261199082a10f141c1d2508582a6384a841c5451b36373a653c0bf194d42062628a8c944f289c6544cb59c5632d2781ce111e060a2a83fc5a108520f7283ec3bd206541ee1488cc6a0f341e40bd5077a0ee0af283cc1511d9141de25885511d4541d61488ec8a0e70ef47914ce7889206e467350718962)))) (q (q (ReplayFast.packedGroup 6 0x77c12983c309ee2fac5d884ef188d2b0e7db8ac295930f0c66d4ac3a02a0f0c0ee81df17d62ec45b08cdb04ae1d12558c2290e89270673587e4937734fc379488d9a7e1ed202fc9bb111a223c20989c080b7017c02d4a9b812e213a549c1c7102a05f2548c08f09ca093249ac1950271185e1788b3c80130edc0e18cce8003000400480fe8987185c25144c1895607742af84e30919061e255818688f3130c23c84c0802b005449a4a8f802a41aa546c01520d9260600a908091b7005481d48d9802a363a413c01520bd1b5600a86d486fb00541be481b802a416240bc0151519055e00a8156902b00546ee480f802a38ba405c0152039201e00a9034900b005446d4803802a3cc20a6c0150299200600a8f9a8ffb005469647f9802a3c123fac0151a451fb600a8e648fd700547394293802a0a4a288c0150a211f9e00a8e388fc300546f547dd802a345a36cc0150db11f6600a8c8a8faf005464647a5802a3212014c0150051123600a848c84272fc41098bd28f3f054418286f68e2b122c24387148e530544172868704661e343d2830102ba0be4394879f0f2206dc22187b304be36b23eac1a71f650ade0f081dd056d1db60dc876c88cf105c23346998b521a621e0c2f507811f1627f90988f6f0ed46f3434580720d123d9c2f51f791eb62d78fb08f4f2a4455e47a1892640fa3cdc1c5104d1e660e08fca8f2b10647b7478f8b5e40023c5c3a115611e261d08ade8f0f0e84579478587422a6a3c1c3a116111e061d08aec8eff0e84566477d87422b0a3bcc3a116151dd61d08afc8bfb0bbc2fe477383722f123b6c5a71bd1119e0d984668ec706cc6b0475389fa3d122ffc1df0bfd08561df8b9d174e085458e45ff8bfe2faa3a8c3070ebd1d1e00a81e103ba33fc24584870ed901e65d08bd3042201e459440b5816a1862314cb4d04aa2d022c7c1dd17bd0aae3158629032e0aac2c747379aaa339413e473588a61a1c18a81e103ba16bc6aa864f0c8e065c39a86048c4713fc2d58cf10c464042388c2330f551b9e3e686f707661f1a2fac6e7089217d2373c73908761cf22fac443101905460a885f50e6d05463f4873704a61c440f081df05e60bdc37381510e591cfe2b185670ad23caa39dc64719c6193c18a80a903821b24156819685a316a48078dc30dc9075e16881d705a51cde7da867c8e333f3c3e681bf0e311cd629f8f868e63054c736471f836e36ba38dc01b03ba004c549423583360cb20e4c1c91bb1075e11a81d68e2303c40f0904d053d1c360f081dd1d7d1c262d584fd1a1a1512152c569038a0c4c22981410bca112434786850c76172415282d08e0b07840ee8109054e0adc3ad46ff8b5240a237dc0ab1cc51bd66c68b3d07621bf2378c44916791bb60e283b11a791b9e3af87d105da1ea2365c09705ee3ef234dc1c10e3d1a66175900e8d0f1de4313c1dd03be3d6436e801b03ba004c03b862703ba121c11284ca8cfb122c2438f788c4f3f74114874c8bff2d8412b8bb08beb077c71845f189ce3e3a2cbc30b1f690f06221909282bb05741e04593839605f216fc5970b260be440b82de8aff005446c45738956088c5bb448987fa37e2242c5550ab61682220ca751246110c53643df893212445dc43d18a8e12da1e7c0150ae240d21e6c4410896111c547416b82d6346a1e0c1e103be15cc171433f836e06d437b4339889215fa16ec12702562cca13fc5ad1d69008e206841a803b06f42fa8720802b09fc3a88015003a01ec24282dd0a2e132c0118e5484ff09fc106855d06710cee1db8dc485bb0b7419d820d06710cee1e682dc8673008c19c833b182630146038ebd174d0b763f3833f0ea2007416e848504120f3c011833b0f2a1bec1e08d190faa1df4056850103de09f43138ce30c6e191c08886990fb2423c3f043cf8f8a38fc37d433f802a00740608079067e008c596433f85ba0cfc3f385b11c861f1400e8485041234643a8879514ca1df21e4c5af1dd10cfe37d875100d61c6a16ec2dd04fe0cec19f8c7d0fce0f3c20d83c921190f3e37d802307be07041e785af1986193c34b8e0d08d90f3e84683c30fc10b763e285b50e760b74690898121450b7616e83cd89921f9a16ec22f0f8a007400a8e5100ed09fe01183df181d061e11184ca804f0eb41e540238e36009c0118751058e3baa011c027030e008c6c587e681470f140694023804e39443e281bd0586061c16e908f0046028c3d687950fb21f5413f810d09fa04b43be80ad1d5e18ac13e81ed04490cf66a38324830f061c01183df079e0cec19f8c7d0835061e0c383d10f89061e72880268047009c72887c50586028c1ef802304a62b242f8833b067e106c1f98c7d0f1e1e843d3879b05d63d9a011c015003a01ec0138e510f8a0b1c16180a30046122412785f10bfe0f341118e130fce3c843be8e510f8a0cf419f867d0f6e1e840c390a30ac615b40d1880e8cfb06f41ef87ad1f3e0b9c7df43cd879a0cec19f9087083517fe01383c7211917c672480268b0b13fc386453d81560ecc6658f7287f7025c1198b4c879b0f7c19c833b1f990efe79f8ea4804f0074242801500ee009c1df8d210ea20b1c16287c5079a132c7ee43cd8b62335c0cd90a30f290efe013873b058e1d42013c01d002a01dc013873b05861e54096c1f30449009e1ef80a30676) (q (ReplayFast.packedGroup 6 0x70c2d585e519a607747c78ab0809f13b434384ff015216ac25084ef1ace1a1c05484ff038613bc315827d19e213a427584ed0b56114c0ee84b9009e19e42f480c9018e018c10c804b0b0608a4370404f8d0e02a427f84ef0c5609f467884e909d613b42d58453062a074c6a48ef3066a022402785d70432160c2a28e1f0bbe10ec2bb86050b8e150c2a084c28baf1a1c3158cf11a9202a427f827d093a12e427580090876165e2c78ea10d5219aa2c1c64102a20b94343831503a600b410c85bd1d1a15a42ea869f010e075a277c4e909da070c34b85e70cee397c06480c7005a35240428cac8943054439987c706121d9217ec687028a13fc12f80a90b56114c0a882e5062a40e48098d870dea355439b84ed09d615dc32786470c9a18142f38ce30d7e12843468cf10f8a00b410c80830bad097e17e8687067e051412f84ff02a20b94277872d0e86404c27384ed1f1e1c9a277c1510616051428b848b03be13e4640867c85fb097c0a2832f02a21a1c40c873d06120bf4446876a867f097c0a286e50e1e0cfc24fc1510d0e0c2417e89bb0dd50cfe34384ff02a20b9437b85970dd613b47f681bd0dc5097e343814509fe097c27786fd0de6160c375870f0b4a127c0a08687015a11640a882e503c2077419f86f7064a193c3238eaf19c639e4084827d0a7e0ab415f86ee8b071a1c69f870e89df051412f84ef036a1a1c0548583018e177c6718cf10d0e1c4433e4583804a006c0108013012e1d82277c151060a1f040a8814505ca1a1c27f85f12025097e3f4815d028a054427782ff04bd13be343814509fe02a463b85830cf9097e2d2815105ca1a1c38186eb0ace110c27686bd0da505160a884ef04be0514312863d05fe1ed231ec1510bea18f4182815105fe1ea231ec15105ca2cf4224843d0cc517d60a882e50e56057417d87430e5a17d459e46258c4a051412f84ef0c7e19b439781c302a20b94343863d0cc2025c6df8c910d2a19342f28d550fa118f60a882e5087a18f459e875e8cdb1a1c054815105ca1dac39e87cd153616a440c463f8c4a051412f84ef0d0e18fc3b587b50e7a025c0ae81b51b7e203440c85e1028617d4333c5f7205518fe12f8625028a054417281df038618fc393872b02ba1ce43a18ff11c8918fe0e186870c7e198404b8dbf19221a542f286638f7a057440946618eba05743b4463f82a218f417c875c8c7b070c0a882e50d0e025c40f8dbe8c4b051412f84ef02a21b9438386f302ba1c0c21e82f902a20b9459e86f68b070bfc0a84145828a3edc3f2449f863e1e7a0a2c25f0fca13bc3438583093e0c0c0a2876b0e7a08cc31f8db6828b1a1c0a282331b821c9a0a2c6870c86373c0a2862a8b07097c277815105ca1a1c37286fd0e0e1bac0dc81410466373c31586250d2e18f46d4858308d6111c380449f84be13bc343849f0fee1dac39e8233036a025c6e78d9b1b7d127e12f868706061d0c374877086071a1c0ef873307f61d9212fc151060e097a0a2c6870a0215a42d381c308a602a418a86970bce19dc7768f730a8a1b7c6e98d97005a01340a2849f07ee1a8c3168302893f117c1aa849f1d25051619a808502a20b9434381d30cce198c2ee800b0cda027c0a28ea10c7e36a212fc7e509de0544172825f0e0e1bdc59e870f0ba71114380425f84be1f4440c87ff0d0e054417285af1b12355432785e70d1a00b43238ce30cee2cf47e081610a02374c6cb8dcf1a6602142e9842106070aac18145d3809a0cd40a882e51aaa19442d781c308a61a1c054831503a61a8c1fb845f0cce198c005866d1d42051c39a85cb8e761e4a12fc25f0fbe1f042d3816102a20b9434381e103ba3f046aa8b3d1b12193c323843b0bce19dc671868d06061e5c67f871d082a1fba181c02d00c61a1c0ee81df1ba6365c6e78d3301123a8433985cb0bba128c04f8cc519b614ac640425f82a20b94343825f0f9a1fdc2d4900f0c9e191c2f38ce30d1a407c031875703ba428212fc68702a20b942d3825f1f82355459e8d890c9e191c21d85e70cee338c346802d0fa60aae6e98d971b9e34cc80f8ea10ce619ac2e986611d82105422f425f8386054417286870f8e0aac3d4830302ba1d7c3e58e5f1c8a1a3c34a8ce31922373c12f854485571a1c280873f0b4e070c22980a9062a07840ee81df0e0a1d240f7901f17a62f5416682aa8e0b169c0e184c90e0a11ac22287c88e0b077434a8c911e921b7a374c097211113be4e084ef0ff620743858741036a1a1c0a882e50dd220440ae87b90ad2050438287cf060a1dbc04b8da91ea236fa382c70b0e8206d4343850108b20544172831503c207742d482d10c9e191c7578605021214fc39d82bf0f451ba63858741036a1a1c054815105ca050c2b384430dd21f3c2d48daf1536139c7c7876e8dd305441728687060a0be43b787b9012e36a466a864089df077438284ef202a2b2437444ef938206143828acd09de1baa566c6e5067e1bdc387815105ca077c129830d02ba1c0c1e1856708862d146d74ac382a20c340ae868701520c5424587690e4e1dc43b2875f08aa159c0a181b51b8614042d486830c8e0424302853f0e7620143ad470593822b0c0c284ef07860544186815d0d0e02a40f081dd03be1e245ed8beb17fe2ec45b082570ed21c9c3b8875f0e0a06d434144ef841a) (ReplayFast.packedGroup 6 0xdba19cc2f50d090cde74a8ecc864332e401b8e94862b2e7c184c411082e22fa181ca2f082a22ca17ec031152d0b7e279853485a308fc246421184ca3a2a037c0310096084403742cd80aa343a156c4ab099506a653a81a911890aae26d826909f1097e3088eba8433086449341a9882a29aa0d0c1a104be06a4543425f88b611741e6825f087210fc49d425f88ba116c1e68939088a24da0d4c1a108b611740d4892f126106a622d845d0892110c54241a1834206a40be829d04bd0a9e18780ab0dfe0704571425f834206a40c04235838a3fb210cc907121d07be454885905d6216a0e9c2df1f1a0aec2c8823482bb13cc24641018fba040203cc30b0afd01d6113807c804303741f483d48037074c343815103ba01d400d830505fe1ea43868218803701e40f781d302ba0834010801b0916077c00982a704ae320427c83bb0bfe031412f42a783de074c0ee81df16822d2c1078ccc843329943c641ef80ea054417287710eba198418082f90e4e1d7c16886490d720f0203ac1d30d0e05740ef82a703de0fec03a806b0e2901d60e98013041a006c0ee80751fb107be15381d30d0e07740ef81ef043208cc5e98ba1041e2f9210cc2190e4d07be0e9815d054e07bc34381df00c601ac15582111a561c52155c1dd1d4a2e720f7c1d3041a006c0ee801303de01d459241ef83a6083400d801304be074c343815d03820a9c106815105ca078400d81df0026083c190864f00ea2ca45958233059a07ba153c1d3041a121c7c78d030b1d075e27f851c82bb0544172870f02ba1e7c17f830b0b520b4437986e50c921ae42f881d682bb01e4387815105ca1a1c0ef86eb04661bcc0ae830105f21c0c37286f70ace110c7f8871e80f3074c106801b03ba077c009807884bf01d458e41ef8d0e02a42f3831503c207740f782110e2a1d6c0648cff074238643b3421982a20c2c3a8815083af15a4010815105ca0ce46fe870708863be438141d38e361d320c2c0971c41058e2ea8e8c828b070c063404f8b561482012c5b30c320e940ce847708320d8a010c021028a1f92010c1850df2013c1d7815100420c0418580250ffe1f443de8771076607040b188190b4635c2012c7d3009e0ebc6d8804f0df20ecc373876b0f6a07042d4816280431cbc3f486f9030a1f4c010815105ca00940ae82ff03a6193c16881850f81074e0da815105ca17ec0e9875f0f96025c2218d5083a72b0c04b87b30fb5009637c804f0d0e14041d981b50742054417281e103ba0c343e087ab0fbe16a4168814120b6193c3238eaf0b3639e408482bf0b9500867db86f9009e009400d802100261d840e98151061a0574397802109160e0434380a90742078400d81dd090e077c0da8097169a2d545a58b5f072e2d741b28cff0e5207bc15387490eb21a0c3aa41d382a20c340ae87650e661ffc3e386cb0fe5061637c8145009e0544183830505f2061418187ae830b0ecc3ef81850fc9058e0a882e50d0e08cc7138324828b013c37c83b50fa5013e343814504be013c19f8163038602a42d5845309fe19e433a8dcd0c5a17a435d8cf104fa03240638b730a42012c01684d1091e086427886af0d6a186c30985d10bb632fc64d806f1d1a05048104163828a013c19f87ff04be070c34385ab08a613fc6a48ef302c60c240e98d3d1a82108421182fc83a71a1c19d836906d60cd405481d303ae33240048e1f1dde1a3c016804d091e126c33f84f10d3a1abc2b58087066e10920ebc6870676070c21e84210846075c2a282ab19221a547a141d7866a070c34380a90b56114c27f815105ca0c541568d3b1e8614f4247868f19a600b40268ce30c7618142de81d704f90ab61a685ab08a61a1c27f831503c2077420783710a42329436186bb0a7e0fdc7578ce302120ab413e43718972123c24d858f19561aa4358433b86d6070c05485ab09fe33c4841862b19c61a5c2f386bb16d203245b98521005a123c35b430984be0cfc0e181450b56118c22985170d0e077c6978dd508d6108421182fd07962d1217ec40f069a1a1c27f831503c20774761851f1bae1b0c29f83f71d5e0424156c2ad057e102c3ce42ab83861a1c05485ab08a613fc18a85450e1218042ef84b907f2338c302858f04fa0ab42614163867e051402787ff1a92097c34380a90b5613fc0b1862b0d8633c413e8b730a42127425c848f0b2d058e34387ff038602a42f380c7019216ac34b846b202e114c18a8d491de6021415583f90822065c0b1844f0d12197c1b88ea10c450aae05484ff05561aec6718cf104fa3a84650845e855713fc5b9852106e23284744404f828a097c0a882e5009e0aac2e986f485571a1c37b849f0dca179434a86bf0da61e7c375404f828a097c2d5868709fe054417280a903860bf4027851f1a820cec72286c30d76179c33b8ce3019200b415583091c463344386871685571a1c3e3870d05561e42184c25f038605142d5868705fa013c19d80a909fe147c36185e7019200b435d8ce30cee34f4224815105ca39146a085170916077c18484f91902118c34384a10e8e0aac3ad4309838616ac343804f067602a427f851f0d86179c064802d0d76338c33b8d3d089205441728e451a823b0c231845304a60c242fa84a11cf23bcc15583f70985013e02784ed09ce1a1c22480a90012018c27f8ead0972))) (q (ReplayFast.packedGroup 6 0xa4a109c51d1b463fdc12b82128e832eac617826516b51cfe5b68b8b04ca2cfa39ecbb51d3e30a21f0c3e1171a0f8c630473b975a2ebc5ce8bb101122e821f0c3e107de2e3a39ccc29170a30040bd473785763d8c3ec4735980a2b645d3473383c2201a397cbbd0686318a396c2c314091cae52288d705862822394c9fb11820b0c519472781de06ba235c2c703de11aa38fc6e912e61a144b1407f80fe3daa2cdc59b10ed1c5e13587171d911c7604d820f1579113e16382c1114501fe1a5844f00fd0b5e1a68e4105ad1c6e476897705ea258a38bc2db053d1c56185880f1ced1c4638a87108aff15fc45c446b858e11ac458463d8c7a21f238aca1705ea0ba44b0471191e62dec475470f94ea248c5198cb50e1d0236401808c864716a446f83228e1f248c6da8a1a8e171f5c204470985d2287a076c0730f4a1f5c076840c811b023412847019f6e01fa2bcc0ed07b911ae17482ec878f169c2bc846a8203033c06681ae80ff1c0403f8101078e1c22380c4c90e011c262d885370fba394c3a247078b622602382c2ef0ed91c06080807f128514ce38089a88a0b26cc1e489a4879f14247f943379fce2c720bdcc2915b22ed206bcc1d16b22ea45f38083066d01fe1e385b1041a01fc0bd83cf0a6a140c28280d7056e201a282c20d00fe05ec1e785b10a6a33047f1807f087b152c7b682bc879f14ac06985b10a960c6c2118ff9100d05ee1e3817b0b6214dc282807f0a960c6c299842301ae0adc246417b8b6214dc282807f0a960c6c2998423041a3fe4246407f80fe040471f89a480ff0f1c0bd81010e120c7c03f8e71081e10f203fc20d00fe2f7c08087090e0a1574607407f8b6207747c88d4f0a1240948338d31079e01fa0bdc3c70e0e0b940e3820d1d1e0694058817b01a51c1e08087070e130b1c16088808e0f39ac38281011366040479289b7088a26ba382c1010e0726bc7be89b28e0323dc4e146fd8206041401446f9821a366237bc9b705ea23d2280c50107ed1bd64d282c7110d1bce7949076866f00dc19b46ef8082320c08346eb928221ac161893c888326947e089b2851f026c147443d936e221c4d288f51df626ba080c1011ed505662208159124e10f453846e992ee25cc22488ec84c305440c081830082205212dcb4704b62e9212ac26104aa2d4a373c1a301221f621fdc81507f51b965fb8b6b04ae2f0215fc31b0fb200a40d780ef057d05ee687817a8b7b152c2de46e38892247a2bfc969058a27c2269c5a719d9040626981011ff215fa370c8d111a610ec46b46d390f6259c16189548b372594161895281c7038c083405180a2166a365c54d096d0f3e40583ce8d7b2ec45ed820f181514765ad8bab04ae2fa2269c3c70a3a14ca171c30d05220b8a044c4d301120e5c7688cfa8497138c125451d878e040412980d319024094720851c8d77258c7e0897284c7300c5d3826318291ade4b18973094e256a35ac5b1102d1ac6281848c8807260c7e0896880b7016c20181ae8d5f2a84575826515790bb60f7886885cf0b9c51b82ed14210b9e17982e7143d1aa65d48da3182d18a6718862904c2096c5d0468d84a63a4434646a384ce2ea45ac8265183d04062648e5302011a7e5da8da318511a765d38da318091a365638e33154102de248848f185d01fe127807f095602da344c4ab07f119f614182248cf312a4818466d88922452080c3c7020119ae08d841a8cc7108c27c46618a8e082a245c48b09f1175e00b85d68c8332dc6fc41ad833e06b4068463f80b2082231ec2c312ad163e24c858e8c5b1534246462b837e2092312c5b72059188e0768d108c37290c46a82c3140d153e2a7848c8bff206c2fac15708691386270834c8be3327414345e989b612322ebc01f02390c0e1818a328bab1e943f680908b97172c63445d38fce3b722e5c12f024e2e6a2e3c1ed01360acc2dec4230919168e10488150fb206ba2cbc5a30b2e243a2d1c2f305e2249a2d0c05720663c0a2cdc11d035d12f624d84bc8b2f0bdc51b440388060d7a25ec4910979163e1f88da48b07202c6f740e781ce00a22bfc3c709e6201c00a4501903614022bbccaf1ce915ae5f98c468abf1f5c20640d5833e06b406a4545a14622822a1c81b085d14fe12288d88a7b03ac08e4539860a0ca2294ce4d18291486132832082eb133c0ba451f94560ed451a42df8a060b7a28ece29049a3e4c2418a8b099510b6216850189c20e02215c42b0fa90ece41883b312d513c640d843489df060c261c16b11e90f3e18c83cf06990c8604283208983055c1bc809082b3112421d892082ab05640aa8028894f0b9c7e044a1817202bc1e541d385220be40e9449f8d4a136c1c644859e2e289c794447d8956123222fc08d035d11762b482ef1415116e1418f98889f0f1c27b839283430684227812f02522dba227cb1f02562c620d0cfd51645016e0d0805a88730684260442583421212211c1a120dd10860d0907e87f706846324249834209221fcc1a118f10fde0d0903687ab068477e43cd8342129a0bcc1a102f10f060d08e3a81db0684076437183421f82028c1a100a10a3e0d0828e86d706842af4369834214a21b2c1a10a71038e0d080e2869b06842d041af834206ba19fc33f069a25fc20a897c869b105c5d1433f90ee21e4208887a83430684573433b88fa) (q (ReplayFast.packedGroup 6 0xb7660782dd170910b63ac8c0e835f10b40d7478d866e1c0a258cbb11662086c6054337866e1e347258ed71fd10af62a782bc86bb3ce41ae8f0909620af23c6c33700fe006c5da878d100e392c26d8bec8f1b2ed460787591666145c62986c10c12170423c8c528ee321ec410885510fa1ec443a475f8956326219bc3370ebe0cdc03f801b100e154c2d8877119021abc3b247718d1a108a3afcdef0a923f7c19f4337866e1d7a3b5c54f05711d9e097812b16350cde3b581df0ece1d6c3d3833709560efe3b2848c866f0efc19b476b8dee320208bc11719451da62a985590cc51d9e3af86f70a511d9626f84e306d51d8646184ed11891d7e7ef875b92e621cc20b896c8c3f127430f47599666086c5da473d8a9237ba39ac3bd20a91c9e73b80b31ea91bce2dc83ca8c7b1ff41d245798dc210542bc42138c7a084c52282ef14291bbe4bb896305d6256a335ca37146610ec5184657945a298c17a891e8c7b084c17a82e9144916867128dce8b37284c17a8a228af32a0c21d8a80857f152c15f4433903610ca075c0eb0e4d13862d98e088977124c6e5449f96fa0f945c1442d885615e2208cc752031093e1278bca85b3124474280391d350b5e6078c0507de2de2162c4dd09c10b0677288bc85531dac01e8039167d093e7458c7083d70c6c2a584228313162c6d7415f9b42017a08ec19d075901ee16382c1114d000e2088002807f18f42bf40038696000a011c2d90529000e154855d00f60624137823104ea0bfc1728fa50006320c03e82a9081e00fc1d781eb078a057c5ef80550046343c08e840101ae2dc410e8c4c82bf1b4c7e0857f11d6190c4ac40239906390403e8e7d0c2a2ddc80181010a8e057c2ad842b004507ae01f83af00f6062413a82ff05ca09bc7208ff90552103c18d854b0ec200341628d7f1f32120c16b82070b662f7c35d403f80f6062413a82ff04de3fe403e8f6d007e07ac30a838d1e323d2c75b41eba14640cc3798df906ae0b420c4c2a90aba000c450807d03d603347208ff9055201ec0c4866b077a0c6c080907b214610b4127900309c61092216c31b0e7637d4212842d0721113e69a8d05194d07ae001807d00f63db4450803f20f641dc3798e0b2065000e03d8c0516ae00e460a849500fa03042948ba703d6183c2ed800302c21bbc5bc81671821095e2a58256858b08fc144c2991d7d00fe5a18289178e0b14227803f16b600dc5d5403f807e1d9a227c59b068e197432b86110b823b8425d849b17591086241849e858b0a2416285191776395c61742a986960aa4208ce5100f90aa63ad82a91eee2f2211fc23f0ebd0c8624184ca855301ec154841118aa30a424a8b6300722b8403e80c119062ed472581eb15b20c843078c3b0bb6000c0b086ef170a15642a983e908423122208c07b089e01f41548b430b42228470b83c508211686227907300f90aa6227807b19ea2d0c2d088a107ee385c2d982a908230cfc18182c7118222f420888be8b4301f406688a1077a015c2d08d6b06bd166e5d58c21043a3aca2b5c30504e912de66388a0895b0a64663444f80f60e4a1e0c447088a249a162c56b0ed10aa6725873c8513393c3ac4269834a32a20ffc44910c105ee43782eb10f9035e2cd844f13de0b1445e407b990639047fc807d01ae05ec020829d0dde01ec75487ed038e014c14583c11d9105ee1a58c831c823fe403e80d70eb605ec765829f03fe09a47bb836b1e961c5a134c26b09b6202c54687bb04a60a2425b851104d23e620ffc26b200607fc73d8d85052907fe135829103fe3b22144c26b09b62a343dd8253095a12d47a58ec904d32e543b8417b8696035c3dd875b04d20a640bd84cb0aa612ac3c6417b81ae09a414c834b0f7605ec75f82a882f701f406080d704d20a641a587bb1906094c144854b1012331c6888f6d0e6a1d942b0873d02f616cc3ac833f043a2dc239ac3c50cd505ee39a856102f616cc181896d058e22f23c6c2b905511dc6450875c8edf391c49145bd85ea2842014c1df01e63a5c12080288427242c49982eb1225035e3ad86f7042601f40678cd901823fe41c4875b1f4e1dc42f480d7055322843b740d797be0c6c2a582a9057a0ae42de804103463c1c148859105c61c4431480d68ee33fe403e8055040e419c246421384261d6c37bcfa70995084e7fc875b1f4e17a41a5807d1eda3fe472080d50dee428c72882128def01545bb82070b7a41ec2ca8edd1aad1bae37b89a484272f7c3b787710dd6147410983df16822e746f98f12871741241c5477196ce2ee47ff87588edf33343ae476d8ffa0eaa145c51105151dae5ad803516f91da65d88e9f18491d9e01c8b408e7714446ab40bb81761fd22fec44b0bf9022639d8e9f1842308c5ec8c2501122fa23accc2d1d3e2ee20ffc1ff0eb11d966028b5718262f942488ede851339f402a8e7b01660a223b0cea905511d7e0ff848c8ebb301474f8ba68eb30a043ac475b80fe01f2153c459054d1a0e1788a9a836f06dc34147598c4e2a3a3a3c1bd0e8d1d5e185880e8e3b189c3f546d98c4e1b62380c71d15a10576380815c8eab0ed46a447018e02006a147c1ed051d1d460da8ea681270ed404947498b52292a019c033148d1a0e22a86828e8f13fc830408783b2021a376c4fd0dd91d0e1788adc85270bbc70142579ec6) (ReplayFast.packedGroup 6 0x29ca06ac0031c920352152c75309fe2722056c07f0586227445788cd10ce02b4152438d80fe3dfc7e182c313e601fc7bf82c313f5035606a84c70aa615643e0848d058a108c1c647c19ca212e438c87c10725200e5d88da71849157e2a4855e8fff09bc38147c189ce17563e085d503af054417281d70d0d1fee03f87ff0586224443f87fb11111ffe4ce8997130a1fee3e28cdd1ba51fde03e807a8feb00dc0f34629936a21041db89b2898718a426147f386ae102a3f7ca61145a294434d884c8fd72d04589821f16cd1fa64bb896d087e25c2068cf2701a202cc1244521976e316461e852116c91f967348a528f6728d44928a6f0f6629da2bac5750699127624e81f087c30f845c847e1892e35a4359424185fe090413547db9bfe32da3ecc44912051f5e51a8fc114e51f5653a8fc1146d1f4e4de8fc1134d1f464918fc1121d18b6316840c8f9f0864601479b84820a52315c79b0c551f263cd87c9037621223e6cc2f0f97369c5dd47c98f3618ac45a47c78b4e11b2336c66d14911ef612282708f6b30943da8c4087bf0f7c5d58493185914de2d885368f7307cc708447788ee2d6a0d8c1b102fa28a2315c1c30c550a1e69b863f050d14de7c285368f6b0fbc5c047b1988a2ec410e8c0a8deb1bd46d047af851e082a3cfc54b0f3d1eae21b8c428f5311bc85147498e1a1232145c627051508ce2d98232848715c412146af8b52409a346c68d0d5d1c1e243870681cf078407345e983be17a2392c01b00fe1c922eac01b00fe1f92087c5ab021d168e0ee85a28b8f01cc2ea42e983c2171a152c2e905491b960de874884b713f44f1425584aa096c37246f5834606ac37a423781063a3467c82368f4f2ec46d18c248f4720540c0479f88de0aea12ac2550dc91e7668990788a9f153c402479391ca219c17a88b6874f18641d3850f06c5016630a8ca700b110de59a80c516c910062a48f5687ff004474e41af88020ffc0d7415782ae10da385cf8b1f461c2a36cc6d91d551e362d98d7087f704141fd47718396341a3b3cc4b07ce309a3b0d07d1b411bde37b8a368eb7013424d83f306a91bde51986f7121d1d667458c208db334d481986d885970b2c2de474d81061244019474783da026a38fcbb1188a087c598461f9fba1c122decbb71d1630aa165cbb718ae087c59a42198432187c2de82cb05de0862384ca3514ee0bd449240599e52080c7f9805907591c164188975076e25ca365c7fd06ae1b2a37bc70514211bd604887d68dd716447d446e790a629dc1da8a5a8d6f2544439897512c61d1c4a4461f8e1228da2f8cbc11d3e31aa2dcc1530861009e1c280268b6f0034822453380fe006c00a45038d6e250a21bc81b086d119638d871e85e314cc1788a4d05ee245a178c2f305e224ea0c2c1c30309117e3c98942885b258c4bb89731062250c5cc896a86ef0ddc24643d1982a30145d3821116ad022e045845e8467152479b405b80b608cc03f801b0fba18921afc35f20ca3cda19bc4191f2d0b9e17389a513420bac4db42ed8b2e1baa16fc9131482110c522423380b60f0c02d85b701af131403f801b05be123202dc0d7046616c42a590a3035615840cd81a3063601fc00d82c103d600543ee848d07a20eec02d42c18b6201fc00d88168467035c03f801b0d6a13dc11980d7045a22846098c05165a2f5c5a8861e8467035c03f801b0fba1ad411682c1062e16e417c85f1066e0be4078807f00361f742128fdd0ac6135c216848d07a20b843b882330a06025c47988e911e23e2447742e186ae106a119c2f905ca1dc417082331e8e38544a688f112be03e422584648467252c4ae823305d91b4e449899f135515f62be88228d6328dc46282c313fd15fe2bf888e8aeb0b6c2ba457f93520b0c4cd457d907a20fa29acf5f110d140e41c8837105220cc17b8e1488fb2a441c840d788fa1324295855d01ad11f61c984f70992157419b44779b462d02237c1ab0dcd0b8617c82e088cb08cc14942ed929625fc419908312f10b864a78961107225ec844898285830894160840f09ee1e32160c40f044a035e06b8e6f1bdd035e06b85b7078611ba05dc5090175090e12182e081af01ec23b807b05da0b045f185b100fe006c40385030a6a0ebc3dd8ae10e0e0efc1b5856301ae3afc14c826c81af00fc36980d70b4e111423286910d7215f4172827085db01ec176847783da026c23b8527087209ba23bc07f003616c43ee8534862b0eec68542ed981e0b0610a875a85130c5416041ef83de0bb445c82e9116101ee144807b1fbe250a144c57f066e0cbc23b83c5051111de19b85b306420cbc03d83a308ee006c763819b08fa2cb22bfc33700fe0cbc144c07b1d8e2cb4131c6f5128501ee03d83370b66098c2708561065e3f7c3a6880b09b62284666426380f61bdc295833700f60e8c00d87590ded01ee19b807b09c20cbc450852880f701ec26584ab0d460cdc19785290512228203dc26307860cda01fc57f00f600fa131c337065e16cc1d184710036066c358832108fa30541318761053a0b7223ec8a108fa428a358c535098a1ac216eccf70ece0b723cbc83112c625ac34d89748f2720c404b88ec8aeb138c2ba479189da298a1aed03306b90ece1d98972877f077c1df475989e6201a216c94511ce251c22e893e866f1e3419b842d1285))))) (q (q (q (ReplayFast.packedGroup 6 0xade001833f06ba046c3ed8f3900aa10542a482bb01e60adc1a58079075e01cc7b087a50fda13041c98f4d1b65078681984a680f30d2c001804f1ca6000c0278079067e0ebc7b681e1081a40cc11341e1875e153421e407983c2000c0398e51071a01fc1d78fdb00f23dfc3b78fa301f22de221eca8d072507861d78f6d067e154400182bb03c20d2c1c98a8d03f63ce219fc3af08e239441c6843d099e11c4728838d0e1a0ebc02780031eda0cfc0fd907b151a09bc75b838e899f11c4728838d00fe3dfc7e182c7099e0ebc00180731eda41ec1868c9705da1aa229bc20d0005133e03f84cf01e23f0a267c07f038e11c47bf83af063e0b1c1c68fef00e201cc593825688e301fc7288fc300c601fc7bf81bd0fca0a246b985f30c960d6e84a8cc314e50cfe36b838c8453133c2878619033a0e941ab84a9096a11c41ad8b2104520cfc620435b8a1e18640ce8471099e0e941ab835b095212d405a85370452187a392ca33076e28d2267c50f074a12a425a84a680eb01d41164037810a1acc0ba84cf04ca00dc22187e089a710646d044c38306130a1cbc5670876134a1a9c1a5033a05f219dc65f0b7e01341cb833b06a518fe0d582bb0c7d1c8e264822e8e3328241618a4484a33ae412847158e8e129a1d8c055094d0a5678e8e6c82ab05541f883ef18a105565c283eb170d03ae1fd80e280a303ac14a815500a10c4e189830f132508d627e83b10469175e14b82b88117175c045471389921bd627b807f0fed19e6207833f0cf215820b4c30909560852002c3ed02d20012352c0411f4517fe11180028bab176c65e4579809e01f229fc56905de339a28fc1510e29146e1dc8daa894f089c001441586ba31f201bc0371d321fd218ec03700622c4a184c20d0607000c7ef42bf829a000a152c04104cf000c773822684c308bc03d425b8a3e211a125c2c7064d075e0018b328363000c03d417794e63b6c51a40d58006034a056c2c710ca238c456805f9c56370a027c34b0a36013c0d881771ca2017c640853480bf000c26381b10611013e00181b104461c3406a80cd00e201cc06782bf00be013c72881b1015a32044d240ad9c92013c0018e5104463ce418180d5019a3afc18d81b1134a0a44725828b04963e041b2404f83ae06c406a83af0006392411184b900fe013c12d872311c2205c130888f04ea1bd417280ad1135096e0278e4900fe29cc02781d7036203540018e49044612e413382a50d0e1bd412d42a5875e13fc13089b284b70ebc4c78261077a096a133c1770586013c0eb81b101aa033c06683af00063924111807100e612e41378f8f04ea0b9405686f5139614fc15f40ad9f761f1202fc53f04dd013e25c80030446392406a81b103ae02b4027870d019a01c403980cf057e017c75f83af00fe099c5348291082a236450e837b094e1ea412289b484cf12e400182231c9203540d881d7015a013c38680cd00e201cc06782bf00be3afc1d782a50dea2764148841511b2273c1bd84a70f5209144c5405f875e01fc46182a5102e225c1308f21047a221a027c1771ca201fc7998e4901aa12e4001822302ee075c05683bd0362033c06683af054a1a1c02f8f430d2a1afc027826f04ea08c437a889705860c72027c04f1f8213ec27e82671e96263202fc0031c9206c405684c70a36017c1848c808a37000c0d8826f098e0c263528390854b0ebc3e284ff067a1b0c13082e50d2e09d402f87ac815b03541de85490006088c79c81d7036205dc06a80cf019a0ebc7288e4909723c8c184851b0af209bc7c7827504620a9417280ad067a3e9417f8857113e417444a40ad80fe22947d282ff015a23922bcc07f11860ebc40b82610e261bd46a987fa8a3739442a48309075e0b0c28d85790baa1a1c2ff86f58a223d2a2ffc9c9130a13f413045d5867a099c29a457980fe3d0228dc2c3019e03341d7800300fe09bc7c7827504620b94152831d1e820cf63e28d451aa90c7617f8fa506390a9606780cd05490c764e288f920ba2732184c3af0f820c241618a0309fa09844cd82751f4a0b947ce890486130ebc40b8261111e09d47d282e51f3a2192152c31d047a03b2130c5ad04ce0cf20ebce491fa2075c7248e511465075e72881c5037e22ca0d8c0d5019e000c7288e4900e2075c38c8a29029a0e140d88261029a01fc08182ab0b8d075e27380d5075e000c72884c7044612e440681d7054a205c79e851b0baa103c0678003098e3924038807300fe0ef41c28f230bfe218c13082ab0dea0c242bc42a589ce000c728807100e601fc39283850bfe237406783af00fe239472282e504c21e4a0ebc80f02ee394403f8f410006088c0eb88071e41075e06a84b90006088c7248e5109ce20341de8f23070a01cc0eb8811081e175440c830283af035425c817709ce203440783bd075e075c161881d054a3cf240ec0d5077a3c8c1c2880f101a000c039840f082a27dc40cc8070de9205e27d84ff09fa3d2c1de8898902701fc51a4811875e352c27d84ff1e962742406c80d101f000c111870d01aa01cc1c288070f5120360bb8e511c921ca2403c003098e17a23e0c07f141905de00184c70f8208340608177100e2afc1df4807898e08347458ad5077d05de5d381771d162fd20bbc177093230120bbc17716ad1f0603f8253199a3b5c294475380fe) (q (ReplayFast.packedGroup 6 0x28e41098a0105862bba01ac29b053a114411c8cf301ea163422c8193031a161c0f78035122228fc5098f5283df163422c8193031a161c42f88cf03de3d4a01ac45914b616340c986e500690d262c684590326115c53c8929147623243728a7c866b116422982c3147a0a7472186f283ab0bbc7a94099a0e21582005c00b08b2115c229809914ce0ee452940fb82a6164a04cc3d501f62aa455181d501322bd20eac0fb0016116422a845303aa0cd45368a570fbe054c1ce83570daa0e4219ac00b07aa0cd20eac00b07aa116422a8349039605f40a981d486930f54783845908aa114c5368a570fbe054c0be819d023b0df43fe8483067e0eb43168429082903ee00583d508b2115422b845301f60e0c1a48a6d14ae299c3ef815306fa1ff40be835702390d2607d8335839605f40a9845908aa07561dc8a5481f72a8c07d803502ce2b9207dc3830712116455b8abb155a00d41b9844b154a125c1a8400b87aa2a8c3c3878b00161e0c04cc167006b116422a8453123a248c77c892080170584551878b006a060c834829906021df43c081d501b60e3c1a483870ce61dd42ee8335010a002c04c80fb009203047978784871f2a8c1d08779071e2fe465c8d050c1e3b3c3bf43d59cfe2b5a1bbc4d706d50dce22c845314be0ee4528423988aa114c11c837314d90d461328b1486930e1c1b6877486331154229903c85170e143c4428586da19a41a4422199760d4210bc5e3026507fe1838e6c83bf23141638a36839f08340018f271e3a39dc1ea80b3044235dc10a41578616147a075c3b91ae1022e46c8cf480a3275c028808b0632414452f88bd0b5e02cc0018e770496193c34b8a63123e17941d780d4811725b4028c3190d0e275c28c8051135e144403f8a611aae00a43c88c1480a30c7c02882850a7a0bcc395405180a23fd40e7854c80a302cc18f804f00e201cc142853d03fe08cc0e7873b080e03ac045828b03be07dc02884e5048e0a7c0ab830d042e22f20ffc557075e02cc03f84e103fe2cf4277828b0dc207dc1bb455799de153603f81c70aae07fe18f853d09c2186c6aa864f0c9207fc34b86b919d61604780453f9b4e301229ec9990586222a28cc4cf13ad13be16189f483ff0c7c0ff82c30fb21c620ffc1ff11ad138639688d2899f02cc38e44c185fe4242259c4ed1a790a1605981f30dae3d2c142804f0cf911e6112807a81371b04018839880a3026c02840eb813603aa071c09b01c5022e04d808a81a3026c0684471813615d20d7c09b035d0efe04d83be88d7026c3b2443d8136198a162c09b058903b604d80ec8873026c34444258136168a211c09b0871105604d8424881b026c211436581360d92124c09b04910fe604d83f887ab026c1ea43cd81360f320bcc09b02f10dc604d837086d7026c1b5436981360da21a6c09b0699101e04d862283bf077c12681f709190a0e04d828308710ff64da8097124905ae0b5825d11e90fee1b98ca6871b06f46ed433988920ce20d3c2ff034d0dfe670857a86371a8c27743199ca228b218bc373075908b604d8768842f0b0c0de831f13f227d410b864f0d2e37b44fd89ff087e36b42768e6b1e65085e0de831f0d5e1ac20d3c1510a962a247c681fb0fcd067e24b849318b505fe6a6872082f70cd404285c281372b440bf8ae906fe026c18c831b062e15745708701033e0d2c54a812f10da21c4151817b159e0a64569419f86fe026c0f6834b044905fe04d81ed0632067c0d383170972085c1168acf05360a641138ad302fe1c42116c37f1cfe026c151838d154e08b404d438d89721c52116c217097207b418d822d155e2a521bfc7010d1a2af47458ad4822f12ac08b436187fa344209bc137191d03ee2f785dd01f6002c032809886bf284c49682eb1211074e4fe81d3143909f627f827c86bb086c743435b8e26160a01bc497006d092e0de824a811b1114046433f8a9a1fca194c0b906fd03be3e484630c55008e0778022805301fc014410f8386043a15ecd0b06bd0aee18f846a856f05443d1423f83be08fa155c3671ad90a3e17f8a10827301fc09c8274849f01fc7d2830b027106b61ae8e16827300a41354137829a3c72098c5b30ac2138433041018a7e190c2738d7c814712e4117408d837e105c84b403f9df225c2014c4db03be0aac01f8003014617a40fb808d1cda00fc155804f000601cc76b80a3005217a40fd81f719ea12d42c88d430836077c0808f8b0d4a157a080c717053e007c3cd4029807e0d2c26d85e9095e12d439a803f0006077c0fb808d096607ec14782ab03da026c76b825300e201cc10684250b6601e40988029051204dc14f853d0202093a09bc29b1f16167a098c731038e1d5c3ce811507f500a60ef84070e1600a414f40a3807e013c253403f85560ca409884db03be139c05180d31e4e3c740d683af1cda0efc2ac855d101628a41e684c7095605a42b18679057a25cc3748c67078e00fa098ced7061208bc155832901a63c741298389014639b4374871b0be101e61a58079067e01fc7bf83af009e018c2a482b7000639441068fc3071a3db409881390816103c6098c0506b6301c248864b1d0a17cc35581370cb63e8209cc00300e201fc7d3836082630e3403f8fc31efe06f46098c05182a0d6c28c864b13fa11e42f9810b0d5604e4098865b0ca5) (ReplayFast.packedGroup 6 0xaee81782bb087108260cd805d041240bc0d18439056b0aec01d4209856a017404084ab03ba1574246850d0412081a166c3d9091a137427842b58ab20ad41a684ab03ba123427182c508de02041668223008d0b360ee84ab056a0d3424684e300ba06ac19a403b8aba017401d84c90583059c6bb403b8aba02045bc85ff00f6083411682c105ba2e9c5968c15180e00ec1cc8f94841308345d382d70a7d0206255805d05d235dc18b81671e3e06ac69b85091cfe08241668081063613dc1c883930956077429783bb0a010c6e255805d1aee06ac69b8209056a07745a185d306d10206040808f18122cb45d38c051686301c0188499068e368c2958655067612c218bc2ad05d3083473f869c85a30fec1e542c180ba12ac74084051966098a15dc1ab0e390a1e20c846084e309d418d42639d560a0c36c423d8dfa05f20ffc4310dd610ba003c265000d07f680689d283270ab410a41838c26036454f8e1c82cf059c2628713099201fc0c1854b077e34dc36e863f053209b43fb418382ce13142648509077e0a1a0b3c5b11a4e0576279807f00360d6a08bcf1d03fd040e07c844702cd03be001821481af12a41e683170c3902ee2a982c5091902b615d8fc10159001e06284970fea1b3430780070ba9005e185826a802b045c08180bb1e0e00540fd90a2802b035c081807f0036005c00a85250b62045c2a3818305ca374473580ef09060d342b1835b081e0ebc27386b10e521f1c2d3837e822f057406b4103802e02ec03f82271da608ba06bc017058102ee00b807f00361ad427b80170a66000c03d840f1ba201fc73583bb061210b200bc4c900fe02ec08180170992000c06b805b0956098c1a0811703fa09c411e8047032509c62d8854b09561324654863f05d209c208bc54b09920b4408b434181ae148c29383928207132400180d700b601fc00d819b0206098c66387dd05a3152c2d884ab00fe006c1fb82e9103611c4138c30b04e1098e264800301ae016c255807f003608141e782d10ebd040e264807f0175005e264800301ae016c2558017079e0efc3af4017899201fc00180d700b6152c00b80bb8aba1fda00bc105020612ac26480bb0616081c08b801720e9035e73f80d7099216c464a8f070a89035e26285b1099201fc00d80d70a4e14ac1a0854b07ee206c73f8f07198e11c48348c8101e2098a1a0c4c9205e003464b40d78b62035a012c619017a0092171c0291aad07861de81e0850b1454137427384e60a1426a84dd072109ce027807f0b3216541398f75094a1232142c4a5009e01fc7bb8f75091a01fc0278f77071239fc78e8e5109be143464b82250682323c2cc826f05c60a121a0c00d0b390cd66548d76866713242bc431582aa2df41f68c288233325c008800d00fe006c3ee84c506d6154c18a8d0b1d023bdc40d83dd02310c5664b800d062901d61dd9033099201fc03a432da06601d2194c3ab0356102a08cc119081206ac82b432383de191a18ccda318410a2e4db845d13410a1609c84c284e70f34265425f9926405a12ec07f00361f7211cc2770d0e1442110c227045e01543d7400b801639e2109c00b0c01065e005819683df002c2e441d5801618120e4c0531c35064e1408424831f1d9c24f8c4a82bf103c0af418da0120cca0b3c5ab031e3d3a0adc68303221d0a08ec11d14ea248c2258a5e823b0f043718a6281cb190436c40358ff20ddc246400b80160dcc3c4400b8016047401a83f107d22c3c58680e515f2056c0b38b1082b7002c01a83f1023a15745874035823a00d40058ab7156a0f9455980e51556059c0ad8ab881cb410c072416780161244551803904420d1a0adc035023a157455a411d806a056c00540e5806a002c08e80e502b70fbc1f58ab681cb2a8c072836d0cbe19541a2800a81cb0474207803500162a8c22a845316022ab40728167089a1a2c32c8652823b00d4551800b08aa114c08e8b01155a2bfc0b383f1089a1a2c32c8d290aba2c0a08ecaa306da19bc345811d02b615740058aa3050a124401a8b1106322ae20adcaa306da197c32a80350016056c2ae8ab90922411a0adc00b07e2056c2ae8b1082b7002c2488fa0823b00d40058aa3161e2ad41f8831881cb00d400580e51559041e001816881cb0fbc57f4035806a002c1a0839100160d0401a8213047203941ed81070f120ef400d811d08a60a743fe8d630a9206340d2815b08560eb42da8359121a236c0f7418d81ca08e401a87891ac6041c1de801b0ffa0a74005834104260f6c08e80e908a61b5421a83570b220eb4194819d06e20cb412e411d82a60e4414e86d518fe31ec1ab811c820f03941ed8239042600d407a878900160d042c68459031a114c53d8a7f020e358c1c8843505362884273829d0b2232dc50181931256072451e88cb066a0bac1914193831a161c2fe410788a6116453d858d032606342c381531e7624ac0ea8a2081cb00d410982391b2a114c21784310b7216440cc80e5053a041c196804104bb24340f74239a09e084e14e87890772116422a8a55006a1e241e283b908b2358c6de85b71c3633cc0f7859b06bd07be0058aa315e22bbc5608a9906da086c12f8672806b1e2411c83b9051608e414e81ef1b7a00d20f7c78908b2115428d825d04e626e201ac239053a33cc14d845908a20d2465b8035118e))) (q (ReplayFast.packedGroup 6 0x1ba18bc21b1b450c0e1978a5f109a29841db80f10b6a3eb448f832b05f20c0c4d18d91137d0c56061816c8607337c53142bf882203ba0f5c2e91f72107c6d6417993a20f244ee400580e201cc15f80cd000a2a4c0bc85c68307262c4d98887108226dc05481bf19961f1a077c3b50dbd035e20c904a81ab25ac41883b512e9009e01380ef004e0ab41814027870a0354273802701ae1184724871b0f2d035e4ba83af09ce004c0018f1d1e4e035c67a843512c625cc4bb896b12e210ec37640d789ce3fec15682e30305009e4ba8385075e035427383b9077a035c8038ffb055a009c65381ab0307428c35b40d799ea258c418897312ee070481c88ed1ade25c421d818281ab07ac0d880d5062e3bc400d84f509ee132c18a40d58906121c0f580d50ffa06c419585b519b20c5417d819d01ad07463fe80270ed903560e880d4862f07440f580d5836213dc06a8e51079503560f581d109ee035400941eb99b20674728801b0b6a07ac0e8835709b21354279840d20e20eb400941eb8b6a335c0ce8e431eea07441ab831709aa13cc26d81eb004e1b64112431799ae06747218f7503a20d5c26c84d509e60c5a1abc35106290c5e30c8012862b16d418b415582aa0c5461542218ab6105411c822086a30d44263803486a3006c0278f748693112c04b813a830b11240c24345828206e21a1cfe1166d0d061dd80008677136431e41e583ca2b6c73a8b96866b0fa4627431b8696046a045c56f011507ee1808a891eca07ec2b88748862f202c2b042e99b861a046b6427b8d92171413d4009876e119c0ca800885af065423342cb87b616e2160c39d07210af64c3899105d62622089c3af02250aee313873a856b121c365424b8b5a092a149c26b098506be0d78406850716cc15e42799c3601542ae84a6843b126c10e42599f4e0e2a10ec21d1b921e820c4c1891fd906160c285e50322199c348422b877200020edc4ff04f106e66e182f51bc21d8a0d0c2f70372112427684b30b16339a0c1c567078d059e0548d3b202e12e43478ce30b0a08aa009c3cb10960002007c0410026076c137800f02ce137c33e8e3c82cf0104009822f044a076c022c42304dd004e02080131fbe0854255800d02ce35da009c1db04ea0bfc2b5800d0026003c37e826f0462011407a83d110e625b4476897712b6068441581828413190475f41e985123f220edc1db008207a4009822509562a320f8ca1111560b0c4f441e9801a004c00786fd03b6094c02080450f7613dc27a875d09960ab445081690ed61c6c14b86a883b70034009800f0dfa011402082531fbe08bc4b688ed12ee112c16541a1808204e47938539052e12da0c1c44b052505d62238684829b0dd41d6411987623cba089d05500f103fe24d8df081bb100414440db9f5e1e5206ccf27214502062d486cf212500be1c48000800b05440a68e6c800300141a5802f0002060c5c080d918822cc438f812918860fb443b402f805e0d2c002402f845e0006002800106962cc2000c081187e060c5c0802f1816018c0008faf083a3dd411284ab091a2ec410685530ab210341628174810300bc605818317622e04264820d01b2310409583e301ba0d742bb849704a608b4623402f83062e04002834b166200bc06c807b04a631046058bb1096239d430785d107a630c408c9006800b060c5c080d9188200140958c0a800b2ec408981a103062e04612803d01b21ed462080810bd603fc06d8bff053230640028c428103183475d820d01021af20d0c0d903062cc43da8c251762398460541839cfe060c08941759872311c5b086b3010a05d20c1cc4301b231040c183eb03b5060e5d88183053a30646dc8ad903b5060e73f80d91882310c61283eb0e262ec46d3820d055a1af208dc55d045d03662ae81a103062cc46228bb102361b0430783610022325c06c41a183062cc46228bb10d8218242e084930e3e182c618411b83422e042ae811b03b739fc61241a1834230fc1f38c42834306840c184b0834306845c08e7f1005068661f80dd03062cc40178c0b024e03fc2f5860d0aba31143608bb083070d2c2ae811282371ec46d18bb082271ec43d340d9988a196c6128f0d16610006117855d045e00045ed8bb1166200bc5ff820d1882036415081131e22183c2e883d304c630c2089cbff166208bc62084c9176200bc06d820d092e311c089860f03c6094c11641139762049c08940d99762049c01780db041a03640f4847b03b618c4089cc430bda0fb477140d9841a183431c82c880032ffc06d820d05460004598802f024e012c0c185cc80032ffc0f6820d044e2ec41a582a301b603d46128ebb0c0e183c30980d90bda128c07081db186230fc23f8ac503e231043da812b000103ce01383aa8103015416082ac803f020400f85730aba068445e401f9db2020400c902f09920834255820b0ae6007c00881dd0aba154c14182631eae03cc129822d04b103ce5bc811306861cbc35088bf18be31741fa80f318c1044e3978b79034204a41a18b3a81030064255820b002200ec0ee8511192e157413183e106d6368440d83d6807700ec02e819b0346020415882ba810308241a5803b04a602045bc805d0336068c25582b507f2081c150811b022608346888b2d17f62e9c606802f15f6078a15ac4ab056a059e2ae81670995) (q (ReplayFast.packedGroup 6 0x3ac45d5403b8282065a019c001000b01c409c800500e20c1451b803b009201c41828033075e0404487403b80e20c14147400585ca00cc1d7803b0de2012407388ed05ca02440198049000a0ebc1178225097201cc19e88fc80770b9404880e70066012400283af007623cc1178225097201cc19e890080770b94048803300e200141d7803b015a08bc028822509720cf403980ed113d02b6172803b00e20bfc1828033012216ac0738049078a0ebc4b08141080621f409586e90ee500ee073803300920f141d786030d0a1ba420783c5000a08bc11281a900761d82048c0e7006601c402483af00fe25d404880ad05fe014405880af14ed02c603f8924815f01fc19c810113d502b609c8070812300cc03f80710a7201241d78a4f1232040450c807105fe04e2022c5e50d221ae422482ef0ad2321a019c0710a720f145198045078a25cc0568049078a28a40198091058e0542048c3c5075e3f1c27d84ff13ba0b8c60a4033877a054427380ad0496191c67182c7078a295c0568049078a28a400283af09fa09fc25c803313ba34cc0f68fdc806701c402483c5098200cc38782311792355a022c0ad078a011405789e709fe29344718049145201c400283af045e014425c8091141d02be002822500e707d40394091858609fa022c071000a0894039822f04e604e402282e5000a089403081f503da08bc13980ad0b4a01241e28a2909ce0e1484d83c5075e02c4071407380e20144002822f044a131c267820a80a300141128051078a01fc2a581f91e4e331c4028f1d00e609141bd809080e339441e280af0ea60ef41e28049015e0bc40388a29146602c61e283af1fda13f452b40af80e201241e28a29075e02bc05883bd018202cc47a82f3046a2472060c2ed046a296a059c44905ea0622058c3af121e26940d08a36815f01fc024881314ee01fc4da83af015d02b603f8f2c80e30f1403f8071015a13b45398049075e01fc51a80af85e62cf42248924815b01c472e8049078a0ebc4938a37023a185a038c9b7134a012447a83c5075e370c32786970bca26ca024c0051cee02c40578f1d038e012403880b3015a08f47ba8744816701240e3800500fe122c73b8f1d015e02c411e40ad8092071c002829506020344640407180920834002807b015a0834002804900e201fc190872680e301240e780b3041a001403d840f078a01c2059c005022d0176539841702ed0126002815680670014056822f00662f7c0ab8e51009203644504049878a0ebc2324033800a02b41178033073e3ca424280cd0c2900ce056840f00660014059822f02ae39441e283af09820122019c005015a08bc0ab8e51081e0f141d78033040e081402e907b0093086418486ba8067103c05680050166055c72883c5075e00cc793907b043205a435d4033800a01441e283af040622840248b2d182a304c6028c0702f2123c12980c11e1a2d5c32a80330b7e0214041818c816739441e2800504a6014403f80c1005208bc05983851e3a3c9c048811511422cb46098c0516ae1d345f24115840201cc663409189420242039c25700e6011a059c1dd151902b608a840f1ca202b40e383c5000a0ebc7938e77052a02cc17283010492320422041159ca2103c1e28a29075e01fc17687d10faa1f5c08a844103423bd427e83bd14ad02b62078005045e0014793802909ce39441e283af00e2228483d8cc70a060a340e780ad0ded045636186c50d2e19447a18d5d1465014673f805081db0b0c4e640e7800a01fc0734051800a01fc02880e7841a033e0c9830880a30014067838307120f1406080510dd21482028c0510aba03b2028ce5101ce303c1c483c5022a1ffc08a80e7181e04dc5e68115026e08c407383bd038a16bc0b580511176168444b405181ce303c1c483c5000a0ebc13b80b31cee1c0c028827505ca05d442e416b81ce303c08a8137082e16bc0e28231077a0c9c3238ce314a2373c02841378462039c1de83c5026e001405983c51cee08c407389b304761c3a09bc07f118228cc4ee8a7314ae389c84a4115871214a4073c115000a08bc0028115098e3dd41c18f1d09e20e2407383c5018205642904115800a01ec29c88a1000a01fc08a8137055a03620a8c3c5118104de08a83bd035a0f141448e7f0a963d8c263800507060f1409b8f1d09e205646284115800a08bc002807b07123c9c256827481db001411740e79e3a39fc64740e383fa28f2067c1c71cee06940be40cd847e3d2a047c61d082901ce00780e680e30ebc6668504800b033c0018073019a013c038808f0052394c1c2800501c60f1415d835b041a01fc113829305321e7c1058fa701bb094c08e85bc811f0d6c047804f03c2000c72983c500e201cc106869f01ba0a2467a8549022a0de42fa408f86b6023c14e804f00060b941e2820d019a033c1d7840f08362024728855b044216640d780ed00fe1f543eb835d09da1d0439f83350f9903b61728003041a0ebc12782ff07a21f443ea872908ba07c2047c359078a05ac6f1841b000604e40a8835b00e201cc06680cf01da0adc1c880e3011d0d7629a83d082d704e435183c506b6000c106804f0e06314c6148b6300720d6407f8c32811f023c0b5435b800601cc64b4359809e07821abc55d06a2009a012c3a300361ff4012412982522de2037c0310b9e) (ReplayFast.packedGroup 6 0x104138830d04de35fc015c2810e3900360298043009e01f42d9801b001a131c1a880bb072100365e486250772014c0218041005600341d784611bbe066c141804f00fa0cbc106815514c20554027806309a6247c4268a2d14ba29447f585ad0f6e0d3c68f80cb0975014e027807d00ee0154069834b00a6015c26985b307fe199400d84730332035c26383510aa6036421980d1072103661ec82cd01160d3206bc04f04cd034e2ae822681a30b141dc8380819b120c1b1814c8183142c6fc8226816b013c70d40b3806a0012058c33119623ff2046c30b030100ce019883111da25cc0c2894280eb0b1c692405d837622ca01ac07f0e450016002808d124a03c479988c3146a0b1c4ba81fb143a01d453b81bd0d5e191c67182f30b5201742d98d430f1a0a1c0758851075e29a452c810d01563f4c01a884f13be07cc058408d80ba058404680cc800b230c02e8a61000a249407c8b79011a28d414e8cf2812b104c64f408d94ee2984492844b00ea230c2d480c10066056c4284005811a03d446180f1146a06f453b85a9064e193c32585f3061e01740e5807504a61184820840f083200145348851021a35cc03980b2811b230c0788a35037a29dc2d483270c9617cc02e8461081e106409a810d14d101d64da88c300ba401451a80b5118626d402e9005146a06f41878a770b6601d40e58d43050e03ac3b88851030229a452c8a1d027a043405583230d3101d64da805d200a28d453b88c314c2249438480950182112c0dc8075028228746b185f1070631b202eca77011a29cc461805d01e2249453085a71e6a3454177810b03a501760468a6114e6230c02e844514ed02365398a611186105c0688925011a28d479982c713da34744ba8a1d034e26d2046ca7314ee16d44618a6101a2249407c8447037e023434885f70fe2287417c8ce910a21eec4da82f7069103460788a6114ee11144618417146a3ccc1638bc312ea0bac0fd8a1c819b0cbc51a40b58616249453082ff14ee0d1450e4075918624945378a59016a28d4537900500e902d649281b30886050c2d480c105ea370c019864f10a2179c05587510dbe047c0db4095818200cc42881bd0b520c7c38483250c9e179c49286450d2e179453980cd0192019405a80950bf61f8c1ca8ef914de35b40f5844302e203dc0bd40cd815602a452c89df07723be41d482ab14dd02d606085a9063e1c240198851109e02d40558a58818306f42d4831f0e120c9432785fb124a030453080c5889604ea060c0c1075e06f42d4831f0e120c9432585f3124a392442880c52096035c2078a6114d203e40868fc481830c7c3848a731c6e298205ac1bd0b520c7c38483250c9e17ec49287b31df229cc22481731aca2872059c9b5037a1abc32785fb05e602cc492834914c102ce4da82f30b5202cc42780ab04562962059c3af0f1902c618781bd0d5e193c0e582a700e604f40c0854b0bad02be00a8e3501e502b6002804f01a501e60568226809f00140008e4900f2000c0278e530ffa392403c804f0226129c00280b506ea013c0018e53015b12d42464029855200a46d18bb901fe2eb2036c01500d902464b989630dd21c6c59e407f80fe01f4264801b002a1ad203ac075039a214203ac9b50886050c0b081b520560ff42fc8c911eb6031c0558e0114b101ce061817d027a065a02dce11002500560ae855d002a0ebc29940158682005201ac1c10dfe356436f40158002016c001807f00b601d4389822700aa0e2401a83c31c36083428b82a901220054039811d170d01d602d803500fe145c001820d09920d2c13c82a9015a024202dc02f0002016c295822e80b700042958fdf00b60f0c4b9405b800214ac7ef807f09ee01ec207852d08c610b423b8c9508bd00d603a80af206602c402d838900fe0854850803500020ecc19b8624816302bc001807f1e460cb201ac0030a4600d2057c5070162000c26480ae81631c8c28380b1006b01d41b284d70e66082430a805b1cfe00d2058c507015f0eec07e40758e2601d46c981b10e2602bc39e8df880eb01d437a40af8e26089a056c07316fa2dfc25e8b888123301c60984bd180901ce0398319175901ce03984bd18ae163c5dc407387be30b410e8baa80db0e1c00d83af00e6212c03684f5104e18f4170822880db01cc4258e7f006a01b41c383af1ed2062c76b86291c0e056414c825480e70ebc0398f69031610548254073875e325c008800d1cfe00d41a58387003613d4039848d2096036c2d98475033a0e9c18d816901a901b60368e7f20d101b67b48387075e39fc1a986190f1a212a024c2c3022100d601a807f00921c4c08c871309ee0982024c0350aba0e2429940358092006c1a5806d03163e9c7b4803500e31054130406d853e0e241a5804900a20c2c036855d055a412c10a807080db0a7c024830b060a0bfc1a58051070e0e2464b80111fbe01c4036807383fe412c20c8d1080e31c143748c4280db01b43f487aa80db20d44178833105220b441c88210ada052c372405186a208ba024c0050696034a014c533185a308424d800107be2eac18484bf0d4e1aac2df85d100522cbc117804d1b7600c44ba83b500d900a66028c2d1842126c0248b7d094e015470d8c2d07be308424d8309097e1ab43088bab16b61acc3fa8c2f00521472024c0f50552)))) (q (q (ReplayFast.packedGroup 6 0x32c00280f703be1ac44bb810500c604bc096816713c1041600285ab01960edc23181050352367c0388a5b01521ee44f041058196001479c8f6103da076c4f040f7819600141db8a371dfe0f2205dc5fb02820c5401d4073837a0c9c32585f3126a398a028c003015e2cb200ecf710196017400e807300a203d48344073803a3dc451b80050b5a032c02e813b0b66072c4db8d7101d601441d78a5b01ea347c36f86fb0972177c3588b930dae338c50f8e0f13c1014646280cb0b6611846b880eb050e103c1d78a5b14d61b7c0868216803b23147b88a37000a04ec2d981cb00a2139c0ac89b708c203ac143840f14b629ac086807301ea041400e86b10a96396c0fd80f703020a5c15c8c8103e639fc05d4073946e0c3c00285ad019601745c98a1f05ce408c78d80730c9d056602884e71f490146031813b00a200f209dc0031ee228dc4bb80cb00ea2312069c14b01a60edc4c74035806a04ea079c03501e5033e01a80ce815b00d40564005806a001202dc03500b5055601a815482a300d453040d5806a03520a6c03512e9052e01a89b4827300d409c4145806a0a1209fc035200d04d601a8134827b00d41564111806a044207fc03501fd048601a8320822700d43c740dd806a3dda06cc035099501de01a8076816f00d44f2409b806a23fa037c7591759010e01a8112806f00d406c4013806a004a003c0431cfe00d42ae8fdf045e25d401e80370002001c1a14037807a15747ef803704222cba01bc03d0aba3f7c108803d0d6618242e08607092e01bc6118037185501be2ae8c2d180a184c3058c211d8a2f6414d804b093a0a8c5fe404380860c7401e8497162615743f581e70c1e196c73f86c716b5010e01e82650aba1fac73f8476807b01bc59c803d027a315404d8043185d026e04d83eb18b1026e01a8c15177601bc59c809b0f96083c0c38be081372eec62d8e591e2901be60a8043185e0c5c5dd40439cfe00f605b8c55171600f459c8c15024e2eec10d80430aba316c11787a10136183461b86390c2a0a84164404397762ce45f0806f05fa094c021819e816f30545c5803d1672049c5c588bd07da316201ecb8b000600f462a820d06962eec5e88c2e807b0d2c01e865d0c2215745dd8b8b18b61e8460a403d985e2e2c01e855d18b602dc1a340358b6200d412e80dc806b157401a407b858a0e4201ac333006a057403d411f85ba085443940a7814e0322063c1bb124e287c04b83111b3a050406389e104261784086810b0bee29ac4ff816d1ec2048408f80031659048e0918c04827726d44d683b500fd048e1a58b2c823b131c2a38560810f021c0b180a9028204fc13d411582461b6a079cde512e901760e0805c802b00547b440dd802a14c206dc015031502f600a814a817736cc23e40b98ab202ea04dc21f013501e61db825f028901c61db8bcf202d00e65a08bb917560b645d6402780f60d44130401b80360054116803900e2015c05a801b002a00bc01383af0295009e00d80151ed2062c20a807100723e9c7518ed70002009c149822710121b62038c01b002a3da40c58070806700cc4bb4039803600547d3803900f203640a681a5033a02f405c813a80f3006c00a8079002500e601780150026006c01c807982b213e201cc015002601e41ca801b070a047462b8b65187a30d46158085092200e41a386550b7e197c6dd8b0706de2cd45f784cd01c60932017c06d005d033e39280d08037005406d84f501e6004c00d80030f7603741c28389019e04540a8826b01ae143c20a86a90dde08ec12082db0e2e003c39b8059056a106a0a8c0db01ba006c00180cf075e1eec20782e50d75045600a835701bb005406d800300020444067c015019d036e00d8351045e04f41a59069041a037200dc01b06a20054156800301b6000410a811081b70054013401b802a006c06d80270001036e00180151fbe044200dc22f002a045400080db09ea03cc08c820d1792094c00d832903d1045608c822700aa02d408a8cf504a6005406c838509ea035c00d8151034a06ac21a833f07ba0a2439c40798a2602fc03c416b8486035a0aec0150e0e056e1df826e829b035c073814c815f23144bb806b019502b6056825a80f302b4057401b803601e2036c0ad00d90466056811880b702b402d415980360cea0abc0ad03050556056830282a302b400d81d081ab02b406a414b80360962045c01b011504f60568278802702b4009413b803608f209cc0ad05a102ee00d80ba826f02b40e44135815a18a208bc01b0a9d045605683fe822702b43734111815a1c12080c0ad0af903fe056879681fb02b476340f780362052079c01b101503b600d880081cf006c3fe40e3815a199206dc0ad1095036605683ca81af006c24640d3815a20ea068c0ad108d032e0568852811f02b4418407f815a210203ec0ad108501de0568844803702b400d4053980a2eac10d8b2e809f25dc476844b12d9010e2ae847880770c4401d4041809e0a92006c04f07fe199403e85b3065e014c0208043001a155420c8d1101a601fc03b840d0772032c21e801b01a61554206808f04d61454238829e811f123417f84af011d032e1c284e70036150c21784f903ee1c5c172818f0fdd01de027807d001a034c20c83ff1a22155402986650086010419785b307220b1406880fb1cce) (q (ReplayFast.packedGroup 6 0x2c3bb877b09d20214016804d0936012c11b85d9059e037c169404b89d615a402f804b1c59020e1dc89d4810300ec0348949010202cc03089cf0ad201f41db808311f60bbc22485e50d221ae46434083a07223f2040c08108c6018415e899101a601d459e8077888a275a030c061002a1eec4c84061802a03c403087bb11e901864e7832f00ee16d40308fad131d0186030804480ef01dc05b80150296340404d8d9100d225241db80b28013405c34885f7088e05bc00480c302290206231807980363e9203ac015131101b603480b3129101a6106806b0f7601a2035c015131501a603e802f1292225c001807480cf40e401d4061876e01f202ec4fd0ce1016e235826c80b30bd42258080806b157401a8e7f0696089408f4041825e04a201ac55d006a37e4819813d04c6082465980e71f5e022c1b54035802a00d42ae8e7f0696004201ac035071212ac0ad40358aba12ac02083bf01720e94000813d06a200541378034808304f41a88e7f0696005400880e70289004616e8886801f04d4282400781ca018425a82090056082a002c55d0082003c2ae800708320012003c01b000d003e2ae8fdf045e2edc58e800f1cfe2eac786896d0caa0f942df8bb301d23a0c688875b1759003e2ae80410aba00545dc8fdf1cfe3a2c6164005802a103c19780f50aaa0a6c1178fdf000a00ec008896f10e6250c2d2810d02fe003c4508cc70e6e068c0cd808d1f15010e00d8083072500be0178bcd012500be06880590126044c008802f145201b433684690d2a32444b180431236291402d88b88087010c0368a30808700bc4878093022600440178a2900da19b423480d100b21a5464886930be6258c02e8151117a01ac7118c89032a04cc0b2804280bb024c0898011005e28a4036866d08d2034402c86951922258c459805b80d6002416b80f280b30044067402f8022033c0b0806d0126044c4b1801501a200143df87c300ba269403c866b1462405c2b3868f0d2a334c31d867f192227440178001006e0e5428980bf010e13a40338069084e33f402d812d1b060d9c76a80590462284433982a105aa18cc070406781a2019c0024069832205240a3807100d21762043c01101a2024c00a89a500ba006c1cb82e504e9019e0338c8880db258c043806d121e0044067809502a6016c0098001027235ec24481d6812b024c06881c302260044067846d0d2a324406480a913a1024e51980118022258c043c0d100cf01ac4594011802216cc002801501a200ec3df805d134a1694036890f08c20a1c3c6877101d6000c0338a2f075e2c5c5088a2b153a15a427e80ef1a720afc2ef834f092a13a40ea8541016101b601d806d089628b2036c003166900460018005012a024c0ce8011000201b41a1813f01ba0eac0564011810e000c04b809501260e0c0e58199013a325c0088d11166610c459a8b1b07da0b7a04ec9630006024c1dc819b09a640cc09f8fdc812f39fc04ac003165d024e6ef80878006001459a806781a2017401d8a2d087e112c518890f1df228ac07785df0cea1064033875481070b0401b4073851626ca033c367059603ea032c1b913ad014605584fd0b5a0704187864f0c8e19342f386770d7e03bc1cd901900ca126c27584e9090212fc2b286a703aa16fc2a08354809714ec310404399921a4435c8567190d00be03380a6804f1b240258083005a021a00ac25300860054013825301b61052013c2530086006c0178027001a02f2021c03d007613b4002403b918a01e453a832f008600ec0658005146e077c3588977034e07ec14889b7124e3afc78781ed03e6191c4f08ce32035010e01d80cb0376001450f8095124e03dc51b81df0d62086483189770c96193c32385f319c6298c08280f914d6043420980bb1f8900ee03c8a75065e01e453a801d000a28dc2d680730196249c01d804314b6024c09286fa8077249c028803b0196001451b87990c8e338c18781bb00f229d477c8a710286025c4f080a904fa02bc0f740979bee1f3a028c03b136e02542cb8c02807701e453a803b003a025a01dc0cb000a28dc3cc864719c6193c02881bb06160bfc4938a1f013a2784054827d007602be0f6810b021a27fc79c8a6a813b0bfc50f82e5019600143cc86470c76192c31b864f03760274049803b14b6384428987b903da357c4ff8589055d025e49380cb136e025c5ab409580f2007453a4073819606ec002809500e6287c0578a370b5a1e6437c864b14d617cc1c68f4d13fd02be0398a1f00f2306c53a4073812a032c03c8a75000a048c07b8a370b5a1e646fd80730c9e010c3228a631df20fc41f48f5d14e102560578095146e01e453a85bb019602a40028fad19e626dc17282f9060e3d6c0634095819600143cc864b0be606ec03c8a75181e10645358a6302060252057c00501ee28dc2d689e1015e01e453a809d02fe298c081c0f9003a249a04ec109021604344ff8a6b0aa2027207bc079065e29d203cc0cb000a0edc46280f70b6a03c47d68927136e025c03c810314c501e607b80f1124e032c09d85b51f5a26dc04b88c5000a0edc0e1812f024e3d0c03c8691032217dc19582e502d904ee07b88c5000a032c1db81c31dfe3d0c0388693032a17cc0998a6301f203c4493412d9a6a004a082c0cb000a3ce47b081ed2036278207bca37118a) (ReplayFast.packedGroup 5 0x2c00cc009045d004e06b8239048e09a46e34011801e0a6c004822f002a15740088009045e0a641a882250956011c00c8013004609b200cc2b3056203b43de81168027082c0b580192015003e004800b1fbe05a406c400d802a3a7c0298009801a0d2c00780150012001405a813700ae057c00a85371f91003e007800d801a002405a80051e1616da007c009016a006c7d285b680130d2c004800d0a6e00740048233001603040144009803a04640128537002a00740f2860f0bb6003c00586d70036004c004827105f2010c22740098036018c13882a9002a0b940044025801e005409a80630e06055a007c01b04de09d417f80e3003a129c22d8055023214dc0058299005638f412884211012331c013803680131c0c0a58135001e1f4c189857f0da604040898fc1088a01c4644888503220294004809e803b14dc0058015044600d4263801d0b6600342a9855d01ae11ac16280251e460222013c1ab0199007600d85370016131c01a85530ab201ec06b400b80160cbc088801d006600740058111002a05344b9808f007623b43a5874f0bca0114016895a803b00544a18d01001721cc0a6802f037a012c2d9808f004e007401f8d5b0c9a1afc07580d5001500fe017801d05d6012c01380490ee2256a00ec04b003a009e38d88ed10e600bc025808f12ee05340de8d5b004e00fc06a896d1df201644b8403f805e00fc77c8d7506ce0ba44b8403f8c9a1afc017814d00171d2c3a7800b12d5009e38d8003011e012c439803b0002053401781bd1ab6191c6718cf10c9e23b43228015007e13440a680a9037a356c32785e70e9e191c6718cf103b217ec27f804f12da06e40628027086e032201fc02f05ea03fc0f5803e8097012c4b9814d011e0edc048404b80f2012600a8942805b053c17d810f00030004197804880032774000804d00ea012c17f802c809b018417c804b8656012600089d0805b00540404001800201b403e802d00ce23f2016c001007601dc00080150102225c036807d076e01a44a486d1058607ec4e34001805a01b401d801513ba262c3b88000805b277401d801500d2252444b80490096262c01689cf02820192025c04900da00ec00a8069129223d401680008093225c20789d711fa00ec00a8069129206e477d81410586273c4c581a7138d00b62d9811d02d606646ef40178586012431a87988017014402e4001939e0bac03580150016000403e8699076a191c4ea863b1df2276c0168d8111fa08c400b402d8ad238b431782e8801701f41d789cf05d615a42d4801503821a6432786470c9a179c33b863b0d7e020c27e869b1e361d5402e86df1de6))) (q (q (ReplayFast.packedGroup 4 0x131c003835101ae0a7402d4007800a00d40148013003e001c01283ef025622f2003c55d000b00141a5822e800b00a41068009000a08bc11387bb004a00e4003801b05320a6c00f8fa5003a0fbc32b4005863600ac002801f041a00a41ef82a91be23e84050847f09361954008800f0cf637e424483f30042003201cc5b3013100de184800a8013002401c403384ee055a018c2770261000636b8000805b00245df402b80122ee2014c0091755009e0048b74804b00245da401f80122db200ec009175100660048b1c802700245d3401180122e72007c009175900365d980098012003c7ef80350019003e005800f003200d40048b05041a00540f1860f0cb600245658b2e801f003c1a88018801f00f40088013006208347ca860f0ba2002400a822f00120894018820d001e1a7c84e83d300dd00460028031041a0024112801503c6183c2e88011003e00940098ec1003a368c637800f18e5009602085ca803f00241128011003e009400984970062083400a81e30c1e196c2e88ec11f4200640078c20804b01040938c0e801f003c6fc8cb704c5007e10680151d16004c5be401d8012028a008c0090235003e0078011002700d400c4011801a002c00e80110532002411281f703e60a6c1a880d700263f94805801f0656008e00a8534803b) (ReplayFast.packedGroup 3 0x540088b2d058e001a001c001000500160028072802f00143814013800a23d2008c00501f9003e0028882801b00144494009800a223a003c005110d00060098005000e000400a8535000a154c01a80151cb6009401489af110e0fbc097801f016a0062003c55d0003004c0028007002a00240008534801300141138015045e009402a80310e05001e002800d044e002400081ed002a052c1198006801b00142078015026a141400280090002008a004c227041a00341198df9045e0d2c004400d845e001400a8135081e018c0194007934a01fc4438995002e26c2002c005000e048406b81070015001e01b8005800a)) (q (ReplayFast.packedGroup 1 0xa003c001002a0c1c00982f9000a0a740aa8017004e03e4004845d001d00160008015081e0c1c00982f90009000e07c802c800300040058003005e) (ReplayFast.packedGroup 0 0xc1978000800700041958001002a001c006830700260b940028155002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21907 : (runProg 6 (evenMask 217) (s21907,get4 s21907 0) p21907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h110 h122 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u90 Z2995 90) 122) 124)
  have u126 := (R u124 (R u122 (R u90 Z3004 90) 122) 124)
  have u114 := (R u124 (R u122 (R u90 Z3006 90) 122) 124)
  have u106 := (R u124 (R u122 (R u90 Z3007 90) 122) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4648 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z963,(R Z5625 u106 106),Z963,Z963⟩,⟨Z2219,(R (R Z7496 u24 24) u88 88),Z2219,Z2219⟩,Z3464⟩,⟨⟨Z194,(R Z4939 u76 76),Z194,Z194⟩,⟨Z1167,(R Z5838 u106 106),Z1167,Z1167⟩,(R u49 Z2524 49),Z3735⟩,⟨⟨(R Z485 u26 26),(R Z5101 u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1532 90),(R Z6615 u110 110),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u63 Z2826 63),(R Z4022 u106 106)⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5299,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1923,(R (R Z7088 u24 24) u88 88),Z1923,Z1923⟩,(R Z3203 u58 58),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4734 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,Z5683,Z990,Z990⟩,⟨Z2303,(R (R Z7522 u24 24) u88 88),Z2303,Z2303⟩,Z3525⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1341,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1341,Z1341⟩,(R u49 Z2609 49),Z3769⟩,⟨⟨Z568,(R (R Z5152 u36 36) u100 100),Z568,Z568⟩,⟨(R Z1627 u24 24),(R Z6757 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R Z2884 u24 24),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z5353 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2015,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2015,Z2015⟩,(R u127 Z3263 127),Z4456⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4789 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1057,(R Z5733 u106 106),Z1057,Z1057⟩,⟨Z2355,(R (R Z7547 u24 24) u88 88),Z2355,Z2355⟩,Z3595⟩,⟨⟨Z353,(R (R (R Z5017 u36 36) u76 76) u100 100),Z353,Z353⟩,⟨Z1399,(R Z6191 u82 82),Z1399,Z1399⟩,(R (R Z2672 u36 36) u60 60),Z3830⟩,⟨⟨(R u15 Z621 15),Z5197,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z1712,Z1712⟩,(R u63 Z3030 63),Z4178⟩,⟨⟨(R u15 Z766 15),Z5404,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2066,(R (R Z7244 u82 82) u110 110),Z2066,Z2066⟩,Z3320,(R (R Z4514 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4914 u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,(R (R (R Z5771 u36 36) u100 100) u106 106),Z1093,Z1093⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7646 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3644⟩,⟨⟨(R u1 Z426 1),(R Z5051 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,(R (R Z6382 u24 24) u88 88),Z1497,Z1497⟩,(R u113 Z2743 113),Z3907⟩,⟨⟨Z671,(R Z5257 u126 126),Z671,Z671⟩,⟨(R Z1814 u100 100),(R (R (R Z6952 u24 24) u70 70) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u124 (R Z3122 u92 92) 124),(R (R Z4274 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5472 u36 36) u100 100) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2138,(R (R Z7318 u24 24) u88 88),Z2138,Z2138⟩,Z3393,(R (R Z4576 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4678,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,(R (R Z5637 u106 106) u126 126),Z967,Z967⟩,⟨Z2238,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2238,Z2238⟩,Z3489⟩,⟨⟨(R u1 Z213 1),(R Z4944 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),(R (R Z5849 u106 106) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2535 113),Z3742⟩,⟨⟨Z512,Z5130,Z512,Z512⟩,⟨Z1540,(R Z6639 u110 110),Z1540,Z1540⟩,(R u127 Z2841 127),Z4036⟩,⟨⟨(R u15 Z727 15),Z5316,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1962 102),(R (R Z7092 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u63 Z3237 63),Z4360⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4751,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5704 u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2338,(R (R Z7526 u24 24) u88 88),Z2338,Z2338⟩,Z3540⟩,⟨⟨(R u15 Z308 15),(R Z4991 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,Z6131,Z1356,Z1356⟩,(R u113 Z2623 113),Z3794⟩,⟨⟨Z580,Z5166,Z580,Z580⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6779 u24 24) u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,Z2896,Z4138⟩,⟨⟨(R u79 Z750 79),Z5369,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2027,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2027,Z2027⟩,(R u63 Z3268 63),Z4470⟩⟩,⟨⟨⟨Z88,Z4855,Z88,Z88⟩,⟨Z1070,(R Z5746 u126 126),Z1070,Z1070⟩,⟨Z2364,(R (R Z7552 u24 24) u88 88),Z2364,Z2364⟩,Z3615⟩,⟨⟨(R Z378 u24 24),(R Z5030 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1418 u26 26) u60 60),Z6314,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,(R u124 Z2691 124),Z3861⟩,⟨⟨(R u15 Z633 15),(R (R Z5212 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1736 u36 36),(R Z6917 u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 (R u124 Z3050 124) 127),Z4210⟩,⟨⟨(R u79 Z787 79),Z5435,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2076,(R Z7255 u82 82),Z2076,Z2076⟩,Z3327,(R Z4526 u106 106)⟩⟩,⟨⟨⟨Z153,(R (R Z4920 u76 76) u126 126),Z153,Z153⟩,⟨Z1111,(R (R Z5776 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2477,(R Z7680 u92 92),Z2477,Z2477⟩,Z3661⟩,⟨⟨(R u65 Z441 65),Z5061,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R (R Z6390 u24 24) u88 88),Z1503,Z1503⟩,Z2755,Z3982⟩,⟨⟨Z690,(R Z5267 u126 126),Z690,Z690⟩,⟨Z1885,(R (R (R Z6957 u24 24) u70 70) u88 88),Z1885,Z1885⟩,(R u63 Z3128 63),Z4294⟩,⟨⟨(R Z888 u26 26),(R (R Z5588 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2145,(R (R Z7401 u24 24) u88 88),Z2145,Z2145⟩,Z3399,(R (R (R Z4586 u36 36) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4698,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5653 u36 36) u100 100),Z973,Z973⟩,⟨Z2243,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),Z2243,Z2243⟩,Z3496⟩,⟨⟨(R Z244 u70 70),(R Z4949 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1262 90),(R Z5962 u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2544 49),Z3759⟩,⟨⟨(R u15 Z531 15),Z5140,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6691 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),(R Z4048 u126 126)⟩,⟨⟨(R u15 Z732 15),(R Z5326 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z7113 u92 92),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,(R u127 Z3248 127),Z4426⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4774 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5712 u36 36) u100 100),Z1023,Z1023⟩,⟨(R Z2343 u110 110),(R (R Z7532 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3560⟩,⟨⟨(R u79 Z331 79),(R (R Z5001 u76 76) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,Z6143,Z1381,Z1381⟩,(R u113 Z2634 113),Z3811⟩,⟨⟨Z586,(R Z5174 u106 106),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6799 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2907 u88 88),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z758,(R (R Z5376 u36 36) u100 100),Z758,Z758⟩,⟨Z2038,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2038,Z2038⟩,(R u127 (R u124 Z3295 124) 127),Z4484⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4865 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1075,Z1075⟩,⟨Z2401,(R (R (R Z7557 u24 24) u88 88) u110 110),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5037 u76 76) u106 106),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1470,(R (R (R Z6354 u24 24) u88 88) u92 92),Z1470,Z1470⟩,(R u49 Z2707 49),Z3874⟩,⟨⟨(R u79 Z647 79),(R (R Z5237 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u36 36),(R Z6939 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3063 127),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u79 Z794 79),(R (R Z5454 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2087,(R Z7290 u82 82),Z2087,Z2087⟩,Z3357,(R Z4550 u126 126)⟩⟩,⟨⟨⟨Z173,(R Z4926 u76 76),Z173,Z173⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z5782 u36 36) u100 100) u126 126),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R Z2502 u110 110),Z7749,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3668⟩,⟨⟨(R u65 Z450 65),Z5069,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1514,Z6503,Z1514,Z1514⟩,(R Z2778 u38 38),Z4000⟩,⟨⟨Z694,(R (R Z5272 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1896 u38 38),(R Z7043 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3165 127),(R Z4310 u126 126)⟩,⟨⟨Z941,(R Z5607 u126 126),Z941,Z941⟩,⟨Z2154,(R (R Z7408 u24 24) u88 88),Z2154,Z2154⟩,Z3432,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4718 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5660,Z980,Z980⟩,⟨(R u124 Z2274 124),(R (R Z7515 u24 24) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3506⟩,⟨⟨(R Z269 u38 38),(R Z4958 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5987,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,(R u49 Z2551 49),Z3763⟩,⟨⟨(R u79 Z556 79),Z5145,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6731 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2871,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z5345 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,(R Z7159 u110 110),Z2001,Z2001⟩,(R u127 Z3254 127),Z4440⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4783 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,(R Z5725 u106 106),Z1048,Z1048⟩,⟨Z2349,(R (R Z7539 u24 24) u88 88),Z2349,Z2349⟩,Z3585⟩,⟨⟨(R u79 Z341 79),(R (R Z5011 u76 76) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1389 u92 92),Z6159,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2647,Z3823⟩,⟨⟨Z590,(R Z5186 u126 126),Z590,Z590⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6804 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2911 u88 88),Z4170⟩,⟨⟨(R u15 Z762 15),Z5392,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z2058 102),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z3299 127),Z4502⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4909 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1083,(R (R Z5765 u36 36) u100 100),Z1083,Z1083⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3637⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5043 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1490,(R (R Z6366 u24 24) u88 88),Z1490,Z1490⟩,(R u113 Z2732 113),Z3881⟩,⟨⟨(R u79 Z658 79),Z5247,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R (R (R Z6948 u24 24) u70 70) u88 88),Z1809,Z1809⟩,(R u124 (R u122 Z3108 122) 124),(R Z4250 u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5467 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2131 u106 106),(R (R Z7310 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3375,(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4931 u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1151 u24 24),(R Z5817 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u49 Z2509 49),Z3688⟩,⟨⟨Z472,Z5089,Z472,Z472⟩,⟨(R u90 Z1527 90),(R Z6587 u110 110),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R (R Z2801 u114 114) u126 126),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z709,(R Z5285 u106 106),Z709,Z709⟩,⟨(R u102 Z1906 102),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3198 u58 58),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨Z951,(R (R Z5612 u36 36) u100 100),Z951,Z951⟩,⟨Z2198,Z7472,Z2198,Z2198⟩,Z3455,Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4652 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,Z5628,Z964,Z964⟩,⟨Z2224,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2224,Z2224⟩,Z3465⟩,⟨⟨(R u1 Z200 1),(R Z4940 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R (R Z5842 u106 106) u126 126),Z1168,Z1168⟩,(R u113 Z2530 113),Z3738⟩,⟨⟨(R u90 Z491 90),(R Z5120 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1534,Z6619,Z1534,Z1534⟩,(R u127 Z2834 127),Z4030⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5309 u126 126),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u102 Z1951 102),(R (R Z7089 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u63 Z3232 63),Z4348⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4735 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R Z5686 u126 126),Z1006,Z1006⟩,⟨Z2304,(R (R Z7523 u24 24) u88 88),Z2304,Z2304⟩,Z3536⟩,⟨⟨Z300,(R (R Z4984 u76 76) u106 106),Z300,Z300⟩,⟨Z1343,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1343,Z1343⟩,(R u49 Z2610 49),Z3773⟩,⟨⟨Z573,(R (R Z5153 u36 36) u100 100),Z573,Z573⟩,⟨Z1629,(R Z6759 u82 82),Z1629,Z1629⟩,Z2886,(R Z4106 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z5356 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2022,(R Z7195 u82 82),Z2022,Z2022⟩,Z3264,Z4458⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,(R Z5735 u106 106),Z1058,Z1058⟩,⟨Z2358,(R (R (R Z7548 u24 24) u88 88) u110 110),Z2358,Z2358⟩,Z3596⟩,⟨⟨Z354,(R (R (R Z5018 u36 36) u76 76) u100 100),Z354,Z354⟩,⟨Z1400,(R Z6207 u82 82),Z1400,Z1400⟩,(R (R Z2673 u36 36) u60 60),Z3831⟩,⟨⟨(R u15 Z622 15),(R (R Z5198 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6905 u70 70) u82 82) u92 92),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u63 Z3031 63),(R Z4186 u126 126)⟩,⟨⟨(R u15 Z767 15),(R Z5414 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2070 102),(R Z7251 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3321,(R (R Z4515 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4916 u76 76),Z141,Z141⟩,⟨Z1094,(R (R (R (R Z5773 u36 36) u100 100) u106 106) u126 126),Z1094,Z1094⟩,⟨Z2454,(R Z7647 u92 92),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u65 Z434 65),(R (R Z5053 u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R (R (R Z6386 u24 24) u88 88) u110 110),Z1499,Z1499⟩,(R u113 Z2744 113),(R Z3974 u76 76)⟩,⟨⟨Z680,(R (R Z5258 u36 36) u100 100),Z680,Z680⟩,⟨(R Z1815 u100 100),(R (R (R Z6954 u24 24) u70 70) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3124,(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R Z885 u26 26),Z5484,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2140,Z7380,Z2140,Z2140⟩,Z3394,(R (R Z4577 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5639,Z969,Z969⟩,⟨Z2240,(R (R (R Z7505 u24 24) u88 88) u92 92),Z2240,Z2240⟩,Z3491⟩,⟨⟨(R u65 Z232 65),(R (R Z4945 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),Z5853,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2536 113),Z3746⟩,⟨⟨(R u15 Z518 15),(R Z5131 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1543 90),Z6647,(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u127 Z2846 127),Z4038⟩,⟨⟨(R u15 Z728 15),(R (R Z5317 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R Z7093 u24 24) u88 88),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,(R u63 Z3238 63),(R Z4368 u126 126)⟩⟩,⟨⟨⟨Z35,Z4757,Z35,Z35⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5709 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2340,(R (R (R Z7527 u24 24) u88 88) u110 110),Z2340,Z2340⟩,Z3542⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1357,Z6135,Z1357,Z1357⟩,(R u113 Z2624 113),Z3799⟩,⟨⟨Z581,Z5168,Z581,Z581⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6793 u24 24) u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2897,Z4142⟩,⟨⟨(R u79 Z751 79),(R Z5372 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2028,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2028,Z2028⟩,(R u63 Z3272 63),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4860 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1071,Z5747,Z1071,Z1071⟩,⟨Z2367,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2367,Z2367⟩,Z3616⟩,⟨⟨(R Z379 u24 24),(R Z5032 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1447,Z6322,Z1447,Z1447⟩,(R (R Z2696 u100 100) u114 114),Z3866⟩,⟨⟨(R u15 Z634 15),(R Z5215 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z6918 u24 24) u70 70) u88 88),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R u127 (R u124 Z3051 124) 127),(R (R Z4213 u36 36) u100 100)⟩,⟨⟨(R u79 Z788 79),Z5439,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2081 u100 100),(R Z7273 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3328,Z4534⟩⟩,⟨⟨⟨Z158,(R Z4921 u76 76),Z158,Z158⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z5778 u36 36) u100 100) u126 126),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2478,(R Z7693 u110 110),Z2478,Z2478⟩,Z3663⟩,⟨⟨(R u65 Z446 65),Z5062,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R (R Z6394 u24 24) u88 88),Z1504,Z1504⟩,Z2764,Z3986⟩,⟨⟨Z691,(R (R Z5269 u36 36) u100 100),Z691,Z691⟩,⟨Z1886,(R (R Z6988 u70 70) u110 110),Z1886,Z1886⟩,(R u63 Z3136 63),Z4298⟩,⟨⟨(R Z889 u26 26),Z5595,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2147,(R (R Z7404 u24 24) u88 88),Z2147,Z2147⟩,Z3417,(R (R (R Z4588 u36 36) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4706 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z5655,Z974,Z974⟩,⟨Z2246,(R (R (R Z7509 u24 24) u88 88) u92 92),Z2246,Z2246⟩,Z3498⟩,⟨⟨Z249,(R (R Z4951 u76 76) u126 126),Z249,Z249⟩,⟨(R u90 Z1264 90),Z5970,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2545 49),Z3760⟩,⟨⟨(R u79 Z550 79),(R Z5141 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),(R Z4058 u76 76)⟩,⟨⟨(R u15 Z734 15),Z5341,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z7131,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,(R u127 Z3249 127),(R (R Z4430 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4777 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5713 u36 36) u100 100),Z1025,Z1025⟩,⟨(R Z2344 u110 110),(R (R Z7534 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3561⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,Z6147,Z1382,Z1382⟩,(R u113 Z2635 113),Z3813⟩,⟨⟨Z587,(R (R Z5177 u106 106) u126 126),Z587,Z587⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6801 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2908 u88 88),Z4158⟩,⟨⟨(R u15 Z759 15),(R (R Z5378 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2039,Z2039⟩,(R u127 (R u124 Z3296 124) 127),Z4492⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,(R (R Z5762 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7558 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3620⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5038 u76 76) u106 106),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1471,(R (R Z6358 u24 24) u88 88),Z1471,Z1471⟩,(R u49 Z2719 49),Z3875⟩,⟨⟨(R u79 Z648 79),(R Z5240 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u36 36),(R (R Z6942 u70 70) u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u124 (R u122 Z3099 122) 124),Z4224⟩,⟨⟨Z811,Z5460,Z811,Z811⟩,⟨Z2099,(R (R Z7293 u24 24) u88 88),Z2099,Z2099⟩,Z3359,(R (R Z4558 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4927 u36 36) u76 76) u100 100),Z179,Z179⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z5783 u36 36) u100 100),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R Z2503 u110 110),Z7766,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3670⟩,⟨⟨(R u65 Z452 65),(R Z5072 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1515,Z6543,Z1515,Z1515⟩,(R u102 Z2782 102),Z4002⟩,⟨⟨Z695,(R (R Z5273 u36 36) u100 100),Z695,Z695⟩,⟨(R u102 Z1899 102),(R Z7047 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3166 127),Z4320⟩,⟨⟨Z948,(R (R Z5609 u36 36) u100 100),Z948,Z948⟩,⟨Z2189,(R (R Z7409 u24 24) u88 88),Z2189,Z2189⟩,Z3434,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4720 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R (R Z5668 u36 36) u100 100),Z984,Z984⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z7518 u24 24) u88 88) u110 110),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3517⟩,⟨⟨(R Z270 u38 38),(R Z4962 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z6003,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,(R u49 Z2597 49),Z3764⟩,⟨⟨(R u79 Z557 79),(R Z5147 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6734 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2880,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u79 Z743 79),Z5348,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,Z7165,Z2002,Z2002⟩,(R u127 Z3257 127),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,Z5726,Z1051,Z1051⟩,⟨Z2351,(R (R Z7541 u24 24) u88 88),Z2351,Z2351⟩,Z3589⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),Z6163,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2668 u36 36) u60 60),Z3826⟩,⟨⟨Z591,(R Z5189 u126 126),Z591,Z591⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6819 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2927 49),Z4172⟩,⟨⟨(R u15 Z763 15),(R Z5397 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z2059 102),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z3300 127),Z4504⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4910 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1084,(R (R (R Z5767 u36 36) u100 100) u126 126),Z1084,Z1084⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7564 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3639⟩,⟨⟨(R u1 Z414 1),(R Z5047 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,(R (R Z6370 u24 24) u88 88),Z1491,Z1491⟩,(R u113 Z2733 113),Z3884⟩,⟨⟨(R u79 Z659 79),(R (R Z5248 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1810,(R (R (R Z6949 u24 24) u70 70) u88 88),Z1810,Z1810⟩,(R u124 (R u122 Z3109 122) 124),Z4262⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5468 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2133 u106 106) u121 121),(R (R Z7313 u24 24) u88 88),(R (R Z2133 u106 106) u121 121),(R (R Z2133 u106 106) u121 121)⟩,Z3378,(R (R Z4570 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4933 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1153 u24 24),(R Z5819 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2511 49),Z3697⟩,⟨⟨(R Z480 u26 26),Z5091,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1528,Z6602,Z1528,Z1528⟩,Z2806,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R Z718 u70 70),(R Z5291 u126 126),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1907 102),(R (R Z7084 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z3199 u58 58),(R (R Z4331 u36 36) u100 100)⟩,⟨⟨Z952,(R (R Z5613 u36 36) u100 100),Z952,Z952⟩,⟨Z2212,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2212,Z2212⟩,Z3456,Z4638⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4672 u106 106) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z965,(R Z5634 u106 106),Z965,Z965⟩,⟨Z2230,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2230,Z2230⟩,Z3467⟩,⟨⟨(R u1 Z201 1),(R Z4941 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5843 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2532 113),Z3739⟩,⟨⟨(R u90 Z502 90),Z5123,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1537 90),Z6630,(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u127 Z2837 127),Z4032⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5314,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u102 Z1953 102),(R (R Z7090 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u63 Z3233 63),Z4352⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4740 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z5692 u106 106) u126 126),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2318,(R (R Z7524 u24 24) u88 88),Z2318,Z2318⟩,Z3538⟩,⟨⟨(R u15 Z302 15),(R Z4988 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1344,(R Z6103 u82 82),Z1344,Z1344⟩,(R u113 Z2621 113),Z3774⟩,⟨⟨Z574,(R (R Z5154 u36 36) u100 100),Z574,Z574⟩,⟨(R Z1630 u24 24),(R (R Z6765 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2888,(R Z4110 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z5363 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2024,(R (R Z7198 u82 82) u110 110),Z2024,Z2024⟩,(R u63 Z3266 63),(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1059,(R (R Z5737 u106 106) u126 126),Z1059,Z1059⟩,⟨Z2360,(R (R Z7549 u24 24) u88 88),Z2360,Z2360⟩,Z3613⟩,⟨⟨Z366,(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),Z366,Z366⟩,⟨Z1402,(R (R Z6238 u24 24) u88 88),Z1402,Z1402⟩,(R u124 Z2678 124),Z3832⟩,⟨⟨(R u15 Z630 15),Z5204,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6910 u70 70) u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u63 Z3037 63),Z4190⟩,⟨⟨(R u15 Z768 15),Z5431,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z2071 102),(R (R Z7253 u82 82) u110 110),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3325,(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨Z146,(R Z4917 u76 76),Z146,Z146⟩,⟨Z1095,(R (R Z5774 u36 36) u100 100),Z1095,Z1095⟩,⟨Z2475,(R Z7673 u92 92),Z2475,Z2475⟩,Z3649⟩,⟨⟨(R u65 Z437 65),(R (R Z5055 u76 76) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R (R Z6387 u24 24) u88 88) u110 110),Z1500,Z1500⟩,(R u113 Z2745 113),Z3978⟩,⟨⟨Z688,(R Z5261 u106 106),Z688,Z688⟩,⟨Z1817,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z1817,Z1817⟩,(R u63 Z3125 63),Z4282⟩,⟨⟨(R Z886 u26 26),Z5503,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2141,(R (R (R Z7399 u24 24) u88 88) u92 92),Z2141,Z2141⟩,Z3395,(R (R Z4578 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z5647,Z970,Z970⟩,⟨Z2241,(R (R (R Z7506 u24 24) u88 88) u92 92),Z2241,Z2241⟩,Z3493⟩,⟨⟨(R u65 Z237 65),(R Z4946 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5859 u126 126),Z1235,Z1235⟩,(R (R (R u113 Z2540 113) u114 114) u121 121),Z3756⟩,⟨⟨(R u15 Z519 15),Z5134,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1550 u126 126),(R Z6659 u110 110),(R Z1550 u126 126),(R Z1550 u126 126)⟩,(R u127 Z2847 127),Z4040⟩,⟨⟨(R u15 Z730 15),Z5319,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z7108 u92 92),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,(R u63 Z3239 63),Z4422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4772,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R Z5710 u36 36) u100 100) u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2341,(R (R Z7528 u24 24) u88 88),Z2341,Z2341⟩,Z3543⟩,⟨⟨(R u15 Z320 15),(R Z4998 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1361,Z6139,Z1361,Z1361⟩,(R u113 Z2632 113),Z3800⟩,⟨⟨Z582,(R Z5171 u126 126),Z582,Z582⟩,⟨(R Z1656 u88 88),(R (R (R Z6794 u24 24) u88 88) u92 92),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2899,Z4146⟩,⟨⟨(R u79 Z754 79),(R (R Z5374 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2029,Z2029⟩,(R u63 Z3273 63),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1072,(R Z5749 u126 126),Z1072,Z1072⟩,⟨(R Z2370 u38 38),(R (R Z7554 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3617⟩,⟨⟨Z386,(R Z5033 u76 76),Z386,Z386⟩,⟨Z1464,Z6323,Z1464,Z1464⟩,Z2700,Z3868⟩,⟨⟨(R u79 Z645 79),Z5218,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R (R (R Z6932 u24 24) u70 70) u88 88),Z1765,Z1765⟩,(R u127 Z3061 127),(R (R Z4214 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),(R Z5442 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,(R Z7275 u82 82),Z2084,Z2084⟩,Z3351,Z4538⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4924 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5779 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2479,(R Z7714 u110 110),Z2479,Z2479⟩,Z3665⟩,⟨⟨(R u65 Z447 65),(R (R Z5063 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1509,Z6423,Z1509,Z1509⟩,Z2768,Z3992⟩,⟨⟨Z692,(R (R (R Z5270 u36 36) u100 100) u106 106),Z692,Z692⟩,⟨(R Z1893 u38 38),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3140 63),Z4300⟩,⟨⟨Z917,(R (R Z5598 u36 36) u100 100),Z917,Z917⟩,⟨Z2149,(R (R Z7406 u24 24) u88 88),Z2149,Z2149⟩,Z3418,(R Z4624 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4708 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z5656 u106 106),Z978,Z978⟩,⟨Z2249,(R (R (R Z7510 u24 24) u88 88) u92 92),Z2249,Z2249⟩,Z3501⟩,⟨⟨Z258,(R Z4954 u76 76),Z258,Z258⟩,⟨(R Z1287 u121 121),(R (R Z5974 u24 24) u88 88),(R Z1287 u121 121),(R Z1287 u121 121)⟩,(R u49 Z2547 49),Z3761⟩,⟨⟨(R u79 Z551 79),Z5143,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2855,(R Z4060 u76 76)⟩,⟨⟨(R u15 Z735 15),(R (R Z5342 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z7133 u110 110),Z1977,Z1977⟩,(R u127 Z3250 127),(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4779,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R (R Z5714 u36 36) u100 100),Z1038,Z1038⟩,⟨(R Z2345 u110 110),(R (R (R Z7535 u24 24) u88 88) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3572⟩,⟨⟨(R u79 Z335 79),(R Z5008 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1387,Z6151,Z1387,Z1387⟩,(R u113 Z2636 113),Z3816⟩,⟨⟨Z588,Z5179,Z588,Z588⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2909 u88 88),Z4160⟩,⟨⟨(R u15 Z760 15),(R (R Z5379 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2040,Z2040⟩,(R u127 (R u124 Z3297 124) 127),Z4498⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4904 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1081,(R (R Z5763 u36 36) u100 100),Z1081,Z1081⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7559 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3632⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5039 u76 76) u106 106),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1473,(R (R Z6362 u24 24) u88 88),Z1473,Z1473⟩,(R u113 Z2727 113),Z3879⟩,⟨⟨(R u79 Z656 79),Z5243,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u124 (R u122 Z3100 122) 124),Z4234⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5465 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2107,(R (R Z7307 u24 24) u88 88),Z2107,Z2107⟩,Z3372,(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4929 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z5785 u36 36) u100 100) u126 126),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,(R Z2504 u110 110),Z3680⟩,⟨⟨Z459,(R (R Z5078 u36 36) u100 100),Z459,Z459⟩,⟨Z1516,(R Z6555 u110 110),Z1516,Z1516⟩,(R u102 Z2789 102),Z4004⟩,⟨⟨Z696,(R (R Z5274 u36 36) u100 100),Z696,Z696⟩,⟨(R u102 Z1900 102),(R Z7048 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3175 u121 121) u126 126),Z4324⟩,⟨⟨Z949,(R (R (R Z5610 u36 36) u100 100) u106 106),Z949,Z949⟩,⟨Z2191,(R Z7424 u92 92),Z2191,Z2191⟩,Z3437,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4726 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R (R Z5669 u36 36) u100 100),Z985,Z985⟩,⟨Z2295,(R (R Z7519 u24 24) u88 88),Z2295,Z2295⟩,Z3521⟩,⟨⟨(R Z271 u38 38),(R Z4963 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z6013 u110 110),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,(R u49 Z2598 49),Z3765⟩,⟨⟨(R Z562 u76 76),(R (R Z5149 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2881 u24 24),(R Z4090 u76 76)⟩,⟨⟨(R u79 Z744 79),Z5349,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2004,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2004,Z2004⟩,(R u127 Z3260 127),Z4446⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,Z5728,Z1052,Z1052⟩,⟨Z2352,(R (R (R Z7542 u24 24) u88 88) u110 110),Z2352,Z2352⟩,Z3591⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u92 92),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2670 u36 36),Z3827⟩,⟨⟨Z618,Z5195,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6866,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2932 49),Z4174⟩,⟨⟨(R u15 Z764 15),(R Z5399 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z2060 102),(R (R Z7233 u82 82) u92 92),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3317,(R Z4510 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1085,Z1085⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7568 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3641⟩,⟨⟨(R u1 Z415 1),(R Z5048 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R (R Z6374 u24 24) u88 88),Z1494,Z1494⟩,(R u113 Z2738 113),Z3885⟩,⟨⟨(R u79 Z660 79),(R Z5251 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z6950 u24 24) u70 70) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u124 (R u122 Z3111 122) 124),Z4266⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5469 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2134 u106 106) u121 121),(R (R Z7315 u24 24) u88 88),(R (R Z2134 u106 106) u121 121),(R (R Z2134 u106 106) u121 121)⟩,Z3380,(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4936 u76 76) u126 126),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1154 u24 24),(R Z5827 u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2514 49),Z3719⟩,⟨⟨(R Z482 u26 26),(R (R Z5092 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1529,Z6603,Z1529,Z1529⟩,(R u63 Z2814 63),Z4018⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5292 u106 106),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1911,(R (R Z7085 u24 24) u88 88),Z1911,Z1911⟩,(R Z3200 u58 58),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨Z960,(R (R Z5614 u36 36) u100 100),Z960,Z960⟩,⟨Z2217,(R (R Z7491 u24 24) u88 88),Z2217,Z2217⟩,Z3458,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4676,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z5635 u106 106),Z966,Z966⟩,⟨Z2236,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2236,Z2236⟩,Z3488⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1177 u88 88),(R (R Z5846 u106 106) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2533 113),Z3741⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5128 u36 36) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1538 90),(R Z6638 u110 110),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u127 Z2840 127),Z4034⟩,⟨⟨(R u15 Z726 15),Z5315,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1956 102),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3235 63),Z4356⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4747 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5694,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2319,(R (R Z7525 u24 24) u88 88),Z2319,Z2319⟩,Z3539⟩,⟨⟨(R u15 Z305 15),(R (R Z4990 u76 76) u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1355,(R (R Z6114 u24 24) u88 88),Z1355,Z1355⟩,(R u113 Z2622 113),Z3793⟩,⟨⟨Z579,(R (R (R Z5156 u36 36) u100 100) u126 126),Z579,Z579⟩,⟨(R Z1631 u24 24),Z6772,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2891,Z4126⟩,⟨⟨(R u79 Z749 79),(R Z5366 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2025,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z2025,Z2025⟩,(R u63 Z3267 63),(R Z4468 u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4849 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1064,Z5739,Z1064,Z1064⟩,⟨Z2361,(R (R Z7550 u24 24) u88 88),Z2361,Z2361⟩,Z3614⟩,⟨⟨(R Z377 u24 24),(R (R Z5029 u76 76) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1411,(R (R Z6294 u24 24) u88 88),Z1411,Z1411⟩,(R u124 Z2682 124),Z3854⟩,⟨⟨(R u15 Z631 15),(R Z5207 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6913 u70 70) u82 82) u110 110),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 (R u124 Z3049 124) 127),Z4208⟩,⟨⟨(R u79 Z786 79),(R (R Z5433 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z2072 102),(R Z7254 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3326,Z4522⟩⟩,⟨⟨⟨Z147,(R Z4918 u76 76),Z147,Z147⟩,⟨Z1096,(R (R Z5775 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2476,(R (R Z7678 u92 92) u110 110),Z2476,Z2476⟩,Z3651⟩,⟨⟨(R u65 Z440 65),Z5057,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1502,(R (R (R Z6388 u24 24) u88 88) u110 110),Z1502,Z1502⟩,Z2753,Z3980⟩,⟨⟨Z689,Z5264,Z689,Z689⟩,⟨Z1871,(R (R (R Z6956 u24 24) u70 70) u88 88),Z1871,Z1871⟩,(R u63 Z3127 63),Z4290⟩,⟨⟨Z887,(R Z5505 u126 126),Z887,Z887⟩,⟨Z2143,(R (R Z7400 u24 24) u88 88),Z2143,Z2143⟩,Z3397,(R (R Z4580 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,(R Z5649 u126 126),Z972,Z972⟩,⟨Z2242,(R (R (R Z7507 u24 24) u88 88) u92 92),Z2242,Z2242⟩,Z3495⟩,⟨⟨(R u65 Z239 65),(R Z4948 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R Z5865 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2542 49),Z3758⟩,⟨⟨(R u15 Z524 15),(R (R Z5138 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6675 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2849 127),(R Z4046 u126 126)⟩,⟨⟨(R u15 Z731 15),Z5323,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R Z7112 u92 92),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,(R u63 Z3247 63),Z4424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z5711 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R Z2342 u110 110),(R (R Z7529 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3553⟩,⟨⟨(R u79 Z328 79),(R Z4999 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z6142,Z1366,Z1366⟩,(R u113 Z2633 113),Z3810⟩,⟨⟨Z585,(R Z5173 u106 106),Z585,Z585⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6796 u24 24) u88 88),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,Z2902,(R (R Z4150 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2030,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2030,Z2030⟩,(R u63 Z3274 63),Z4482⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4864 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1074,(R Z5751 u126 126),Z1074,Z1074⟩,⟨(R Z2373 u38 38),(R (R Z7555 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3618⟩,⟨⟨Z397,(R (R Z5035 u76 76) u126 126),Z397,Z397⟩,⟨Z1469,(R (R Z6350 u24 24) u88 88),Z1469,Z1469⟩,(R u49 Z2706 49),Z3873⟩,⟨⟨(R u79 Z646 79),(R Z5221 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1782,(R Z6933 u70 70),Z1782,Z1782⟩,(R u127 Z3062 127),(R (R Z4215 u36 36) u100 100)⟩,⟨⟨(R u79 Z793 79),(R (R Z5444 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2086,(R (R Z7279 u82 82) u110 110),Z2086,Z2086⟩,Z3352,Z4542⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4925 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5780 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2501 u110 110),Z7739,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3666⟩,⟨⟨(R u65 Z449 65),(R Z5066 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,(R Z6451 u92 92),Z1510,Z1510⟩,(R Z2776 u38 38),Z3998⟩,⟨⟨Z693,(R (R Z5271 u36 36) u100 100),Z693,Z693⟩,⟨(R Z1894 u38 38),(R (R Z7041 u82 82) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3164 127),Z4302⟩,⟨⟨Z922,(R Z5601 u106 106),Z922,Z922⟩,⟨Z2151,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2151,Z2151⟩,Z3420,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z5659,Z979,Z979⟩,⟨Z2255,(R (R Z7512 u24 24) u88 88),Z2255,Z2255⟩,Z3505⟩,⟨⟨Z261,(R (R (R Z4956 u36 36) u76 76) u100 100),Z261,Z261⟩,⟨(R u90 Z1320 90),(R Z5982 u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2548 49),Z3762⟩,⟨⟨(R u79 Z555 79),Z5144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6727 u70 70) u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2859,(R Z4070 u76 76)⟩,⟨⟨(R u15 Z741 15),Z5344,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,Z7134,Z1978,Z1978⟩,(R u127 Z3253 127),Z4438⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4780,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R (R Z5716 u36 36) u100 100) u126 126),Z1046,Z1046⟩,⟨Z2347,(R (R Z7537 u24 24) u88 88),Z2347,Z2347⟩,Z3575⟩,⟨⟨(R u79 Z340 79),(R Z5009 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1388 u92 92),(R Z6155 u110 110),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2645,Z3817⟩,⟨⟨Z589,Z5183,Z589,Z589⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6803 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2910 u88 88),Z4168⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5381 u36 36) u100 100) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2050,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z2050,Z2050⟩,(R u127 Z3298 127),Z4500⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4906 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1082,(R (R Z5764 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3633⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1482,(R (R Z6363 u24 24) u88 88),Z1482,Z1482⟩,(R u113 Z2731 113),Z3880⟩,⟨⟨(R u79 Z657 79),(R Z5246 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),Z1808,Z1808⟩,(R u124 Z3105 124),Z4238⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2130 u106 106) u121 121),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z2130 u106 106) u121 121),(R (R Z2130 u106 106) u121 121)⟩,Z3373,(R (R (R Z4564 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4930 u76 76) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R (R (R Z5787 u36 36) u100 100) u126 126),Z1129,Z1129⟩,Z2505,Z3686⟩,⟨⟨Z460,Z5084,Z460,Z460⟩,⟨Z1520,Z6574,Z1520,Z1520⟩,(R u102 Z2795 102),Z4006⟩,⟨⟨Z697,(R (R (R Z5276 u36 36) u100 100) u126 126),Z697,Z697⟩,⟨(R u102 Z1905 102),(R (R Z7049 u82 82) u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3185,(R (R Z4329 u36 36) u100 100)⟩,⟨⟨Z950,(R (R Z5611 u36 36) u100 100),Z950,Z950⟩,⟨Z2197,(R Z7440 u110 110),Z2197,Z2197⟩,Z3452,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4728 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R (R Z5671 u36 36) u100 100) u126 126),Z986,Z986⟩,⟨Z2300,(R (R Z7520 u24 24) u88 88),Z2300,Z2300⟩,Z3524⟩,⟨⟨(R Z272 u38 38),(R (R Z4965 u76 76) u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z6042 u70 70),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u49 Z2608 49),Z3767⟩,⟨⟨Z567,(R (R (R Z5150 u36 36) u100 100) u106 106),Z567,Z567⟩,⟨Z1606,(R (R Z6752 u82 82) u92 92),Z1606,Z1606⟩,(R Z2883 u24 24),(R Z4098 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z5351 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2009,(R Z7181 u82 82),Z2009,Z2009⟩,(R u127 Z3261 127),Z4450⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4788,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,(R Z5731 u126 126),Z1053,Z1053⟩,⟨Z2354,(R (R Z7546 u24 24) u88 88),Z2354,Z2354⟩,Z3594⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R (R Z6186 u82 82) u92 92),Z1393,Z1393⟩,(R (R Z2671 u36 36) u60 60),Z3829⟩,⟨⟨(R u15 Z619 15),Z5196,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3018,Z4176⟩,⟨⟨(R u15 Z765 15),(R (R Z5402 u106 106) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2065,(R Z7243 u82 82),Z2065,Z2065⟩,Z3318,(R (R Z4513 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4913 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,(R (R (R Z5770 u36 36) u100 100) u106 106),Z1086,Z1086⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7643 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3642⟩,⟨⟨(R u1 Z423 1),(R (R Z5050 u76 76) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1496,(R (R Z6375 u24 24) u88 88),Z1496,Z1496⟩,(R u113 Z2739 113),Z3886⟩,⟨⟨Z669,Z5254,Z669,Z669⟩,⟨(R Z1813 u100 100),(R (R (R Z6951 u24 24) u70 70) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u124 Z3114 124),Z4270⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5470 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2137,(R (R Z7317 u24 24) u88 88),Z2137,Z2137⟩,Z3392,(R (R Z4574 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4937 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1155,(R Z5834 u126 126),Z1155,Z1155⟩,(R u49 Z2515 49),Z3733⟩,⟨⟨(R Z483 u26 26),Z5099,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1531 90),Z6611,(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u63 Z2815 63),Z4020⟩,⟨⟨(R Z720 u110 110),(R Z5294 u106 106),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1912,(R (R Z7086 u24 24) u88 88),Z1912,Z1912⟩,Z3201,Z4340⟩,⟨⟨Z961,(R (R (R Z5616 u36 36) u100 100) u126 126),Z961,Z961⟩,⟨Z2218,(R (R Z7494 u24 24) u88 88),Z2218,Z2218⟩,Z3460,(R Z4646 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21907 ok21907)
