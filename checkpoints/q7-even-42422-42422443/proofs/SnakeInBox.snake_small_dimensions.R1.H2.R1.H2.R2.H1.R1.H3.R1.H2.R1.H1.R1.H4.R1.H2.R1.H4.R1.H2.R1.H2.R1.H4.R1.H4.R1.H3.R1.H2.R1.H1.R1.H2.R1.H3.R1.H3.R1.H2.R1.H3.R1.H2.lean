import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s28449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 1044938474622779428) (lf 57349)) (node (lf 6509830173) (lf 7822176171160722800656) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 107764958265412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756683911430455428) (lf 734172510832263184) (lf 8117504234619358806058) (lf 756683911430455428)) (node (lf 31339370061833) (lf 1134999473395925016) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249052440094493409292) (lf 119854284357708) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 819747502097350696) (lf 7674737348549831868472) (lf 79724190736521)) (node (lf 12282388627) (lf 783712104586002460) (lf 12282388627) (lf 12282388627)) (node (lf 8929206034056095482002) (lf 891789698409218060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 666609718449569804) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 116559171977292) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 927833887450169384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 990896932522786854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 846758097833033748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3490135) (lf 801731996492890150) (lf 1204363)) (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 864793390553235514) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876069) (lf 990906273606893648) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 981874338628845584) (lf 882808885621522480) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 954865381221548056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 1008923971792142422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 891787497708060680) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 7453376421863937851452) (lf 3422724115)) (node (lf 12617924756) (lf 954848888547278876) (lf 12617924756) (lf 12617924756)) (node (lf 7852433429) (lf 81370236190740) (lf 7852433429) (lf 7852433429)) (node (lf 974943) (lf 828739301008605196) (lf 974943) (lf 974943))) (node (node (lf 51129237020685) (lf 1135020366734786638) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 107764957872176) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522847) (lf 828743703081713684) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 1134986279256686608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436383241) (lf 981890277923455040) (lf 5436383241) (lf 5436383241)) (node (lf 15638257863) (lf 6936606350433440595976) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537279629) (lf 107215269134360) (lf 111058459639856) (lf 10537279629)) (node (lf 1433647) (lf 7516815384) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 882810539452432392) (lf 53331750395921) (lf 53331750395921)) (node (lf 1675407238955302996) (lf 8560117987306438590472) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 46731190542357) (lf 1008906383028650038) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 100617327796375) (lf 6862972514117985091624) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 6375735332) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105473) (lf 7305739392490930634764) (lf 2105473) (lf 2105473))) (node (node (lf 121508719763613) (lf 123156241973344) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 7822257252446690033710) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 12818743344) (lf 139103322218709) (lf 139103322218709)) (node (lf 3244337) (lf 1044916485195890708) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 1044928579018031146) (lf 11208302727)) (node (lf 26940786663461) (lf 85767007469592) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461643) (lf 9298140903429819285568) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 8559955857719852957704) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 837759151358033948) (lf 8117459203021131530290) (lf 11745222791)) (node (lf 26941189333009) (lf 6862945485923151052828) (lf 26941189333009) (lf 26941189333009)) (node (lf 102157552558725185994768402) (lf 74774576095240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17181884600) (lf 8117459179931387346952) (lf 17181884600) (lf 17181884600))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 990907374527807570) (lf 5838675991)) (node (lf 12416639145) (lf 9297978760649094119464) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054145634328) (lf 120952655151140) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3318163) (lf 8560199054298754662412) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 1008885487810838544) (lf 1319067) (lf 1319067)) (node (lf 70922862534705) (lf 8043735274921919152174) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827023) (lf 936852082962071612) (lf 1827023) (lf 1827023)) (node (lf 3277117) (lf 107756703318052) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 990899676335603748) (lf 155655)) (node (lf 4362346513) (lf 9297915697060171284496) (lf 4362346513) (lf 4362346513)) (node (lf 5704884293) (lf 1135007169977614390) (lf 5704884293) (lf 5704884293)) (node (lf 1876163) (lf 1004417079401119814) (lf 1876163) (lf 1876163))) (node (node (lf 92368641532038) (lf 819744752043212816) (lf 891810587452260400) (lf 92368641532038)) (node (lf 89464347826477860678582280) (lf 954858784151683096) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929465358) (lf 138546787516492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 7674593206973476683784) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697043081) (lf 107213658619944) (lf 8117477220718175928376) (lf 114908697043081)) (node (lf 16308920467) (lf 7822239228152575868956) (lf 16308920467) (lf 16308920467)) (node (lf 7852433491) (lf 945832893937762316) (lf 7852433491) (lf 7852433491)) (node (lf 14020102025499227422780) (lf 882782497342259212) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 123156241842252) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 1008898681950797864) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 105014769352746) (lf 53332555817045) (lf 53332555817045)) (node (lf 3490073) (lf 936830091722620948) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3473755) (lf 891803990382477350) (lf 1597587)) (node (lf 1466531) (lf 864770298393133072) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 102262098198586) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 114356994695248) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 89619862257680) (lf 891820483057057840) (lf 1155085)) (node (lf 11745452171) (lf 927847081589604376) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 9298167939321234718810) (lf 62127843434573) (lf 62127843434573)) (node (lf 7718199347) (lf 74774575710216) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 107214061568046) (lf 8560199080687033729084) (lf 10403094675)) (node (lf 31339772796951) (lf 85769423781916) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785941) (lf 909808494965243924) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105583) (lf 909804095509233676) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 1008922877850550356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 8265123222106065813544) (lf 12953559227) (lf 12953559227)) (node (lf 68725718556749) (lf 108858027065392) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260709) (lf 8117450179329202356244) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 7453376409769309945894) (lf 10000375941)) (node (lf 96218610196615) (lf 7896161305839299887120) (lf 96218610196615) (lf 96218610196615)) (node (lf 860241) (lf 7896134310629814681664) (lf 860241) (lf 860241)) (node (lf 16577781959) (lf 7674476113383164837896) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973579) (lf 116561319460888) (lf 114356994572336) (lf 1140973579)) (node (lf 25841409253391) (lf 1008922871206674456) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 891787499385962504) (lf 7583965201) (lf 7583965201)) (node (lf 2023655) (lf 7453331357280361742344) (lf 2023655) (lf 2023655))) (node (node (lf 10182981046451145187332) (lf 864793393975787578) (lf 8560280149878373056580) (lf 10182981046451145187332)) (node (lf 9076653869361651925142) (lf 7822203205952626606120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 103360468844580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969249) (lf 7305757406889440149516) (lf 8657969249) (lf 8657969249))) (node (node (lf 6936696433977169445004) (lf 138551552344176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 7896071250339426730030) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329564) (lf 936853737799548978) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3309875) (lf 882796790993436708) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 7231952432688632627242) (lf 11208417415)) (node (lf 31339370061863) (lf 85769423388696) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173196812426) (lf 954876376337989708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925291) (lf 74770012209160) (lf 1925291) (lf 1925291))) (node (node (lf 9346855575561) (lf 107212853313564) (lf 936846586813218866) (lf 9346855575561)) (node (lf 62125695688721) (lf 7822176177757792567324) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953392339) (lf 105012755988492) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 8117477194329896861704) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 927848738507571264) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 7822257249148155150376) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 7785406500) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 936825696092291084) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 6715317483540607893520) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288176160) (lf 8265105211006091182126) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 123709890896033) (lf 891820484734795844) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440961) (lf 127550328537124) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1044943972181000228) (lf 1138821)) (node (lf 12953329821) (lf 783705505100316688) (lf 12953329821) (lf 12953329821)) (node (lf 116561454579844) (lf 954863184077553718) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892547) (lf 936859785985917002) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 864780748316999696) (lf 97864319909936) (lf 5033271307)) (node (lf 128105521160329) (lf 837769590141796376) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858300559) (lf 1008919573745631310) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323209296) (lf 7231889363602151653384) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674566190327676371080) (lf 1008913530189774888) (lf 936849885348102200) (lf 7674566190327676371080)) (node (lf 12685090995) (lf 8264979100320919928860) (lf 12685090995) (lf 12685090995)) (node (lf 64327135158341) (lf 1044912086343999500) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249050813) (lf 990868890009763852) (lf 17249050813) (lf 17249050813))) (node (node (lf 12550627467) (lf 138549404860492) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 8043708250025619996712) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294605) (lf 882798991828877354) (lf 51133398294605) (lf 51133398294605)) (node (lf 3473693) (lf 81371645476884) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3342685) (lf 6936777503711955402790) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 864770300809052176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4765294601) (lf 9298113878533520130106) (lf 4765294601) (lf 4765294601)) (node (lf 15638241477) (lf 115456506323026) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474236461066) (lf 89620666875928) (lf 990899676335603760) (lf 9887797112474236461066)) (node (lf 15771984011) (lf 1008911876090232856) (lf 15771984011) (lf 15771984011)) (node (lf 5436465169) (lf 630578720997998600) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 801715508247674888) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 8117459212916736180292) (lf 14161207443)) (node (lf 65424633258023) (lf 954848890426392604) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960574963860) (lf 945837291984273428) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056431) (lf 1044912086343614476) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 1008923975214694486) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 9298167911833444024360) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983196) (lf 114362027737136) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3211559) (lf 891794097865015316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3408241) (lf 8560226090190170095654) (lf 1105927)) (node (lf 100617059360903) (lf 963849492611383312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 9298086860234290741312) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 666607514862911496) (lf 1908841) (lf 1908841))) (node (node (lf 3154239495) (lf 123158389325848) (lf 7674692309255023198258) (lf 3154239495)) (node (lf 91277957943850287122137102) (lf 117655261069336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123159329751184) (lf 1004417075240370184) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880247) (lf 846751504521461768) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 8560226107782356140102) (lf 10537312389)) (node (lf 35737953558569) (lf 9297942731852075089960) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839167513) (lf 108864469516324) (lf 5839167513) (lf 5839167513)) (node (lf 17249050849) (lf 7453367388276404027404) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414155484147122316) (lf 819734300642705424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 954858784151928878) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 882806688410271800) (lf 1826911) (lf 1826911)) (node (lf 3211577) (lf 1044926379994693668) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122313) (lf 3473789) (lf 8117414162626811232298) (lf 1122313)) (node (lf 57728185999399) (lf 864783491727163416) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 963886874261880908) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 882780298319003656) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 981891931620196380) (lf 7231970454783723536440) (lf 44533509398541)) (node (lf 62126769446929) (lf 756690506821730332) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410819158163) (lf 765688908842614796) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980599027) (lf 8560226073697495678984) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 981891934036115520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526441) (lf 864783492532666408) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439179) (lf 860290894061338662) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 81367081975828) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 7822122127965194256400) (lf 1237135) (lf 1237135)) (node (lf 9445602264933595545760) (lf 1135002771931398190) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 936856487451033668) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3547567) (lf 97864319909924) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1044956066809085988) (lf 1138823)) (node (lf 15101075617) (lf 783705507516235792) (lf 15101075617) (lf 15101075617)) (node (lf 5839118407) (lf 864793388137316410) (lf 5839118407) (lf 5839118407)) (node (lf 1925283) (lf 1044946177043005514) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 927848735286345744) (lf 945857082320945200) (lf 11476770955)) (node (lf 1044936279962468488) (lf 100063074762776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297862) (lf 9298140914424935563348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 765686711228645384) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 936836693155217544) (lf 864786796906020910) (lf 7305793462074738245692) (lf 936836693155217544)) (node (lf 103366442500244) (lf 8265006121918684200988) (lf 103366442500244) (lf 103366442500244)) (node (lf 7852499029) (lf 81370236092436) (lf 7852499029) (lf 7852499029)) (node (lf 1056863) (lf 7305658327697637818380) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 7896161319033439420456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 105015306240048) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408159) (lf 7453313349478921994260) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 8560118003799113007142) (lf 2483134469)) (node (lf 30239724199943) (lf 963849490866470928) (lf 30239724199943) (lf 30239724199943)) (node (lf 581641) (lf 1135009369001164858) (lf 581641) (lf 581641)) (node (lf 7047274535) (lf 127551134302303) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940491) (lf 107214597963800) (lf 1044943972181000240) (lf 9731940491)) (node (lf 1548459) (lf 116553870311448) (lf 1548459) (lf 1548459)) (node (lf 6510223437) (lf 860278797419986952) (lf 6510223437) (lf 6510223437)) (node (lf 1675407238955417700) (lf 7453313342881852227592) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 7748434236364146507923) (lf 927841589735833654) (lf 8117477227315245695044) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9298140883638609985564) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839151175) (lf 105014500835364) (lf 5839151175) (lf 5839151175)) (node (lf 2023615) (lf 7674647252368028483596) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730843) (lf 1135024766928781398) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559197) (lf 7822239238048180518958) (lf 12953559197) (lf 12953559197)) (node (lf 123709890977949) (lf 120959097602096) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195179) (lf 936830094138802196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 828755793683021866) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 756690501989793816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233316286277107722) (lf 9298113881832055013440) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638241449) (lf 7305577260705321746440) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745239183) (lf 756694358065217564) (lf 7748515314347014651954) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1135030259721961496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034097808) (lf 1044940126038065160) (lf 15034097808) (lf 15034097808)) (node (lf 16577798329) (lf 8117450172732132589576) (lf 16577798329) (lf 16577798329))) (node (node (lf 954848892909928580) (lf 1008908582051905594) (lf 945866980207509578) (lf 954848892909928580)) (node (lf 1405158271937331240) (lf 7822239234749645635624) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 794709) (lf 114355585286180) (lf 794709) (lf 794709)) (node (lf 17248821441) (lf 7674737324360576057356) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 927820693310210064) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 1135002771931103278) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 936849883938816056) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 936842186350477348) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2751668233) (lf 3383707) (lf 8560172049193664806954) (lf 2751668233)) (node (lf 57727649128485) (lf 963862685005709336) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 1135023662652096588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 990866690986508296) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429028706310520840) (lf 107212853608476) (lf 7748515317645549535288) (lf 82209907429028706310520840)) (node (lf 32439284424723) (lf 783712102170083356) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605361344659) (lf 860288693293219852) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 1044909888126124040) (lf 16846315739) (lf 16846315739))) (node (node (lf 3825410057) (lf 107215269527616) (lf 3825410057) (lf 3825410057)) (node (lf 32439015923739) (lf 8043645199630836695080) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 891817740720455718) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490065) (lf 81371645378580) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 6862945479326081286160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 864791189114060854) (lf 581699) (lf 581699)) (node (lf 942181) (lf 990899682979577924) (lf 942181) (lf 942181)) (node (lf 3342661) (lf 936849882931986468) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 891820483057057828) (lf 90117)) (node (lf 2214797329) (lf 8043537100045640073232) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 954863182198439990) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 107759924928580) (lf 1892581) (lf 1892581))) (node (node (lf 79174032212100) (lf 878287698908119056) (lf 936842188766707754) (lf 79174032212100)) (node (lf 57728186064937) (lf 837765192095219736) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 1135026961187029068) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 6936723444023752441864) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 837761900606865448) (lf 8560181064089500958776) (lf 114908697059469)) (node (lf 16308953267) (lf 9297942725255005323292) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 909804096918732812) (lf 1744981) (lf 1744981)) (node (lf 9298289549712696230074) (lf 747674506507878412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 116561319460940) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 954855485617045544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1044940128051331110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 882786895388868628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3293529) (lf 828753594659766310) (lf 1335435)) (node (lf 417827) (lf 7822257235954015617040) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 9298023806540972556346) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852597349) (lf 1044949475577888848) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624369291) (lf 981891930814890000) (lf 936852081955274800) (lf 13624369291)) (node (lf 10994736881380117200906) (lf 102262098051096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 936823494652854280) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 981880387217866798) (lf 7674737350748855124028) (lf 5570207763)) (node (lf 12617973908) (lf 963856087936237596) (lf 12617973908) (lf 12617973908)) (node (lf 64327672045637) (lf 860288693830090772) (lf 64327672045637) (lf 64327672045637)) (node (lf 115457138689183988937637950) (lf 846753699786522636) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 1135020368882270286) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 8265105207707556298792) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057741) (lf 107758515421232) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 7453367402570055188518) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 7896134284241535614992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860229) (lf 1008911876090331200) (lf 860229) (lf 860229)) (node (lf 15638257831) (lf 7231754255613330292744) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 10939367448) (lf 945870276460675120) (lf 10537246853)) (node (lf 26941189349415) (lf 138546787221528) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 882780300131205128) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 828737106011947016) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187346) (lf 1008913531129298998) (lf 936856482417868868) (lf 10182981046451145187346)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 105015306240036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658067569) (lf 7453313345080875483148) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386137229) (lf 123158389456992) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548445) (lf 837765195719196718) (lf 1548445) (lf 1548445)) (node (lf 123709890928797) (lf 7785406512) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326257) (lf 91262686642212) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 6936777505910978658346) (lf 13355786375)) (node (lf 31338833174565) (lf 954848888546885656) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 1008911877164236864) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958123) (lf 666607519426314248) (lf 1958123) (lf 1958123))) (node (node (lf 13892706439) (lf 864780749122306076) (lf 891810590539431986) (lf 13892706439)) (node (lf 62125695688745) (lf 7084306414808068325404) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 122604674252808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16510681272) (lf 8560181037701221892104) (lf 16510681272) (lf 16510681272))) (node (node (lf 5838659591) (lf 105564055633984) (lf 1044956067614490716) (lf 5838659591)) (node (lf 1515703) (lf 7084387486198430908456) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 127556167467044) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7748569336651822268428) (lf 3482023) (lf 3482023))) (node (node (lf 1319063) (lf 79172353589264) (lf 1319063) (lf 1319063)) (node (lf 96716463925156082222497824) (lf 8265096203806836424750) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 1044940129527726140) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 108856349163556) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 1044942872669356068) (lf 155659)) (node (lf 6509830161) (lf 6715398548333900709904) (lf 6509830161) (lf 6509830161)) (node (lf 6778626117) (lf 8265069186607118663734) (lf 6778626117) (lf 6778626117)) (node (lf 1876131) (lf 1044943978019749958) (lf 1876131) (lf 1876131))) (node (node (lf 92368641532036) (lf 878301992559493136) (lf 909824986230177840) (lf 92368641532036)) (node (lf 101716168335497) (lf 1008901980485435416) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929432590) (lf 954876378217087054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1076488969238724782) (lf 8560036922513145774088) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 114909770817677) (lf 927848736896958504) (lf 8560199078488010473528) (lf 114909770817677)) (node (lf 102816619585683) (lf 819740901605031964) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933397) (lf 990896930777956364) (lf 5704933397) (lf 5704933397)) (node (lf 16980599005) (lf 891789696731217932) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698127515) (lf 123158389325900) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 92366493548584) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 93464864096298) (lf 53332555817037) (lf 53332555817037)) (node (lf 3375389) (lf 945837291111579668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 936839987327270950) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 7822284257551779889168) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5436399685) (lf 1135009369000869946) (lf 5436399685) (lf 5436399685)) (node (lf 7852564517) (lf 1044950575089516626) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 107212048302096) (lf 909834881834975280) (lf 42333143965709)) (node (lf 15772016811) (lf 954868679756480536) (lf 15772016811) (lf 15772016811)) (node (lf 44535523155985) (lf 1135030259722092640) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880275) (lf 6789203534629336137736) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 945859283626115132) (lf 12013707411)) (node (lf 65424767508531) (lf 1134992876326453276) (lf 65424767508531) (lf 65424767508531)) (node (lf 117112149942421) (lf 936853735786283028) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105567) (lf 936825693676109836) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 116559172206676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 981877085260431400) (lf 12953559227) (lf 12953559227)) (node (lf 51132995575837) (lf 111063492804656) (lf 51132995575837) (lf 51132995575837)) (node (lf 3309861) (lf 8560172037099036901396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 8560181054193896308774) (lf 13221601413)) (node (lf 127005338443943) (lf 8265096187314162008080) (lf 127005338443943) (lf 127005338443943)) (node (lf 663561) (lf 8043708263219759530048) (lf 663561) (lf 663561)) (node (lf 16577781927) (lf 8117197971152999383048) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973575) (lf 117658683621400) (lf 115456506216496) (lf 1140973575)) (node (lf 61026049810471) (lf 116555749425176) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 1004411577682149384) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023639) (lf 7674692286165279014920) (lf 2023639) (lf 2023639))) (node (node (lf 10537312403) (lf 878307492936286266) (lf 990899677946413124) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8043564134837543878696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 107764957872164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657969217) (lf 7748479264659274694668) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 702640708586242064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 1135030266232520860) (lf 105015306780722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3359031) (lf 909818389160312868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 7305739408983605051434) (lf 13355901063)) (node (lf 26940786663433) (lf 1134992876326060056) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 963883575726948428) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 801715503818375176) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 927831143905607708) (lf 945853786067976242) (lf 26939175854093)) (node (lf 35737416572945) (lf 7895963154052764991516) (lf 35737416572945) (lf 35737416572945)) (node (lf 133605092925651) (lf 76972189581324) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615707) (lf 909801899304763400) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 8264979106917989695528) (lf 12953526441) (lf 12953526441)) (node (lf 104575551798932480008470554) (lf 860280998456541222) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178765) (lf 945832895347048460) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 6862891436130552741904) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268019740704) (lf 963865985285799982) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564942032) (lf 1004411581708681284) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473729) (lf 7785021476) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 990902974870536228) (lf 1204357)) (node (lf 15100813469) (lf 7822203192758487072784) (lf 15100813469) (lf 15100813469)) (node (lf 125357547602052) (lf 8265105215404137693238) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892515) (lf 936859779543466058) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 878307490117713936) (lf 846777889042399280) (lf 5033517067)) (node (lf 101166412513416) (lf 100060658843672) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967751) (lf 963886876006727764) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323209264) (lf 7305676339897124077576) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 936828446616682632) (lf 92369916395560) (lf 8117513249515194957880) (lf 936828446616682632)) (node (lf 12416606357) (lf 837755300114546716) (lf 12416606357) (lf 12416606357)) (node (lf 46734814781461) (lf 105012756643852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980353213) (lf 1044912086343516172) (lf 16980353213) (lf 16980353213))) (node (node (lf 14698111115) (lf 138551552344140) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8265069178910537269288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 936842187357421610) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490077) (lf 801722105317441556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 801732000922091558) (lf 2483101701)) (node (lf 1315106069256880132) (lf 9298023783451228373008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 663623) (lf 981886980865081402) (lf 663623) (lf 663623)) (node (lf 1876165) (lf 1044956066809110620) (lf 1876165) (lf 1876165))) (node (node (lf 9887797112474035109892) (lf 107212852920344) (lf 1044942872669356080) (lf 9887797112474035109892)) (node (lf 102816082649227) (lf 105560632983576) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 860268901815189512) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 6936804508817045258248) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 8560181070686570725444) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 9298113862040845713436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112082825364) (lf 990873288258060308) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056383) (lf 76973598965772) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 1008923977362178134) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1134999473396514856) (lf 12685107357) (lf 12685107357)) (node (lf 105181121531399715324264476) (lf 114355585286192) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 936839989743452198) (lf 2617319431)) (node (lf 127005875364007) (lf 981863891120898064) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 7896161332227578953792) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161833) (lf 6789068426640514777096) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301985295) (lf 10939662360) (lf 7305793456577180106802) (lf 5301985295)) (node (lf 131403384971431) (lf 1135024762163740696) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027440272) (lf 945860934235734024) (lf 14027440272) (lf 14027440272)) (node (lf 16577781975) (lf 7305793433487435923464) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 927848738104918074) (lf 1044943972986585158) (lf 117108525670533)) (node (lf 35737953558553) (lf 6863008542915004121128) (lf 35737953558553) (lf 35737953558553)) (node (lf 794711) (lf 111063492804644) (lf 794711) (lf 794711)) (node (lf 17249050817) (lf 7674728317161321299980) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 837748699420622864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 963865983540887598) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 891817741928415288) (lf 794719) (lf 794719)) (node (lf 3277113) (lf 91267250044964) (lf 3277113) (lf 3277113)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 846770196219133994) (lf 22541666230281)) (node (lf 57727112241161) (lf 92364077334552) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 981901273039798348) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072811) (lf 891787497707962376) (lf 2072811) (lf 2072811))) (node (node (lf 44533509398537) (lf 1008895937198424092) (lf 7305793459875714990136) (lf 44533509398537)) (node (lf 11215908654132681310224) (lf 9297915703657241051164) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133605361377491) (lf 105012756086796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 936823497069035528) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 7600923341861002149928) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 1004406082137194534) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375377) (lf 828743699055018004) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 9297861653864642740240) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 7084387493895012302902) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214564843680) (lf 936856481008582724) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178821) (lf 882806686598234148) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 127551134302244) (lf 1204359)) (node (lf 1008911880453062800) (lf 6863008529720864587792) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687883271) (lf 7822284280641524072506) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 954852740864573456) (lf 990893079265738800) (lf 13624254603)) (node (lf 127555698237576) (lf 1135007169977434136) (lf 127555698237576) (lf 127555698237576)) (node (lf 8191291231262545068174) (lf 1008922872280514644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161131920359472) (lf 828737101985349640) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1204243) (lf 878307492130979886) (lf 7674728343549600366652) (lf 1204243)) (node (lf 12617973938) (lf 864776897878818844) (lf 12617973938) (lf 12617973938)) (node (lf 6241820693) (lf 860278798225293332) (lf 6241820693) (lf 6241820693)) (node (lf 1007735) (lf 8560036924712169029644) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 1008919579315667022) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 8043735271623384268840) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 105015708942384) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440927) (lf 7674674278363839266836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3473761) (lf 7674692302657953431590) (lf 4630618117)) (node (lf 56628540203047) (lf 981863889644388368) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047012361) (lf 927847081589702720) (lf 7047012361) (lf 7047012361)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 102265520603160) (lf 108859436351536) (lf 10537246859)) (node (lf 1400973) (lf 117653516156952) (lf 1400973) (lf 1400973)) (node (lf 7583965261) (lf 105012487651336) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955417684) (lf 7674674271766769500168) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 1220629) (lf 927848737836482614) (lf 8560199085085080240196) (lf 1220629)) (node (lf 101717107957927) (lf 1008892085954936860) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 105014769303588) (lf 5839151127) (lf 5839151127)) (node (lf 1958111) (lf 8117369110137863028748) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 1008926176385433690) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766869) (lf 120952655151152) (lf 139103053766869) (lf 139103053766869)) (node (lf 3260715) (lf 8117513229723985657876) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79187223900077411688054791) (lf 3178869) (lf 846770192460939306) (lf 79187223900077411688054791)) (node (lf 8486322021408760414342) (lf 783712100156669976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 8043744292016778559552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542568) (lf 7453151213295266594824) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892722831) (lf 878294296783290396) (lf 882803391284674610) (lf 13892722831)) (node (lf 1071961176664227982) (lf 138546787516440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1044909887320743944) (lf 1728595) (lf 1728595)) (node (lf 17248886969) (lf 8560172030501967134728) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 8560280153176907939914) (lf 1237015)) (node (lf 1405154423445192728) (lf 8043600163634562908200) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 6510256153) (lf 115461539381284) (lf 6510256153) (lf 6510256153)) (node (lf 3162371) (lf 8560181039900245147660) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 954842291477086224) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 7822347324439237607470) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1044936275599810616) (lf 1843423) (lf 1843423)) (node (lf 3440955) (lf 97859890708516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 7453376411968333201450) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 981877083783626776) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132727140365) (lf 1008923970718318668) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 1044909887320260616) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849072140) (lf 1134996726765027356) (lf 8117450199120411656248) (lf 82209907429036952849072140)) (node (lf 11289920813158002606098) (lf 7600842270470639566876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8929206034056162730178) (lf 846753702135431180) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315707) (lf 666609713886167052) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 1135012670153392192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 8265006128515753967656) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 909832139229970470) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 747678909788897300) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 7084306408210998558736) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 7822284278442500816950) (lf 614467) (lf 614467)) (node (lf 876647) (lf 990899676537126980) (lf 876647) (lf 876647)) (node (lf 3342663) (lf 990893079265738788) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 909834881834975268) (lf 155653)) (node (lf 4362346521) (lf 8264898028930557345808) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 1008906378532192310) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 909835982755938374) (lf 1925349) (lf 1925349))) (node (node (lf 756683911430455428) (lf 756694357259911184) (lf 846774590507466800) (lf 756683911430455428)) (node (lf 57727649128457) (lf 864786790262095896) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197556295) (lf 123152819290188) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 7231871349203642138632) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 878304193193394216) (lf 891813889074315320) (lf 114908697059465)) (node (lf 12550824083) (lf 7084369465202851627036) (lf 12550824083) (lf 12550824083)) (node (lf 6241820755) (lf 936825694683004940) (lf 6241820755) (lf 6241820755)) (node (lf 2072701) (lf 76969035464716) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 117660831105100) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 963862685006004264) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 105014501474342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375385) (lf 891794094777827348) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3359067) (lf 846767993437683750) (lf 1597579)) (node (lf 1368227) (lf 8264979093723850162192) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 954865381221695546) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258181) (lf 1044949469739343952) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 990895278289027120) (lf 13624500363)) (node (lf 90068884532267569981440010) (lf 1135009369000722456) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465229) (lf 1135024762163953750) (lf 5436465229) (lf 5436465229)) (node (lf 7852679219) (lf 990866690986606600) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 1008901984982138926) (lf 8560181066288524214332) (lf 5570453523)) (node (lf 1499191) (lf 981870486714155036) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 882810540257738772) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105595) (lf 882782497342357516) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 963886881576763476) (lf 51131384569869) (lf 51131384569869)) (node (lf 1423172670715281436) (lf 963862686750916648) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 53332555702301) (lf 122608700391472) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 7674728331454972461094) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 8265069165716397735952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565257) (lf 105560633081920) (lf 565257) (lf 565257)) (node (lf 16040911047) (lf 7305541231908302716936) (lf 16040911047) (lf 16040911047))) (node (node (lf 702640716170477700) (lf 13086851096) (lf 990906273405468720) (lf 702640716170477700)) (node (lf 26941189349391) (lf 1008919572671741976) (lf 26941189349391) (lf 26941189349391)) (node (lf 7584096337) (lf 1004410478170505224) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 7231970428395444469768) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 100066497790006) (lf 8117513256112264724548) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 783718699239850024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 105015708942372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658067553) (lf 7674674273965792755724) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 1135030264486920288) (lf 121506572181645) (lf 121506572181645)) (node (lf 2072765) (lf 864786791067549742) (lf 2072765) (lf 2072765)) (node (lf 139103322218653) (lf 882810542271004722) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162419) (lf 828753594659684388) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 801734199945347114) (lf 11208351879)) (node (lf 22542605918217) (lf 963856087935844376) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 9298167925027583557696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056427) (lf 747672307484622856) (lf 2056427) (lf 2056427))) (node (node (lf 13892968591) (lf 878307490923020316) (lf 909824989048946738) (lf 13892968591)) (node (lf 35737416622097) (lf 756690504405811228) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 860268902083624972) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753999036600) (lf 891787500795248648) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 5838921751) (lf 105558217089088) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 837761894768394280) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 127550328922148) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424519) (lf 8117504218126684389388) (lf 3424519) (lf 3424519))) (node (node (lf 1319055) (lf 1134986279256260624) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288241712) (lf 954858786031042606) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106390194929471084095471648) (lf 103361878417468) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375425) (lf 111055640854564) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 909835981346619428) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 6862972500923845558288) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 927841586313281590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 1044943972181205062) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 837759150552727568) (lf 936846584397054000) (lf 1138699)) (node (lf 128105521160359) (lf 95665028186136) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 963883577471844430) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856913457) (lf 747672312719130632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817673) (lf 954870334661230632) (lf 8117504242315940200504) (lf 114909770817673)) (node (lf 133603213598867) (lf 837755297698627612) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995625029) (lf 990868890211549196) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598973) (lf 909804095509135372) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627475) (lf 10939662412) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 1134999473396219944) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 860288695306485802) (lf 68725987057755) (lf 68725987057755)) (node (lf 3391773) (lf 990873288056373268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3277149) (lf 1044926379994775590) (lf 1089541)) (node (lf 1315106069458231330) (lf 7896071233846752313360) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 581701) (lf 8265096210403906191418) (lf 581701) (lf 581701)) (node (lf 6778560549) (lf 1044950569250971730) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 1134996725959720976) (lf 936856480001851440) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 963875879145439256) (lf 12550758539) (lf 12550758539)) (node (lf 6510223439) (lf 107764958093380) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8117369107938839773192) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 65424767508519) (lf 8043735265026314502172) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 936830092729516052) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105535) (lf 945832893065068556) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 116561319690324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548475) (lf 9298140890235679752232) (lf 1548475) (lf 1548475)) (node (lf 68725718556701) (lf 111057050353712) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326245) (lf 882786898610257940) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8560199068592405823526) (lf 13221666949)) (node (lf 100616656707719) (lf 954842293356625936) (lf 100616656707719) (lf 100616656707719)) (node (lf 860169) (lf 8265069192104676802624) (lf 860169) (lf 860169)) (node (lf 15503777959) (lf 8559919828922833928200) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 117660831105048) (lf 120954064437296) (lf 3154255887)) (node (lf 91277957943850287122169894) (lf 1135023662652096536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 909801897895477256) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023607) (lf 8117414143935113560072) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670547) (lf 102265520750650) (lf 1044942873474957380) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 8264925063722461151272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272597) (lf 107758515421220) (lf 6510272597) (lf 6510272597)) (node (lf 8657838145) (lf 8117414146134136815628) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615939732) (lf 756683904919994384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 864786793483468846) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 846777891391242296) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424567) (lf 936839987327189028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 7231970447087142141994) (lf 13356032135)) (node (lf 57727649128487) (lf 783718697226534936) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140427) (lf 1008919572671742028) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 828737101985251336) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175837705) (lf 927848736091652124) (lf 990889782341763122) (lf 26939175837705)) (node (lf 62126769446953) (lf 8043537106642709839900) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211795902611) (lf 860278797688422412) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615675) (lf 7748569334452799012872) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 963875884313002048) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 837761897184313384) (lf 1581241) (lf 1581241)) (node (lf 104576584825608357357961242) (lf 105014500917286) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 8560280119092047478796) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 7084252365015470014480) (lf 1269903) (lf 1269903)) (node (lf 869299194305118368) (lf 1008901981559586862) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013431976714698912) (lf 909834889686761540) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506497) (lf 882803388063301668) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1044946171204288548) (lf 1335429)) (node (lf 12953329809) (lf 7895990169053459496976) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 1008906379606097974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 990902981514461258) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 89619861962768) (lf 882806686598234160) (lf 9597722763)) (node (lf 127555698237606) (lf 954863182198259736) (lf 127555698237606) (lf 127555698237606)) (node (lf 114912858267791) (lf 8265123246295321624660) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 7674611221371986198536) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 936836693155233932) (lf 819750800632234030) (lf 945857084602859576) (lf 936836693155233932)) (node (lf 12685041813) (lf 864776895462899740) (lf 12685041813) (lf 12685041813)) (node (lf 64327135158293) (lf 76973599350796) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609606779068) (lf 6789149493632830849036) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 927833889731887144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 1044940128319766570) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522845) (lf 7231952420594004721684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 7231952430489609371686) (lf 4630585349)) (node (lf 1368103) (lf 927820693310636048) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 1008908578629353530) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 120954064461916) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474236461060) (lf 95668450738200) (lf 107759924707376) (lf 9887797112474236461060)) (node (lf 8633913991695749628042) (lf 1135012667535654936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 105012487553032) (lf 53331750412305) (lf 53331750412305)) (node (lf 1126035163082014898) (lf 7231952413996934955016) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161240211) (lf 100066497495094) (lf 891820486144081988) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960574849172) (lf 1044940126843371540) (lf 120960574849172) (lf 120960574849172)) (node (lf 2023663) (lf 7231925394598193938444) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 117658683834454) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091067) (lf 6863008546213539004462) (lf 16980091067) (lf 16980091067)) (node (lf 123709890978005) (lf 115461539381296) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424553) (lf 8560199058696801173524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8560280133385698639910) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 1008885488885170192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 8265096213702441074752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 6936642379230459625480) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 13087146008) (lf 7453367409167124955186) (lf 9731956875)) (node (lf 855780147877691534) (lf 1135026961187029016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159329751184) (lf 945830694914506760) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 963877535123947578) (lf 8117504252211544850506) (lf 14295474325)) (node (lf 31339772715033) (lf 819747496258879528) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272537) (lf 111057050353700) (lf 6510272537) (lf 6510272537)) (node (lf 2105569) (lf 8117450174931155845132) (lf 2105569) (lf 2105569))) (node (node (lf 270363) (lf 864770297587499024) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 1008901980485681198) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 909832140437930040) (lf 778331) (lf 778331)) (node (lf 3309881) (lf 93461709930532) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1677860873) (lf 3539325) (lf 7305793452179133595690) (lf 1677860873)) (node (lf 31339370061861) (lf 927833887449874456) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132458688525) (lf 1008922871206674508) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072805) (lf 909801896485879816) (lf 2072805) (lf 2072805))) (node (node (lf 82208726765350394861289480) (lf 1008913529384468508) (lf 7453367412465659838520) (lf 82208726765350394861289480)) (node (lf 11216124826914795094032) (lf 6862972507520915324956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120410953375891) (lf 76972189679628) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 8117513223126915891208) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893641) (lf 1008913531800387648) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487979) (lf 7822284270745919422504) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439131) (lf 882810541465698342) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 936830091722522644) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 6420223621556246741008) (lf 1564815) (lf 1564815)) (node (lf 1153027620231119008) (lf 837769591349788726) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 945863686705791044) (lf 843877) (lf 843877)) (node (lf 3260741) (lf 891813885987192868) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 765703199339659302) (lf 1335431)) (node (lf 303139) (lf 7822239221555506102288) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 8043645209526441345082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 111058459811914) (lf 1990819) (lf 1990819))) (node (node (lf 11476787339) (lf 954870333050617872) (lf 1044936275599491120) (lf 11476787339)) (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 9298167936022699835476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 846751500763267080) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 95668450983982) (lf 7748515319844572790844) (lf 1543675923)) (node (lf 103366442500244) (lf 9298023790048298139676) (lf 103366442500244) (lf 103366442500244)) (node (lf 7852433477) (lf 860280997248581652) (lf 7852433477) (lf 7852433477)) (node (lf 1007727) (lf 7231889365801174908940) (lf 1007727) (lf 1007727))) (node (node (lf 18143888187405) (lf 113260637323342) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026781) (lf 8265096200508301541416) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767885) (lf 105015977410608) (lf 53332555767885) (lf 53332555767885)) (node (lf 3473695) (lf 8117396136133673811988) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 8117414160427787976742) (lf 2483200005)) (node (lf 56628003266567) (lf 1008885487811264528) (lf 56628003266567) (lf 56628003266567)) (node (lf 663621) (lf 954868679756578880) (lf 663621) (lf 663621)) (node (lf 16040927463) (lf 630578717843881992) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 107214866432024) (lf 936859778536783920) (lf 86321394720901)) (node (lf 1548429) (lf 119852807847960) (lf 1548429) (lf 1548429)) (node (lf 5436448785) (lf 74773166424072) (lf 5436448785) (lf 5436448785)) (node (lf 1675403390463279188) (lf 7748461248061741924360) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 15944596496403) (lf 954870335600754742) (lf 7748569367438147846212) (lf 15944596496403)) (node (lf 135802102669491) (lf 9298167905236374257692) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038389123694614) (lf 93464864047140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1958079) (lf 801717707270930444) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 119857707090010) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559197) (lf 9297978763947629002798) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 127556167467056) (lf 121510733455517) (lf 121510733455517)) (node (lf 3309867) (lf 945837293393559572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 882798990016774186) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 837755296490422296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 8265105220901695832128) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 7674512142180183867400) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 7453376416366379712562) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 6420223628153316507676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 74774575833096) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181884648) (lf 882780301540491272) (lf 17181884648) (lf 17181884648))) (node (node (lf 1677910023) (lf 102265521045562) (lf 8560280156475442823248) (lf 1677910023)) (node (lf 1405158271937216536) (lf 8264961092519480180776) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 696345) (lf 115455096930340) (lf 696345) (lf 696345)) (node (lf 3219847) (lf 7674755338759085572108) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 963849490866044944) (lf 188431) (lf 188431)) (node (lf 35738222010417) (lf 927837188266770478) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827035) (lf 882810542942093372) (lf 1827035) (lf 1827035)) (node (lf 3506491) (lf 101158828245028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 8560181056392919564330) (lf 92918464454791)) (node (lf 57728185999397) (lf 1008898681950502936) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458639373) (lf 117655261069388) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 74774575611912) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429036952849072136) (lf 1135014318951071772) (lf 8560172056890246201400) (lf 82209907429036952849072136)) (node (lf 11289920815357025861650) (lf 7822203199355556839452) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929188018558074372242) (lf 882810539720867852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846250203) (lf 6789068428839538032652) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 1135014321366990912) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 864783494948585512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 936853736994242598) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 765693308298412052) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 756683907336044560) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 8265006136212335362102) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1044942878508122180) (lf 942183) (lf 942183)) (node (lf 3375433) (lf 1044936275599491108) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 936856480001851428) (lf 286725)) (node (lf 6509830169) (lf 756683909751963664) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 100063074943030) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 936857586962661446) (lf 1990885) (lf 1990885))) (node (node (lf 92368171745412) (lf 878297594512916496) (lf 882803388063301680) (lf 92368171745412)) (node (lf 57728185999369) (lf 95662612267032) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465414) (lf 1135030259721961548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 7305658325498614562824) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417976457) (lf 864783498371137576) (lf 7674755362948341383224) (lf 88520417976457)) (node (lf 16308986035) (lf 819740899189112860) (lf 16308986035) (lf 16308986035)) (node (lf 5704933445) (lf 945860934504169484) (lf 5704933445) (lf 5704933445)) (node (lf 68727329235005) (lf 828739301008506892) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 119859854393420) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 981877083783921704) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 91267250511910) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 909808493555744788) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3391835) (lf 882796790993518630) (lf 1335443)) (node (lf 1400995) (lf 9297996761853464100880) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1008908577555447866) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258149) (lf 114362028032080) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 1044938474622779440) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 105558217064472) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 1008926170815397978) (lf 53331750412365) (lf 53331750412365)) (node (lf 8255332435) (lf 1044909887320358920) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 95668451278894) (lf 7748542341442337062972) (lf 10134659219)) (node (lf 31339772796967) (lf 1008892084881031196) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 891817739512496148) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105591) (lf 891789696731316236) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 1008922875703066708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1423205656064114716) (lf 9298122875837170237480) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057693) (lf 108864469516336) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227941) (lf 7748515297854340235284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 100617059377319) (lf 927820695592353808) (lf 100617059377319) (lf 100617059377319)) (node (lf 7046995977) (lf 1135012667535753280) (lf 7046995977) (lf 7046995977)) (node (lf 16040911015) (lf 7453115184498247565320) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 113262784528408) (lf 1044949469739221040) (lf 1171471)) (node (lf 61026184060971) (lf 113257214492696) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223377) (lf 891817738707189768) (lf 6510223377) (lf 6510223377)) (node (lf 2023667) (lf 7305757404690416893960) (lf 2023667) (lf 2023667))) (node (node (lf 10182981046450943836164) (lf 1135014320695902262) (lf 945863681672626244) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 7600842277067709333544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 105015977410596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067521) (lf 8117396131735627300876) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730829) (lf 138549404860528) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 7822284274044454305838) (lf 16980091037) (lf 16980091037)) (node (lf 139103053717661) (lf 891817741525762098) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195187) (lf 846767993437601828) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 6936804527508742930474) (lf 13355835527)) (node (lf 57727112241189) (lf 1008892084880637976) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 1135012667536048192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925323) (lf 765686706262540296) (lf 1925323) (lf 1925323))) (node (node (lf 1187857) (lf 89620667269148) (lf 7748569357542543196210) (lf 1187857)) (node (lf 62126769446959) (lf 7600815248872875294748) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222074355730) (lf 666609717040283660) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181769912) (lf 7674755336560062316552) (lf 17181769912) (lf 17181769912))) (node (node (lf 12282159251) (lf 107215269232704) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 7600896320263237877800) (lf 12953526455) (lf 12953526455)) (node (lf 67626206978123) (lf 12818743332) (lf 67626206978123) (lf 67626206978123)) (node (lf 3211529) (lf 8560226075896518934540) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 6198808649475800924176) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 9298113871936450363438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345474257) (lf 891820491177246788) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408193) (lf 114354578391076) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 936857579513495588) (lf 1106053)) (node (lf 10805813393) (lf 7084333429808762830864) (lf 10805813393) (lf 10805813393)) (node (lf 125358554259650) (lf 8265096208204882935862) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990887) (lf 108859436556358) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 878304191582781456) (lf 1044932977064558640) (lf 2885787659)) (node (lf 128104447402121) (lf 1135002771930857496) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 981897975981359182) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129454063665) (lf 6789167505832317108232) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720655664502898824) (lf 1008898686447255592) (lf 8560226100085774745656) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 7822257242551085383708) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 1044940126306500620) (lf 64327672045651) (lf 64327672045651)) (node (lf 17249050845) (lf 936825693676011532) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111123) (lf 13087146060) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 7822347321140702724136) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 882810541734133802) (lf 53332555816989) (lf 53332555816989)) (node (lf 3440925) (lf 1044916484390125588) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3293533) (lf 91267250126886) (lf 872488965)) (node (lf 10773348921001831055364) (lf 8265006115321614434320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047012421) (lf 954865383100809274) (lf 7047012421) (lf 7047012421)) (node (lf 1908965) (lf 115461539659858) (lf 1908965) (lf 1908965))) (node (node (lf 9887797105876965343236) (lf 1135014318145765392) (lf 945863679390810160) (lf 9887797105876965343236)) (node (lf 15772115115) (lf 981890277923356696) (lf 15772115115) (lf 15772115115)) (node (lf 7583965263) (lf 860264503768612872) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 8560090965708674318344) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 878304194132918326) (lf 7748524331441874059332) (lf 12013723795)) (node (lf 30239992635415) (lf 8265096193911231774748) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963908) (lf 945860935041040404) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056439) (lf 990868890009862156) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 981902379597906006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 1008898683024703528) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 114354578513968) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162407) (lf 8560181044298291658772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882786900221427845) (lf 3375473) (lf 8117504232420335550502) (lf 882786900221427845)) (node (lf 127005875314855) (lf 9298113855443775946768) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532530699875680264) (lf 927847083871420480) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 9076870068535266164902) (lf 666607514057605128) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301739535) (lf 123156241842200) (lf 7748461271151486107698) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 1008923970718318616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15034097870) (lf 936823495659749384) (lf 15034097870) (lf 15034097870)) (node (lf 16577880279) (lf 8560136001704948105224) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 107214866579514) (lf 8117504250012521594950) (lf 14295408787)) (node (lf 1515577) (lf 783718701655769128) (lf 1515577) (lf 1515577)) (node (lf 712789) (lf 122608700391460) (lf 712789) (lf 712789)) (node (lf 2105597) (lf 7305793435686459179020) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615939724) (lf 783705503086870544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 882810542673657912) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3506487) (lf 990883183660941348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7674692304856976687146) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 837761893560287256) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 113257214492748) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 846751500763168776) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 963877533110681628) (lf 1044932977870307378) (lf 44531361882121)) (node (lf 62125695639569) (lf 8264898035527627112476) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605361361107) (lf 747674510333100044) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255135803) (lf 8117504215927661133832) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 963877535526600768) (lf 14429905047) (lf 14429905047)) (node (lf 1515689) (lf 9297996775047603634216) (lf 1515689) (lf 1515689)) (node (lf 104576584825608357357895706) (lf 860285396503117862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 990868891620835340) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 702640711807500304) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151800) (lf 9298167915131978907694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564941984) (lf 909834883244310596) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522881) (lf 891810587452260388) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1044949469739221028) (lf 1597573)) (node (lf 15100813457) (lf 8264925050528321617936) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1135007169977909302) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1044946171204288575) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 927831143100301328) (lf 936849882931986480) (lf 10403029131)) (node (lf 127554691580040) (lf 1008906378532012056) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717255) (lf 981901274516242516) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 8560054936911655288840) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 936836693155233928) (lf 837765199141748782) (lf 990893080876646456) (lf 936836693155233928)) (node (lf 12685090965) (lf 7822284264148849655836) (lf 12685090965) (lf 12685090965)) (node (lf 6241820741) (lf 105013292859412) (lf 6241820741) (lf 6241820741)) (node (lf 1056879) (lf 7231871351402665394188) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 981897979403911246) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 9298086847040151207976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 93466273767466) (lf 68725718605901) (lf 68725718605901)) (node (lf 3359007) (lf 7305739396888977145876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 7674674288259443916838) (lf 1409392645)) (node (lf 30239724216359) (lf 954842291477512208) (lf 30239724216359) (lf 30239724216359)) (node (lf 860231) (lf 9298167921729048674362) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 127556167565416) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 107214061027352) (lf 936857579513495600) (lf 86321394720907)) (node (lf 12684976269) (lf 113254932774936) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434513) (lf 122604673597448) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 7305739390291907379208) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 107214598144054) (lf 7674755369545411149892) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 105013293514772) (lf 1761367) (lf 1761367)) (node (lf 2023647) (lf 7305712370893166362636) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 117660831318102) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581245) (lf 7084369475098456277038) (lf 1581245) (lf 1581245)) (node (lf 139103322218715) (lf 115455096930352) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162411) (lf 909808496374530068) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617434119) (lf 3506545) (lf 1044926380800540710) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 1134986279256981520) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 954868681635692608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257833) (lf 7231790284410349322248) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956871) (lf 138551552344088) (lf 7674728338052042227762) (lf 9731956871)) (node (lf 1071961176664260774) (lf 123152819290136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329751184) (lf 990866691188293640) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 981891933633462330) (lf 8560226109981379395658) (lf 14295408773)) (node (lf 35737953443865) (lf 7600878305864728363048) (lf 35737953443865) (lf 35737953443865)) (node (lf 712729) (lf 114362027737124) (lf 712729) (lf 712729)) (node (lf 2105537) (lf 8560172032700990390284) (lf 2105537) (lf 2105537))) (node (node (lf 270351) (lf 79169937670160) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 95665028431918) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 936853738202202168) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 882798990016725028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751602697) (lf 3359103) (lf 7453367404769078444074) (lf 2751602697)) (node (lf 26940786647049) (lf 954855485616750616) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140421) (lf 116555749425228) (lf 51132727140421) (lf 51132727140421)) (node (lf 16913350884) (lf 936823494652755976) (lf 16913350884) (lf 16913350884))) (node (node (lf 82209907356971112272592904) (lf 89620667564060) (lf 7674728341350577111096) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 860285394758287372) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 990866692597579784) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410069) (lf 105564055928896) (lf 3825410069) (lf 3825410069)) (node (lf 67624059232299) (lf 7896071247040891846696) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733373595) (lf 1004410480183771174) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457297) (lf 990873288056274964) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 6715371526736136437776) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 837769593765707830) (lf 565315) (lf 565315)) (node (lf 876645) (lf 945863680263340100) (lf 876645) (lf 876645)) (node (lf 3293509) (lf 909828284765110308) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 7231889380094826070054) (lf 1597575)) (node (lf 319523) (lf 9297978747454954586128) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 8265006138411358617658) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 945870277333106768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 101162854842416) (lf 13624270987)) (node (lf 10994520702000933650442) (lf 102259682131992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125265038) (lf 1135023662652325972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986913395) (lf 882780298319101960) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812111379) (lf 954858789453594670) (lf 8560172059089269456956) (lf 1812111379)) (node (lf 12349489300) (lf 927827290380402716) (lf 12349489300) (lf 12349489300)) (node (lf 5704818709) (lf 105013292957716) (lf 5704818709) (lf 5704818709)) (node (lf 1007711) (lf 7305676342096147333132) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 113262784806990) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 954855487496159272) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 103360468844592) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490079) (lf 8560117993903508357140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8560136018197622521894) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 79172354015248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094341) (lf 963875879145537600) (lf 7047094341) (lf 7047094341)) (node (lf 16577798375) (lf 6789032397843495747592) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940485) (lf 105564055535640) (lf 990902974870536240) (lf 9731940485)) (node (lf 12617859212) (lf 123151745384472) (lf 12617859212) (lf 12617859212)) (node (lf 62128917192781) (lf 860285394489851912) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936101522781798484) (lf 8117396129536604045320) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496389) (lf 963877534855512118) (lf 8117504248913009967172) (lf 15944596496389)) (node (lf 101717107859607) (lf 1134992876326748188) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 12818186276) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445859000902036996286) (lf 7231952416195958210572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 119859854573658) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123837) (lf 7084387489496965791790) (lf 16980123837) (lf 16980123837)) (node (lf 139103053766813) (lf 127550328922160) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359023) (lf 990873289667346452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 936842186350526506) (lf 10134560903)) (node (lf 1384489) (lf 864776894657298456) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 963875880890449984) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 8117233999950018412552) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 7748524321546269409330) (lf 13892706443)) (node (lf 35737416622121) (lf 6715371533333206204444) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 105012488208392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753999036600) (lf 7674737322161552801800) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3691192343) (lf 107214866874426) (lf 8560280157574954451026) (lf 3691192343)) (node (lf 12953526455) (lf 819747498674798632) (lf 12953526455) (lf 12953526455)) (node (lf 794649) (lf 120959097602084) (lf 794649) (lf 794649)) (node (lf 3293443) (lf 8117477196528920117260) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 981863889643962384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35737953509409) (lf 7896161322331974303790) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827031) (lf 882808887433527356) (lf 1827031) (lf 1827031)) (node (lf 3522875) (lf 103358119936036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92918464454789) (lf 107212047581200) (lf 8560199070791429079082) (lf 92918464454789)) (node (lf 57727112224777) (lf 92366493253656) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458500) (lf 1008926169741606988) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449731119) (lf 747672308155727880) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849055752) (lf 783718705078321192) (lf 882806689819557944) (lf 82209907429036952849055752)) (node (lf 12550856883) (lf 8264925057125391384604) (lf 12550856883) (lf 12550856883)) (node (lf 8929206032956583854226) (lf 882782499154460684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846250171) (lf 7674512144379207122956) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 113262784528460) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 9298023796645367906344) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 945860936248999974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 828743699055116308) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 7600815242275805528080) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 864791191529979958) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1044942872669577284) (lf 942187) (lf 942187)) (node (lf 3424585) (lf 990895278289027108) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p28449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4872906c3d52419486e202921aa3eb082c8fa4ef58cc23bd28f2c6b323c9472620191c8a3530fdc8d4524580c646ba8e9c40323a5104e1ff8412a3370ffc8cd51c78bba471a8bcc5bf22f10b5e1ec82d685bb0f6416e44a18bc212822bec5dd0af910461ff8410882b0ffc20a440f87fe103a232c40308c9118e20184628937178424d44998bc2126224fc5e1093d0d1e1eb834686970f5c1a5434d87ae0d3227dc40509f50e661ea839887270f541c9439187aa0e4212dc22504b5095e112825684bb089412e4501880a140212ac22504a910a620084288a97177c2a545498bbe15222a3c5df0a8d0d161eb834486930f5c1a4430f84520c3a15ac2270569109e200842688471004211442588021092233c40308cd11a6201846889ff101427f45438bbe150a2a2c5df0a890fbe1e983ee87e30f4c1f843ed87a60fb22f7c5db0bdd16162ee85848b0317742c0457f8bba15fa2c1c5dd0b0517b62ed85ec8bd7176c2f545f18bb617c21e0c2110781468e2ef91a290070f5c40152438096460a8cac2252329490608b806504b11e1e432878685b3095412d864705b148fe16a80e101b202023ccc79903bd1ed643287b4904320fc41047cd90ca1f3291ec06503f148de91b86bca4770a9c1c852398312072291bc7f710bd48d63c0885ea467192c32186dea463038406e802aa45f17042f7522d9f1a42940cf8f2ea4571424290851d1f4d13f620284fca45307fc1ce922782fe06aa912c201108206ac3cac7f10f2939560c186ef09ba15b2725c6f7072538ee72a8e4b0346069471d4e4b9cbe067c7254e559caa39040d08ecca4473eb4285914689fb1acc27e5221880a0ffc299521f830e02ec0e444fd826e13f290ec4030ce2187a1cac3d50729486e09684fea433005c00f8080a42f0c3c01582b303220e5a90ac06104b5484e32586470e7d4846153839285f7088c17d520f880a04b427e520d8dee0e52905c40509f91da64198768a39708943218256909703341e7867d0e92132c8e586990f7f212c3df5209819a0b421cbc3d5072d481e1ea86f7072d481610780c102290b6e1ec82daa4070b5c89cc6870d06187a151c221011e0a8a1fac75907e903ce23d847908de44e2077c0f31d3603bc79040f381e203cc71f51bb9efe05d474d51b58e5e1c94372518787f619848c38ef58442024c15147f790661fda3c0c8330f013b661fb847d034246a48da87f90f071f8c3c1483d9dea3bdc2888ed88e07183430787028f1b1d341ce81ff03060f3441a8837107a21e4437883f0fae1e343f691bb0356459417b813b063b0d3c18e51758c9a45d2900c62f0c861bca24ec5db099a036c24e516f89961d2433e916ea3ff1d6410c83f2a3fb19f41e882e9019a0b3a428c7430dd6165c384869710da21bc42851fb81b204521e0c3c123f31d4c1f951f78e8e0f9a8fac5d30e92132c2f251f3842a0fca8b3c0c10176459c032802aa3e31bcc3a7873ea3df085c8eb45f38eb217ca8f6c6d90db61cfa8f5c1750a4205128f4c09305411f1615482ab08d1046643387c4822704640f28112a3cf0b8c1768a0e8be7176c10c85f28223036c08851e5826e140219ac3cf0669478e2ef917d005606140fc51c187961d248e091cb0fca478643c87bea3bf174c2f281a923bb20dc8edc86f0f19476642588108de71bcc378861ea3af036408b51d59fce40ac1328ea284b3089412c51d38136119a8bac22522e947461e983f4a39f06042b751cd8cfa0b8c34c51cb8cfa08dc168518f8bc203948c751c9813611a28e3c6f909de16028dfc5d3041a46fc2f291c58fda470e41f883ca3830f3c1a891bf841a0faa8dec049025200aa8ddc6ef03060e028dcc5dd07aa1c0439f4413809a104a8dbc0d903a7085408741d183a207840e951b58a4a04840a351b386ae0d545fc42318c4e08c23b3c7a50dcf21a43b346e38dce1c9c37151b184f208ba8d7c6090c06109a8d6c199028d08ce10e823290071b5c0b783488fe7200c43387f2a357042404151a98c5200fc292840ca34f14540918146a34b18ac11951a38dae05bc2a351a1828e467e3d4877f909a1dfa8cec80310ce1daa8cdc04b082546660f281e305b61cd41a5408b8dea1602044c08b001e02228cbc5db0be5464e2019192a32b190c146833f00d2096a8c9c671014a119a094c129024e07e28c8c3ff0c66104a8c7c689093946361ec82d8a317178434484a0a2cf06cc0dd80bb03f2049c11280c5005606cc0dd9166a313178424e484b90f2213a406c8671005001e00380010c72090a3e3c85510191ede43387b68ebb1d7442547b18f6221a43e3518788ae1d843de518590d21ec28c1c3ff0c62104a16ac3d905a9201e1ff84128ec31d8440351818f6221a43dc47af90ce1eba8bfc83b0eef21543bb517d82d205b4015517b82d6059c01543f387a60fca8bcc6f5031616028bbc0cd05ca03f28bac06d04b545ce3eb887910d50fa61e583e8a2e319f425f87490baa082c2f2916f90761d8e3b188530d2d442603e807f005543d60f181eb039d24a649490fb08e64422494c47508fa43d2117c21d045d221e443897911260ba448d4887910e24a417288aaa2d745ac8b6c4bb098a12bc636516ba2d632142638a3ea2d712e425e84a51489221e17382f1110d45a6032916780d207e27ddc5070a2e3eea8b2c20d07cd) (ReplayFast.packedGroup 6 0x151a98ec68926394cbe16a81f106994cb63ac85eea6571bac384532985d21a5a993d31103554c960228082a647205441d414d830a05340e5532182de152293dc74524f54c7e91882daa63b039416d531b8312073298cc79710314c5e0c781f8a62b0d948e887270e524c22989c79503594c463c987dc90eb05fc376887503591d8e41d871d0ec54c3e177807324054c36154918ca6170f343eb875f0702056c17b8348a60f091c16b82d50e6a4c1a984c24705b64c1e0f8834aa60b13a48d152e587564b92981c2a72493039492453018ee21fe214cc071046a194414c52ff882e126a97ec6ff055e0e5a96bc3d525ad4bee02291eb00554be60f68116a5ef011c20852f58bba062c0fc52f3831616e40e7525f841a497a978c2170ea2465a185c2ad06154bbe7788e7704ce3a22976c827106d4bae1f481ad25d31e4c3f652e78cf6033c8f352758ea249d2972d2c7054e0fcc0f081e52585498e398928886170c2c01552078ea2498a8f1c2a7240d02f605e91e2a57b05fc95e52e3830a061c01552bd87424af28fcc21523f11e6e3bb879aa5c3209c409484f909e1a5a90bc65300ee485a96fcf2f1e4a11c479452dd8d9e1cfa96dc45325b319fc24452d78df60e54356c6ad0e7d1d763ae87a4a5ab1ca416d52c583124b12969c063010542fe85f847d08ea42aa85fd0b108e642fa968c7a304654b3e066867d23cd4b36153928903da481a965c3a30e8e0fa2904c1fd25920e8490452c98b4e1d142f252c7854e1c94394839703da4a228b7c2e922dd4b1615392c3a5124b063988396a57f05fc95ec6ed07054aee3a392b987d24ade38488490fcd2006400883aa56b01d407e52b3818e076c34d52b180961042943c74b250d4abe0ed9290a55b1eb43fc52ab8b6e17ba954c6ef08a615ba953c07f017e044a952d17b06954a8e069848aa5431c042c2529f846a0cda94ec2bd02254a6e05f80b900554a662c2858309d2173a904c6ed0b4e1d149045297819e122c21d8698a52b0b940669290a5270124062529187d2499c07d528f81ae045a946c67d05ce4a1a945c0d925130a9c8c65287a4d64a1692a8696a5071d0c2d781810dd6114c38487170add21d638487958f2a21d2940c1830dde0e0a93fc1830add49f603082588f9f1e4c3e7527ba412179293cc64304b149de319840ea4eb084c2e285f0a4e7062c2c152718c9a10a2937c1810b3649b6375856e8e2f1f8c439469b87060a748c646958d361c5c34a526b83fe49a63a583e8a4cf1de43f6526581b24632931c5c5249d49863a683e8a4bf1d341f491c5a38a179292ec84d0d31496e85884791e5d49660d691dd0bc9495e33d8419091549563f78858a4a7085c2f75251842e465a927c2130bdd49362f2924ba386215a924c689231948ee33f82d0a45f3a7c28e8ea8a44718c4207521781fa1dec34c52118dd615b2904c709109220da901d17f01f948061398fe887eb0f4c1fa51f7842247428f5c05d00be07e28f4c1df1089479e07d86970ef71dec42c485d8dd621728efc0cf01f9473e7f086291fd547063ef8840a37f0a741c151b18452485a8b3c04922cd1e362c7878ca2e3162c8b842d9844a0b628d2c3d92405466610091dea30f48ac911484b85de212a8bbc03123d5459617691c09db30f2c8df4e5587aa48ea43ec5db245d21ee2ea8e5490f3024c8c3487787a24822437c3d9242121b617791e690d308949004867879647da432c03f1db1218e33091e88f8b100c3e2485d8baa473a42ac1e72331214e01e91a4907f18ac1194231843a08c2419c74f0e2920ae31391b08457087411543eb87960faa167c3d1059d0a9611082a485430884150445b87f6116a3f8c20922ed17962e985e4866f0f3c19b4245843e0912120c21f0481090e10f8242847f087c11f42d187a20b4222bc3fb08ad0ce61e7833886670f3c199437f879a0dfa166c3d1059908b610e822c853f088414f42fd84460bf2271c3cb22c90f9e1e583e687cb0f2c1f243e387960f8a206c3f7081910761fe84e287f30fe420e44df87fa137a273c3fd09cd13861fe84e08ad717542b5456f8baa15ba244c5d909111e5e3f887968fdf1fc43f747df8fe21f7a3bdc7f10ef5077e41f81de8f2720fc3c9480f907e203a40bc83f102d1f8e41f882a8ef320fc3bc4789907e1e223e1c7e30f851eb63f187ac8ee31f8c3b8400d90660032417c833105d208e41988228edf20cc3b7484d90aa214a40ac8551029200642a880080b7219402d47ff90ca1ffa424c86f10d9209e4378826901721bc40547d990de1f62421c87910851d7e43c875e904b21e4412481190f220423ebc8790fad1f2e43c87ca908f213442e482d909a20b23f0c84d0fc11f4e42687d2900b218c40247c190c61f023b6c8630ed91f4643487d08f43219c3d0475b90ce1d6a40dc86710351c8e43d8722908b21f4391484390ee1c8a300c8450c011e8642186008f3f2124300479d908e18020efc79f03bd1e6e3ce81de8f2f1e840ef47658f36077a3afc79703bd016e3b2805a801b1d7c006475b8eb60032923c04d0a5a10521bec3cd06f90e061e6838087070f341c1456d8baa15b229ec5d70a79121e2ec848689171764245445587f6115222cc3fb08b113961fe84e49f77147c7dd4e4b87aa392a045c5dd01150fd610c83f4a42b089490a521d844e)) (q (ReplayFast.packedGroup 6 0xf49e48df5045e1ea44238e010a2a4f8e35186bc9b0b0b0c1ee82f29afb0f541ec8d849adb0c4c9da468f8886070c133822d19fa1e8c3d387b70f5e1f046b68cc1008632bc6c7868f1b42070c31c82670586090c17a805101ce020a347ccaf1b1e070c31c8267043e368434782c31be2090c431810900b237b46f3848d09a535b63d187af19fa070c31c826700a6090c6578d8f05863682657c3d507b219a46c24035995e00d40178cfc995f330401d8cae8ed71dac4068456998f0ba41788a84997f0f541ec93dc8387070c65f8d7d198e0f5c1ec91cb051e35b49f153e58c2a0ad29f1cde708723302373c6e70f4a08aa9f0c1231c5f4f247174d438242048c6a193c91ab54f7e04780911b1e35ec6f64cc787ae0f648e5828f1ada11142168cc6a7bb0afc33482b4a79f4f3c31386251a954f3e6fe862d1ac54f0630686769afb070c65f8d7ca3a70f1433b4e0b87aa0f5c6e3c12b061d1efe17493290f7e21da6c1c2f105d22f1a3aec66723a519563ae86549afb35f46c18dfc9b0b026415a4d839ada10b47054d81811e02ba6becd6d088610dc6f34d7b87aa0f6466cc671014a0ad265fc1c3197e18c41ec83d70c0609740308d6d19b210e42268e0a99b3331c21b8cd89af3198422b4d7585e20ba45e24a11945228441738a3e9ae318342334cbf8386103c65f88069a4f188c9e74cbf8a0635b41ea83d707b2003c009802d009a011c12a825d04be183c321830f197e382c6638d271aa2371c3138121045e1eac3c08175028932fe65f8d35087632ca65fc3d507ae0c3c21c8cb519b232fc313822b0f52211c9e78cde801b00343d54d6f861e0c7a6b6c3d707b235ae326806d04b934e633391c89a3718c420941c39ada346c0e18d7519db18cc2094cb981060e9e00c80c48387360c6c08d6d1a3634e439983d503de0f6402093dd08fa11c46768d7b0cce012404d91c9056a16046b593c91ade4f043d487e1197203140cc81c31ae20dd41d387071b0932e66c18d8127ba11c46bd847d19da199c23b8d7d23a612346bc8109086232e29eecd831b024f742918d84a7bb34e49ebc0410c5a10343fc87ad0465360e6c18d7d27ae10f46ba53d79ada4f4c68d4d839ada346c9eb8d83248e35d49ee842d1af14f766b68d1b27ae360c9238d7527ba018c2228cb8a7bb4f5c6c18d6d1a36491c6ba93dd0a3a36129eed3d71b061904213848d1af64f746b68d1b0a5204b469c92471aea010431682330f561fdc206847319da01240e28158a7bb4f5c6c186411ada346c9238d7503e61ce42a384450852018c65c52478c62491a9edc09127b31eac3b780b2a7af35b468d84431aea4f4e026852d082135b69e98d6ca79715c48e453c380c610a26bfc091016535b66b687a9108e35fc6c293c30d7935fe69c803d1afe35b43d58781028a18843168d75275a4f2a6b6cd39007a08cc310862d1aea4eb465c8d391ada4e6a9eac177028946ae03191aaa7a714846c246b98f52211c35c53d18e5a1ce436f53c38d4a4f0c6b74d7f824604846bf93c91add4f3e35293cd8a421af29e5c17519714f261ea83d7278f04dc359830ea78b18c49d653c387aa0f5c34e86a3061e04dc6bf53c19a7208cc3158d84a77f08ac3b680aea77b0dbc14953bb8cce19da91ac145246a1af23b6c76d0f4d4ee601e8145233e08ba9dbc64108514ed639687390dc14ece11993b18d7a4ebe42387a8a75b011c40353ab8d4a1af26b6c2771ad94ea639687390db94e9e1eb83d9274b018412a53298cfa4ca29d1c74b04120bc494852ada55a08ba9d0c227044a0b5a356c6b10d594e7e3768708a73b00ac918930ca73700f4115517185d245c29ccc0ab03fa06b29cbd18d05b60aac125861ea72b19f426482e90d314e4e8cb81e523114e463348676a71f07ac2c252d981a64b623b3c767045d4e360ca87010b014e2e3a786e0a7131d54370538781aa035c01553858b864e0e3aa924ea703499c1f5537f82fe1bb41c0537d8b16114c2539154a6f7134c8cb536f8d8a059419b534b842a03649a5936f23194de62d78874a6970aec9a55365842a4d929bbc27b1fd14dd61b6936490eb0e8443a5373a6e64dd47fe827721394dd6142827f1fb94dce74d8ec104f239b29b8d17b00560c041a4536f8e524d3a9b6d17d0a9146f604c822723794dae10a9366a6d3166c2ca8c9ca6230804988534b842a4d2c9b3c36b26cb0edc1f653638aa629e29b0c16f0a954d2e8db935101b21ca416d821526964d1c1db82ab07da0d7c90a86030ced04c609a813103f14afe5b68bb3257e2bc29afc5a30b4a162c59c535d808e021a9adc4e90a854d669ac85a30b4e29829accac30b4a29aa9abc4e90a654d5625084cea6a7168c2d2859d16654d4610a934f876e0fca9a6c0110032021a619c6ed0dd630ca9a5d18d05aa1ca434391d106d60d7c90a534986d61ca48e85347877647e29a2c189075e07229a1c2130b8617b29a0c7470dd6165c95c533f87aa06240fc533d8d12039424f533b87061f663ec87e6a4c30834930527f8dde49fa988c17f0dde163c1c1931103591d8e2d78743040212fc964876324f54ce60fe874301564b3a427c843109d4cde8bf80faa3c706248f15335854e0e5a3e2c6892492039416d87c50492092c21484a0a5cf1d2410592e6a667038412882da8f371e6c07d533189d2) (ReplayFast.packedGroup 6 0x19da068c23d10be011c0268e4f02461a8c281802d07fa39bc6a9877d1036107406885391ce6190473d84598c464f321fec0470f921ef40268e4f02461a8c281802d001e0ff415c8e67044219844318e6905820b0c7328459103e1e0c0a281771cda18d412e832506760bec73546358c6a190c3ce86231cf51166023804d1c9e048c281841d01a214e43268e72847b011c0268e4f0c6600b43c08d53234e39bc0d0823d1cf1106e02c82428447057402d92770c561a8c2818633005a08cc3d488470d7e1c1433b415d80b61a8c93b8503008e0134016815d0246393c0b1c62b2765057693b805b0cce1a8c2818047009a00b4007815d1c9e396c10e862b01224b44306865d07fa206c3d0875b083a14dc20d8d5682bb49dc02d86670c1a1a8c2818633008e00b40b18223196e32d473a80d102ba207c40d8e790f06216c6a981451cde05dc6938e6d08b239ea111c05b0c5649dc0b182230d46140c6a84163808e18dc0b18d2302c618ac351850310c21af20b1c0470c1a1a8c281802d1cd6034440f87831aa6058a068c503008e003c068841c8c6f087411086691ccd058e7378311028a05dc73640d18a6e14e42148e7280b7011c02d8eeb1cfa08740268e630246337467092770a0618cc016801500220ffc1fe866708d2158c31b87b71036139427085ff0bf21a746a1861f1da20ae474c808f05460a843ad80d11ace058c77c8d470f561e040a3819d0336077c3ee86a68c6f49dc023805b1dd6013473181230c6600b43be86670a06051c0cf81a11da23bdc11ec7130ced016e023804d1cc6048c66f8ce31cfa49dc2818633005a003c0ae8ef700b63be411e877d028e05140cf81771da23b0c22cc7131ad908f6048821d02460ff440d875b1ace08f42fc8d12847b048c0ae8ef719be338c6a182331da21eac3898781028a05dc6b68ec282bb024409181a108ea15940a3877d101a206c22c85ff09c9016e09186271a863b44048821d19ba33841fe82b91a8e3a643d187ab0cc21edc3ad87810546218c0a3814501a206740cd815d03be1d943ee86a70f4208f431b805a8d4f1a9c35483809adb19dc332866323d9344e20e85370a72344a6b3c6430c823a3402c8ee49abf19042134d5b9ab6051a11ec6610f6e1d6c3d0823d10c5356e272881b0ef9355e2148e589aa7067c8d3457d8dea15f26a8d3b110a5351e31382329a87067c8d082329a77199c2334d2f8ce211a2691c7ad10a5347619d825a9a2f13342134d1388523b9267bc6d726c12fd63028603091a109c00c84668f6700e40198e428f63090c17a87c10f651a3e130822e84831a3c5fa8ce4838b07143d1822f0bf217d417d87b1048107163d781190389339615e8cfc97eb1a3c28982bd19ca00fc67b851f17ea344a674c75f0fc932be0ff92ea97eb18b40e1821f10a61a949d847c38c5a0104119479f8a3e103211dc1c3043e0f541ec823b04721e7c3ad865d011a0ad2347c03f0641180600582fc8a27352c674843d088a10b46ab8cb51aa2010c8d543f7960e2fe41ce8bf4838b09042fe82fa807f144c6b3851319d200fc6578d3a807f144c9e48d5b0d461a3c6748d4b0a2200fc1ea83d7061e046c00d86bd0a221a8c1fb81c3043e216c42387b71036107427285370ac607148e48d531a3a218a0e2c1c3043e19743068601085218ec6a8403fa792356c28886a30c2a35f469d87c3007e1afc42d881b09ca158c8e48d5301261984691403fa792356c28886151afa34ec184861b03860f541ec8d3f057a0b0c6a387071abe00fc0498d531a7207141cf83a3178216f457a41c587aa0f641e98bbf178e0e842de8af6807f070c16183f70452087c1ea83d907a634bc5df83a115ee071405d80c31a2e00ac01f814700a21d6c3be4d2f83860b0c1ee839f0746351414f83130f7a345c3c0803f028d1f0e9e4800b1a86345c18983151a8a351c30a8d5b0a221a8c35e88610f86216c0248d7d1a76070c39981ef1a4619846a9809b1a7216040e280c501ce34fc695c2691b09348e3db8d7d1a76070c1508d1d858634fa683c7af04851a3e289868f0c52352a347cd670a27144c316862b1c01142e28593d48a2735b49f385130d1e344c9f38d6d0a261a3c67293c91a0e01049f881c304c233ca347c68f0386347469182611b81348e28f93e100820f541eb822f0f461eac40d8781028a051c0cc8cb3061e38bc34e85570839347602093c907aa0f5c2928d1d045e1eac3d48781108e1af434e830f023646b46594d1d8386087c13093eb10a5334e1e183229973010c65c4cb380260084062468f87aa0f5c6698d230d1e0c3c009801b06de02042228cb28d1f4f246978d370a22070c1ec83d30c2a35f468e85331a3e0b0c5e38a1305e22f92289cd6d0d1e144c6698ce48a271a3c9f38d6d0a26334e1a782bd0645144e0e1804104c608bc3d587812792341c091851327a91a3e9f380411ada1a3c9e493ed19a6341c67293f11a25334e02093c91a56375c71593f1088a334a715c44519bd375e69581091c5610f46eb4e2b80824f249f78e2b27e238da9f7c1f30e5a079c39c82910a8e14cc8cb93eea7e34fa411753ef8a3e2e642a98b9c9a5711146598109087a34aa9f6c1c304c2347c0e182611b82070c1308041279208cc9f5d3e91b694f9e6b693e71a494fa6351851527614f9e0e18da104c2))) (q (q (ReplayFast.packedGroup 6 0x133aa55c097012a07e2a54c067084d529e909825ca5f3078497c54a583d60d22a51c8550a6552860108158a93f07b41cc549d842e21f2a3fc1e328fd45ce8b9939ea937056c1a6549986d60fbaa4bc3bb23fd52562e08e7ca92716948cc53eb875e0c1c9f55491869e0a4a997c227044a08a4997548f86da0fd29fec64527f9523631e865aa91700742135489844a0a4aa43c60f0c2a1a2a1dcc3b923fd1c8e2ec92a90dde1c8aa42c5bb238d520e1a4834702d60962a40c1f1022d51fe0f88114a8fb13ac2a3547b83c20fcaa3cc36f0dc151de17f8394a8eb089411483468e47209c3915473a5e60e840bf93269db31a1476c5471860e0e52a37c36f271103460c480d086070d841238302a8db01240ac430386060d1aa35c4eb28d3151c2a1816d084d4c5620284010a85215611484050d66187a1b2c365262a091c42a546786d64742a32c36b07760fbaa31c303069151860218086a0234044218900aa8bf089c11293e0a62f4c5c1409372a88f1524a238542a8bb4aa4970d2e125b51e563ca81aaa8b7412c823545984f20984745527da21e440421790f69fa33f4480b826120a1490693e92409fa309e41368fcc850b0a1413582771fa1515e2d4840909014fde1b793f68b7f16fc939545585fe200a841c16f0699414e84182c320a5489691285e4a8a7091c14a5451875235baa27c1e10b0151362388f52a897083c7c354498b8214d2a23c16909fd51161b08294a887003c2135441881216ac24051c58e9a4714271543f8b6e160aa1ec4470876400aa1dc555192550e60948170a86f12bc6265435899a4942a19c13303f13b7e2168edea86310e4899542f82de0d2aa16c36b07e950ae020822e9a0f341c3d154298036020a8bfd17f01ed106e31d841aa84f43dc75d8431220150960ff94238746219aa01c10f2806044aa10c8270fcd507e09884fea62700e46c0876d045d06c60c09313265506be0d781d50361507621380e105a9506ea05806d0d1248321c2c385063d50660c69108a82f0a0c1348fd0a82b01a412d541394fe2df41a98b5e9ccb0a041348e64816302c4225843d1ce102c60589006a823157c559540f975e50362af8a7ea81701b412c54099cca09b473d5407989e12b4631433f80d20cfa77cca4714aa129c51f4ee59dca3be42178edca80b1a242675403842e133a9fcc7290e6a1b928c0cff327f239b2121d18104850cfe19f825aa80310b480753ffa7fe39c42168e72a7ff10e42229002a7fb124c0368426a76700449d953fb885a3fd29fcc4311fe94fde39487350cb21b7a9fac1f1021d4fce10a91d0a7e304c428040b58e521cd436e40b1888a39da001c0b5000602c29f7c31303914fb60318d5ea7d706241ca53e78b86135a9f0c0d905a94f5641d93cd909a1a429d9c01901054e760f081ed021d4e5e10781c8a6ff018c2134147828e002c0595377841e043a68ec6070c060cec68e801b061d459e11291669dd713247755369a7424e729b0d139272d4b3e17492cea523082494853398c461af26a1c0391a851efe33e87bea5cf12dc973533789864ce2946c74b25194a561049294a4bb18f492e4e9984163a62996c039045d4c8e01e822e9a8f00ec6a34d53806e354a66ec03b19b94c862c79368a5b7034c96d52c587664b12954c1832551495e2579256a35b05ac8d647b380821eca979c3a126fd478e1da91e2a59707fc96552c984264bca8bcc2012591218e3a8887c844308844314853843a214a271c74d09c517762ee9178a63307840f68114a62f4dcc13a82831cf54bae2b88468a5bf1b5c99052ad8c7a18fc39f45bd8b7a4ab2968c3b325730a9c31a4099813202548c652af8bca4c8c24552ad89d2062e0c58580a52f084c2f6527180d6109292ec6630c5e187a906c645084d31b603381f8898f131c51e84b118d9131e26384ad146947968f284c7098a12e451f51e5a3ca295425d8a3ca3cb132425e8c84a35b09341a5428785020a1c9bb51ab8ab2157c4ed51a7a34e32742ae8ad8a34f15642af8acca3430d8c1b782568c7318e4121504b888e10c482547678ece01ea85fc1c304ca098465d4f878bc2036c0fc48cd844a100432686f29197232c466861e9def07fc104820513953bae33d80cf0fda1fac3bc8817109a4a5c07e4ed98d02187a74cc2e9019a132c99b91f49d1b1d3476c4e7d84324cb22bbc0a30aee11a273ac74f0db939ae2ee93168d3705f40f6869a9ccf08040d64e5b8b1a2b0a721c2ef01f918de31b8b2e9c5f467c715450b8246142a715c03d0289375e01c882a8ad34c6424445678ad2159c8f44d85808a0a2c6bec061010d359e13e823089a3043c2684d578bbe17843be4d518c66466a6a3c4730819348e25384b31581344e55b84bf158d1ade42386b699c71cac39b86dc99bf0104956840c99bb11f4206424f86920d2c181824f0c3d217e42f85e4996f1f241f5485fa4961a6242dd2550d211f2692e87ea8f430b0c121479d880a47923bec06308491a9e2d784c3015607f43a183a305e24abc97546379666163459646358e0206541cb44e587460e8454e441d8e8e1bac95c43fda17e4b7a11ecefb1f0e11cc7c14223844a0a520aec06d24e103461d8920c80b7088c02d927702ba011c0268e4f02461a8c2818633005a00440688e7508d2158c272881f0f06469c0d08e790b76) (ReplayFast.packedGroup 6 0x50fe37a943ea8cb1d4ca3254638da2518a181c6d106054a8e33f92a2a7d71bec9f545bf8dea16faa17c6d7285d502e326940a8acf17542b345698bb215a26b6c62f1ad9485e2649216a05b40b41318fe8a837191ca0d449389264832ab5c267204555a617682e7168917c610b85f0aacf11f423b8f44aac7004c00d8086a40318f4318865a8f6b480428e851f1f210a2614487b50fd145b68b68ae4aa9b3114614839d165145b65b2839d16e145468a8912d086e45028a8c443085a45427e8cfd12a993246ab1916d192212b46374307860e44e2ab2c015003a021a915c42d088610f48a851878ab62a9a7ded1872456147c2838fbca87750ec64d48d38ab6234aab1d16d19223212ab0c4bb175d2f5e16f8bd69fc710bc7f14c91a2da12e42528c90aabf18cc9d6555d8c8a125c9bf553780c254daaadc1eb0b0155662388f5caaaf16642d28c94aaab028c2bc8196aaa72f045e3839d15f9552e0c894e6a14f552c853555188f611f4856554f85be0bb45f2554d9fce431c133902aaa973f7c133902497bb0b7c5ee505583fe5022088c217099a0442613c0d9021d09fe1ce8c2684e709cc13f826520a954b615394e68d271a4ca8d543ba8762b2c568c54d15a150ee2ad943aa49b2ff41aa8ab09f8f2ffc1aa8ab297db54b416f82ed17d91a5e3a4924d0d2d0a161428fc6aa5354a45bd554994fe29c41738a6ca8135024a8d554785fe392aaa2c55117454f563a493d50bc9550ea958b7caa4f29cc5b8835316a91a2e32284930d151a4e92a8692a8b350249345153888e10c48a95409a4aa54626bcc0931af13f3e00a952684e740641398fce850b0a14a2c9408aa832d245ba82e7173d54fe314901aaa7b1554646553b85c60bb448c4e7f84f639faa9cc3231eb60c6a19dc32306760c82a9bc64704b1473e8e7862b0c5a42d235fc6a50d7d480685a85211f053f1e81f8ea71f8e39a281fd03f24023f0a81fc27f04ca40b2800cea704fa39a27e3c27f04ce39fa741cfc71d9e39bc1338e829f8f40fc80082731f8d40fe132827f207d54d6a9a844b087a3a7aa9acea3088a42b2a92d5152a4a54ce31e95318c5e196aa97c2e3150954b663182e3179554ae5b6839d15e154a65d782e71699549e013822902b20c82a92c7351ce94bbe97784b9098a2632977c9890976270242fc74910bd414682892eeaa4712bc5c055218b8217c2828d05104e609fc7e65051a02e09948285433845250caa71c6b329c54efe04793be8edb1db41155517aa2e42e421690b2aa2f10dc22190a8aa235444753844521651c8e1e68722aa2311342218e9ea86f50dca8b90b3085642e2a1bd0ad216e10bc8634c37986e50daa60d5110976131462147c98e961f249354c738b1e31ca21ad27d087e10d48795437a98250daa8fc20d040a233aa8ecbf706a62a8aa8dc74b07d554663a58696aa2f10d421f90a8aa2b1ca439a9478a497492c34a5513982a0d4c56b4f5b82560562726ce4d1eae10c47ad5511988a12e463146938e961a4aa87c74b0d26543692a9268a98f531c35a424f86c251d41274c37a98208140ff8a66962330dc1cf83a3162130de61b839d1679542e09b8532aa131bb40bf8794860f0f1415383071c95541e37581810b3615b23cac7950e1154160849250aa07202c41b51c1a2f2470495e5501a662172a278c18f09e11ec631d87b09adf35bc19154ff8b461792a7ec9eb146553ee335848f08c549661059258a49f16e492752598156169492c54f99e8a03b475d54f788a63d72a7ac227057d091602c8244a41312d49044a21a61620d24f6c15503a127ae4f589ed074228828b9d173257953ce2e08714a9e316e4939508180860312827d0810586413a4f5c39f074627aaa76c4ab1921360e6c194ed18ad53be10281fb13d953b61728be4a9d728ac52682e7142553a63318676a9cf0eb41cb54e585360a540308beaa98719d430f5433a86600aa91ec73d0e76530c91e825ca2ff45fc2f254e3826e13faa70cec3086243faa4cc3b7293135be1d68d6ea9bf1cc439a83ad294b0bfca52839498bf0f0c18d4beb8086020a5e4c1e10be1295645482e7112129465eb82e51889285652a8a511429285e5e48a1694ab295417482e518bd2f26a6f82f129c129565e482f117d5285e50b8a5494a328b41738a50a9bf318c1728bec998f537c66389d505ce273aa70c2e91795537e55989e305ca2a3250bca1705ce28baa6ec015004603128e8d1d103c60d2a1d3c00f074d536e1e182bea9b30f0c0a581c8959f2b1420c8acea9af1c4c92947b180b21ec2a6ac29d057d4fbe0c493ef072950ce39e873b025e50caa69c2ad014d50660c89418a9a3085c06d84cd0229533e3a583e685170d24145834ca99b08a40999108a997184c30c868aa9932c6460f83a118c92c361cf8b0ca98f04b40ac433382be0ccaa62c2e717dd13c62c2858309e2173a27cc4f90d69530e03494a6a9830834100820714bd52fe8d69370a97b52f4221844d1d8952f688f84451d9d2bfe57f8b18a977083c060810ea973494c26754b78c8a108a9fac1e327e952ce30194b2a96b319c58d83a118414db698a936ca903078ca405437956207ec58c5407a80e50dc25984bf18752bfe57f8b3aa96718143454aff85ce2bfaa58c5af0b3631faa53c73d0e621cec39494a6a95f19ac23354ad81b6)) (q (ReplayFast.packedGroup 6 0x200631795768ffb3e040fa93ed0e7a46240848cfd27be36842518ded01ce120c20b8cad03860f24328807104be0a446a58dcf00720f7c22788010ffa363c33082210bf61ef402a80570ede1d843af80ad0302116a7c0cda11e462006317957705720a446ee83dd1b9d12760e182690c5e19049f6841708021cf40fa865100e23e048c4849d1bda128c0848cfd1a9600e44008f23044e19a433b861f0e0a1a74700938f8c561ae4117480187b20f4c5e28bcb179a2a1423a844f040e20046644f81838607d40f383d707b20f4c2468d7b022a3c8c0548bb7007e0c9c6e24f2383860b0c6c74efb840a08244f04de99f023bec0d18f229a0f2c8463c85a718e9064e2ef85e10325336e01c8162999312fcadc4cc38c664eea2fdc08f0beb17ec2fb85f50487090c15045fb845e32343d185fb0f6e0a82646cd07045d31aea0580e50c99294e365854294870f64343873e947755ec90241938c82108a0c7c193031d269e02195be913708541f646cf815632ba22ec6f90c3e11742c146a983ce465a2f5c1950e020e522e8c6412785125ea898c6288bf28142618bae8843128c35495c1089228ec2108a430bd6465c2da81e518d6117c529840f231250fc39a8cdb092d117e63584210946290c8cb81e703ca078c51d85eb0b6a494422f95c10ba2226c25e898313021b3a44dc89d11361b3e4d386cf0e6a3b64279c4f30a8d1b3e37c873f23121b3c22e861e98d710842518a43232e078c51d85eb0b6a117cae086cb2b221b749f6840f092d2926274853094871d5421049a78c1e184c20f89a688bf10843aa84a3084217642eb92511486108451d84a30bd616d492885d708be2924638445f8842128c8cb81e5147617ac2da85b72b821aa4207845f23121a0433b4a5394a6117a521cc8d1486130c6354a538a06105402685192b9215c429085091a61063e0c7802a88bf147428c85091bf615c46fb4421ab82108452993ad0866112c664442188421124ae0864108bd108621095c1084e4dfc66149a79db2126424f845d03e256d430f4421884228ecae984e92b82269c2078a53886610f46f449a7884228ecae984f309d21014ae086a90ba6107c529845d0ae2103c30f8989134e1024ae64a53aba6108451d84e92b82103c251918f2ba6107c210853f2b82174c529843d092e336c8c481e501b6196c6d19367142d336e394948d05221b82661c00f100e125e225843d19851086ae98a3b0946576421087350e62125c9c7854688431124ae0842108bf294c9d6844b19b5108625195d92bba28ec0f8918908be05a4210841f08024bbc01595c10946196c95391e4abbb1b2c2a355d98a8a150c0f88735093d4ade95b83e6ab434ba41f340238046187a950c7512b41294e22495d89477175425192a12bb6577452984bb1475577625e84c91901576e3aa9250abb310f46ff55d1a75a044aa1fc51d1bfd4a862e985d52ba12f260ca92a08dfb1d442db8bc9287d1be637c86fd0c3d575e06d849eabab013420a55d38bae174c63d84bb1941292625e8a48aba331fc25d8ca6ab9f028c23454a180225282ae6c5191bf5572e3aa85eaab93148469940938bb21754049866108b5570631995c0ab8f1d54acf52978b724a5a22ac5d90baa1152ae2c5250009570e294921a89bf17542eb86a309bd570621e862f089237faadfc09b0055025604a809b2311115604884548d531aa421e8e028d531aa422493c51c7113862ea85d702461382adec12d00551aa62258ce085f71aa417d55bb8ea60fba286c50d27ad1a3e316868eab731d242f251c5841a4712adbc3d70d9a1cfaac7c23505b550f6175874b2b1d34be0528d2ea2d315047c3464d80da193283cc6cb0dbd40468b4825c9cf741d483c843b1d2139c6738943d2021193632684269ce339ec738842f1ce556d63698548ab6710b4750532782fe4c9c95e46af81c2096a355c6af0d561cfaad8c52724ed56be16b918d00ca56b6321825aab57472437f8671072d56a60a58151246148ee069923aab4f1b24363861ea98719cca6155a586de0a6aad1c75706da47daacec2092b3956862e085eaab3f1b2c36e559da70203f2acdc2f12a3556665b282ed1851565e10793970e26072a011c02308d1565606d9204ab2715040358428ab231b2c2a4558f8cfa033490b558bab162d3c50382e516f953ae8668517216942766c194eaa05b4274816827d04e23f0aac6c423296e5386324873ea20b5384882558bab160bc417389f4ab172d0c17489faab13057416d8689296d561e3aa85eeab0b4e84015923100c20b6a81cc26104ea40e2ac1c22505b95606104945880cf019c212557f84120fa2a45c613291555ae30794a8810b021402e8063093d427684e956b1fb955f60318084aaf707940f680c1272e53640a89386aaf30bb433d84af0d314a1639286e78e5e1b721f2c755232d05263a5928507c9050e07686e700f500160a48005028555de320865aaaeb08741328053001b00341154add95ba2bc41738ae2aae70e7c5704f81834206947c055718c6619da54bc35706a22a5aa64cae316fe0e845b14b3f873e2cfa588cb11299154de1699536aadf1d243a28c66aadb329c655859b167554a65f69528a4fb43dc221910e886b49f421a90fd0856440a99bc2e9266d552e156954aaa431d44a9054ef840653baa3ec6cf28f9) (ReplayFast.packedGroup 6 0x157c5f14fd193ea2004aed940b2a520bec25c8fd10abe5522ae0c91311fe0b9c48355bf940a0ba45a646638cc6199439f55bd920e221417288fea5af1bdc20092d70e7e1924a6155bb94620fca9e0c603278127fe26184a913fd560e8ec82f113f94cee99d82ef05da275252bca5705d6319a6eec2a71bb955d61768a2aaad344e430f866923194f7e9ef8a7eaa9f1c9435a553f8d9a4e2aa5ac74f0dc930e6331866924c92cfe3a285a722e5291625f84c309522912589d4b5167e2c4c1d18c38967f0e7459f5439a63a52bca1c547185da0bac51f51d9945247645b84c8183023202a1fc1e50e524632a1cd19305ad507e2ad8ca0a7bf278c1758ab2a677273453882f114fd4bb627692dd82d25772869c0df21a5499e5269267173d4aa698e9192a4cf0bac62b525985de0bc45ba5057a1f2142487f501b9f5a14647d44a5194a228fa7e9c2c3054109b628e826d203609e47e9501ba0ae09b61368261203548d6aa78bc705c6315a823c5cf0b9615c4299500b89e2172a7e5c091015d3c4e7898fc904da402a789c27904c2411a73fce7f04f209848264e7fa02a09b47e54a198c2a39fa436c26d1e250b8643682e11431487e4bb82ef112147661778c449463079416d42e185c20b7c5184a1994320bac5e6518581b60354233510ba21e11ac8854ffda0723f141368ffca07309e481c4aab97ae2aaa869c4612311420e3aa9078a047036416d4f81897e169434b4f6b8eaa50d2791c6d7210539fe15591a49c7b34bc92484649c2314e48694e0b8a12436a6b8cbf5091a201c00780111ae2109a700c6a302c537f624684269bf3499c07c4df586a60b9ca044a3382fe0e840d641b18b3606c2504ca3314120bc45bf4a3385da0bbc5194df18c5e19da66ec52319b937b62ef92dc9bcf168c93d46ad8d5a0c3a414c6070ced205617884b728b10c1e33a830683af114c3778183255215bc41481d7102a12226eec3ad057d375e1d0939e9b9f14d497585329b8b1a8c0919234870f0e1c1874da185ee0c7a6c7c3ad2571356e0918d430bf2356a07fc0452b7903e607c81d701fd352e1e7815f0f2d348e28d85191f21344e1e294e8958b344c56b8abf09522b12689cd231a2532d60e18cb504d634fa692c1eb072933f63a381810b3632ba2b7c5e525da15ba672c39d24d605fc99d4cc18eae5262656c3b707dd2f5e1db8bc58eae0db41f74b0580ee38f257ac4b522f1283e37d9470941b130492c4a0b877e56ea4fac21526e923163a1939e8ffb03649f0918d03f21a1ca0a47b9a3b24b6a3adc0e50d56507a32fc26304ca3a6a31cce7f2045189636686e48c032314461802a893b189c11644598cce11a21fdc6570cb2187a1e4d43903f10bf623c84731c210bee17d8b71178a0b8c62242fbaad22f5c5c542f98c4a54fa11fc5070a3a3daa11dc6190c1619da11cc6170c1219da10fc603085107161139582824b1b341a44119891a4fb2078c0ed015d00d61d08c18800f001c6d083d507b200d4791866905760ad467e80f11a9600e479181c304c208ac3d187ab0f5a1e043b781c51b8a087c11c8199034a37e408c83d907aa33646f683fb294214a47008df50c561a94092823b05f508e66a5803907b20f547918cd91bda024405680e701da4ecc660421f87b20f547918cd91bda02441fd839b0386087c0f383d707a6349490f819f024202b43ad82e504722c120e2c3d507ae4f1c1898df51c02354c69240f19b4200d479182bb19fa001c1cd83231a9600e4003839b01e2371417b831a81e30f541eb93c71c1637d4700869d0a12058a01acda11a96001c1ea872d0e720f6401a8d8f19b219a415d8ded056a33f41fd8091038a03c437041c58072070c130839b07aa079c1ec83d31a4a487c0cf822b15ee2bd417e82f1160103c667e80391b42070c13083131b8a03c411581c50f4600243d7823e81e333f401c8da10386098411587a30f5e046417c80f10d4a380217cc1c304c200e411582f92aea330417e80e727650bf63d387c10f561dbc179839d015903c667e8da103860f540fa81e707b22d0417e80090c7237f41488cc1021e03b450640359b42070c6a5826107360a7415f80a9007e37141ba8e010c561a9411687a30f6e0464300829e800f36840e18ddd0572363c79180071982014c13582bd19fa00d42fd8d4a800f36846ee800705723c8c6c781c3057a33f46a580f1007209846f682210f6e1e8c11540079bba070c11a8dfd000e0a5415e8cfd27be368415c8f231b1e352c6eb87a30f5238043db8847054217fc18b84591a49001e6ee8ce51b42070c6fe826d1bba0ae47918d8f079237b411087b90f6e46143d18d4b000e20aa1e4d3df015236840e18dfd04da0f540fa83c903ce0f641e984511af6363c7918b411686352c01c882b0bf61e8c3d5805900ae01543db876f1bce0a8432f958b01ce045405684a3091a07fc0bf8569168d03c66bd80a91a9600e49ef81c303ea079c1ec8da11e4609843fe80591bce4fb424e848d1b9e37c408a829101e227d23fecd8f03863c8c13085f4893b35ec79183d707b24fb42468df1093a1ff41ee8ddd19ca03c45058353139d1ff60e183d707b20f4c5db8a0f064e03c401f8dc4893b12749f681f503ce1ff42468cad0522368408a8dcf07ba0af46ee4cada7da123403181f503ce518408a47fd8ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x21fc18c82110dd244a41f995a311da23f447c87431982152c46d43f3ab4622ca108c3c111661ba42c3912907761d4c1f994650421152e101821985de033c33d92168423080c108821911da236c47a88f9019e01cc59f87490fbe17921b2c21126cd0c6637e887f0dd20c642a5879708021014a478365128e271467b855513710d961db912911060e84377893b06ca4864485899f00e60bbc74e46ef910605fc1e6948f03fa1764067920912861bbc1b2875f1222270c3b98073096e390a441d48f25ca07f48948953125e256c0678365096a24144af930f22f11f7e17792028f2f152c97286e903fa161c894801f0c22100c2028325079e057c1db948f0f2e1f7c4a9895b0bb2033c25a9179106a1d7c0be818112ae1614392873129320fcc12d8a308fbf161c89487df0abe266a3efc17f02be0f3c0fe85d9019e1d7c0ef878b0fba28cc95e80a929a91e5e0fe89a312c227142ec80cf02fe352c42091f51391152e37491290a96033c463454ba2521e5c97286e903fa161c2a588d7117222f437683a102fe0edca47835f07de234446a8727144247d22a5d1290f2e4b942a5817f11791e5e2ec88c68a9744a42a58841118e235ca478af511a1152e1e7832525ca07f430d801f0c12185c3088401080a1f7c3cb815b02ca220c12d88d7117a232c95e854b053a1cd416b488b880210142a248838c36182430b861108021014465854b0e4e526218cc199004a005c06286fd063221fa377c401080a057c0b0894319ee26ca242c6c310850c663a983bf07e6078497294970dd2161c89484010806101426a86ef23c602ac7ac8f5d1e561c2c2c28485133e254c4cd82ef0632242a242c0ab03fa033c2298485137e26ec3a4917f08764f52377c1fd0052007c0128017080210144c7897f1316253c30085d9019e47d40bf8555108226146a58cf7126d1ba6374948f114d1ba645595a31106080489488990b0e19ec3a484b30bca470c3ab912911321764200840525ca223c1e686e9108a1b0c1db901507e6222c0f186c50a96227a374c403080a1ba437686ef115e228c3a983bf28f6161244ec1e107e121fe37e88e91cfa229c43f855b1cce2272474c6fd11d20f0411c48e98dfa009400b80c511d1399e1ff84050a5d0c660bf92e50052186c1b2830f1cce0e6c906919902760dac18c4e6782fe07f473391db106e1794906c74129312cfe25a84cb133d23c61d08b3e91d344a41ff840311d208e42be83bf23fe13548f188f101563d74a268f648afb100c202857ca3c71304255899a92131bb405748e9a25225fc474890913264b94a47894f2412262a484c8e923c62424014801f004a0ffc00b84050776486430080731c7614bc0ac51e3a8ca08e2478c40311da23a447a937d11e147060558a32a3170bfc18d4969854e0afa37ec979112644a44b4867b096e259c37e897509aa1d248c58239225225a420285dd23c625c44a581d78b16075a8c5c7491126082c4b3867b096e033c01283ff002e239406285a5015645fc95784311ea51bf6449896912f212dc269823912ce224c0128017080649d437e88e5018a25c405594f6a2e725d42a9907f12dd44a6344840108060394250507f8d964c5283bd347047140e6200840502be058481c504d81ca462a821c2ff0249260e2398982a07324f467b89a4a02b0d9c1f74ffd830a052c0e64fd1897e1a5a7dad17526391a6e1cf86ed0d350e161c283229e3716b45934f13898a470273fc55f1569385e2af8ada9a87157c534433b8abe296202ac055011203640318d430c9a4924043804522ea0ae419d4d57ab062e2a6a1d31d241a0b6a674c70f0e161cfa596d5010b9d1e7e1d0917280ab0154044466f891a34ea2cec6ab09fd0e26adf8bae85f30be41a5434d85fe0d3217cc6490dae4f0a136c19129a5066e2c585a50b3a2cb202ac80100a9015e94c85ca80ab3f4402b8054815f169c100927a80af04349ba405580aa02bc0ce8fd10212018c2498d570f3e021c9ae804503360afc02b873f0cc61c341c4419b80c6021c022935d0336015e17d824108e6001a02ac05526ca02bc02a819d2a92157ca9487550dc90156031826d05f23f4408480551ec20be47e8810900c64d742218f5080ab02bc02a80571fa204249a6866f03361d5c3cfc7552a921a362af95288cdf0f5415c93dc83374d34113819d1fa2043403184931aae1cfc337819b056a0fcc1c792d7071355242af9529099a491433b419d8c921b2c9e1419b8cde0e2415a40579fa2042408680632816105c9ae9375069e552415f839b033a066c1618056833b128c5a78b430d1a0814a6787ed102e157c0ce45f58886001a0cec487169a13345a3419b8886410a02bc44320ed015605780e72816018c82690151c2e386c1a7808726ba011489d8fb50d1e18b43d587a70ede1fdc3e0805520fe015c005879f057244a42048d4280af02b40cf82b92251015604782c30bea02b45a782f300ae01540ce819f033633a4a6740afa816018c13680af05f239fa436d039282e3ff217ccfd100c61234213860d269a119a136c02d010d02bea058fd104da02bc789426d80c64d72057c10910da02440738473015e1dc43b787f90f561f0c084886d04da0be46a34f039e2639fc239886d9e0609844364f039e3609e47814e1588fa11cc70a55d38b4616745d055c99512) (ReplayFast.packedGroup 6 0x25e00b80db07ae05bc36b828b1f0e533404b811491971d34175959c919307ec2d3817728e522763978727075222741ca4307802e0c1a463d2a927c1230600b8a3a917b1a24a5748b98c860a3c90a48b39a463e32457c8b3115e10f476f48b7916e10e4225914e916f3bbc2198ee0916722bc76984331dad22be21c844b088a44b2455c51d0a124512453c5190a2e14148a348a38b2a16b42d08ca8913f37a491648998452089c380839891275374a7a42e185c2562a2bfc5850afe1bd42e7488f833e356a445d26724b255d45004887a3b251c46ab48838e9632da43fd33b27bd21ee26184a913b121b6775959a904f1a8c9d8942a902b082c409c4cb259d204621d90f28fa33a1c745842f1d091ee6a2d904b087641023d2ceb7085e3b023cdc431088e440a377c67d0f72546231cc60906b5186e02081628c2f1d5c65646118cbe18e2304c7d10f49180639887148ad7111c83e453b8ca21b8a243c6cd069510164948f4687ff54948114211841e030461341b18ca613148e64141848e511207dc3af263500a61d09226802f41fc00b402585da3a3200fc67b1029005e00f856b004a26cc9c1801f1cce009447786170c22182430d88cb003e00a41ff8017080a26940ac81411f763ea42828fa6804b007c7338600803f41fc00f8553004a41fc408801e804b41fc108801f902606c407d801f004a005c83b80c48363186c30486170c22232c0d888270ddd06c601483ff002e10140d889b90a7626cc2e08487134906c630b86110c12186c46581b10abe26ca0d8c8ef07461d1c30b86110c12186c4658205003e06c4377c55d134906c647780a90b6a06c44d7456fa0ae147428391148a73133c26c823981b6128200fc539003e08e440845398aa6007a201c449226510063a582e70d3108e600f82118c02170411c401fa0fe1bbc00f87130471007e41388ef0422161c20084030ade03ec3cd89b90b8216ec4d989af130a007c3a689950a72227c06d952509411e6e17b83a307fe1014299831b02760d3c3cd92e9284915be29d91ff1365084683f82110ade23bc409c8270ddf269430d86090c2e18442ae88ca8adf08442b78813042215bc377886d0aaa2324108856f104e1bba436c9a9104f055491046ef91ea1554459456f8ade18062ab854f119115be2e18557116514e62dd89af0302161c05584c1233204ec9104211a0fe1bbc30082110eaa14e44d285c10b6a26144dc89af0ade209c4ca9283136d209e89494351242227c99b89b68adf0e8c43d45398a06066401483ff002e1014243c1591f79084630081990dde08448ff80fb03fe121c0cc8029002e056419144878052005c0ac80fb069e0d8c1b784871192243449e90390d8a0cd44d687cb05da1f94a8d448787fe10147de42118422180437785c110f6155c24342118c021bbc108856f0a7211cc41385b50b820ffc2028533027621b443dd1ff01f521b64c3818113261bac2c381ff0e8e1e52413c539104e260c1084827880a141c28e912a902715342a888d08a730ffc2008405223a14e488c4601a0fe18044d988118aae23423c6c67d05ce3f42300d07f0ad515be20084051e9214e47a5456b8aa614ee30d86090c2e18442af88ca890f0e8c46b42118802100c20291210a72449a00fc18104021e3430d8029003e182401286170c22005c465860108a6129c29d88b704221d342f2856f106a1c744088825090e14e42b5453b88a60f4496d867f01a6204c2b488270a7615aa3c6c201030217541ff84050aaa2614253853302761e3410880fb12420db496d80d32a7e20646a5893e8f1b129c229820103021d342f29199106a1e34055881112aa227c96c95252516248242ec45310b91f7e36686e08f37100c20292290f2e25545e489ae8f2f07fc0c081aa8dfb18b46a346ef87fe100437e83150dde436c21690e28ddf1bf4377879720fe0c541ff84050f363fb479a90d90fb300e4700479b88021e6c2168f3708e626123cdc3ff0802100c86a842d21b91e5e18a87970802100c202842d21ba3fbc86f8f3721c618b435192371a8d1e5e1ff8401080a384486c47758fb24bca37ed2210dde2324377907f0aae2692377c6ef0a3a141c1ff84051f7a0c5487546ef87fe10147de831507fe101470590d88dd318b4a1543478d9a0d1a2fdc189072117763168cde8b8b1d5c8f9457d807217ea2a5c75707dd0d1617f8347068a1cbc69243f38e5e1c9437042458c76091218cc86d205903ee8b9854b12fa0fcc2a5897d0afa25d407d8025002e481c06240fb9126152c4be857d12ea03ec18c85c50ddd0c66108888707fe100c2ee40fb8a9625f42be8975063225c410888870806101407d8f290aca3cb22eec3fd12cd03ee2be897501f608444438f2e81f7152c4be831912e21754108888712f2246c44980cd07a2161c2e285c112ce23944b584c303fa060407d879b0ee61dd437491e1104a476c4b791fd035a21ec0b2829d0736252caa389328afb25e44498211123615f42c38e991126152c4be84050dfa25c42ee86ee8dfb084448d8979112645c44b346ef92ce02ac472457d92f2152c4be83ff080a15f44b886ef0b1214bc4b546ef8422246c33e8893110e082c26586968dd3056c445454b8e0a08e2108c23904224d2c8b9821107e71d4410b85ef0b8225ac2ae88c0863316dc2be42118dfa)) (q (ReplayFast.packedGroup 6 0x8ec725816511c20b1c47a8948858f08a4113823b1c96007c4ae82e7121625320b2c415003e08940b28485058e4092242c229044a0594818841506f222842428881112653d407388e9015222d4471889912ee06b48ee8cc8916b258c4748894890b08a41128165206210541bd8379114223bc3a682251ae6070c44085d30476007c1e882e705be53d4054891311ee2634a8a85a5035a40f43c5848519d1059620a88a1110216fc00f82c90596174c1e8837902ca0cba440c20d0416080447188e9110105963a6874902ca25da450c0d1082a08a4113823b1c96007c1e8822512b223cc4a0817f0b7e224c474897313824a340ff874b0cfa0b9c210902505920cba44cc8e30b4a258a259c01f11c625dc4b182010cfa0b8c7c0448b84520c6a244c5d3003e0f4411482250e9a49843f687e503be12cc4214415847610548fc8892882b122400f82c1082a238c483897312ee258c100953b0cfa3e0220ac22729ea02a42448899003e08944508415041a0e7447b88e70916236433e84bf1faa407413194089143122444c801f0582089c4799529073a416a244c899003e089c244897311e60e7482d82e71381122644c8893045253d4054848911c625dc4b1817f0e92169425f919902760c82244c0a9003e08941068415073a23dc473867d05ce12fc24494090212524220ac23b003e182c113801520b60b9c47b898d262216944de90710b7641cc4d584150a3a41b244cc229044e08ec72588e112b208a4113823b1c9625243c6c2010452089c11d8e4b003e25344ae85a50f19225e114822506d20d1a2dfc01f045208941139063210a0b0c818456788423782271c229044a089c80e8375204112d6a8f8973040e22fa259c6c32935122e00f82c105be56f4a7a80c111b10fc625f88e687330344496433183c60fc2194c3710a95071640b92a2834f08a411388ec803f069c112822727c2007a0b2d5a311e903461b18229044a0d1a00fc01f034e236c45a84d4803f069c48f801f28be12cc0e284b51151007e48f891b034e007c46d8229044a089ca2f93a105aa221439a86790e521cc445480c703da0794997839928ce1d24448820d111a22242e980d102ca0f1445681d7078622020ebc6ed041a0f3c2e9817f22f2169c41a91c50fae1d7c194838082cb0f3c1148225044e4344837833120750346448888d112e0e6c48a839f29ea22b43ae88950b7e075c450401f803e246c0d38225044e4e8416a872903ca03449a7890681a3069c48f801f01a20dbc113822505aa07c446d829304464fb42a9959112d903469d08227044a0b540f29348803f247c2e9891b034e236c112822701a20594245801f27420b5439a8679018e4cbc48e89388917069c48d891f01a2059417884898452089c846837520bd05963a688db038a244c0b2839b073e0e744e388f729ea4e843ae898d0cf216fc0eb89bc82cb033c10588db044a089c9d082d50e6a19e439881ed03e24cbc4a28165069e0a4c11193ed2b22154c4da41658e9a0f2c27191c50fda161c40b848b0912105c22885490b0626d44de86c502ca159a068c1a7123e03441148225044e4e8416a8731293e25720e2c8db1339034646d822905e2071492f801f12a222644cb858f0b1a23ac06889a0838b236c1cd81c512a253d405492e6923f22d40d388db1332246c48789c10cf617641148225044e517c9d082d5114a12cc39a87290e62031c0f681e5265e0e644a08959123a519c4b9491d879e08a4112822705e21d2c104908d20be40ac198c379065f0dec197833123d1246e0d388db28be247448d84b3115212d44ce491b834e089c11282d503ca4dd448e81a727421cd49978227044a0b54063945f123622a44bb894505d61d341a891d500e2567248dc1a728be246c176921e923708940d3822704be005448d491d834e517c12f88b5044a089c00a89c1114a0bbc259891ba47e475248cc973117e15544b644b3916a069c46d89190966229248cc8b5034e236c26584b71331245e479839d12b12456448888d073a2202259c4b3112d24462d3925e921b0834259869691ff194c47cc20506ae220a436c2090e9621b20e2c229044e0e441c981ed0e62071200fc209003d23761cf957e91b7039434481c4916b069ca2f93a1044a4c7411382d503ca1ca49bd45fb8cf612cca8c41a78bf6069c46e88ff034e23742fd83c704520c8445a81550ab6247a0d3c5fb11ae245c47c8919124e1d2c11481ff02fe0e741e28321063604ec1a783e70fda1e4c0d347978dea1c522fdc92b11f224642fd88dd074607fc114890d28461fb43c988db064204ec48889171132248c2cd8796922323e448c83a303fe05fc0d3c1a7015253d246dc92b0bf623744868927075a245c47c891903fe508c37687e710920e8c3a588db0e11243647c8919045208941a788b506a624322fdc2290bf60d3c62f45fb925617ec48b86ed11f224641cf89270e9608a41e1832102aa22d448f820510ce1f9c42487090b522472486c347122917ee1148227076617ea485c4bf120b169492f48ffa40e249247ec0c129e923e647c95a311b923e61db819911eb089c47494dd057d23be112902491db3a5c1ba8eae91d34d1c11d48e5840601cc0bd48db8b5e247244cc1951131235e11482270762392a46ac21710c5234648388ff1226240c46c839d2519) (ReplayFast.packedGroup 6 0x253e4a68b2b0b1a2c924a6c58f0b4e320a4a5c94b0b4231ca4a5cb250b122c824a4c411081e003c8d7489d8b463a323adc6890bc20f643ad44e58e6a1ca4370435f89ca29741cf8a5e86630d7c44e94a506921c9419849478eae0cc409249458ab2157455f48c18786230249ed40b25bd23ee49d823a915b00744a388fb078a22b247dc947003a0f0c1e2893d11f6271c4a28990927b00741db83c512f51a663f5884d0e8619f4265893d0d31251e382823a928b1d2c00e839b003e130c055929492871b2c37045bdab3e1c942de49418eaa4e4a49fc1fd0b5e470249ec2e9041603343f68779089a03f249dc3c5003924e60558b04926f4b8442e48838cfa220a035c06b18d924d60ca8701075a51da1cac1950e024e3427e839487771d4c1dd87149267038c0154931818602ec455492d925a4e2a497d421284924b673a88ed23d90516315827d26724ebc1164001800200240a2492b8e864caa10ec529241d003610e800c924f16d42f781e3266124962d18fd092470f1c0e849218c860a3c32d46458c8a538200bc0172ad1247e00b931e923b005c50c40ff802e03fa1fdc01707f5246e00b89a69233005ca614023802e008a22ec01708b91be600b86f8831f005c0c74917802e561205ec0170179245600b92e29227005cabd490b802e569a483c0172b51240e00b92a49203005ca19424f802e093a185c017061523f600b941891ef005ca5f48f5802e5332477c0171db123b600b925c91d7005c9b448e9802e4e1a473c01726c1238e00b937091c3005c8de48df802e44e246ec01725f5236e00b929a91a7005c8d848d1802e4692465c01722cd21a600b88689177005c8f846f3802e1bca45ac01722f522ae00b917c9153005c884402b802e00aa30fc0170c3d22962dc8e7c914300f444cc6a502c5225e8b48d5e86f3181c1bc486d85e221b244ac74711b9224e28c88aa90bb165c42e44018cfa10021dac3b5259922461d18cfc8cbf098432f468f80821a3a446c20928790cbe363832e91130d8c8214885a17e32d21c3c133070d220601c883e90fb18a466e484b841a3bea40ac2092b351d363a6956e90271a04869478d884234b2349c4211b65184e2108df28be3108466745bf88423892271c4211c4112ce2108dd8891710846c9448988423562242c4211a0910562108e1287e3108470f43c1884238a21d7c0170582007c9184399874254221bdc20124490de630794a286ef00e49df4375875e4fba197c60f28d50b2e2d5955684df191c91e4185830a53620b2c6c728dd02063088fc31fba09bc734401d86ea059411d83c1003a007c04082e505d225da040ca55003d00761138165057e007411d801f044a416c81282cb010222a44488895065e516425184bf24ea2292197c1650476083490388a48103059411d832f04160824040432f844a0074812822720b616fc6cf80a902ca08ec19783770e921d2c040437782ca08ec4bb874d240e2702197c01f05920ddc1bd82cb06f200740b2823b07a20cbc1cc8977128a4a5424484a324ea27021ccc1650476007c40991e70946130c93a898886ef08a4113823b1c9605944a68375111a007400f895d078219f417484c32b02252200ec01d06eb23f40b2432d81b6462200ec16504760f0400e41a78e922052040d20712e5007600f82c1003a0dd4170401d86ee069c196801d044a00541f88399120e020414243f18732059411d92070452089c725841501a20fc220ac229044e08ec725801f082a25644468903019a459220ac74b003e138c11b890f110a0834a7a80a910250fc600f8225128224b4444890109c603342658271207e232a1bbc23b0452089c725801f12ba0dd448984e3046e03444a2437584520dbc18d41a784760cb411482271c96007c0d3895d12ee22a41728229044e423c1ba9060834f059411d9207065a007c1bb82e7034d0dde48c86cb1ce9069e0b2823b240e12d411482271c96423c830837501a2252449688bb06a6069a196c165045208ec00f82c10ca20c8418d8155069e0dbc1b182e1240e12d419681a712e62244483884b12610cb64e088d31355069e00f867d0d2505964498165034e08ec3a88376834f0cb40d3822507320fc474188d8834f08a4113823b1c960cb447088f7073223641f888b10ca601e40d343f1aaca0e661b78222865b224c11d81650ea20cb41bbd4f524a20b1c05482170ea2176c00f82c1004e089400a84cd0212460ca6582930db221f49298159048233a2196c377065a23a411d81650ea208a41138e4b003e0b04a7a80a90732240cae08907122623440bf874b094632bc2c385f0873353d40b282170476089414b81092a423f3a1bbc32d02ca23a411d87510452089c725822506ee0a5ca8294f486ef240c1ce8906865b53d412f816504761d4411282c72a0a0a12163c60b0c26196a0b2c8f5003e05944b98977110219f4259890712c6226425f93d506de194411141658452089c11d8e4b02ca245c163839d0f190b1e11482270476392c0b289170e9a22042e982c7082a007c1e8822511c223dc1f8837506ee19f41739021109e0cb4a0442c787320b1c4a0897306be122a1ccc2c711ea24c444b84b3120d0b1e16380d111bd0b1e11482270476392c0b2839d0731059606888a102ca237c47a8931003e2514173890b126905964508229044e))) (q (q (ReplayFast.packedGroup 6 0x1ec2369c10d020a07e232fc6d30e7d09ae3088fdd1cda09ac7e246118c22197c13b82751d010ec618f83b1061d267e4858e7488cb2ce4704426981461192131c99f04d2098a72ccfdf27ae428272bc14b1c9f05440154e4da24610b488d42f9a8160be20acc0452ac60562219c43d086643ca4a7c1c3129d24f649e8f229c9744fc0798f549c8f00740e781d1008a2452722c1eb014e22d2721c58b0b4a2bb2708c5a31c2113f627e8fbc9c5f063cae7446b88d63d82714c321268a0c3a600cb7f06aa300266eccdd156138962268ea09c4329f45bd835316b92d665ba835316b1387e5d38a810aaa2ec2236c47b08da11dc7a84a5d870e297263fc12902b126fe4ae89be929708dc91d4595833631fc63a8595164d066e0cd894a9c272ea42cc8aee850f0a1c9b94c1da6563072708c5af15dd100e8a8922b0866100a705d567221a11e47a348659e5642b48648f89211a21948624e09a16e10b485642639fce40ac1319096967310f421990a8912329645408a71112229ea3b3c0330ecd16262c48b389be704a409885329bdb37b480784391ced37b622584331ce537aea0090069bd346d483c89709bc33c8c6ecc64d25bd0d360b786d7069929ae1af8a6a99bf3f7c66f90a09b671ac418d4da5871a1ab26cfc99508f211ac7944d93889242ca6adc1071ab535de0bb81791ca135ce9b18a7c8a7f14fc39f4d579aae0a4a6b6cb6b0dda2ec26adc101025222a26accbe91f7d355e321896e9a9f1aac2994d2d8eaa494a692c2d30525341607f8241026133f632095b48a931ce40f9854899ef053c0154ce9888a112c87b4ce388d63d7a66ec55315593076630939f18391b7e2ab8ca0817b48cc36f86cd04b902de05b80bc99a307ac02b4ccf8d920972665c80302b93316355920a996f079c0fa810e996b07dcab6425593120952657c10b020607e263dc0b507b20b5c8c6806518f506fe00c81be995b402c0154ca3939a0d4c4fb4c838aae2e8a5b0c35316c131ee4a7825a9437274c1a98a1a98e728ac4ed8353143906fe00781be8da737b4369861e98db2aac629855518a915362a6855b0aa2317262fc447087644bc89a850f2261304e10389d489d71ad409884eb02e13036098920a980b315c565835318212fa628f85210a36452a5e4cbc91f5639842188fae97932f24223842f1cb12f2672b843b1f452e667ce91170a2a444a368c6d50da2187a59fc18f0b052c964cc85008cdb19b439f4b059c9a113421b8e4495eb19a430f4acf82520c7a53cc70d0e221cfa52ec9af03f12956759844521e1290e45488e9014d28ee51d911f086e446251dc42d088644922b5ce7b147615ac7494a3b885e10c474b4a3392161b7a518c3ed07de079496a4a21803a28660f681e5120e07224e4c353182d271e11a81c303f222d44b741bf8036245a0dbc1bf036e07e24e2d24909a9270e0228322937f05c40fc49bd87b20b4c32189bb921622e23a9c7532b7526e61b08d6a936f04ac01549b59c5e4e6a01bc1a1006e1eaa4d9d525117112b60f381f50229051e26284ac806f00dc3c0876f028d26be0978170935b4f6411549a985ce543a256c4ad1819269e315932291eb08a447a88a9025e07e24d2c0391f95268e365946893430bb41718bce933f3fe484b8261206d09a613482751f9926762ab8ca293370a241f549998df2160a4cbc62f2775265679290ad08de42aa4c9cd510c66574209cc16702711c5e06f80d509ad0216aeb808487530ea426284af140a575c5c943a9975e281c25695d717290cc617f83a906610ace9958717242106461598191258526463198016931f1d44955498b8a7e15cc2ba873f00d6124a4c4c06900ca07e24c3c1b303f12616a058d6b06d2200a4c1c0a103f125fe1b786e291ef0d8447b497d90d237c24bdc7350c920cb42134193832605e40ba8f72832739b40bb8e4e80d7064c035464583261912496c1931259198e0c986628b3b064c2ce4979832633a21e4c19307911ab60c986ac8ffb064c3fe49778326290a4bac19329551aae0c986aa92e3064cac6496f832640424b6c1932b6d25ae0c992ac92cf064c6b6496183264cfa470c19311c104c60c9813091bb064c46e495d832647aa4a7c1932425232e0c988ca9177064c8f648b9832622ea094c19302511cfe0c9873e83f3064c0fc4287869e0a1c98b90008e7707fc1ce95a124511cde7748ed508fa391a395c1930d564fc22a6cab10a9a2ab22f0c5e10e562e742aa8b988e57156caa245e194ee29e42a68a7c8bbf242c37041f7a6be253a0c9c193087a07da2edd3012351064e0fb842d19c6064c2f093ed1c1217842ed84ce89a30e8c8e241f783ee557c0c941f78bbe064c671873b03ee176c4b3829106c622e46bb84d105b6155c2af8be9174608dc60944d18bc2177c0c9877d1bd6176c5678ce30326259c2688d7706c622e2268c5530bbe064c671829114f236941308d4e83d3183c303865a832725ac395873709a2331436e819303d2257466544d1880e10b44b041e983ee176c0f485e109a125ae0fb85db03d2178421c844b19c625840c98e0909a3490c26849678e561cdc370496199c6064c66584451bd5257e321865a92bb10e42198cd08b1b163457646bf8c561afa4adc2e728b125661a98c0492af155c63d4955a4861b724a9cb8d0b1a2e1a4a8ce5b1579) (ReplayFast.packedGroup 6 0xd5c1a88a9a9e0b3c147f084731fc93d2e3a785de9e63242ca5a4e93a1663cc423c90c6995b50e435a4b1788e63d9a2c1c18f0b06029c6564b0996122c5c5318b3112fa2bf256ecfb52679185e30b8f8105da2b7272cd52512f12d865b08c009b4b0e2c66fd3e5061d31b61558f5091c71b344714bf180823eea568c60d0c0a196a2a6c54d17e1255e55d89568bc325142a8ce930abe31d22a6c5030a9a1784176855115a22b5a2a8c551283d2fee5608aa705da29ca5f8d43b18da0bb42f04b59a46a55025aacb3b0ca62bba580cf891fce4324846852111411ad669785eb19b1185e5808b1a86ef1cc435a88ee80070ddc30b800301122d545ac82fb20462ddea9993f896b3270c6be4b5586ee185c001808905722d543178faa96ab022400183770c2e0ae47e846478c8e2dfa54ac5a714c50dde1b680032ac64d341bb8045152a18bca46891705f52a561bb80891b0a2a540014b51873e2daa54ac36d05f6237605a90228ff32fc41d1864785ce2d422edcb770aae29c21bbc3632ac64d341bb8311197e0afc2ed862f0db652346d288ba8bb70ddc18882bf06da000cab195650bb60a9c17d45db86220afc3348363061e181c5998676871f54dc9d2928b0d590dde1b68363000602247c6832086332d6454a8bfb06aa2aaa16ccb4516e22e2c539897d16a9000e001838f008a0b6418d83191afa021c02f848700c6558c9a68089057e32fc1bb862f0cb6183c187838b0da611921bbc2bf197e4fe4a1b89170da60e2c9ee42d9871e01146be8003010e018c04482b90786056416c8319a78a1b8a16cc50301ce0b6418c83771e9617747f1438f80060c8c37182d98c5e3d8432d40038c8e4bdc32382d90112039cab1934d2aca000c317865b0db6523481185db197e0afc9ee896b071a0e3c1908159041e23722edc311062e0ae43da85db1df51dc65ba8ba107462ba2001d34d0112558c16c8771197e559405a902327ba000c107934503122372001c08905b2191c3b891cf01ce05643da8cdf00063d747928f83033e2ba23b8c0e7062e0ae41bb87b50bb5191eaaf86470a060224073934d239e396400190b51fc23c9444080390f5622643b79087134a0c4c6e290aa80074f5c7828feb007610343fc87f50ee2211c00193ab033e3f6c1898f709fab0c4c29a4b33857e19a459946478a0602240738311062e0ae42ed955f1df5176e9eb8f051fd63f547b8803b0bb6360216cc3630112558c6c29215274a0b64307864725160ae418783209eb73d6ca634fd1a7f2499417d4a939526549a7e5cfcb29d53f3e64282ed18853f2e28e85192161348e3398b338cea267a587cb0f16660e7c58b48b39a4622cc29090cc9f8b2f4463b8c3d180625f455c43779e4a3f8482e83771ebb3d748594fc391de127a46fc8df05b53eee01d8f049f5f1bdc9ee4fab85f63ea661c92652a4a19da7c6c2b905b23e327d3c341063d3e8e99988ea97e32c041d18bf105be2eca7c6d3e105f52c0656e82df16013e0656e82e315ed3d86301860d23a53d7e2d38ada9ebb409c1338fe085b34e9c03093a501b20b627a8c2530c3d20a630a88289e9742cc9eb8fe89e93185430391d29e2314d429985b50a01337e8538cde89fb140c27e4f0da16a43042398f329e133c34788900908ea3c22788c47108e63c42786cf0d200a11f48094df586ce47420e4c1e3039126466e789908d330bc434c46ef89521bba00bcdcf002d25f61028df4828709dc0a140f3894603ca4a6c66512f924ae2d2894c91af165c495430791ae0c1a48fd3a1123d2476302891c9e6f1d2c79b43798c2a0de2473cdcf11cd23466e788d0832303740c8494786ce251a6e7d45f1159253e11a894e8ddf0b9c3774dc58cce373a28ac5151b891ff61ec87fc9beb19f46fa41438066050a486c67b12193d1e1789580911f00f44474f378ca655e2743c3a1264d0c2e114830a91c751d44714d9f9c963a1c59749959b3e265485e84731e553cd615c92489ab3145c6ac4be997d2406a6acc51d1ab13bee85a90871fc222847c14b7384c24f5c8224b4396f22d0c5b18efb16e52a4e8d98a929e5b0d8c0924f29988e169c58a4349869251d445a4f2388fe540c2f2446d81e645547b28473227d03ce23680f29df71294a2e4ee99d7609dc7fc499984f2443a10ec585043a2662481d47512053b862c2852713313b7e921829a8f631ec48344e97887243ca3d8d0f30f6240d223dce0b1d2e11ec79f4ed99d0e2cf42d48b2e92b3256455f4c0f86a6303a757d3b513753a6609981f89c2b0d5c1af8e1495bf29641a98ade96b32d6453b4a93954e0d445494e93928a2ae254ac35706a22a52219c43321ee10b48804e8b9d263a2a74bce0b21f530066008ab49c2b0d5c70a8aa496c32d845404e93a9920e8c1ce8b6e9d172bccab98ae29d0f16ac2d78c9c9d0b063446d4e83860a0e4239bc4750e6d3a063a392b69cb723f472d4e7b9d52111485a4c5d9562155c62e4b3594ce155c59a495792ae2afa739ca670aba2cba734c8ab0a8d399e55a8a9d0e8a4e7a730c207154d396e05082b49c97178c9a98e5a9c2b0e745354d0ba78e0c8258ec5a30b4a2c72489d4bb0786244a671ce151a1533762f1855f19b903ce72580f319c52aee2a9855f1575396e9ac855b1a0d382617b92f29bb3357c9f6928e96733764a1747b18586)) (q (ReplayFast.packedGroup 6 0x552c1c98305072e00ac0f581ed00dd30c674594bc984b030c05d89028a932e245b88ae5170e163c74645438c8218fc67e94470a8615240f185730bdd2c865908c3d073a3092448ca5901562242157c2af29cd30ae18d8dc706451c0e3818aa59d2e3ad2140c275050239da535c6312ba90d7e1af8a6b156a0e745524c01888a42525b0cebb02ea3e6a304c35d0c1208ba54dcc0115362d825fdcac1096f275c25b8ab697d33c44a43872a8c9319343244b81889a3b4a5b9d33d22d51846ad6808084d73f9c751827b212d0206040826b0c223992077c0ef29f2425a324d42f084649c4324834a96571a245954b558d9610a2595c0e505b92c3e6bb91ba95f735cc2af8c8295bf4d6492f4a29a906472a360c19700d51aee094946c8bf31b042fc86ba937f0814a8d498982ae33da4aec98924f123768ba94152b21192e03c8e9a8a8b468c8ba85430a8a192ca0a4703888a10b475b466d8c6255da23dc47b1c1643da2c4c8ef093115ee451859f0b1114d66ac8be88a2745249eb901888db30ac623839d165506ce0d98b0f18b20e8460d41b9837210a20d9cb0f07460e7461840f381e611b40d98b5488d728a425b8c3a8857198c6f842cb85962cba134c18f04d10ea633e867b15f507260978320838311e423541b98e0619120d9c47d2ab105660f581c8810b07040dc81f8800702240ac83d903660f4c001946105f6018c08480430e7a021405483a9278a4ea21d4c1c3000e00fc289862d0d1e102413087a91142211c6e493ab1c4d06ce0ac8d3f000651840318da7011204246d881c30e7a039c0d993c52bb636f413383a8836710ac003415980063544044815926ca056465f853500060224083946112ba06cc02f8043027605f403181091afa02a424395db1702098c2198a931c42504c3a4949315be2b8a0acccbf0a6a000c044810728c225740d981590a06017c021813b02fa018c0848d7d2ac602a418b93752b2230e40f486db0db219b48cb8c911bd639344df88dd0a5e14042bd819510662c447458b130e9a524c176855f14bd26fe5b989be91bb396444f453597f6000c04481070a6a4dd446e4dc58972558246ec003278a022408495db008635f446e854c9b27157c2024bfb8006022408495db0a6a000ca308063278a02240848043016a021464890c7086e42da29ac00301120424aed853497032e0464884b9267a54a22a6c68d080914d60448cbf187207a4001946100c6017cac8810712ba558c29a93750a9914d629a8bfb0a6530e60018c39011132fe001946100c6022408484649873518403181090805131e0c7858486eb0dd42634405aa92101454682df156524a6015812f825e3a62312c7550c491016176952e85f324a420282f908e23d0a5fdc5750a0119b631795332aee575a335c66b0cd92e165c584c517112e0617d933d19212ddea918b8a96ab3d4c23a913688bf117c26084bf140d2c5e5c08b8b096e27f256ec28304ea405a522c2a727c128ee1079344937f2fec5c48555170926668a08b1722ad1a163be93c30d0a0cb2463c34f0dc5219645c8a7900391fe63fc8d9321591fe621e86e78886431a2edd3470ced132e4cc8ff8894f04aca8543d78eae1b346fa438f93ae2b042658abe87170f5c36686628007557c0014375958a291477c94ed094e54f217cc9291e7d015e02b90fd085a440a001c0032aca0be4371436d8aba2d6211ecb6305ce2d0202bc437088643ca001c363269a559400195250e9e015c1e28b33197e4f7437b88ba80af558c9a6808907b2245c8119265008a0ae41c783208007000c1b1805700aa558c9a68089047a085ca6887551a7621949d2889f1e060e2c9ee836d0dce1b741ba86cb0bb628ec3fc8616914312ec2528b94913f2b446f8438b8eaa0db478186dd0d960e2a432c36310c908f6001836d069e015c9a68089113e54a425c874d11420afc9ee86691be2231c6978451047a06549cb8617186e169479184091b8a2d62463c0550112100c05a810526a92286a94874d09720e6c1d683c30c2e30dc2d285e5238a20dc424855f1ccd227e1b1808910cb30e406c86771be2180c90a80b505b50e2e18b8f491e22482c7de9540810f1c7495d405780ae021cab2951705f32b443178f4b1be1021e02b88010dc5015e17c8087269a022402b95171a76123c22c86670db21b6c6f8862f124246e41e288c727b908f618b83131b0a32b415f408790ca000c1fe8057269a021c15f8cbf0cd208f436c89791be108f602b9516810f3c347828311062e08f43da8efb114210b4844405780c6021c02282f90926022408681052ac64d34ab28003100219bc1fe8363033a45d4811838b00ae0f14599438b8eaa1b7202bc89f27ba0afc1908cbf07164d141c68057137d227e7b083c32786173c9ab85ca887f198c33b42f9a69a022400189951a7610fc17c8b772bad0be621f808928fe12b49a68003132a1164ab18063033a5574043804505f20f1437a897910650be6aae93bb0c0e0c8c6b782b924ca0be221fc089269a000c4ca8d3b087e575c432d533016910fe9a68003132a34ec044947f095a4c647c3820f29a2018c0ce955d010e01144ca8d3b06c62b7422c8dc50f6a10fc9ee8701237222ec3a78e93208e227c5aa855f14c510fe3da89950cce0c441e28efb1be2411c749843f10c915262a4865e9537) (q (ReplayFast.packedGroup 6 0xdbc40040d78ea2494a037c14b01ce01bc1e983db268e08542e2837106ce0af415c93f5273a46dc0e98f8704aa0a149e094a91ce215ac12586aa80df052c073806f057a0ae465b939d04020b7c10b84cd1c86043c9e080d701aa52a470582591a762c14738856b04960bec14287b3011e08bc3d5876f015a39c43d9824b045e1ea442386c1080a07ec73887b3160a0e6c1a78317075a0c445e4855d03422d642fc889902c60bbc2da86a11d022d0a16fc06f02960dbc15c82bd0d161532125ce710c5a189ca188eda84030f14037c14b04960aec06080bf02161bc49e08201099a0dbcae3842307260beca5e87550bde161c00e84050aba2d642da9285234201bc14282df16850e4e05a92648403092c378814b01820aec05484a3099e49241b7952905f6185c3a682010b4a179441b880b28822d641c994bc8f730b0c64646f1803a348a35bce2718850d7e5838b1514c22ca44be8af884970afc334801d02960dbc48986b70496085c2668e43021e4f04414861701ae0354a5482b5297a2c140cf81a517920c4c4c485eb16b2486c2e68db318be20f2125c14b06de4e7435b854d02960074489824b06be52f235bc01d16651aae3d9822f0f4e1f0417982c30f721f42345c0d92492500a289c1bd1ad50bbe870851308763ab2125d28b054e4b020a5c2ef2a6a092c1778a6502960ae41b888af037a331c64382b9115e06f438995cb0a87157c50b42ef84961b6436d85430d160bbc21545018a021114ad9468b8296092c8e786d90db60ae43e2862f057a22b438287130e1a13647e585ef03ce29e44b5865b0d1623b412f93ff0d3a1ecc1178e7b0d6e1ea22a1c14b05721f1472745019d3e10e485444fb851a257a125ca2b0496393ca88424b82960ae43e2414b8296092c19fc36f14c9092e0a5836f113e052c26c836f0c5e196c4c788012a66134c3aa86d923fe257c1da82e105de25e42f781e5094234e47e5920703d22b4425188ad069e0d8c280854309f6092c6be8a1d12722c22177c007088a32ea0a5c14b1c9a47fc1b782e12a21092e17082d90986102471441bda49223420a5c14b14550386ac480e101ca10920a5ce4d05de084c1258e6707b222b49e0882909a6492498e80e505760a9c19f80170d563474036815d064206f40a5424b84260d8414b8249049622b441484d324920aec37842ef9c9a0dbc1778e67915a348a3e2d24909a50bbe8ff84d324920a9ca8882ef2979092e12583d9115a19d433987510de6289426985b70f8a1a2432f4e65873e2db2727c36f17ae0b82468c8d10c9a180ca0e4e4d89b228aa722c9cf13c6272c94689d499533fac81782651d51130e1708b49173e2e0c5748a0116ea19f426181fd2811263e3a8898f0dea079c4b54c8786de227a50ccc870b3232a20dec2a9143206f25a2c94d1065040e0819354813b4c7415f93dd138a02720dec151115606f24e2d2a919b1027604e84a084af4f044e28256875f0ebc16a430b86160ad2355c0e525ea35da29fc6ab0a7d2c5e1708b17171619f45a2423f847e3c3428490ae9c87085c6134c7b8eaa0d8c9428c7a887f179c21f414b85760b4c0a54e29a15e42d428790b08de30afc37881850552393a1dad31d2046134a183c307076935de9248d2f20992f0e25192f0829707440a5815111d526e64dc940a859705748d18d6a8337066c6bb82ca963b2c7479442df8c2e0e74714954305be2f0a714c2ed0479389e5ea82e71909248ea628caa85df2c4c7458a0905de27aa468d2490c9a2344ab582d48b8f171c491447788ee496c8624477aaa23c9423b8f2a9c2708d40e14e0b852e0da44b74df5816a0b5a588c3af2319271661389c4945728ac5888443166b113476b4b11945645042228ef0838b071442b4a65900222ba499cb350abe154c5324393a50a0d7c31a83930b963f521afc35f0abe2c42378c1851c51037e06f89328d17198c345873e80cb019424f46018e521802280c5c10ea2218ca24852f29e628940f1814f0dea1bc428095b5083e37226f5ce431c253726a5c84d2997f19f433d8b468aef15dc65f41498cfa052211fc23f0a0e147423991589b8f43942398f3c9457112c21e84491db506f60de81b503f115ce8068f0b08e6400a29fd5c30ae614fc6e34a1d93b628ac5268a1d12fa284a6becc77146e13247e249778cea19cc385874f133e242c4bb865a96e3029c4554b17962e2b945b89055171511be89d846f1ead289600e86750de61c5239dc73b1449144e6be85129b8f1aac90748a7914e16b42d58b8c914f2bcc2d48ae49127229c4494db3a2c64524288915e9b4f20cc4348e748b2b33dca8d42cb83360b2c2ca4d9f98aa2cbc1d18c9c96a32ec45a88b7a9127224c8a5850722c135f68a48f6d08e6456a6bbc5950b2216ac59b4593967a164c59b4d079b3e341a6b9c1352aa9356605580f899ef495434a4cdd8e5e1cd439c865e84ff310c13f8b268d833b948a99135087645322c2c6f90b0906e60dc801900361b024c1c3a324bd20467258f1b190d1e9604e89828f3720443cd87a496ab1b245aa4cbf892207e25f9d1890b12038c214495992b2310a548ca9106ae0d545f94a91953a0d445484ca3994627ea656cdb31855320e0528cac902343f44088eb498bb07c47224c59841608044e5458d8b4e163261cccdd18b90ec61d8832280df) (ReplayFast.packedGroup 6 0x226484543df9fc23c943ec90ae84db16d460684c6818b041410b800300fa04243aa84cd1b920afc389882914ba08ec9f084a307ea01fc12f89bd159e0e6c2c3821704be01c407388a910160234062826d02fa173450c813b0ae60f7c211844f09024a0c49b8bcc890331242ab8aa8889f2abc2ab8c5a884731446118bcf28ba31821efc0e703fe06ac3c787910ffe1f1c227847f09022e1401c822b0f46108c94683df0f6115ce3b68573015a3d3a3b6cb85015a3c741218f16815b00e43b680ac8f2b1d1c0ff81ab0f2a1e4438e93cd18652e167eb8fc9048718ec12149bd937a2b3c01549bd811a10b42b986e90f461edc4de84731e323f4c78f49bda0f63f4c82443df87c20f7c4de835317ee2c2c1cc8c16937b2a8c56d839914d11d4e3a387088b1f19d432d863f27150efe1df87528b1b16345778bb1174613a44de458d8b1a169c2c78ba709d22eb22c6caeb15e613a42c64b718c5e26ea5a2c6411bf9249e2da84e9124e17bc397944e80cb35ac032825c967b353c7884b3780c64c92592c443088a2c92599c017291e1362592c42d1dc52c5e6a8806e943316d46f98a18961313a40fb4b078e4e553a36fc6df15ad2c1610b80db099a045a10fc21f100d2c064c9806e95eb18cc03748d18dee234256ec191005527fe4ff84371c492b569798aa29247248c63242438586016412142c795a20b1c3179533113e242c4bc4a978c0a3f0a156c3ad055a0afa322c645085129961768b148aff37145c244f589ea15fa52bcd570535291ea28832294870894036802a948352cca464a3b8a024edca884a2f9bb222ba513cfd91f9a0b0c7f34a1d9d223bd476a42dd82ba0b7459594b694332fa429949eb93d6044a504c61705f61694a9449ff9d4e10e485c49f3895e302a4f5d4ad021d271e46d93f4909706842d9420b9096082a4dbc84b136e080c51749bd8b36169c5d449b79096082c55844ed804213b47344999848e4c72105c20b1825132e77b8a5e850347148c341c183822662135c26b05023ba213ec27d15ba132a13ed0c71fce09f484b49ad8b5e0e624c7c7b92b2120ae3d6882a929f253c12e4977a5620afa49ccaa715820bc44eb492b82be0ce207bc20301ed130e708892b15e507de26181f7164e2cf42cb8b3681eb08249c080f4925716945d8491d97ae005a475c6731375238e3338eaf277511be54b924c8383070423748df98ba121a31cc1790c7102761d3809c898724ac26140a18142369246ec36311c523463a894f28dff373c46f41b18e9206c2157c6ff055d232e0608a3a9167373c48e4897845226da448c22715e913ae0f884ea90f7009c682421d8df2087241ec2251379202e03f8a428fa3225c9db47c58df23b8231bd3d11bd1164e11289c683af0e740eb457b803a24621f7c6370af6164a1f6c3ef287e0fb23dcc1eb03e22dc23cbc03913591b9e0bb81791cb9081e1038c588db71d442db87968da34ccc128873512051b0611a81c311951abe2c58ad48c4f1c9c66e4601914e341a2f4c6d1049d0c3e187819104b914fe294853e898752c450c44b7a9fa27ac513839d13e511ae724805b1dd90dd656d8a6907462aca16cc46b1889095e43d84b6840318cc0dcc4130b8d061e224844b1d9d03160c380a68097290462382f11911005e1b78017113e0f14037836f002e227c36c86db06c6189c319804b04ae354440380110401012e0378d510c4e0c843858017018a0dbc15f804b2a6622ec0f381f503e64f246bd8db107ca4624aee837480970d8c037804b24461b0426c4017818a052c1b1836f0c4e22b40378633069e02d46918cc3278220a400b91a10d5e0e6c1d6831107860a1416c81b91166130c298880709b2004c3aa85ef2b3e078459242d9960247941f281e523122c5c4ff8b950956281a0dcc285275218cc25182d9081e13643aa85e90b6a567c0dc86e70c0205d44488e448d5f22b4691806f0c6619dc33487b88c033a8421b8ea6818b01bc31988ad06de0d8c17080170ce6242c31380c504af0f1431986011b4e0b5c20787c50a6103160378633115a0dbc1b182e112ee005a04cc2f12a55005e33b93c110522474357801680970d8c1b788ad00de18cc02582bd0572344cad7825680970d8c1b788ad00de1f4440580b5250a095c691809925620aec0258cc32782031429883211bea2374939879c90170f644b38b452a660ed23e8c3d9115a01bc3e880b504ae026495882bb0096031492493e68fa30dbc36c89672a6625e212bc14b06c60dbc03786331a4619dc9e088290cd2247400b8c7b03ca095a3e2c2a71a151ee66a882be8de3432438390c48dcf39447c7843b1f091b061e285c10ea20c8415f853104020ab49e346b99412295c5d946ab85e22c52350c24911d51a2e475825c8c4f33b4037456b802650a22a6c4bb094a12f452344238f6e1ebc11090750836407a1c9c0df093d0dc602c87b886db320c15f433fa15a17747f342ef80c6124a16fccc70aba427212ac6a504971ae411642019f5e1c520e9c6e7215901be037814b86de000a04ec8ad1966246a037c06f0a02074ca88806f80de0cfc515806f829601bc04e82bd196e0f144b3409d80de321c0a5806f0c5e13ec04e82bb27c2042c9a3836f080a1a34431836c813b01bc0e986d90db6052c31784fb196e0dbca9989791176372437b809c83a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4242518003051e01f41488651028e066c560818b27aa161c55d86cb271605c49ac419b8abe051a0c5c6790cfa408c5434147828e000c1478291285e03fc0628956828f03fc0a3800326d603144ac41718786391a07fc0230006196432b80c50522133c07f848f2776199c0cd8eae81ff062c001828f018a008c267931d021a041408484a30cb24dac03e807f0522097c32880e701fe071c11d94e91be220a446f8239057e17440ce839b0f72198c2a386d30e8204c40be8915070e23f40c78197186e05c40fb84ff011a0c7c1fe8f090a0604ec0eb837b015a3cec7aa8f6f0d4a186a0ebcaff03561e4c43989230f2a30720e3c0ff0006196432b82910902066e32c844e81ff000c32c844f038e031401184cf0e7a08e42e88105031604240f780a70006001c0f9880b25da03fc27a85c90336338a07fc0230212000c03e959701fe57720e3c0c50046133c39e82390ba2001c0f7818b020a0424001807d00fe08ec40582bf25da0f0c39985830b9e07dc671418b8006196432b8291044e062c448866910521cf4757418b80060a44272800300fe01f414786570cb2008c06284cf044e075c0e3417187e6172c0c79298828f008c08480030cb2195c148814702e2062c11388910d8e20a427288b88317001c67c8d7b08e637520b8c14700460424001807d0522097c0b881c3000e33e46a28d8d1b360b0c239857d1baa01645a28dd282e3062c11f8147004605c4082810900061964062807f052253a49dd823b04720be415f85d10f720214596423f82e2000c32c8735033a4eec11c418b828e008c0b880030522195c32c810903161cd40ce82391276238a0c5c865091e0afc38982f8828f008c0a38119033a17440c5817100060a3c98e82910212128c9b580c500fa01fc12f80e7276a1b843a7823f0d6e0afc11d839b0f721b4c48a818f0b9607dc140826c847f3f747909059239e4c4a0a3c18b0046000c14782910212097c07381468317000c148828f0cae196403f807d02e2062c27281c7844e08e40528671243a2714697802b12161bec18684f88317062c11380230006195c32c807d0926067411f8007038d08fe00180c504be25142ee418b844e008c00182910cae196403e8d451fe6062c24981d7833a071e45c81af905222420c5c00305224fea0b8c023018a133a0a3c171028e41ac2169068828f051c2fb862d1e7e40d48799095011e090a0b8cff5085a3fca0a3d3131e423cfc78a8f41008218ec1b840958c5618b487f4023812a000c1488023047d02560018291051e0314011809528fe121c9b5865103164f840b8849702e2051c0d7897317fa2f2c5588c4d057e0eb41e288c10cfe034c2ec8c1f18ca30dc58c817f0e86352c42c8690835f05c40a382bf073606bc4678a8b11824a3461b81d6835f0d4c1028c0b177619ec4d44171828e05c40d782bf0abe0e6c1068423075a0f1446081d7251a071c54741d7875226a452d41c7a51a02bc3768a82835f0f7c2af82bf07360eb41e288c1153a297c4848ab482e3504415f83c3075a0f140b889c915b505c60b8855f153105c61a98a8d15462b1c53480d303ad051e562940706a6051c562835302e1062e0018095095a196432b822711221b1c4d9882882e327cca894095812a008c9f680030cb2195c062828f052205c405c81ae82e332440c58465000601fc1f98101020e32449da86bb0a5204a403e88e1038e05c400e831b12362cfc3ce41718006041c080812900fa0c541a3817112ea10cc6ad41c78a521b2c9ad938b11b607dc827801e831704040838003276a1aec281825f038e268c08081070d76140c001807d0252062c11488da838f473c8648fe7215a209c861418b820e0404094800300fa238412f834702e225d46ad801f144e062c82941af820e0404054824111ea0c7a0c5c62b045a1ea442386bd27561a8c873409582024812011c00305224ed4011402786a60d7a011c00305224dac1478657098e009c1bb834700fe01f408380950056186432c80c50ca213941f995d7065a17440ce86e10e82008c3e885792391008e00e861d0c32151c0f581af038e062c01141af803a0e6c30e8619015235bc011813b0b02161c27b81af0f22476c4268837096a007c97785e507be10044e044f79162157c4794377845222a404ac4e50129009e00180db00fa131c0838021015221ec03f8659004e0ddcaeb92dd0ba10dde39a890106ed131e001829109ca000c26380272bae17442b984f725b915ce196866707f5131e00182910cae196422788a9102612b433b848189ca23aa227c01d086718648e94423803a0e6c00f867d13510f7e4b9855f117d0d7e84a85dd1fb909b67fd85dd21f508fe9f68432818b000c1488659018a089c334890b271103160018291276a000c03e829107ea576c08284cd278a0a3c9f081090cb21d546e482bf0e2619dc332838b00fe4fb49dd823b131e031411f88290736161c25182170ca209b4369808502fa23f42e6835f143204ec1ef879518123224561897d17b10f7e55383c98aae30fa11fc4a3042e07ac0f98171079204c46f98fbd1f8903160018291276a000caed81090eaa19642668dc9057e1c4c33b838b0cca1974a74882904764eec14793ed278a0414148821700fa01fc3288a5d04da1cac0628f0d047e0f7c5f8842308e610b479344239fca) (ReplayFast.packedGroup 6 0x4366f8867715ea1b8a045d5250cea0ae433482270c0e186c011807d275a052c267858f046a070c045810d04722334200410d820a043403e807f095a0c6a045c23503860414086807d00fe19a411387270e1e04d425080a51a5e38bc4548131011504d611a81c3021a01fc113815d0c3a14a43d285471cb604d448b461d844e22ac0b782a91ad5186e11386690576181c65b95a506de0a4c3218b708c331d3c48594788c0f19d415d8669044e000c65b874f133e26ec485896b0c8225e437a8dc91a5e08e22e4caf50ced1676aaf858f80de0e1a2c5d249053a339227fc8ef06591176019803d1cb90e161c2874b0e8e32221c2cc450e86311a177c31f070a4f1a029c05305de3eb2122c48d26fd06be6bc919d09e9014e12280531cc6112c0d78fb888af471c22e441b808e4b4a122c2452abe398a193c25f00050bbe17784451cc50bbeaaf8fad00a6110c7e04245889a3f02029d3c51f5a014c21e8fb880a7014c9e28fac80a7008c27d825f051e0a447bc8f911ef63e8434787a30f5e15ac9d982ef1f62016431d841b048a1e841608325064e3df4029838519bd0bbe27d8f791f220a3c7bd868f0f46203401188ad1a6e018c177811927da19045f58fb709063c04048847308ae19743178b710ced13ee0118088850312343ae41af8c5e06bc03784fb09fd06be3178d37087211147d88fad0c82490c8c19277001e005427f84e5276e23ac36581af2712144c26c8281260a05bc0fb8b2d1f7d13fe31980711a6e113421c88071f823ec400780150c824edc24988010d9622e44b3829285bb199c2b892eb29f6008427f859d0c0e1c3c9dd41b797d632e402e805f036d019e0ae8b2b00ce0b722c1c9510b461aba2beca111aea2942263c2bd098d15e60118cb8898f14fc054803f807e131a2b9c25f0006221229fc72d0e722552294c0230da6384c1c3451b81b2066a27cc4f91762165c5c444f98b16254a27bc0e1267913d601c8d80895b08a46bd80a5125111b62d488c486cf16bc462427f8eae0d9c3ef424ba4c621ba01ac24b006a0e7400b8aa6806b2a7c00bc0170abe09fa00bc03508da12b4037801711aa49da256c03508da0e6c1fe444f8cea19cc7a5424b94c2113c01a846d049627bc46a827f07ef157c530424b8496039c01a846d0736007433a867316663d2a125d54d073600d423683f722da2c5417884c906de0c8c00e86750ce63cc420983fb0d3a092a1fbcb15006a11b4256834f06a20fda256cb152a9a194c264881505e233da144c079040a1d2c329828903dd125e4319538889f157459043f7aa7e0fda01ac035161a2c5201ac3a30069019699e806488470a1c3218080871b0a341c6436d82de144a0d1c51b03460012130c62b006609ec117405384c243bc029844921d109861b682611d610db62278053087a43a2130c05321d2098422090da84c34f1475884f500a7424424b903300a6098416182bb20c9098624b903309ee12b47f8836d21b61a3c3d187af04c2106c8718423100113de2568ff1092e40cc1b690db0d1e1e8c3d787b700a6098415d90650586106c11090e302324392256cff1092e40cc1b690db0d1e1e8c3d7805304c243bc2238eb102960aec14a906500aa0b0c20d90e286db3544029cf3d00a612b479e84971b8e11f487684f70cce37c4389836c895b3cf427c84ad00a7436c67684972066557c75880531fe23e4c0ba8142895b125c8198ff10d1e11143d58443085a3ac43b790ef21c6046425644f9892e40cc7f882611b96039c0768eb12abe436c2ee8517085a147c28390ed21c63e4c87582ef09b2179c29f44c780de0c6a24bc4c71d62557c86d849709ef110c87744c7892e11348774497a1223fc424b8f3d007212d47588277098e1eac11544c7896a3ac4263843921c5131e3b784b51d62131c27ac44b21d1131e0368643098e436c214864d2122125c79e84b51d6203b47f88dcb1ae24ff424a90e5134a11d44a690ed0d962614ad8873f160e2642263d091092e3cf425a8eb101da3fc413b86e90f561dbc256844121d210c4871806d168912b679e8ff121ca371c4d24497898e125c25690e309ea0a34a058c6b28360adc8c644f5895a438c03686430852125c40182b70a2512b621884ac892f125c19044c79d6212d61478002892f125c256d24321b5125e2228eb11b0a0c6a240c5711a5d113e9e290da8867467c00244018cbe1912057c6ed074202ba1e3c2f11bf220521a5cc2521ea0d2a0acc547003a24c40ac4201803a244a041c9c3010506e610081b900de19cc33a83c7003a3cc2140c20f004627aa0dcc2010802030c0dc82808403080493b41b9837210041e3804505220c8a211c06f052510061e3918300de0ff63398675003a3d2a125cfe72192473c12543df9116157443f41b9837201bc2c741b9a446490c31881b88403354410043a980ea27f21c6c63112bd0e1e14a800286ef00e49ed932c850f097c001828686e330ac18d8305071a234a186c5032416224a140c151009d09b6147931c84870cdc11a931c847f1b3498441ef85da0d5c1f541d78cf612a4a0441c78006044a0cdc003022d062e23485792bb905c63ba92ca8047000c03f8659100e008a07fc2e72a1a1002062c2e708024954930402381fe000c9b580c50046051e0a38c43040a2afa0a3c20d1cc1008e07f8023021a)) (q (ReplayFast.packedGroup 6 0x49221eacc43188e0f2660c80af16290efe06a924884970eb412543378b4e134217dc337017a4d2c00382fb058e147c05c80bf077e132c17d8023017a0364a5d83d5070a149469684eb098e146429f83bf05f6008c05e80d9297634b426383d5099614941d1851f24ca0f2415b8fff04ee3b3229fc689192114660ff83a3017a373c8bc91c5106a210454987d70fde22d428c45259a5a0bec01180bd01b252ec1ea8aa703f6147c05483bf09960e14263852510ea3062292c007017a4a2c39a87290855147e1df84cb05f6008c05e80d929760f541c282fd1c864e749fa84a3028e13ac26385e5106a21043eb87ef0a32147c94587312a59147e0578c188a330e8c1f3834f1526049444482f725e65662265c4cb188d131e27583d5098e169c26543d587aa2b92275cfcf1711132e64482ed1719131e58e8c4288671b2c99843bf877e02f41ecd52505c90efe44382fb017a0efc3439530877f001c50588bb10d20efa1eaca6516510f265c68003017a0364a5d8ae51712169c5c5874324ca4a2414e879f16c90bee05a82fb066f2f5c44342fb817a0b9606a9264817b2f5c05e41c9800e00742768101020e0722162c369167102f600382fb058a258c55380bd05ca0ebc21586cb07910b9616282e5154d02f61628aa7017a0b963aa855f0d6d02f617d857d06de0a6c03e80bd05290b161ea82e7058a15f41b88b28858b0f541738ac107aa0b9450883d507b20e8c0ff82fb05ce0dbc26394250fd21fb43f287cd0fae10cc603815f066e30a41d6830b1b9a0b1415d9066858b0f4414e82c5092e32040ef433787a205fc95e82c3058a0cdc39081de88670dbc366849f086630a2263c3d505ce0bec1a98c070d9a157ca3786b6893f0dbc1d6918a88671f5c0bf92bd25e61bb416282f72616200c2eb8c7c87b30f5417382fb131a0f6464443d585f62a1c1ea855f17a90f663a783ae87ab2a1c2ab8bd307a71b2ca3743af800e0dbca9286730cea23ac32b8a328723067c2198880869b147428f8052850b097c001828483db07b42488584862f0c5c21c842d1d890c5e88c84451d8d0c4e0f486ff05c107260e488a885fb008c08942678cce2c148c2875d280507d6153918d05aa092439889691d0a0e5a0f3d39f073221ac09d87d71c120c7a0e1c59b0dd61f9c4248752821b23b49fc40f1854e0e440f6824a816709241d7403fa5be51544dc834c807705cc0d08004800f00fc01d80f1000e070c11a955f16660a4a023c10d29de132a01fc0b32abe001a01dc0f1007e07d40f3873904ce00ec08b807d022a008c0238c911c4610dc703948b0efa087e27588da808f001c023873d03ea1ce424f91892336182c10f84eb1235099e39686a8807700ec1e983d90483150c66340f187a60f6401d82e1000602ce003853f196d00fe93b80068077370469f803b1a3e18ac290803f1b7a02cc4d387a927d2211c6da93c927563662059c007278a221201fcd3f0076347c315803d0386099c11887a927d2211c6da8d272792366201dcdc11a7e131c679803b1b360c4c6cc80070d4a336c28c93d31b7100ee1a793b4800f17d400383d507b203c401d803f098e343c23980b31c3100fe01f84c70d7600ec078800707aa1ce41ec82bf00de336417e403f81e200fa059ccd9057d00ee0788241007602cc6ca84c71a1e0f641ea8cd91c32378c1e985731ac64f3c1bb8199006902ce26386bb07b20f4c2be403b848203c46c483d907aa33646d58007098e33cc01d8091062e0664059876f0f56001c2b986e4862f36741ea83d30069090614e80f1098e0afa078c525062e03c436983d907a6090405486bb0af91b4e18b852500de090405486bb000e1ce436982fd85fa4e2426c46d38cce18bc8e940f1862e149407886d3048103c618b8d1f000e34fc07893d68dcb1ba469f46d3800e11f42398db91b561c4c4cb43178e5a1ce418b86e08d77008c65b45258a4a0c5c9e845258386001c6de8d630d1e1e8c3db8d350d7638dc29282b91b2a023c16182a10bfe336a35dc4c71a1d1abe3218a2880ef01dc03c89d681330bac04c40f18a3e001a017c02f01e111764508b76806311747ba80311ced0b4633e82d08ce30d8c243465f8cbe3e3c7b8955f1ca200cc02992232b62140c7008f8a8cbf557c2268e50813f027c06f84668cbb09ec9dc46458efe1ea44294625a7d2214a30ec0010ecd146e3b38009136913b62638d5a8517146c92040d181a20a2a0f7c20503dd13ae00984ec8417131c470418d831a3a0a099c9b70bc6082a050c133014106ee0dd84c7130d07ce0f984ea861f0064187461b91de2fca303c5870e6d02de10780b68b1f0f6c70a452981aa3ea212ac62b04a912b61138c6c892f065438094e68803085c2da958686e303041e1830b81aa0afa045c3c30182022c15f428b8d9a23da09ac29b00fa0a543aa86e50c4a333a086c1fb03fa07fc4ea40d58cd2043433480d501160aec65b813529a2089c33a87511b92242c72c40d58116085c15c800300fe557c03780d5240e125a06ac0232abe163c037808b05720aec10b8669278220a406a81050046000c03e807f0516514c1b8428b846a070c03e82271cb609740fc834106350356001807d00fe085c92891fb022a51fc393825d01aa0c2c145408b8116100458080230dc5100604581358576044a045c6690116) (ReplayFast.packedGroup 6 0x571a09ac6cb0096284c25e8a8900ea03f45e382030f121de40ab81db03ba15b40bd84db02760ef40ac40fd8096284c544820301fa0f8c3f687e70ef22124ae4875500ea067c07c8bd101562bf4903924f026a2f9a0cfc04b142612f45e8413597c2235c5f240fd84221fb43bc87e90f0e0f6c0258a131512080c5f286a917c604d403a84c901fa0f1c0ee80a902f604ec0cf8afd04264d12108ca89137e2f920e4c6c9123104d65e38bc12aa60e7c9038be6809702f40e48be304220f6c02580bd16b204d4544835717ca26fc3f5884d0eaa50d479b8bda83931aa405ec3d9017906ce1768288831f161c06b40bd81b2012c00194bb026a084400f818f017a031c176855f159a298c25481ad898a260a063c55f159502f606383db19362b246cf82ed06ae31d42e78d07214a0eb405e418f87b6063c00180d9042e52ec1cd81b325724b1c0e4418f800647bc25180d9297603548c6818f0cf22cc453182ed11fd063e06c8003042e390c05f80b90152463416a8729051a494c2c381ad116a09440c781f8835b07fc1ed83190ffa05f40d691db0fce533c4338c9e851b03648c687290006085ca5d81c98b9a17ba09ac04b04222d245cf8a7701b21d2c102800329762ba409a81c9173a2c147218b83171e02a41468ba10b5e4a0c43a8b9b1b1e2da2146c00301b252ec72192b1026a2c141e283ff0c9a0c5a0e4cb8301b2000ca5d813515d229dc1028b9f0e960f6c25f85a52b7220dc42088490fde0f9c18c83d91742235c0578b9b126a2da209acae907b61dc41ce830716d1031e1068205159102de2ab8c92810702dc9bb404b826a08441ed804b0736031c1b881b306160ffc05c80bf2a72072414695a4809704d41ec81350096020c56581298abe326a041c211026a012c1b7837101060d84094842b234e1394932829d0abe298c7898aa089532a54566442b981e2b22094c37107b630dc0418129017a1782094c3711a0d02f63a594cf0fda1f9c8e1884919922cbc64e8dd71859012e06c821706de012c05e812f02520c7a09ac42b0d522f8c1b781348857007c3548be308560ebe3a883ae88571aa45f18a8904222f9c254835317721b343aa842a89532f940118b0517b619ec32882110e960dc45e88afd0952216ca1246a98abe2a222bac74326f1084600f89f5178e2aac108855f18a9084655582170eaa561ca1a855718a61b2c35480d92806084405f80b9115639a49b681f90aea19341ff85cc8d53008c0a5908286c3036412383610282408c16a80231a490e060bf838085bb056c0fc4007800e0b72350c00728951a0e0038c7e836f001c0db466b800e2dc2331c00716790b1e00382c68c8f001c52b45f5800e23aa21fc007087d15de00385768b0b001c4ae442b800e10aa2bec007198904be003812e810b001c04240b7800e02da2b9c0070cd5150e00388648a53001c53c4525800e32ba28fc0071315146600389ba80d7001c03544c7800e24b2227c0070cc50fbe003897887db001c35643d5800e25c21e7c00712dd0f360038f86870b001c735437d800e25aa098c00702610cae00388ba85f7001c45c4129800e04a216cc0070e7d07e600381f8858b4cc4274955a8487157c54241f58abe29c20dfc807115d06461f79321114632642d38c9482af080c95a413f9ed60b1209ec01302ae35ba07bc9a10c8d03ae5159577115d032e00880210995003617d836f001903260118294818f03646e781f4817b0aa46e788a9184e349405f84ca8097012c9324083a516012e9fb8528801b003405e80d509ca4992006c00d05f602f4a3283b707da28c415582490a320edc041400d817a003428f83c300961a0c15581bf002d012e05e82fb001a147c1e18dcf00960a5412480170552395c669404b837237c200bcbeb057d003605e800d075a0a9c0c882bf25260c8a006c00d12720bec2af8a3d0aae0f4c51c400d9272005c62280c700960d4c00640c785f602f46e780c6802f0bec05e8dcf002e031e0a08247060622cc1fd40178a4a0bc460c817f079a24e402382fb017a012c0af8017019213241ea87550dc6250c0b28659187e239c2eb80c703bd012e5fc82f1180d005e292817f079a24e400b87dd001a02f41a98c45098e03241c2804b0dda4af4979829d06564924422867b1875032605e8dcf089d003600689390aae31f42af86cb27123212006c93905e22fe403a82f1001a0bec14d893905e202f432c84c90abe3aec62184d302ca0394473400d9272057c1e789650a4a080c17d825f017a150c0bd813b027e04f42b98017183205fc07b829d0552420400680c90fb61f743e6824303bd03260bf8da106f9003607580c9019600347834243817a17643908243187503de0bf8203017a492416c8c3b0bb2033c3af877310d603dc05481a1057e0f141c28dd7009515ce1d682a70322420415f45439272057c1e78525040602f43c287870f961f5c2b9857d054e150c16b457d82be0f3c05e8017183205fc2638765018e4acc16d871b253d131e05e85d90e3e131c61d45738e621a2461d85d9019e1d940be817f2a5a30622a1c0bd24920bec14784d3037a557c21a453f89a603ba292cb290d5627ba28fccd305f60a4c05e82fb1b9e092428f8e57120e4c3228fc683037214666f8829a89d713242578a3489a319e4063958e89971a8448f44c7a37e))) (q (q (ReplayFast.packedGroup 6 0x51404787a30f5217fc2fe87b7108e0a8415182110bf20ba405681e78b5e079a1aec059006e089c0378dd1058637fc00380410bb217546ef835d1bf6353415f8329028a1e8c2ff86a3101a37dc2408def0122116a1aec5d50ba61c1c0d2835d106216c2161c2c30c5e01bc33b83598bae174c3a789430dc2242c00e88ad29ae26c2161c037044e01bc02c86670cd20b0c6e88def1b22024c1ae8808858700dc0068667044e11cc222842d199a0d847024227808233fc16182270cce19a45688d0319e2097c1ac4227808200dc161862f044e01bc1d2864109ca19ac33b43a5808233fc2168d008713189c9ad4359812620243d686e919d50b0e0208358844f089c112801f19e20b0c677435999fe110c688400780de00dc02c80410a3a184c1c4800d19fe140c2eb8dd1000e377c1ee835901560c2c26c85e707ea250c516435980b214746a68059008200dc28e8dd10a0633fc1c480071bbe0f7413a83290f521f4c3f083a506e60d6419283c11bee4f1c18d43c18a120162003c613001a161c210871f0e320e6c15c8d4d1b2200e413a83290f4620340498def08fe001c3e38df710e21a8c384938e8713016428e95cc86bb1eb46a683298c5606be13a932c806f06bc020803700b10a3631593e8806f17542e98cf50d26350401b828d1b7611d423e8dad1b46199caaf8d710c6649dc2098cbd1b52140c690885303421eac417843b0b6236fc3828df0851b0a346d18cf5006e11cc6d6869309a612342168da8806f18ac01c80371b760a346d187c30d261e8c3d5880d0fee11542068dad0a0614440038db6851b18ac31984132b62197c3128db6806f0a346d1863324ee104c2818d21006e214a146c52327ad06be020805901aa039c67a86931b160c2c6a081af1b5a199c1468da30f861eac3fb887d1b761c4c9dd8df11b7e10bc5fa8da8851b199c8c286932abe18cc6b88cc3197a4e746d487110e261c3421d8dbf23060df49118011002a500c22b8458835f17640d7809308e611d44048da31b761eb49e988530cbd010602c82bb051a1a4c6c58d410082042465e8033107e1e8c40680931b5a0a046d48d510862368a020c28d1a82016415e86930576362c6a8804109b2368c6df87c30c5e1e8c40680931b5a34e436d93ba851b0af415d85d70ba60a346a8806f06ba122c244861309661f0c13a87a3101a024c20a86670eba34e492483c1142e0ca41c443c19aa201bc15e91ff0db60b846f894e486bb354403782bd09b2134c8ff9249142a0d463aa8942851b0aec2e9828d02120d44ad2835d057a3544267806f2492226ca94435d851a04241a895a5001a030415e82bb015217642ea81d90e3213346a8806f262e2e4457386350db62d9c9bc8b9686a30a3415e82bb0bb217542e9924300de226c1a8835d1896323c176805117210d762e982bb051a0d4415e84cf0db6014444f4351857a490c037889b02120d42146c2bb0ba6122c244828d0b7e008c31785f104ee00cc11587a3101a024c20a86670eba176c1a8d249160a0144a94428d8912016415e85670576122c05f80c104f212743d187a9101a206c4238093082a199c146897700de54e2146c50309be0fc49e584e30e0e17e2020cd511a82368c020883f0f4620340498dad050210bc6d441198e0253c202cc1191a2a0aec6cb8d690782046468a8dc31aa2380c02c8ce104ee10c43748e0f0f460a0440680931c39046608c8e1d00b233841468e0306a2016467083c10cde123400c8d5f088e38e2146c1191c3a0f046b88e0f00b210e467041198baa0f647018ced24ee014c2818d69051a11d471a95b11c621384447881d1bca201415c835c80b30f9c1e0805906c238e408c8e1d2abe380c6b480410576365c0498dc3105620221f3cd1502323874aaf8e0307b311cc1464361804613644008291033a4e2208cc0590782557c7018119088638e202ccd691c1e557c70185d90bae0d8471c862f1242361c02c863b07f21fec3d6868f1b850d86707955f085e380a1aec0931b2d0d462188e0e85ab09dc117428d801a370a100c25f00060f0c10041a98e9e4924155931d107a28ca085cfc706ae0d4454c405184be008c6a8806f052602e405f80d100a20354289870280a303542898643046a354403782bd003a008c31782d509ca49942fa825d277620a40288069051a0d843d487e10fa602a407388af0a02042c081852507ba4e24ac3817d0d86161c191831b185604ec17b837303520d740fd83a486c308b43e1822b0c5600cc76e41a986c206a43d487bb0f8628720d4c7d30fc20d640d4835c86c300cc11587ab0f521da43e987e100f60d640d4c3a512561f3c0d442d580464ffa146c023062d084632a8d6684072c941018439086e3b6a101cb812265067e0358424817b2d6444582c1017904d607e804b17ae427207eca8901fa0d3c09a8bc706a62ee4366819f27162f9a0cfc2030ca22f940258a13026a2f1c54480fd06ae2d241a98bb9033e127c5e08cf71129080e46380fc826b03f41a78a0b0eae03f41a791f717ce0d3c5448afd19822d241aa8bb906622f041fa8be311920edc17b894681fb57245e880fd178e2a245f2949717ce04d42ab8bde826b012c50984bd151201d409a8afd1ab21de4101413581fa2f1c73e85870096284c25e88a517c21bac10187e30269080e42b86950ca2) (ReplayFast.packedGroup 6 0x29ac01c909f0a5a4264315909b045e4ebc1bb40598b6a016202fc077075229ca029c0031d4500de3bd815680132b4c2a98ad8800300041328c86800318c440381a10026104c01b86310002103c4038015034223b46618090800318c420784130002014c4038015034223b400793ad248619b432093b71abe125412f861f11221b2c9248665089e0bec195875504f213649fa93bd0616020c998854704ba02140fb83251eee397c31c8260800318c44038015034223b42078503005a003c9d6841324860024091889f190e330c9c893c104be064c04893b71abe125436592492712136407393f5277a0c2c04193310a8e097404281f7064a017c73c835b0faa1e043b4800100f502460a185388013002404882658c62201c00a81a111da0044921874f0db20cac29482fb07de1bdc37a86411b9235dc9ee40918012068431888070026104c01b4009801218c44038015034223b42079243113e321c66193912782097c9cd87a90fa602440a1d3890d9a04f2048d3ad04be201c00a800f081e136426793f5273a49949de86a10f8a09740fb85cb064a0e0475f40098c62201c00a81a111da103c281800f275a490c04882770246227cab88c8719864e449e0866505260fdc07393f5273a49943e2825d0d9a4e2426786a103ee172c0ba851b136a18ac00481431edd048e3188807002a0684476840f0022490c48c86430c7e0ed4294830b27ba234426c4091824602420d0c631100e0054307861510520d6428c40918c62103c2818807001e4eb420980910342269c3d587a90f02211c16182652ae2321c9c8866505262c3c30e80e707ef136426993890eaa4924366894e8587227c132c7050bf1068612f82651002257c21c9028812318c49d6809104be257c65440918c62490c7998807005a003c04881a08247048c1fb81a18c62103c28182c2824718ac92186311e660fdc403800f007a024609190cb2b6243340d08091087242ea048d2431e6635c46af90c1090611d404843f78c56188412f826512be40ba1f8ce5703950cf627c8b87067a2eb21f3d5d3176216a45ce416782ce271a1ecc2bd27390f06317829a876329fc5408a59080a29cc3b18a7c84af2fec12b8ac70956278a1d2c15d05250d8696f91a30a3e538c49e875b1bc10a061d1891080bf3fec7838ff700be3f7213cc2811f2a09e41d88f9b0c660d8472988072b62003c21c8f9709260e941638641276e0a4c36591a30596150c28982ab1be10e961b08e53089a3e7a140c361088a394a13cc2811dfa3e747b98f7f074a3e7c13c83c11f2a11f428b85dc87830a0477e8f7f074a3e7c7ce800d08ea0f047cc43a59efe0a0477e8f9d07623e6c1b0862f074a464493b800d0022005423a8f990cce34ec6618469091e12442e38a0b0cd61bd4307864306fa1bfc149875114110e961b083a51ca50f061b08e5307623e6c6b8843b1f2d0a066a88f951f3a0ec47cd83611ca63dfc00684711f320a042188f968763112c729836186c2557c7ca84431f3d0d86aaf8f9507623e6c1b0842d1f2d0ec621e8f94874b11147ca4389a7e60fd426b438182ee0d6a144c46f1c41086617b838083df0fdc5938a611652523c1c481ef13de2ca458a874b06ae0814006888d0512086457c8235263a2c7a0f7d48f162a1d2c53081ef0fd6213479b8f6b163d0e265938ae514c2155c1e98b2286ef143c9f1435f80063a9a1aeca6f06a62d4a1a4d52506921a046f843498692133a1acd51524010d2631e834900a30144a984349842e133439487350046309ca3c8a40868715cc2308755099d0cf62d18ba88653010cabe408589d2150404285ca85d3133c828405d80ba1282108c2110fc90b0e0ba89b48083010465c42a3801a0d7a048c09106ee35fc2fb876a85430cf41a1829280c30a5414d8061129d001e003884e8507001c6a54267800e4c2a113c0070f31077e00381de8423001c3af41d9800e21120ddc0071085068e44b8348828b045406d8c908127332c289404180824c9202cc9270e4e016202fc4750019016639282c48083017c02e81ba807314acaea4037aa7e0ec2003c059008200dc00381d90072199c6b89191002234ec2478459002a49dc31993ad0bae174c049838909b216d49dd8e7d0db63cd450a40938cce035413385db24ca4eec30c95288073001c319805900824eb467692770a0600e46738ceb1962340c42987a30f56203440d87810126137c6788d090572149c67d8d0d02ea068a01cc00700b200dc93b850319da18cc9d68039199a34a40a28d548073001c02c803724ee46440068633275a11d401c805b19aa149c66b403981da003423a8ced24ee140c10882270a4e34cc01c8d60844f34c401c8d5c842302442ec85d509be207c40e87830f5a2014049845b0bee084468c8277265908466a988531a920ae469e41d9890a18cc93b84132abe140c3c685f10912051607680398c5609dc0ba851a800f010402c800700de00e424286130c52051420a866703b216fc31783591be1076601c84430c25051623984550fe6351a01cc039058601bc0a284431bb5051601c8227006e0034239847d0586001c02c81451c66386c6b2866706521e8c40d84df1c5a15c4231848d085a38320a2c44300730b0c113806f000e00dc02c81d90e3237fc6e88623050600341ae839b057235346c880390652)) (q (ReplayFast.packedGroup 6 0xbc44f340ef8b5a3a1a056c9f916c60bc45b64077812a4f7403d80ad0c061b54129868700ee193a056d531040502561988ddd093e0b8203dc247052501de4af848717ae07c2017c02d04620114024801127ba0c541db8803074a0b82016c231001e00540088e57008a01240098bd704223774131802d01de01dc07086cb06a2086c26b80e5263a45d414d8659005e239c0fc84f3032d01de024800f008a08c45eb82111bba098c0268702805b003c022823117ae084405680491bba098c00a80111cae011c4c4804d027600b42c3807700f60f14656883280f744145eb84b704ca0ae4878407781c21b2c1a8938b235639cc8d385ad149500b6007804504622f5c10880491bba098c026802d0e0603841a890ff1d86110426c9110805b003c00a801117ae01240228231042237741318989009a00b404a807b06a201dc3cd409581c20d448d5851d149500b60078045046205c40248bd70422377413182c1002a004472b8989009a00b409d8ff3012a08cc3d387c105ea0bcc3a58aa501c20d448d5873b1ce502b60078045046205c40248bd70422377413182c1002a004472b804d005a04ec15f81bd24920c5429f9105154a011c8c0862904661e8c3d587a70f6e1dbc3e080ac82e3097c11740ad85ea111471f8e8f1d56023c27a829f04aa05c405642658a4602f45118a4d13e2293c12f918102e21772131c00f008a08c45eb80150022395c02389890276098c13283e1054a0bac1789413180a0a6c32b8659003a0b0c1a98b0b04fa305a161ca6904fa2b6a152c3e117ae011c63982a510fe272c14d86570cb2007413e89e4854b2f5c023835306ae27dc4f4829b0cae196400e8a1f04fb16b41cc401d878a0072132c23104ca003c00a801113122aac5eb82310aae157c629835118a909965eb85590aba153c55883511559098e5eb82631836157454e4263aa3a0bc450d425b95220d745b14231809a01ba0f8c1f1062508be308931684230b8414d82930c860972105c6cd0cb20bea0f9c6cd075a537c17f8345294a4a2c35791b483a74e2c1e2863f0af506a62758c6f096228fa0d0c06f024d066e08e83f4832729b49518a748323128c0cd80db08b905c63a189ac823b0dac10a8003291e2c5c4f540e9801a27fa031c44f0b910176006800a80a7018c02e403d82ee4ee2005d0c9001654d4193803d001642b40d08f890a420cfc2228ea303a61194011829106520b1c23b403d801642b47f3862b03423e2401e8521212e074c0bb84451d46014c19f89a70c121eac3d484650f02208c42385d12b8a17e429b83a3120a1582029c00b215a111475181d3096a098a005c05301d2002c9e2827c801706847c48fe7007a014c84b81770c561454861831f05ee14846d789a70c124ee43d187ab0f52002c08f811d0f6e1e0442387d3000a17e435e835b02e207fc96585ff0d3e0c943f487ed05de1f340ef905f06720b2415240e983423e24029909702ee3f9c315803d0a4236bc751826b089a146c130865d0c12431c3d587a9023e047410492430f02211c79580050bf203a410892ca80a706847c48fe700a6097c4d387ab0f02064c75181f322ee428c090819083273f9c31581a11f12014c12f89a727d2430c3d48847007a14849e290c7032617e485195b10de1014e0d4908d0622428c02981f383423e247f3852102ea1134863924307223caa0d4cfe703423e24090864503423e248bb8052834333b43fc81a9218606842838505041642b20d0c1a921863f9c0d0909721921a8c31581f30d7a3a8c430804500464f143d690ad0dd2119412f957c8417491c86241a1834243149e9806e8343346ca9a80231a3642b40d490c31fce161c0d0850c83e718ac9d88260835306a42958a6a835354d40119535166e11920d0c04108ed064e11887a9108e4eac0c8c3112119058e3738b6082af074471d81ee828749f421e844921f9049e371870f0e160df43178713003b007427285f482470144089410f8dc6008c38140a5915204040974091856e0c8a042c091010a01a48ca81f103c607ac18f8323068204bc4d783c3075a0f146b793c70d3a1ac41a885cf014a2e642c08190814b09e42e78581014a064401e8ffa814b16040c88ffb02c6445a048c08500d2465432180911f4e096a048c085232a190c048810f0cb20214034919503e2078c12388e70d8e0de4052410f8cb24654042806903e2190c1128091048e239c30a810f135e0cbc0d49570821f1b1c0f18069232a02961f981f28123078c0f58fa7079d023666385571429021601780838c8654c203dc4d916e6509a017c02f1a360a3c8ca8ec3088a43fa03bd3b70e0500be0348127232a0a3c68d8225005e00ac02480830c8601dcac9856f010a1a8c03d4085a1f2111475e407b99b601ea03bd195051e1c0a017cd1b051e01a48ca81f103c600bc105870300730db40ae402f9a3600e4147825f00d246540f881e3021e00bc04180771d6a11cc23c894d1d723aec05283f680ef465412f828f1a36020c01c808d0c8603b42228ff3015a10e40cc90f32942564c2818076805f00bc041ce3f088a3cfa017c08d00f61ecc3158797045606643d594a10ede1fdc281802f081a3ad203dce6d088a3fca03bc1270c5608b43d488470d7a4eac34e86a3219e0d0418a830e80730a3c12f91951d363f740198c010c62) (ReplayFast.packedGroup 6 0x19d42fa40a58152181a043c08728b1027637a85bb0775022e3a294fe80ff29fc03a8a06806f13246c180fd019a00dc9944035801a2b0404e8ac3006a2afc5eb8aa700fe07bc9ac81ac80ff01fc04e8ac317ae2a9c07480a5073e2a7c1538a8701c200d40a38abf158256e48b7808b13ad03a60708bd7154e00d455f800d00fe497a070c0a517ae2a9c01a8abf013a2b0c56080e113ae03a41cf8105153e02a415381a7150d03a601a80e1071e275c04e8abf0b0604040548035157e0274561859f1572161c074410197ae2a9c01a8abf013a2b0c560800d24c21a6454387e50fae3d1c38e80a5053a1d0c94881db07064b4454f40e180fe00345eb8aa7006a2afc04e8ac30b3e2ae408092610fd621342c18ac10d2a19442de8956814b00d45eb8147154e2afc560800d014a042408292610fd621342fd807f156e0384a2c4109806a2f5c0a38aa7157e2b04006890d156e01fc34b80e18cfa0382082c09d158600d455f859f1572161c1cd89ec81d30f0c4f640a5815200d45eb8147154e2afc04e8ac3158200340528ab7158a19ec48692e728b2167c4eb8101157102960548035157e2b049248a87034e03044eb407f806a2afc2628ac080bf02bc0f74035a91e01fc4eb80e903de017c0828a87021208d45538ac1001a029455382091582230c0069269102a0d3c01a829503124fac15783fa82132b04264809d15861d0c3df410580be03a40f7821300fe003456089d70992002c269948f154e027456188c326064c7492482d3153e092414e82a90dda0e7c44a87e50fae4a0434d92b3157a4e8c2dc80a907e1017e03f800d15820274539805f0ca6227c1af40e980fe003456089d70992002c269948f154e03a455c8105021229cc02f865306be488c9174109801a02745618ac1259604240978a87014b0dbc0524109801a027456183a31582132438e9286820b003404e8ac325961fb43bc80710fe22a1c981812f0dda2a7a03fc0e9001a01fc26694d1160a4ac401187f880ff523c55380e9157202745618ac1001a2adc33d84af00160dc40f783a302121f24539865100fe54444a489fe80ff085c03f810525ee1a0c3da41098ca6003425787c9040207ba083c99909a6002a074c109020e275ca478aa7041203a4560809d15861d0c006938503de4b2c1d18eeb156e0494543853b0f921c74097cac1001a4c0c2c58a9e824b523c553809d15864e140f7800d2596042408389d7158222340528a728213523c08380e9270a07bc553809d15860e8c4eb8ac1069e08243a1800d06de29cc02f8653111a56744cd87c909a22a1a083c107099a04245538759023a0e22084c109270a07ba084c10107962b0408384cd156e19ec074809d15861d0c00692cb0f921f94328875508022af437581bb0d861b72083c0e900b9040604e8ac3073e0e8c54f81ef02aa232a074cac1094613244eb819b154e03a49a181ee81d3128c56084c913ae085c04e8ac3001a4b2c1d181c3157a16d42f640e1a4922a1a04ec74f118619d4339809d0bbd029626487eb109a1f948f087ed0ef21d2c33e8877272a0a643f8409d80ee01ba04dc4d9001500d6553800d153e00d444a81b9158502564b682d90d8e35ba03ec8111a0d01ee20c914e80ef01dc00086e30c6601ec403800f081e01dc000955f001a01f459993c11a2e27fa03ec5c101ae2cca03dc0770002255cacf8077099e01ec4ab841f0c66201c00784931ae2136406d8015081e466c000955f094600343718757069e0dbc172940b00fa0f649bb82850f8a152203ec07709b218cc403800f00f6124c000872705ca557c20986e306de502c1a787570e9e1c944ab8d71081e466c251807d2b62151c0ac8cd080fb00340e882c502ae15240fb827280f701dc000955f01d101de4c9800d001618cc8f281a9081e4a84a748cc31281010e0018077069e008c111807b008602e4276407b869e008c111810700fa040409788da808701dc15e831c8057010c04d809d0046040403e8109020e025c1118295005613b403d8d2f232602541c2816909ed01ee049807b117a463203dc07b0c1a18542c98a9704d101ee01584671c5e575c09c826e80ef000c03b809d02122c0403d4097820e08a40524095856e1ad203dc1070046026c11180a509da0c7a00bc2bd002d01de65c8003008601f4084807b0d0a25ec03b84112336182c10f40778212008c03b87f90212008c006806f221643f203dcd510212008c2014077800632e43288d510212041c0a5807d086a0a54342864d065a463c04b94a680934eec079404589ae011200ec231003901168b5800a805f332c1a3401d805e18bc02280770526190c00e862f005a01140268049001e4e4415f8a3b0a020c540de898480ef0044017802d008a013402482c7113e54cc31783c50ce620cc15f895f2a6a1bdc1da82b4805f00b402680452a2100b6118800f002a00444c48045009200b4185831527ea4d940178077017a1574202407785260a6c321812504b900be08993f5024a00bc14d834905c900be06c81130dc656b41a482da805b08c400780150022395c4c48045009204ec016809500ee00bc32480e1037a01ec98e816f083e0a74a3184ad0cea54c498b8bd701df011c05e80ef0d7101de0248045001e004400a8989046200b40268077076e0f7c03d82de81df02b40778ae315e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3201bcaf500de201c00a800f00c62c5c00195b1058e02d41728d2327824eec12c803708524fd4aee403794a608e401b8afa80c7085cac3806f24ee170404b875500c5025e57a806f100e003c08e8003162e390c93b85c12782096408884270b6a0b1c03b8587069e1b0c393925109460c2c142839b075a01fc65f8b4313fe03a43a5823d168e1c8c5a5403799220ba2013c09906de00d403b80f3187a025c51b8c770992026412f800d006e041c0138c02806f03cc61e8097146e31dc3a58036812f025c1b78098812f043c63b80ff095e31a406d84a301e630f401a8205009619f42a882170132003493487e523c24a9c0648115160a104411a84b50172100c1668097053a024a064c0c9160903fe0258551001a002c2668c69021e034c07f410f81e630f40878c7906e20e8c0f7410f813215444c083ae81ff1544006800b099a31a40798c3d006a08140258c7724d203fc3f68651102e495c8418c7081e70264079942d18e903ee3298882813302642f040f38abe00d204ccb83001a000c01a948f187a026451b8b05009631dc634867d0ca612bc47c4099a91e30f463b8357111a04044368135046a4c74634408d8db637c2029d40b080501262e883a4808313ec14884e5002e13ec148862f004622b402086730ea2177a020c049002e13ec14883f5051e010431793c5004637c49e093bb11664e241a8819d00a6079425084d3011a26540d4800a80a74e240ce83510eaa561c1f284d300a61284456856b264a198c2e6857d03d9012600b80410c5e481c9c894da808315e400b8023042606dcac340178046012415d8041074e005a020c4fb05220124011804119a5012627d86570cb20494148828f0132008c45693c500921d5c2a583d706ca4d9c08787130ad6172c0f093bb1052250c10e8a468093012427d8291051e03cc45981271be103ce011812501f60904005404989f6196409282910132008c45693c5009203cc3a786670bbd043e505804881f7008c8f24099804647940068125001501fe53f817d281e062c08780fb00fe026207dc5c30b8203ea04cc003013103ee0a98af0813339f45be809915e2084c9038bb302aa0f0c07d8e651d99026673e810f1d4a0b845be815301320f1476640998332043c50383070131054ea478b7d17660e8c0878a07171602ac0b88bab0b6a054c7a682b91e5e0b8425e924909a63d920b8c10f140e2e2c5be8bb3074606640c0817127321e2c3eb882510ba2e54072868924924a2414e92be82a7043c5c5948f16fa0e8c5038059174a054c0c78b6d1b1e0b84852418f81561d1c0fe937882a7043c5038b8b16fa0e8c1e581fd075a0adc5b6817f127e05c48ed9249172a033c113816114fd053610780c1029a000c9ce94bb0396054c474410f821e27d45be410f87b650345d78755031e0514aed83510dc650d41f9941300020f54087418f80062c145ca8b8b069e29fc0be8755270a52740c78af1125e2eca0c7c755270a52742008af1176621745d5418b81122e2a0bec55d173d051e0a392ca82e3039c1708b7d17161d1c04486ce82df183c0b4c74f078a049c5124157801e006412889028297181430a86670b110186393872f0e6a1b5c1728060825f000c097819b1136085415e89ea825f128c40080d5037a105c0978a7f16fa2d3c102814b099a085c3248b9516be034c9518819050605f4841819e8297503c097c0d5037a105c0ab812f02d2157c5bd412f882e03540de815709462004102816f0abe052c1cd9459025e32fc2668b4c82df105c06a81bd02ae1a340b4c801099a1d5431b414b882e226c0ab82050946502c0a584cd197e231ca04414b8946055c2af8205169a19f4097814b0d9a52d41a28b5082af128c536840514e219f4a8c88572386205c0c984cd006a29f4044820d1991052e2519519038a0b9c33e84a32a3221643f7855f12fa26fc14484cd16ad052641493c10c66330c40384ff288504be33e895a814b049c38a407d9c963b6403e409d815615d2044c075037201d404483e70b0e4e0a044c0750b0e022419e815514922bea044d38500eb029403a84c301122bcc2cb809d15d9022605280750b5e16640448bac814b01d44538ae90b5e2e82044c0750986022404eca590ac6155c0a5408980ea16bc26185630292155c54040758b0e05a404485ab014a37ac5ce86f5013a01d41cd883280eb29f45bd812f140a2ebc22f82f124d61fb43bc80751ab102760448169014a37ac2d5809d173904be37a890f0cea19cc419890b057a000c9ce9485098d02960c785871cfa02242d580a5140202ac25e8b75173e29dc03a83c7069e54fc18c40a58112161c2d58599014a22b437a8833025e055c27781c8814b2e6c50184bd0156280c5d580a5292a2de2052ca7b00ea0f1c1a783532a7e2d6a044c16915de0224574859115da0f1436d408982d22bbc2c3958703c6525457188d513ce572c2518a5911b201d4044855715d60d44ae386cb2b2251f41a78cfd0002131c3798bf515e202941e341698b4a0cea0abc5292a6639d20a5caeb00b22bb20a4cbad00b22e9a0a3d42124dd05163668363271104e626786a10b9d04be2e0852f19da14c2092c02309b1042600786d0820b128c0a240b3801e02ca080c3570365025e04b8002806700cc16a40a38146062a07ec58d0c0103a6173814881c3) (ReplayFast.packedGroup 6 0x1d4631837116760e8c1b78293046a0a6c05b94250fd21f943e687d7010a03a460a936f194203cc61a83ad14a903ce95e829d0a265642074c49f01e63cb201bc0751956318c1b88b3b07462b5c03f8357284a1f943eb803717da01d456b8079002a01d41b88b3b016e02a475983ad186a4af414e9265037a0d243cd403786e201d459d8cab15ae01fc1ab94250fca1f5c3f687e30fd21e1c05b8037194e01e42ab8ca101d2305449a8363100603ce7048c3481d307ec0af817b0aba04ec00b853309b613a4a838ca681af379c0f740d38b4e168c0f740a78e2e029a067c8dd0066013a066c01527f20b92064c075099d031e1a493f8811b0d4c5de40898cae1b8a043c0891d1a29f40468b92801301d44ab800900ea30e4251889d186e24cc2d783a3010e1b7a05ecb0900f902de00a80b580021b8a03ac21700ea02d400a80a901324e743aa80b7017a0e2c32340bd817a37c205ac099042e02d205ec12701ad02de03a82170152309a046c20503ad01d600a8075042e023405ac2c72b0d023603a8287025e3544054820280eb0054054806385260a6c028c64300a101566768004807f097c001801504d5001605b800510020152019c01d112d001605e80b700aa0d3c024807501924924154918f016e01540608ed700160d3c0639007016a00cc3d1881b0a6e450c0028a43023600fc095812d21ae44f435284e70ac638f201fc34f018e01d40649249055202dc0028a430236015480380c104be3e9401f80631369001605b805500ea032492482ab0552463c1a780c1001600b4027803f056e11a40468004819302dc1a7864d018f02dc02a80750526030613693ec80eb01540208bd7001601d405b80bd069e0b841498d6b064a401c13a80b51dae00cc3d487d306b602f40bc8ed6817b005487b405592fe450405b800b00aa2cd205bc403008202da05ac62b228501d60548015022602e403a8ed7016a085c0f192a705360a4c05b8049148643dc0bc8005025a577205bced7087244b205ac075016e520497c83cd002a02d205bc04300464c64a3f83cd080619342ce40b5945e0a6a021c0c1008502c697c91d70c8d01d6aed800b038e0034060900700063b5c13b8075227e27d415e80d50342446c2e584971d1502ae01193bc8153008c04c40738b5e021a02bc47b05f2015c054807309a502a617c8667230a015c23d940300e71234381405785f211ec0398023015201cc23d82f90046133c02b824501ae4f02039c47b05f2010403980a9891a015a039d3b31a75018e1a691430a423e9202dc00b02c6331a025c44b0872440201fced702e63e9201ec05b0a4e3af2013c30d112604b429a4017959604a401f801700fe01cca478c56802f02d4013834f07b6012c598803f149a2b2c60280b10d9a005c24f8d8300c630bc32b839d02fe00f40b48c9e814b19643714027959602dc3658027193e1d3ca3c402786de1c1401383511935009e64f804b1662009c19b404b959604a405b803f2b46315c03983d300fd009e01f8a4d0982009a01fcacb016e2b2c01f83d3025100fe013803f193e02944fa8c57017a02a464d821700fe2b2c102874707d6155c64987e523c2012c3aa95db1ed6322c929894b06c23042054c4b9113902961a780a526ca315a052cacb07b60d5c602807f018e326c565813f016d00fe565934718ae08140dc8b310abe326c3a795db1786494c02584cd1916034c33f802707a20b0456585870b6e325c0c0845328ba15a4617815f02c2304401f8c92806f08141d1803680e729341758357004e029459880731936130444e80c880e702945988a4d00e60d5c1758209240e327c3a383eb0fda1de43f180cf191602ac0ed80cd026a03a425180a901f103a69038c9f04264a5c2f6918f192e161c228926c81570d5c52682eb041202945989207193e1d1c1f587ed0ef201cc05480f4814b009c52680ab014903260dc8c9e8153293406480cf0152322a067c2eb041201cc8ef84ab004d02a61ab82eb04122cc49038c9f0e8e0fac3f48787042602a44d5802701d2325c067839b073e30bc91c8189030a04ec0a880df05ba2392074c3c32591033e10493408193032452640a586ae29341758209019e1ddc3f592cb07c60fac64f839b073a1d0461786f7002a0292067ca4d00e60bac07c84bd004d03260558026816b2f5c62b40b1819a033c09a89991915018e56585570252420c649403d84121bb444a82670fc9005e4d5834f06ae01fc0a0930706060aac1fd4005802e00c401a80b1000a1024205803d1d7609ac7798e5d134e18243d587a907b61e0442395c50bf21c142d783a31dde018c765403d802e00d42228005a1ee450c7d28ed704c209ec31585210f561ea428d8609007a1e04423811f000a17e435387470746283456b4063857a018c00a93c1105208ec15c80990c5e196c00b88ed132e013c05a84d90a724e749fa8049086604e205ac015002e08ec9e0862f0df220a4476865b024647940b1800b198e463426581e5030a13c204cc0150dc5018e00a8cd30b9500de0a395070aca1072004c0090abe267200ac36f123a2bd40378807002a018c58b8037038e133c00080b50472348c6614037806e2bd40378807002a003c93b8063162e047406a834f037a19b4a058b551cea052425182bf07360534142807f0762157c04bcb7b01d2)) (q (ReplayFast.packedGroup 6 0x70200fc00900b9005e0048113001239dc316840701ce005406a929d1d7609ac74a8ecb00160f7411687a70f8234ac1798e890582014414d80528023044c004c015001205bc0e986e28013007c00b83710012009452c855f0021009644f800913ea007c1b880b7015230c400489f5004e2dfc0128011006e013c06680f6809f128c74685a5171900de1a781f31535009e00884a30b4e009c1d1925f001a128c0088027066e0d3c1d19179107621341b8807513ea30dc01287491bce1c7429d8690804f27d400481f50021007e00f83b7002239fc013837100ea0edc61b839b0022128c3768de700bd009e1db83ad0022157c54e401f875a0e6c01280110152128c0138037066e169c1a7925f05ce02bc00f80850526029c54183531769007e25180110736009c01b85a724be0edc057802505ce007c19b834f075a002405b80a91682096c366815702ce3cb4a318301062a236c027810d1f4500de013837100ea0edc61b83ad0736004400484a3006e2b8437680d6806f0e6c012801106e202a4251836f2b4a0a4c32880a7018a157c52d402787360094004801106e202a4251802715e60dbcad282930ca2029c0628b02804f0e6c01280110152128c013834f006e569404282930ca20314053808d151d00de1cd8027075a0edc00880250e9200241b8807509462a6c5b7817f150205dc70f8555234603f41bd40278012004425191c50b4a16845c68009016e0dbc1514025801200441b884a300fe009401383ad010a350c70b8337015e5472013c009002e01fa012c011001201fc9b583710946319c58d80af18420eb400bc0a906160054031400980220dc405484a3004e4d2c004801718ce2acc58d9179107220d43e687d7004a02bc61083ad054e03c49f082f705fe08d41998bfe804b4d2c6e7834f02161b340ab81671e5a222417b92f31841005e01b80090022009c9a5874d06e201d461b80a90946005c2f291c5106a1f5c01240378012009c9a5837100ea2c4ca02928a804b4d2c6e7834f02160d5c366815714d22b6c0b38f2d11120bdc56a4017801200441b880690012009c9a5837100ea161c0128011016e128c01b85550ab6005c297800d017a168c652402580120044013934b0e9a0dc403a8c37016e128c0128587196a363c58983e926b201f43f68555238614bc05e8ca5011631f2012c0731d190026329802700ea133c98e80a32696097c00883710946031c03c8025001207dc03e84e90a89031e0138075099e1a2494580a300224d2c3a68371186e128c0638b1d24961792063c3570b1e2b7a051c65305da01e61b88075004e4d2c61b801109462c749ea867905c9009e013801106e2128c03c80a305da0d5c0638a8f0502296a063c07901460d5c01382ed069e0dc403a89f5186e097c00884a30cfa00d49ac892524be2a6c0f9858e81470dc403a89f5186e009c00884a3018e028c33e80c91cfe24941e440c98146031c03c89f5004e00441b883ad1cfe01d461b8b1d0cfa24941b987490946179442f883504e2478441282d124760b340ed829d10f218d49368c40814701e41a7837113ea097c00884a315ee2f3c0518a84818f01e41a7837113ea009c12f801109460b8c07b84050c2e028e1aa8bb703e602bc5df407986e201d44fa8c370022009c3a484a300f2179441d884d018e0bb405140c79d1a028e0d8824280f3034c12f807900ea30dc251855f156a03ec547407981ee169c30b4073a4be0d5c1ba406986ae3d7c5344027802227d412f80b70152009c6c98500804f128c1b8801113ea009c0f1825f281619c40858072804f01e4143807904be0dc405b8075015207a45688349018e472ca05864324f21614366948300d24e7417f84cf0206028c2bb8d73004e14bc00b40c780f2025e054808080f30d3c4fa801106e2128c039c55f006f29a456d8337156500464fa8075006e03a40088b7b1562194c03c8073069e021e44f86e280e702a400a889f1d810046074803700ea00445d88073019201d456c931d046a0402039c07501d200445d8803715b20dc461b835705da128c07d8bee802303a401b837100ea128c0398aef0746004404b80c701d20dc403a807315de00441d18087075a00548494087818e004403a80e900e60dc45778037094635b45b58ce5053a49240438b88818f03a41b8807500e62bbc00894250fca1f5c3f487cd0fda0e8c1e5801501d201d4a9480d914fa0dc45778c37019e2d740af80f305ee092c6b68b6b02fe077c06392b281e729f419992f3046a29145b540cf81d201d4a94890f06e22bbc05486cd02ae059c4448f2d1ada08645b5401181d201d4039890f016e02a41a782890d9a03cca94815702ce3cb418088db019e00440638fa281e703a403a834f06e201cc577803725961fac42684a30a761a52039c03706e201d461b84a305da03cc1ab8a67006a0e8c03940f385da128c3298594814f092405340e981520dbc14980a700da56941a4865900ea4eec29c40a7810a02a4ad2834906de0a4ca4486570cb20dc412e80d911ce1b1c053801306120c7c0a783f31eb5029e05b80a90996236c00e804e810b02a41b782932912569432c80b700ea1b3412680a6806f02dc03a80a9138232ac631803706de0a6c14980852a261b341268659014f059c796824f0602236c9ce80cf05620d0c05340858152) (ReplayFast.packedGroup 6 0xd44024403f807e3b0c75f85231cda4f5c2388eb9132e014201fcec31d7e148c00685e3080e1c140298e3f00ae21f43fa8847105a16cc42581a504f200fc73686bf062a3aaa029c2bd0081014674d829b0059013e2dc8394808b0f14020c01507f900ee21f800c806f0da411f4033875a0172017c59900a100ae00a83c08037006c0594027802a049a00bc01d006d003e07a80e0801b014c00a807500420a4c05380210012026403a8657002a139406a862f1be24eec4149391001a03dc409918f019201b428986cb04fe009c02d400d813218bc03a8657002a139406a93bb00120034053802104be193402a88af1bda00c42038d51100e49dc11580170a061eac3c0802b116e149c235800f009500ae23a8fb31dce00ec88340218082026200fc0090152157c055400f80ea008400f802b002a195c3178041052609740078053037d00ae6b5802a803f005427280cb003e06f406082b9009d007e32b801509ca0354010862f01f2007c4148041115e49dc09e88068043005403a802109ca08fa010c6cd0c5e005432b91ad04fe00840178429285e12d403f8033014e014c02d4021802a139432b80f304fe1b348d6802100c20114648801f015601043734061802a1394317805327761262010c015003a01840d1802100aa014c06940559922007c02a8407115d01fe32682cb10aa014c409402b802a00aa03ac02d0011013e1498249009d017650782af010900b60168bd7017100b600a802d0dc5013e18d8033064500b6051804f005a04ac02e953316210176051804f062a0aa41538033021207a4615404f809e02445eb804f0006490c0de805c809f020c6698bd7008e000c19183c501be0e6c6ee80a3010201fc04a804f053a54cc16b404f97ae02b437682f706fe1f5c3f288f1009e023403a8867028a0332027cbd7015a013c03f40a3863e03a405e831b056e0f0c051802d09ca2c42074c3c5063502f66ee8bd7005a04ec317953312be03a448f800305ae020405e814f053a03ba04ac09505e22b8a07cc0532679001601180f5000901764578023249202e2004c00900b9004e0048012806f23ec01b405b8012016a07bc8fb029503d6004854c808b002402240f391f6082a056c009015903be00480ee81e3002410840eb8012095a023c009008d03a6004831281cf23ec72b409f91f6027a070c0090351037e00486b881b7002409940d991f61ee206bc8fb0bd1035647d80e081a723ec1c940d191f6037a067c009040d03360048ca2819323ec30d40c791f624c2062c00910fd02fe47d890a817b23ec48340b980120b8205bc009213902c600483a68157002466340a98012285a053c00923c9028e0048cb2813b23ec45a409b8012276a04bc00913c5025600489e6811b00244fd408b8012274a042c8fb0c3d01f600489d880f300244f2407580122812039c009139901c600489ce80df00244f0406980122772031c00913a1013600489ca808700244ea40238012134a00fc00909a900464ef8009802a010c0268043003e018c25d801109722b5c01180a90012192c2bf4009815200240344043803e4d9403184bb002212e456b94c1015200241ab80430afe01a676f811280c701dc021404d803e10f40264011802201a40318225042e02a400492510e4e4a9c05c88f7016101a60318217015200241458423042e064400f4063812e085c00f819101520a4a030c0a9264900fe030803f1d890186030840729790186031806100023b12030ce9d00c601842038bc50012005415d84d309b249241a882e100920c5a030ce6f0c5a101c03180091c8201bc75981af0f561fdc030406380c63b1421e8eca80c7018c765806905fa004a034d24300c7061c76540619c823b144568317297a1904a98865909ca3b44070851d27761bf4764405f8786073c0e68ffd0d820d2a02ed1e50135014e00484d880a307fc1d1841c809b02a40048ce91d69010e01180a9001254d2008c0a9002100fe00a8ced064500960128041007d00960128016807f3d9c2218016804b111472440179ea6015477f803f02ea39249e28017004a3d9a01fc0551dfe3da401f8f0f134e0a347b187ab0f02148471581211e721acc08d87a90fa600547a2835b064a35ba012c4371eb1005e00b841a8027128c00991e5254249da009c633232219dc33294e9009a004c8f280150eaa0252011c023077e007c00495db1921008e011830b00a2009400f80090046044c17e800d097612e400a859d2abe100c326959529a2530461b8b3b0286003425c84bb07360f841e283ad1246079c61a4027805a068a012c0250b89008e00f8043001a002402884bb00fe02fc05c8023004e03446b588ae80a3097c001801f001a12e425284bb13ea54a45828bdd189d00969a88729023a0fd410a8009003e06441de810501723244977832d01b6045c01288a8809f02740064037854e0eb40c680b315b900ae0208292803f002400bc01700e2007c089402381560a5a00fc01700e2007c01380090045009e92195a480471114002401f8012005c0388d51003e19d4075401f913e28aa00bc009002e0014aaf80110012005c6a88004802f005c011801e804b04c40154023808600540048023080e100c0118003070e0094185800928fe19340ae955d29a256542218f6708fa01842948b2d22b9009600484070886))) (q (q (ReplayFast.packedGroup 5 0x3b43c08e5d0a163bb2003c04b004d0016006804500f2523c01a8097002e00140088007009a010c1d1802f250602ac00d807c802f00140088007009a166c00b40058052128c00285f30052025c01e806e800b011403c8007009a0014055804325961f9c42487e523c21fb43c987e90f9a0e8c02380970e8601c433e803f0116125c1d689350bd60a7403182f7059e076c0ee80350b5e06ac384813b0e360c8c1a78334807f011403c8007009a0014055804325961f9c42483a3012e0d9c01a4029812e011403c800500e2001c026802900de523c02183a3251900a6002804500f200fc003804d019e00a404583ab0e0206541cb829d22f220d48f0893500c6330404b80710cfa01cc0168237059900a68bc883723b620d43eb85a725e600a417b813b076e0c8201fc007009a010c0558280800b001400bc04500f100160278007009a00d42d78097007e005c03787430582158c3cf829d000a01642da806900ce492403e802300f50016003804d074216bc04b88c510e6203c3a1879f01361024a2b847f011e198411087bd0ec2116c24192770009013e6c7808a807f001c026803501d616bc00dc68901ca025c3a18007009a4924944829d0f3e022a00bc097007a001c0268d8f015e022a003c00d078600d404b804500f20ee43aa9385013600fc2d48007002e1b2c045924f0dda11b4008887310d6006c0c187e30fae136c1c1927f2bba056414e8451018e054406c403f8a9e01a200bc017076600fa00bc007012e01c4055867d002e00d42d4804f002212ec428404f876616e48524017812e01c433e80ab00de036c4928034800f0034021839f01160e6c04b8213006a005c01f8071000e013c9a292c9030a054400880d10dde01f2027c03503124bf404b80c3009e034404f807d0dde0464008404f85760632003c0970a060e6c1cf808b007e01c433e8035042606241e5874312c2056c02880c30176031c04e8069009e018c36280112b561bac37784dd03b2001c03e882109464bfc29e405184260e7c0458961012e19f401a818907364bf41e587432592004437586ef00fa014400c806b02da05ac234806900c6126c36284a3000d01461099345055a039a01fc189266a1cc472a8305054e4b1458880c31441005e05580c5002e0054191401b812e1d0c021803f009a1bac15981d503061074740808b015603141a782a7258a006c06e80e719a500fe1d18181056500f625f803480770054366838b0076035c0f5805e8027005400980b50015009e0138eb52322354493b80771c7e00fc75c8475007a3afa01fcced0c66199c8e98322804f00fc013800d080e1c0c2218ec1113e) (ReplayFast.packedGroup 3 0xc541888021001a2f5c001829b05720fcc27281650eaa0d444b684fd009222bc28080231ade492425380b68007000c022802d0026227ca88400180024f1400a8293000b00b40094001800e01b40ae838d0c86346c9e284e506a2002caee91a325ba00e434580910002029c004802508d6058c002400b9a360e3418f81370d6635bc318838d000e05744a1875706a2257c123801e800f0004003400581da0012003c38d09ca346c18f93c50c62257c003827f006e0a8402d9389014d001e1c684e50c86001c032800e800f4f1468d838d0c62001c191831f12be097c005803102c600146f69243075a08ac01293c70f56)) (q (ReplayFast.packedGroup 2 0x5400383230256002400e84e50995002600a80030012002c01081b9001a00ac10983e50eaa00ec109812b014a022427295870eaa06d401983ec8013001c0048041010d002e00383228013002401082930536190c12e8007064604ac0528019001602c415f400b814200cc66f400980420a849c4800c800f) (q (ReplayFast.packedGroup 1 0x34317831b05720a4c1fa809307e613949c4875512da02fc33380210a0222bc01192490942038c0784005801200140034009800e00044bf40078006) (ReplayFast.packedGroup 0 0x3002a0014010897f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28449 : (runProg 6 (evenMask 217) (s28449,get4 s28449 0) p28449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R Z7245 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4777,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6566 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3978,Z7470,(R Z188 u76 76)⟩,⟨Z987,(R Z4936 u76 76),Z987,Z987⟩,⟨(R Z1950 u54 54),(R (R Z5808 u102 102) u120 120),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z4202,Z7653,Z380⟩,⟨(R u90 Z1264 90),(R Z5099 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2135,Z6067,Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R Z6900 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4594 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R Z5277 u102 102),Z1470,Z1470⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨Z3418,(R Z7084 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R Z7307 u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4838,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5660 u120 120),Z1809,Z1809⟩,⟨Z2541,Z6639,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z4030,(R Z7512 u88 88),(R u65 Z237 65)⟩,⟨(R Z1046 u22 22),(R Z4995 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,(R Z5857 u120 120),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R Z6797 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,Z7697,(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5158 u102 102),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u44 Z2152 44),(R Z6115 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3242 63),(R Z6947 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z689,Z4646,Z689,Z689⟩,⟨Z1510,Z5297,Z1510,Z1510⟩,⟨Z2361,(R Z6362 u88 88),Z2361,Z2361⟩,⟨Z3467,(R Z7117 u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,Z7353,(R u1 Z45 1)⟩,⟨Z939,(R Z4875 u102 102),Z939,Z939⟩,⟨(R u36 Z1831 36),(R Z5720 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2623 113),Z6720,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4080 u76 76),(R (R Z7545 u88 88) u122 122),(R u86 Z287 86)⟩,⟨Z1129,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1129,Z1129⟩,⟨Z2045,Z5990,Z2045,Z2045⟩,⟨(R (R Z2991 u26 26) u60 60),Z6826,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z472,Z4454,Z7751,Z472⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨Z2230,(R (R Z6179 u82 82) u88 88),Z2230,Z2230⟩,⟨Z3264,Z6973,Z3264,Z3264⟩⟩,⟨⟨Z713,(R Z4710 u120 120),Z713,Z713⟩,⟨Z1542,Z5447,Z1542,Z1542⟩,⟨Z2386,(R (R Z6398 u88 88) u122 122),Z2386,Z2386⟩,⟨Z3547,(R Z7171 u122 122),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R Z7408 u88 88),(R u65 Z117 65)⟩,⟨Z971,(R (R Z4912 u76 76) u102 102),Z971,Z971⟩,⟨Z1913,Z5746,Z1913,Z1913⟩,⟨(R u49 Z2719 49),Z6745,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4142,Z7601,(R u79 Z343 79)⟩,⟨Z1188,Z5061,Z1188,Z1188⟩,⟨Z2105,(R Z6027 u122 122),Z2105,Z2105⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),Z6852,(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4512,(R Z7839 u122 122),(R u15 Z519 15)⟩,⟨(R u90 Z1422 90),Z5246,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6219 u82 82),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3326,Z7013,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4747 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1624,Z5489,Z1624,Z1624⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6507,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3602,(R (R Z7205 u82 82) u88 88),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R Z7253 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4783,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1723 36),(R Z5624 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2528 113),Z6576,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3998,(R Z7492 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z995,(R Z4959 u76 76),Z995,Z995⟩,⟨Z2001,(R (R Z5815 u102 102) u120 120),Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6772,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z392,(R Z4220 u102 102),Z7663,Z392⟩,⟨(R u90 Z1271 90),Z5120,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2139 44),Z6079,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3201 u54 54),(R Z6907 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4606 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z5281 u102 102),Z1482,Z1482⟩,⟨Z2349,(R Z6294 u88 88),Z2349,Z2349⟩,⟨Z3437,(R Z7088 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R Z7311 u88 88),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z5677 u102 102) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2549 49),(R Z6651 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z247,(R Z4038 u120 120),(R Z7522 u88 88),Z247⟩,⟨(R u86 Z1052 86),(R Z5004 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2033,Z5865,Z2033,Z2033⟩,⟨(R u49 Z2932 49),(R (R Z6805 u88 88) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4360 u120 120),Z7709,(R u65 Z437 65)⟩,⟨Z1344,(R (R Z5162 u102 102) u120 120),Z1344,Z1344⟩,⟨Z2169,Z6139,Z2169,Z2169⟩,⟨(R u127 Z3250 127),(R Z6951 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,Z4660,Z693,Z693⟩,⟨(R u90 Z1527 90),Z5303,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2365,(R Z6367 u88 88),Z2365,Z2365⟩,⟨Z3493,Z7133,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7362,(R u65 Z66 65)⟩,⟨Z949,Z4883,Z949,Z949⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5726,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2634 113),Z6724,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4096 u76 76),(R (R Z7551 u88 88) u122 122),(R u15 Z302 15)⟩,⟨Z1141,(R Z5038 u76 76),Z1141,Z1141⟩,⟨(R u36 Z2049 36),Z5995,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6831,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4470,Z7763,(R Z485 u26 26)⟩,⟨Z1390,Z5215,Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R Z6191 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3272 63),Z6983,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z718,(R Z4728 u120 120),Z718,Z718⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R Z2396 u102 102),Z6422,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3560,(R Z7178 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7424,(R u65 Z128 65)⟩,⟨Z975,(R (R Z4918 u76 76) u120 120),Z975,Z975⟩,⟨(R Z1922 u102 102),(R Z5789 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6750 u82 82) u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z354,(R Z4156 u102 102),(R Z7617 u122 122),Z354⟩,⟨Z1192,Z5066,Z1192,Z1192⟩,⟨Z2110,(R Z6034 u82 82),Z2110,Z2110⟩,⟨Z3124,Z6859,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4524,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1429 124),Z5251,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2304,(R (R Z6231 u82 82) u122 122),Z2304,Z2304⟩,⟨Z3357,(R Z7021 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),Z4755,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1630,Z5495,Z1630,Z1630⟩,⟨Z2495,Z6535,Z2495,Z2495⟩,⟨Z3616,(R (R Z7212 u82 82) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7262 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4804 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5635 u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2532 113),Z6602,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4006,(R (R Z7500 u88 88) u122 122),(R u1 Z201 1)⟩,⟨Z1016,(R Z4979 u76 76),Z1016,Z1016⟩,⟨Z2007,(R Z5832 u120 120),Z2007,Z2007⟩,⟨(R Z2880 u54 54),Z6783,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z401,Z4240,(R Z7672 u122 122),Z401⟩,⟨(R u90 Z1315 90),Z5134,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2144,Z6091,Z2144,Z2144⟩,⟨(R u118 Z3218 118),(R Z6913 u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4618 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z5287,Z1494,Z1494⟩,⟨Z2353,Z6311,Z2353,Z2353⟩,⟨Z3455,(R (R Z7094 u88 88) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3749,Z7321,(R u1 Z37 1)⟩,⟨(R Z888 u26 26),(R Z4856 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1822 36),Z5692,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2570 113),(R Z6671 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4050 u76 76),(R Z7527 u88 88),(R Z271 u22 22)⟩,⟨(R u86 Z1059 86),(R Z5008 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u36 Z2037 36),Z5955,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2956 113),(R Z6817 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,Z7737,(R u65 Z447 65)⟩,⟨Z1356,(R Z5175 u120 120),Z1356,Z1356⟩,⟨(R (R Z2185 u108 108) u122 122),Z6147,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3254 127),(R Z6956 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,Z4678,Z697,Z697⟩,⟨(R u90 Z1533 90),Z5309,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2371,(R Z6374 u88 88),Z2371,Z2371⟩,⟨Z3500,(R Z7144 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z7380,Z88⟩,⟨Z960,(R Z4891 u120 120),Z960,Z960⟩,⟨Z1871,Z5731,Z1871,Z1871⟩,⟨Z2647,(R Z6734 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z317 15),(R Z4108 u76 76),Z7581,(R u15 Z317 15)⟩,⟨Z1154,(R (R Z5044 u76 76) u120 120),Z1154,Z1154⟩,⟨(R (R Z2078 u100 100) u102 102),Z6004,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3057 127),(R Z6838 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4482,Z7779,(R u90 Z502 90)⟩,⟨Z1399,Z5221,Z1399,Z1399⟩,⟨(R u44 Z2246 44),(R Z6198 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3293 127),Z6993,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z722,(R Z4738 u76 76),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5474 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,Z6455,Z2401,Z2401⟩,⟨Z3582,(R Z7185 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z7440,Z141⟩,⟨Z979,(R Z4926 u76 76),Z979,Z979⟩,⟨Z1929,(R Z5796 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R Z6754 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z369,Z4172,Z7633,Z369⟩,⟨Z1202,(R Z5070 u120 120),Z1202,Z1202⟩,⟨Z2116,Z6043,Z2116,Z2116⟩,⟨(R u127 Z3151 127),Z6866,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4536,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1438 124),(R Z5259 u102 102),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2326,Z6250,Z2326,Z2326⟩,⟨Z3380,(R (R Z7039 u82 82) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),Z4761,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1655,(R Z5507 u120 120),Z1655,Z1655⟩,⟨Z2504,Z6542,Z2504,Z2504⟩,⟨Z3620,(R (R Z7226 u82 82) u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7287 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4810 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1770 36),(R Z5654 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2536 113),Z6618,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R Z7506 u88 88),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),(R (R Z4988 u76 76) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2024,Z5846,Z2024,Z2024⟩,⟨Z2884,(R Z6792 u122 122),Z2884,Z2884⟩⟩,⟨⟨(R Z405 u88 88),Z4326,Z7688,(R Z405 u88 88)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5144,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2148 44),(R Z6103 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3235 63),Z6923,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4634,Z671,Z671⟩,⟨Z1499,Z5292,Z1499,Z1499⟩,⟨Z2357,(R Z6350 u88 88),Z2357,Z2357⟩,⟨Z3462,Z7110,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7340,(R u1 Z41 1)⟩,⟨Z934,(R Z4870 u102 102),Z934,Z934⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5706 u120 120),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2598 49),(R Z6707 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4072 u76 76),(R Z7536 u88 88),(R u86 Z276 86)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5022 u76 76) u102 102),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u36 Z2041 36),Z5966,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z2987 u26 26) u60 60),Z6821,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z455,Z4438,Z7744,Z455⟩,⟨Z1367,Z5186,Z1367,Z1367⟩,⟨(R u44 Z2191 44),(R Z6170 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3259 127),Z6964,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z707,Z4692,Z707,Z707⟩,⟨(R u90 Z1538 90),Z5436,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2378,(R Z6386 u88 88),Z2378,Z2378⟩,⟨Z3519,(R Z7157 u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7399 u88 88),(R u1 Z104 1)⟩,⟨Z966,(R Z4904 u76 76),Z966,Z966⟩,⟨Z1896,Z5737,Z1896,Z1896⟩,⟨(R u124 Z2688 124),Z6739,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4122,Z7591,(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z5053 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6018,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u124 Z3106 124),Z6844,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4498,(R Z7807 u122 122),(R Z507 u76 76)⟩,⟨(R (R Z1416 u26 26) u60 60),Z5240,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6207 u82 82),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3300 127),Z7002,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4743 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5480 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6467,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,(R Z7195 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3881,Z7450,(R u36 Z161 36)⟩,⟨Z983,(R Z4931 u76 76),Z983,Z983⟩,⟨Z1937,(R Z5801 u102 102),Z1937,Z1937⟩,⟨Z2806,(R Z6760 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z376,(R Z4180 u120 120),Z7646,Z376⟩,⟨Z1247,(R Z5093 u102 102),Z1247,Z1247⟩,⟨Z2128,Z6054,Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R Z6882 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4544 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1464,Z5263,Z1464,Z1464⟩,⟨Z2339,Z6258,Z2339,Z2339⟩,⟨Z3397,(R (R Z7052 u82 82) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),Z4772,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6554,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3641,(R Z7231 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7248 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4779,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5618 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6567 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3980,(R Z7473 u122 122),(R (R Z189 u76 76) u100 100)⟩,⟨Z988,(R Z4954 u76 76),Z988,Z988⟩,⟨Z1977,(R Z5810 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6768,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z383,Z4206,Z7657,Z383⟩,⟨(R u90 Z1265 90),Z5101,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨Z3175,(R Z6901 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4596 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,(R Z5278 u102 102),Z1471,Z1471⟩,⟨Z2345,Z6282,Z2345,Z2345⟩,⟨Z3420,(R Z7085 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R Z7308 u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4842,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),Z5662,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2543 49),Z6642,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4032,(R Z7515 u88 88),(R u65 Z238 65)⟩,⟨(R Z1048 u22 22),(R (R Z4999 u76 76) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u49 Z2920 49),(R Z6799 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4350,Z7698,(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5159 u102 102),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2153,Z6122,Z2153,Z2153⟩,⟨(R u63 Z3247 63),(R Z6948 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,Z4648,Z690,Z690⟩,⟨Z1516,Z5299,Z1516,Z1516⟩,⟨Z2362,(R Z6363 u88 88),Z2362,Z2362⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,Z7354,(R u65 Z62 65)⟩,⟨Z940,Z4877,Z940,Z940⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5721 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2624 113),Z6721,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4086 u76 76) u102 102),(R Z7546 u88 88),(R u86 Z290 86)⟩,⟨Z1130,(R (R Z5028 u76 76) u102 102),Z1130,Z1130⟩,⟨Z2046,Z5991,Z2046,Z2046⟩,⟨Z3018,(R Z6828 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z482 u26 26),Z4456,(R Z7753 u122 122),(R Z482 u26 26)⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨(R Z2236 u108 108),(R Z6182 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3266 63),Z6974,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z714,(R Z4712 u120 120),Z714,Z714⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5451 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2387,(R (R Z6399 u88 88) u122 122),Z2387,Z2387⟩,⟨Z3551,(R (R Z7174 u82 82) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z7412,(R u65 Z118 65)⟩,⟨Z972,(R Z4914 u76 76),Z972,Z972⟩,⟨(R Z1918 u102 102),(R Z5747 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6747 u122 122),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4146,(R Z7604 u122 122),(R u79 Z344 79)⟩,⟨Z1189,Z5062,Z1189,Z1189⟩,⟨Z2107,(R Z6028 u122 122),Z2107,Z2107⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z6853,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4518 u102 102),(R Z7850 u122 122),(R u15 Z530 15)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5247,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2295,(R Z6222 u82 82),Z2295,Z2295⟩,⟨Z3335,Z7016,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4748 u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1627,Z5490,Z1627,Z1627⟩,⟨Z2454,Z6522,Z2454,Z2454⟩,⟨Z3613,(R (R Z7206 u82 82) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7254 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4800,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1724 36),Z5628,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2529 113),Z6590,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4000,(R Z7493 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1004,(R Z4962 u76 76),Z1004,Z1004⟩,⟨Z2002,(R Z5820 u120 120),Z2002,Z2002⟩,⟨(R Z2855 u120 120),Z6776,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z394,Z4224,Z7664,Z394⟩,⟨Z1273,(R Z5124 u120 120),Z1273,Z1273⟩,⟨(R u44 Z2140 44),Z6086,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u118 Z3211 118),(R Z6908 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4608 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R (R Z5282 u102 102) u120 120),Z1490,Z1490⟩,⟨Z2350,(R Z6295 u88 88),Z2350,Z2350⟩,⟨Z3451,(R Z7089 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7313 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4852,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z1819 36),(R Z5679 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2550 49),Z6662,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z262,(R Z4040 u120 120),(R Z7523 u88 88),Z262⟩,⟨(R u86 Z1053 86),(R Z5005 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2034,(R Z5870 u120 120),Z2034,Z2034⟩,⟨(R u113 Z2952 113),Z6806,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4366,(R Z7722 u122 122),(R u65 Z440 65)⟩,⟨Z1345,(R Z5164 u102 102),Z1345,Z1345⟩,⟨Z2171,Z6142,Z2171,Z2171⟩,⟨(R u127 Z3251 127),(R Z6952 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R Z4662 u120 120),Z694,Z694⟩,⟨(R u86 Z1528 86),(R Z5304 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2366,(R Z6370 u88 88),Z2366,Z2366⟩,⟨Z3495,Z7134,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7367,(R u65 Z68 65)⟩,⟨Z950,Z4885,Z950,Z950⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5727,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2635 113),Z6727,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4098 u76 76),(R (R Z7556 u88 88) u122 122),(R u15 Z305 15)⟩,⟨Z1142,(R (R Z5039 u76 76) u120 120),Z1142,Z1142⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6832,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4472,(R Z7765 u122 122),(R u90 Z491 90)⟩,⟨Z1392,Z5217,Z1392,Z1392⟩,⟨Z2241,(R Z6194 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3273 63),Z6986,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4733 u76 76),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5460,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2398 u102 102),(R Z6446 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3572,(R Z7180 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7425,(R u65 Z129 65)⟩,⟨Z976,(R Z4920 u76 76),Z976,Z976⟩,⟨Z1925,(R Z5790 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2738 113),(R Z6751 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z356,Z4158,(R Z7622 u122 122),Z356⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z2112,(R Z6035 u82 82),Z2112,Z2112⟩,⟨(R u63 Z3127 63),(R Z6862 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4528,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1431 90),Z5254,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2317,Z6234,Z2317,Z2317⟩,⟨Z3372,(R Z7026 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),Z4756,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1631,(R Z5496 u120 120),Z1631,Z1631⟩,⟨(R Z2501 u108 108),Z6536,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3617,(R (R (R Z7214 u82 82) u88 88) u122 122),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7268 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4806,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5639,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2533 113),Z6603,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4008,(R Z7501 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4982 u76 76) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2009,(R Z5840 u120 120),Z2009,Z2009⟩,⟨(R Z2881 u54 54),Z6784,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4242 u120 120),Z7674,(R Z402 u88 88)⟩,⟨(R u90 Z1317 90),(R Z5135 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2145,(R Z6098 u122 122),Z2145,Z2145⟩,⟨(R u118 Z3223 118),(R Z6914 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4620 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5288,Z1495,Z1495⟩,⟨Z2354,Z6323,Z2354,Z2354⟩,⟨Z3456,(R Z7106 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7331 u122 122),(R u1 Z38 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4858,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5699 u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6691,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4052 u76 76),(R Z7528 u88 88),(R Z272 u22 22)⟩,⟨Z1063,(R (R Z5009 u76 76) u120 120),Z1063,Z1063⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z6818,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4428,Z7738,(R u65 Z449 65)⟩,⟨Z1362,Z5177,Z1362,Z1362⟩,⟨(R (R Z2186 u108 108) u122 122),Z6155,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3256 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4680,Z702,Z702⟩,⟨(R u86 Z1534 86),(R Z5311 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2374,(R Z6375 u88 88),Z2374,Z2374⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R Z7382 u122 122),(R u1 Z91 1)⟩,⟨Z961,(R Z4895 u120 120),Z961,Z961⟩,⟨Z1873,Z5732,Z1873,Z1873⟩,⟨(R u36 Z2666 36),Z6736,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4110 u76 76) u120 120),Z7588,(R u15 Z320 15)⟩,⟨Z1168,(R Z5046 u76 76),Z1168,Z1168⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6006,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3061 127),Z6839,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z503,Z4484,(R Z7795 u122 122),Z503⟩,⟨Z1400,Z5235,Z1400,Z1400⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6202 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3294 127),Z6994,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R Z4739 u76 76),Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5475 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6458,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3585,(R (R Z7187 u82 82) u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R Z7443 u122 122),Z158⟩,⟨Z980,(R (R Z4928 u76 76) u102 102),Z980,Z980⟩,⟨Z1931,(R Z5797 u102 102),Z1931,Z1931⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6755 u82 82),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨Z372,Z4174,Z7643,Z372⟩,⟨(R Z1203 u22 22),Z5072,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2121,(R Z6046 u88 88),Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R Z6868 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,Z4538,Z579,Z579⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨Z2327,Z6252,Z2327,Z2327⟩,⟨Z3392,(R Z7041 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),Z4767,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),Z5587,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2505 u108 108),Z6543,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3632,(R Z7228 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R (R Z7291 u82 82) u122 122),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),Z4826,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1785,Z5656,Z1785,Z1785⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4022,(R Z7508 u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4990 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2025,(R Z5847 u120 120),Z2025,Z2025⟩,⟨(R Z2885 u54 54),(R Z6794 u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z406,Z4328,Z7690,Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5145 u120 120),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u44 Z2149 44),Z6106,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3237 63),Z6929,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,Z4636,Z676,Z676⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨Z2358,(R Z6354 u88 88),Z2358,Z2358⟩,⟨Z3463,Z7111,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,Z7346,(R u1 Z42 1)⟩,⟨Z935,(R Z4871 u102 102),Z935,Z935⟩,⟨(R u36 Z1828 36),(R Z5717 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2610 49),Z6713,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4074 u76 76),(R (R Z7538 u88 88) u122 122),(R u86 Z281 86)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5023 u76 76) u102 102),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u36 Z2042 36),(R Z5974 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2988 u26 26) u60 60),Z6822,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z459,Z4440,Z7745,Z459⟩,⟨Z1369,(R Z5187 u120 120),Z1369,Z1369⟩,⟨(R u44 Z2193 44),(R Z6174 u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3260 127),Z6967,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4696,Z708,Z708⟩,⟨(R u90 Z1539 90),Z5439,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2380,(R Z6387 u88 88),Z2380,Z2380⟩,⟨Z3522,Z7159,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z113,Z3842,(R Z7400 u88 88),Z113⟩,⟨Z967,(R Z4906 u76 76),Z967,Z967⟩,⟨Z1897,Z5738,Z1897,Z1897⟩,⟨(R (R Z2696 u100 100) u120 120),Z6740,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4124,(R Z7596 u122 122),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R (R Z5055 u76 76) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2083,Z6019,Z2083,Z2083⟩,⟨(R u124 Z3115 124),Z6845,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z512,Z4500,Z7812,Z512⟩,⟨(R (R Z1418 u26 26) u60 60),Z5242,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u44 Z2255 44),(R Z6210 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z4744 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6483,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3593,(R (R Z7202 u82 82) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z162,Z3882,Z7453,Z162⟩,⟨Z984,(R Z4932 u76 76),Z984,Z984⟩,⟨Z1939,(R Z5803 u102 102),Z1939,Z1939⟩,⟨(R u63 Z2814 63),(R Z6761 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z377,Z4186,Z7648,Z377⟩,⟨(R Z1259 u26 26),Z5094,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2130,Z6059,Z2130,Z2130⟩,⟨(R u127 Z3163 127),(R Z6887 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,Z4550,Z586,Z586⟩,⟨Z1465,Z5264,Z1465,Z1465⟩,⟨Z2340,Z6262,Z2340,Z2340⟩,⟨Z3399,(R Z7067 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),Z4773,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5601,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6555,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3651,(R Z7234 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7249 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4780,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5621 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6571,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3982,(R Z7490 u88 88),(R Z190 u100 100)⟩,⟨Z989,(R Z4955 u76 76),Z989,Z989⟩,⟨Z1989,(R (R Z5811 u102 102) u120 120),Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z6769,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z386,Z4208,(R Z7659 u122 122),Z386⟩,⟨(R u90 Z1267 90),Z5116,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2137 44),Z6075,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3177,(R (R Z6903 u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R Z4600 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z5279 u102 102),Z1478,Z1478⟩,⟨Z2347,(R Z6290 u122 122),Z2347,Z2347⟩,⟨Z3432,(R Z7086 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7309 u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4845,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5673 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2544 49),Z6643,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,(R Z7518 u88 88),(R u65 Z239 65)⟩,⟨Z1049,(R Z5001 u76 76),Z1049,Z1049⟩,⟨(R u36 Z2031 36),(R Z5861 u120 120),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2921 49),(R Z6802 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4354,Z7702,(R u1 Z426 1)⟩,⟨Z1341,(R Z5160 u102 102),Z1341,Z1341⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R u127 Z3248 127),(R Z6949 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,Z4652,Z691,Z691⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5300 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2363,(R Z6364 u88 88),Z2363,Z2363⟩,⟨Z3489,Z7130,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,Z7355,(R u65 Z63 65)⟩,⟨Z941,Z4879,Z941,Z941⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5722 u102 102) u120 120),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2632 113),Z6722,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4088 u76 76) u102 102),(R Z7548 u88 88),(R Z295 u102 102)⟩,⟨Z1132,(R Z5032 u76 76),Z1132,Z1132⟩,⟨(R u36 Z2047 36),Z5992,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3037 63),Z6829,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4458 u120 120),Z7755,(R Z483 u26 26)⟩,⟨Z1388,(R Z5213 u102 102),Z1388,Z1388⟩,⟨(R Z2237 u108 108),(R Z6186 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3267 63),Z6975,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,Z4720,Z715,Z715⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5455 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2390,Z6410,Z2390,Z2390⟩,⟨Z3553,(R Z7176 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7422 u122 122),(R u65 Z126 65)⟩,⟨Z973,(R Z4915 u76 76),Z973,Z973⟩,⟨(R Z1919 u102 102),Z5749,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6748 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4148,(R Z7611 u122 122),(R u79 Z346 79)⟩,⟨Z1190,(R Z5064 u102 102),Z1190,Z1190⟩,⟨Z2108,Z6030,Z2108,Z2108⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z6855 u122 122),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4519 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,(R Z5249 u102 102),Z1425,Z1425⟩,⟨Z2300,(R Z6223 u82 82),Z2300,Z2300⟩,⟨Z3343,Z7018,Z3343,Z3343⟩⟩,⟨⟨(R u79 Z744 79),(R Z4750 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1628,(R Z5491 u120 120),Z1628,Z1628⟩,⟨Z2478,(R Z6531 u122 122),Z2478,Z2478⟩,⟨Z3614,(R (R Z7207 u82 82) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7257 u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z4801,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1737,(R Z5629 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2530 113),Z6591,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z4002,(R Z7494 u88 88),Z194⟩,⟨Z1005,(R (R Z4963 u76 76) u120 120),Z1005,Z1005⟩,⟨Z2004,(R Z5825 u120 120),Z2004,Z2004⟩,⟨Z2866,(R Z6778 u122 122),Z2866,Z2866⟩⟩,⟨⟨Z397,Z4228,Z7669,Z397⟩,⟨Z1280,(R Z5129 u102 102),Z1280,Z1280⟩,⟨Z2141,Z6087,Z2141,Z2141⟩,⟨(R u118 Z3212 118),(R Z6909 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4610 u102 102) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,(R Z5284 u102 102),Z1491,Z1491⟩,⟨Z2351,Z6302,Z2351,Z2351⟩,⟨Z3452,(R Z7091 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3746,(R Z7317 u88 88),Z35⟩,⟨(R (R Z886 u22 22) u26 26),Z4853,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5689,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2551 49),Z6663,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4046,(R Z7524 u88 88),(R Z268 u22 22)⟩,⟨(R u86 Z1057 86),(R Z5006 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u36 Z2035 36),Z5915,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2953 113),Z6814,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,Z7734,(R u65 Z441 65)⟩,⟨Z1350,Z5173,Z1350,Z1350⟩,⟨Z2180,Z6143,Z2180,Z2180⟩,⟨(R u127 Z3252 127),(R Z6953 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R Z4664 u120 120),Z695,Z695⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5306,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2367,(R Z6371 u88 88),Z2367,Z2367⟩,⟨Z3496,(R Z7136 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7374,(R u65 Z70 65)⟩,⟨Z951,(R Z4886 u120 120),Z951,Z951⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5728,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2636 113),Z6728,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4100 u76 76),(R (R Z7563 u88 88) u122 122),(R u15 Z308 15)⟩,⟨Z1151,(R Z5041 u76 76),Z1151,Z1151⟩,⟨Z2065,Z5999,Z2065,Z2065⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6835,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z492,(R Z4478 u102 102),(R Z7767 u122 122),Z492⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨(R u44 Z2243 44),(R Z6195 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3274 63),Z6988,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z720,(R Z4734 u76 76),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5461 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),Z6451,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3575,(R Z7181 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7434,(R u65 Z130 65)⟩,⟨Z977,(R Z4922 u76 76),Z977,Z977⟩,⟨Z1926,(R Z5792 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2743 113),(R Z6752 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z365,Z4160,(R Z7629 u122 122),Z365⟩,⟨Z1200,Z5068,Z1200,Z1200⟩,⟨Z2113,Z6038,Z2113,Z2113⟩,⟨(R u63 Z3128 63),Z6863,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4530,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z5255 u120 120),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨Z2318,(R Z6238 u88 88),Z2318,Z2318⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),Z4757,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),(R Z5503 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2502 u108 108),Z6538,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3618,(R Z7217 u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7269 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z792 79),Z4807,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1763 u102 102),(R Z5647 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2534 113),Z6614,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4014 u102 102),(R Z7502 u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4984 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2010,Z5843,Z2010,Z2010⟩,⟨(R Z2882 u54 54),Z6786,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R Z403 u88 88),Z4318,(R Z7677 u122 122),(R Z403 u88 88)⟩,⟨(R u90 Z1320 90),(R Z5139 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2146,(R Z6099 u122 122),Z2146,Z2146⟩,⟨(R Z3226 u122 122),Z6920,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z5289 u120 120),Z1496,Z1496⟩,⟨Z2355,Z6338,Z2355,Z2355⟩,⟨Z3458,Z7108,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7333,(R u1 Z39 1)⟩,⟨Z917,(R Z4868 u102 102),Z917,Z917⟩,⟨(R u36 Z1824 36),(R Z5702 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2594,(R Z6699 u122 122),Z2594,Z2594⟩⟩,⟨⟨(R Z273 u22 22),(R Z4062 u76 76),(R (R Z7530 u88 88) u122 122),(R Z273 u22 22)⟩,⟨Z1075,(R Z5011 u76 76),Z1075,Z1075⟩,⟨Z2039,(R Z5962 u82 82),Z2039,Z2039⟩,⟨(R Z2961 u122 122),Z6819,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4434 u102 102),(R Z7740 u122 122),(R u65 Z450 65)⟩,⟨Z1364,Z5179,Z1364,Z1364⟩,⟨(R (R Z2188 u108 108) u122 122),Z6158,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3257 127),Z6961,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R Z4682 u120 120),Z704,Z704⟩,⟨(R u86 Z1535 86),Z5431,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2375,(R Z6378 u88 88),Z2375,Z2375⟩,⟨Z3510,Z7149,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7392,(R u1 Z100 1)⟩,⟨Z964,(R Z4898 u120 120),Z964,Z964⟩,⟨Z1893,Z5734,Z1893,Z1893⟩,⟨(R Z2669 u60 60),Z6737,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4112 u76 76) u120 120),Z7589,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z5050 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6007,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3062 127),Z6840,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4492,Z7799,(R u90 Z504 90)⟩,⟨Z1402,(R Z5238 u102 102),Z1402,Z1402⟩,⟨(R u44 Z2249 44),(R Z6203 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6997,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4740 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5477 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6462,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3586,(R (R Z7188 u82 82) u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3879,Z7444,(R u36 Z159 36)⟩,⟨Z981,(R Z4929 u76 76),Z981,Z981⟩,⟨Z1933,(R Z5798 u102 102),Z1933,Z1933⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6756 u82 82),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z374,Z4176,Z7644,Z374⟩,⟨(R Z1205 u22 22),Z5090,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2122,(R Z6047 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3153 127),Z6870,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4540,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1452,Z5261,Z1452,Z1452⟩,⟨Z2328,Z6254,Z2328,Z2328⟩,⟨Z3393,(R Z7046 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),Z4769,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1657 u88 88),(R Z5589 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2509 49),Z6546,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3637,(R Z7229 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R Z7293 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4831,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,Z5658,Z1791,Z1791⟩,⟨(R u113 Z2538 113),(R Z6627 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4024,(R Z7509 u88 88),(R u65 Z232 65)⟩,⟨Z1023,(R Z4991 u76 76),Z1023,Z1023⟩,⟨Z2027,Z5849,Z2027,Z2027⟩,⟨Z2912,(R Z6795 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z408 1),(R Z4334 u102 102),Z7691,(R u1 Z408 1)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5147,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2150 44),Z6110,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3238 63),Z6936,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z682,(R Z4638 u120 120),Z682,Z682⟩,⟨Z1503,Z5294,Z1503,Z1503⟩,⟨Z2359,(R Z6358 u88 88),Z2359,Z2359⟩,⟨Z3464,Z7114,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,Z7349,(R u1 Z43 1)⟩,⟨Z936,(R Z4872 u102 102),Z936,Z936⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5718 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2621 113),(R Z6717 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z284,(R Z4076 u76 76),(R Z7539 u88 88),Z284⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5024 u76 76) u102 102),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u36 Z2043 36),(R Z5975 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z2989 u26 26) u60 60),Z6823,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z460,Z4444,Z7748,Z460⟩,⟨Z1371,Z5189,Z1371,Z1371⟩,⟨Z2215,(R Z6175 u82 82),Z2215,Z2215⟩,⟨(R u127 Z3261 127),(R Z6970 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R Z4698 u120 120),Z710,Z710⟩,⟨(R u86 Z1540 86),Z5442,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2381,(R Z6390 u88 88),Z2381,Z2381⟩,⟨Z3524,(R Z7162 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R Z7401 u88 88),(R u65 Z115 65)⟩,⟨Z969,(R Z4909 u76 76),Z969,Z969⟩,⟨Z1911,Z5739,Z1911,Z1911⟩,⟨Z2700,Z6741,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z4130,Z7597,(R u79 Z340 79)⟩,⟨Z1181,Z5058,Z1181,Z1181⟩,⟨Z2084,(R Z6025 u122 122),Z2084,Z2084⟩,⟨(R u124 (R (R Z3118 u108 108) u122 122) 124),(R Z6847 u122 122),(R u124 (R (R Z3118 u108 108) u122 122) 124),(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4502 u120 120),Z7827,(R u15 Z517 15)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5243,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6211 u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3320,Z7009,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R Z4745 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1617,(R Z5485 u120 120),Z1617,Z1617⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6494,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3595,(R (R Z7203 u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z173,Z3885,Z7458,Z173⟩,⟨Z985,(R Z4933 u76 76),Z985,Z985⟩,⟨Z1942,(R (R Z5804 u102 102) u120 120),Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R (R Z6763 u82 82) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z378,Z4188,Z7649,Z378⟩,⟨(R Z1260 u26 26),Z5095,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2133,Z6062,Z2133,Z2133⟩,⟨(R u127 Z3164 127),Z6889,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1468,(R Z5265 u120 120),Z1468,Z1468⟩,⟨Z2342,Z6266,Z2342,Z2342⟩,⟨Z3412,(R Z7081 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R Z4775 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6558,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3652,(R Z7235 u82 82),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R Z7250 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z4781 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R (R Z5622 u102 102) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6574,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3992,(R Z7491 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z990,(R (R Z4957 u76 76) u102 102),Z990,Z990⟩,⟨Z1998,(R Z5813 u102 102),Z1998,Z1998⟩,⟨(R u127 Z2850 127),Z6770,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z390,Z4210,Z7660,Z390⟩,⟨(R u90 Z1268 90),(R Z5118 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2138 44),Z6078,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3196,(R Z6905 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R Z4604 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,(R Z5280 u102 102),Z1479,Z1479⟩,⟨Z2348,(R Z6291 u122 122),Z2348,Z2348⟩,⟨Z3434,(R Z7087 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7310 u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4848,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5676 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6650 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z4036,(R Z7519 u88 88),Z244⟩,⟨(R u86 Z1051 86),(R (R Z5003 u76 76) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2032,(R Z5863 u120 120),Z2032,Z2032⟩,⟨(R u49 Z2929 49),(R Z6803 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4358 u120 120),Z7706,(R u65 Z434 65)⟩,⟨Z1343,(R Z5161 u102 102),Z1343,Z1343⟩,⟨Z2167,Z6134,Z2167,Z2167⟩,⟨(R u127 Z3249 127),(R Z6950 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,Z4658,Z692,Z692⟩,⟨(R (R Z1525 u22 22) u26 26),Z5302,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2364,(R Z6366 u88 88),Z2364,Z2364⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z7359,(R u65 Z65 65)⟩,⟨Z948,(R Z4880 u120 120),Z948,Z948⟩,⟨(R u36 Z1834 36),(R Z5724 u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2633 113),Z6723,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z300,(R Z4092 u76 76),(R Z7549 u88 88),Z300⟩,⟨Z1133,(R (R Z5033 u76 76) u120 120),Z1133,Z1133⟩,⟨(R u36 Z2048 36),Z5994,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6830,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4468,(R Z7758 u122 122),(R Z484 u26 26)⟩,⟨Z1389,Z5214,Z1389,Z1389⟩,⟨(R Z2238 u108 108),(R Z6190 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3268 63),Z6978,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z717,(R Z4726 u120 120),Z717,Z717⟩,⟨(R u86 Z1546 86),Z5457,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2393,Z6414,Z2393,Z2393⟩,⟨Z3555,(R Z7177 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,Z7423,(R u65 Z127 65)⟩,⟨Z974,(R Z4917 u76 76),Z974,Z974⟩,⟨(R Z1920 u102 102),(R Z5751 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6749 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z353,(R Z4154 u102 102),Z7612,Z353⟩,⟨Z1191,Z5065,Z1191,Z1191⟩,⟨Z2109,Z6031,Z2109,Z2109⟩,⟨(R u124 (R (R Z3123 u108 108) u122 122) 124),Z6856,(R u124 (R (R Z3123 u108 108) u122 122) 124),(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4520 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1427 124),Z5250,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2303,(R (R Z6230 u82 82) u122 122),Z2303,Z2303⟩,⟨Z3352,Z7019,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4751,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z5493,Z1629,Z1629⟩,⟨Z2494,Z6534,Z2494,Z2494⟩,⟨Z3615,(R (R Z7208 u82 82) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R Z7258 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4802,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5634,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),(R Z6599 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4004,(R Z7498 u88 88),(R u1 Z200 1)⟩,⟨Z1006,(R Z4965 u76 76),Z1006,Z1006⟩,⟨Z2006,(R Z5829 u120 120),Z2006,Z2006⟩,⟨Z2878,Z6781,Z2878,Z2878⟩⟩,⟨⟨(R Z400 u88 88),Z4238,Z7670,(R Z400 u88 88)⟩,⟨Z1287,Z5131,Z1287,Z1287⟩,⟨Z2142,Z6090,Z2142,Z2142⟩,⟨(R u118 Z3217 118),(R Z6910 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4612 u102 102) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,Z5285,Z1493,Z1493⟩,⟨Z2352,Z6310,Z2352,Z2352⟩,⟨Z3454,(R Z7092 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3747,(R (R Z7319 u88 88) u122 122),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),Z4855,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z1821 36),(R Z5690 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6670 u122 122),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z270 u22 22),Z4048,(R Z7525 u88 88),(R Z270 u22 22)⟩,⟨(R u86 Z1058 86),(R Z5007 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u36 Z2036 36),Z5954,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2955 113),Z6815,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4424,Z7735,(R u65 Z446 65)⟩,⟨Z1355,Z5174,Z1355,Z1355⟩,⟨(R (R Z2183 u108 108) u122 122),Z6146,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3253 127),(R Z6955 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z696,Z4676,Z696,Z696⟩,⟨(R u90 Z1532 90),(R Z5307 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2368,(R Z6373 u88 88),Z2368,Z2368⟩,⟨Z3498,Z7142,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3826,Z7379,(R Z87 u82 82)⟩,⟨Z952,Z4888,Z952,Z952⟩,⟨(R u36 Z1841 36),(R Z5729 u120 120),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2645,(R Z6731 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z309 15),(R Z4106 u76 76),Z7572,(R u15 Z309 15)⟩,⟨Z1153,(R Z5043 u76 76),Z1153,Z1153⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6003,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3056 127),Z6836,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4480 u102 102),Z7778,(R u90 Z495 90)⟩,⟨Z1394,(R Z5219 u120 120),Z1394,Z1394⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6196 u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6992,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z721,(R Z4736 u76 76),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5463,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),Z6454,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3578,(R Z7184 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z7437,Z139⟩,⟨Z978,(R Z4925 u76 76),Z978,Z978⟩,⟨Z1928,(R (R Z5793 u102 102) u120 120),Z1928,Z1928⟩,⟨(R u113 Z2744 113),(R Z6753 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z366,Z4168,(R Z7631 u122 122),Z366⟩,⟨Z1201,Z5069,Z1201,Z1201⟩,⟨Z2115,Z6039,Z2115,Z2115⟩,⟨(R u63 Z3140 63),Z6865,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4532,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5257,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2319,Z6242,Z2319,Z2319⟩,⟨Z3378,(R Z7033 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R Z4759 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1654 u88 88),Z5505,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2503 u108 108),Z6539,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3619,(R Z7218 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7275 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z4809,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,(R Z5651 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2535 113),Z6617,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4018,(R Z7505 u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4987 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2015,(R Z5844 u120 120),Z2015,Z2015⟩,⟨(R Z2883 u54 54),Z6790,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R Z404 u88 88),Z4322,(R Z7684 u122 122),(R Z404 u88 88)⟩,⟨(R u90 Z1326 90),Z5141,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2147 44),(R Z6102 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3234 63),Z6922,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,Z4630,Z669,Z669⟩,⟨Z1497,Z5291,Z1497,Z1497⟩,⟨Z2356,(R Z6347 u122 122),Z2356,Z2356⟩,⟨Z3460,Z7109,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,Z7336,(R u1 Z40 1)⟩,⟨Z922,(R Z4869 u102 102),Z922,Z922⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5704,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2597 49),(R Z6706 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z275,(R Z4064 u76 76),(R Z7532 u88 88),Z275⟩,⟨(R u86 Z1110 86),(R (R Z5021 u76 76) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2040,(R Z5964 u82 82),Z2040,Z2040⟩,⟨(R Z2986 u60 60),Z6820,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4436 u102 102),Z7741,(R u65 Z452 65)⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨Z2189,(R Z6166 u122 122),Z2189,Z2189⟩,⟨(R u127 Z3258 127),Z6962,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,(R Z4684 u120 120),Z706,Z706⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5432,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2377,(R Z6379 u88 88),Z2377,Z2377⟩,⟨Z3517,(R Z7151 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3831,(R Z7396 u122 122),(R u1 Z102 1)⟩,⟨Z965,(R Z4902 u120 120),Z965,Z965⟩,⟨Z1894,(R Z5735 u120 120),Z1894,Z1894⟩,⟨(R u124 Z2682 124),Z6738,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4120 u76 76),Z7590,(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R Z5051 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6015,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3063 127),Z6841,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4496,Z7800,(R u90 Z505 90)⟩,⟨Z1411,Z5239,Z1411,Z1411⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6206 u82 82),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6998,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4742 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5478 u102 102) u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6466,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,(R Z7192 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3880,Z7445,(R u36 Z160 36)⟩,⟨Z982,(R Z4930 u76 76),Z982,Z982⟩,⟨Z1935,(R (R Z5799 u102 102) u120 120),Z1935,Z1935⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z6757 u82 82),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨Z375,(R Z4178 u120 120),Z7645,Z375⟩,⟨Z1235,Z5091,Z1235,Z1235⟩,⟨Z2125,Z6050,Z2125,Z2125⟩,⟨(R u127 Z3154 127),(R Z6880 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4542 u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1456,Z5262,Z1456,Z1456⟩,⟨Z2330,Z6256,Z2330,Z2330⟩,⟨Z3395,(R Z7049 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),Z4771,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5595 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6547,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3639,(R Z7230 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,Z7297,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4837,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z5659,Z1808,Z1808⟩,⟨(R u113 Z2540 113),Z6631,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R (R Z7511 u88 88) u122 122),(R u65 Z233 65)⟩,⟨(R Z1044 u22 22),(R (R Z4993 u76 76) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2028,(R Z5851 u120 120),Z2028,Z2028⟩,⟨(R u49 Z2914 49),(R Z6796 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4342,Z7694,(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5157 u102 102),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2151 44),(R Z6114 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3239 63),Z6937,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,(R Z4640 u120 120),Z688,Z688⟩,⟨Z1504,(R Z5295 u120 120),Z1504,Z1504⟩,⟨Z2360,(R Z6359 u88 88),Z2360,Z2360⟩,⟨Z3465,Z7115,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7350,(R u1 Z44 1)⟩,⟨Z938,(R (R Z4873 u102 102) u120 120),Z938,Z938⟩,⟨(R u36 Z1830 36),(R Z5719 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2622 113),Z6719,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4078 u76 76),(R Z7542 u88 88),(R u86 Z285 86)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5025 u76 76) u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨(R Z2990 u26 26),Z6825,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z470,Z4448,Z7750,Z470⟩,⟨Z1375,(R Z5191 u120 120),Z1375,Z1375⟩,⟨Z2229,(R (R Z6178 u82 82) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3263 127),Z6972,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,(R Z4700 u120 120),Z712,Z712⟩,⟨(R u86 Z1541 86),Z5443,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2384,(R Z6391 u88 88),Z2384,Z2384⟩,⟨Z3536,(R Z7169 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R Z7404 u88 88),(R u65 Z116 65)⟩,⟨Z970,(R Z4910 u76 76),Z970,Z970⟩,⟨Z1912,(R Z5740 u120 120),Z1912,Z1912⟩,⟨(R u49 Z2713 49),Z6744,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,Z7599,(R u79 Z341 79)⟩,⟨Z1187,Z5060,Z1187,Z1187⟩,⟨Z2104,(R Z6026 u122 122),Z2104,Z2104⟩,⟨(R u124 (R Z3119 u122 122) 124),Z6849,(R u124 (R Z3119 u122 122) 124),(R u124 (R Z3119 u122 122) 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4504 u120 120),Z7837,(R u15 Z518 15)⟩,⟨(R u90 Z1421 90),(R Z5244 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6218 u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3325,Z7012,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R Z4746 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1623,Z5488,Z1623,Z1623⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6495,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3596,(R (R Z7204 u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z179,(R Z3976 u76 76),Z7465,Z179⟩,⟨Z986,(R (R Z4934 u76 76) u120 120),Z986,Z986⟩,⟨(R Z1945 u54 54),(R Z5807 u102 102),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u63 Z2826 63),(R Z6765 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z379,Z4194,(R Z7651 u122 122),Z379⟩,⟨(R u90 Z1262 90),Z5098,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2134,Z6063,Z2134,Z2134⟩,⟨(R u127 Z3165 127),Z6894,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4592 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,Z5267,Z1469,Z1469⟩,⟨Z2343,Z6270,Z2343,Z2343⟩,⟨Z3417,(R Z7083 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4776,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5605 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z6559,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3654,(R Z7244 u82 82),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28449 ok28449)
