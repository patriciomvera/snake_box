import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s34657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 6789167508031340363788) (lf 57349)) (node (lf 819750800901554310) (lf 963872585778118714) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663173) (lf 136354072559706) (lf 1663173) (lf 1663173)) (node (lf 16846266603) (lf 105015306240036) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3162451) (lf 1098987168514752532) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 138548129792016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045651) (lf 8855274923874838855732) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974509) (lf 909832140035276850) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 3187075) (lf 7748461264554416341030) (lf 1204243)) (node (lf 35737953558581) (lf 7379535384781250838556) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 8043708267617806041160) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440164409) (lf 1044957722653294666) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 51129237020685) (lf 14631329882) (lf 9002983986652628320312) (lf 51129237020685)) (node (lf 1728707) (lf 113261777895476) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1062924286098661384) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 882798994580127752) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335431) (lf 3309861) (lf 972885281047511052) (lf 1335431)) (node (lf 102816082649227) (lf 1008916280780783688) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832672909) (lf 810742496564248620) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 122610042732580) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559941) (lf 3391835) (lf 891806189405683748) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 981863889644453904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 1008905279020630068) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 122608835657798) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046450943836164) (lf 878300893047848976) (lf 1062957275608350762) (lf 10182981046450943836164)) (node (lf 138001260044443) (lf 900805693018800156) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 8043744299713359953998) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775325369) (lf 1004423677678944344) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86441664369572614215221262) (lf 900814494413422636) (lf 1044950575425060946) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 131953610063926) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 909832137485139980) (lf 16443613413) (lf 16443613413)) (node (lf 2105567) (lf 1044942874817134600) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 101158828146708) (lf 13221568645)) (node (lf 7315234853) (lf 981902379597906006) (lf 7315234853) (lf 7315234853)) (node (lf 1974479) (lf 1116987273641459756) (lf 1974479) (lf 1974479)) (node (lf 7584211051) (lf 1004403883113906214) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246853) (lf 3260771) (lf 990893079265738788) (lf 10537246853)) (node (lf 64325255864341) (lf 113260167282716) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348809) (lf 1008908577555349562) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434676557187076642734132) (lf 127556503011423) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416376969) (lf 878304192388087836) (lf 7969885250431186681906) (lf 12416376969)) (node (lf 4362510381) (lf 9150548916650155622428) (lf 4362510381) (lf 4362510381)) (node (lf 778331) (lf 9298140915524447191126) (lf 778331) (lf 778331)) (node (lf 9445854496202495295672) (lf 1099005865245966440) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4362346525) (lf 963877534318641198) (lf 8707836089169320017990) (lf 4362346525)) (node (lf 128106595147973) (lf 14362001472) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1098955282677751820) (lf 15503777959) (lf 15503777959)) (node (lf 8658067553) (lf 8560280116893024223240) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 1098976173398310932) (lf 13355901063)) (node (lf 16040452263) (lf 6862891436130552741904) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 6715425586424339398702) (lf 63228026183699) (lf 63228026183699)) (node (lf 8855513644349823500462) (lf 860285396771553322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 990902974870536228) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 9297933718055750565916) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950553) (lf 1008916274136809536) (lf 16711950553) (lf 16711950553)) (node (lf 8121147447) (lf 1044943978019749958) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 11678277678) (lf 972885284000301112) (lf 6107389979)) (node (lf 516155) (lf 119858310889516) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 1004393985495842824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 16846250171) (lf 990866690986377224) (lf 16846250171) (lf 16846250171))) (node (node (lf 1400995) (lf 1135014320561684532) (lf 8560280160873489334360) (lf 1400995)) (node (lf 15638012041) (lf 123159127523406) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 122609103093780) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 1098955282677137420) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 8707628891700623392780) (lf 90119)) (node (lf 8486322024707295297670) (lf 1008908582051905594) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832722117) (lf 136355548954736) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 13154115620) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3375445) (lf 990910671452045332) (lf 2885902347)) (node (lf 102816619602099) (lf 6862999522521609830416) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076821) (lf 963869282075672628) (lf 51133264076821) (lf 51133264076821)) (node (lf 1990771) (lf 1004423675128807474) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 3416479) (lf 972885282792341542) (lf 5570207763)) (node (lf 1405189058262908980) (lf 8855274910680699322396) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956933029609626) (lf 1008916274136907848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 1098989367538212938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506840682637) (lf 16644595832) (lf 8707908139066776682552) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 123157382692916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 105012755988492) (lf 1990819) (lf 1990819)) (node (lf 1153060609606910172) (lf 8560090965708674318344) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1098986070614114316) (lf 1597579)) (node (lf 8633913991695816810658) (lf 113262784577614) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 61028197556295) (lf 819749694476828716) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726061) (lf 127556167467044) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605194) (lf 3293533) (lf 1062942977795899428) (lf 9887652997286160605194)) (node (lf 64325255864371) (lf 8265105194513416765456) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 9298122882434240004148) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 115461875818578) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 927848735286345744) (lf 8707854088174666743850) (lf 1237015)) (node (lf 1126004372998013082) (lf 9150485866255372320796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305051) (lf 981902372551442516) (lf 15101305051) (lf 15101305051)) (node (lf 136905641238745) (lf 1099000919121363032) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1564833) (lf 963864889196724268) (lf 1044953873959944280) (lf 1564833)) (node (lf 8486466154191170060422) (lf 109963645616186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 972882532268441612) (lf 1892455) (lf 1892455)) (node (lf 2056415) (lf 8117459179931387346952) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3227961) (lf 118753161674772) (lf 1006706695)) (node (lf 15906218155) (lf 1135024766928781398) (lf 15906218155) (lf 15906218155)) (node (lf 16175079631) (lf 8265042159511796252716) (lf 16175079631) (lf 16175079631)) (node (lf 7449960527) (lf 1004411579695415334) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 3211625) (lf 108864805060644) (lf 1171471)) (node (lf 64324987297813) (lf 123155772080156) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769429) (lf 8265042167208377647162) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 129757338959980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563942537) (lf 85767544659996) (lf 9002920932959310135346) (lf 14563942537)) (node (lf 8389140525) (lf 9298167905236374257692) (lf 8389140525) (lf 8389140525)) (node (lf 1827035) (lf 9150666047623862812768) (lf 1827035) (lf 1827035)) (node (lf 8255332443) (lf 630578715964833800) (lf 8255332443) (lf 8255332443))) (node (node (lf 6510092321) (lf 1135014320159031342) (lf 9003002008747719229510) (lf 6510092321)) (node (lf 13490512009) (lf 16643981376) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642341) (lf 105014500835348) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034753) (lf 9003056017858387312648) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133315338247) (lf 3424585) (lf 990893079265738772) (lf 40133315338247)) (node (lf 16174669997) (lf 94567664025616) (lf 16174669997) (lf 16174669997)) (node (lf 102158438020455122562727954) (lf 819754092523339828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 1004411579963850794) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3195253) (lf 990910671452045348) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 6715425576528734748700) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 117653516222528) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 1062972120894373958) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 13087703092) (lf 1098986073566904376) (lf 14698127515)) (node (lf 1564855) (lf 138550008840236) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 107761267105800) (lf 942183) (lf 942183)) (node (lf 68727732084845) (lf 765686706262540296) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10773348923200854310916) (lf 927848737836482614) (lf 9003056061838852423768) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 14362001492) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465800) (lf 120959097602068) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293443) (lf 828739301008506892) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 882806691430072332) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622626) (lf 5637668899) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15906463885) (lf 6715398563727063498796) (lf 15906463885) (lf 15906463885)) (node (lf 1941613) (lf 122608834625572) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3408215) (lf 1098999263142838292) (lf 11476770955)) (node (lf 133603213615283) (lf 79170474868752) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632852) (lf 1135006070465888308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 107764488331320) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3441023) (lf 882806693443338282) (lf 14161207443)) (node (lf 16711622839) (lf 85767544635420) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 8265123239698251857992) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643491687329514818043960) (lf 1004423677276291154) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990879889489084556) (lf 16913031292) (lf 990900782826750022) (lf 990879889489084556)) (node (lf 98531217821735768226848834) (lf 102266795671606) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 860280996711710732) (lf 7852597349) (lf 7852597349)) (node (lf 1056887) (lf 7969822176946659196936) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3359023) (lf 8117540246923703418892) (lf 1089541)) (node (lf 1417261) (lf 1080977173353726030) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 8043618180232095678508) (lf 13893198023) (lf 13893198023)) (node (lf 139104396091565) (lf 129749620613156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049483) (lf 3408225) (lf 972875381952888868) (lf 95118293049483)) (node (lf 29140480991253) (lf 9298167898639304491024) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 1080963973643763766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867093) (lf 118760410701912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 1008913528579162128) (lf 7969822200036403380274) (lf 1237127)) (node (lf 4362559517) (lf 9150512887853136592924) (lf 4362559517) (lf 4362559517)) (node (lf 14832853149) (lf 1008926169741606996) (lf 14832853149) (lf 14832853149)) (node (lf 141303956185273) (lf 1062972122370768988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1564827) (lf 1008900885470511148) (lf 1098999268511744092) (lf 1564827)) (node (lf 48933166964745) (lf 119859250413626) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 990868890211549196) (lf 16040927463) (lf 16040927463)) (node (lf 2023615) (lf 8707773004689676255240) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 134148203511828) (lf 4765048839)) (node (lf 25841409253391) (lf 1080987068958376032) (lf 25841409253391) (lf 25841409253391)) (node (lf 1974497) (lf 1008900880974118956) (lf 1974497) (lf 1974497)) (node (lf 16175194343) (lf 972882534013272102) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3195245) (lf 127556503011364) (lf 9731956875)) (node (lf 134152768102578) (lf 6641602571436743295004) (lf 134152768102578) (lf 134152768102578)) (node (lf 12691900407449987498068) (lf 1008908577555513402) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1135043461982863588) (lf 909835989198389318) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 118757994446984) (lf 1008913529384468508) (lf 9002983983354093436978) (lf 118757994446984)) (node (lf 8389042205) (lf 98967589650476) (lf 8389042205) (lf 8389042205)) (node (lf 12987084341976450695256) (lf 13154902111) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8255135803) (lf 7305541231908302716936) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319057) (lf 927848737702264884) (lf 8707854105766852788298) (lf 1319057)) (node (lf 14564270277) (lf 117661166649416) (lf 14564270277) (lf 14564270277)) (node (lf 13282196226605860044900) (lf 122607894986772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050873) (lf 828739301008375820) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1188989885118226438) (lf 3244363) (lf 108864805060628) (lf 1188989885118226438)) (node (lf 131953073684624) (lf 9664200720) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089990970954113218) (lf 9297978767246163886132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657395039200706664) (lf 1004423674591936554) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971768328) (lf 3252619) (lf 1044956066809085988) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 810733700471226396) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1117010363385823296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 972888583004946506) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 524323) (lf 7969903268128231079992) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 11677630510) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 909832137216704520) (lf 1925349) (lf 1925349)) (node (lf 68727329366109) (lf 891787497707962376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30239724199943) (lf 1008913531129298998) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 16643981396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742795) (lf 127558314950676) (lf 7315742795) (lf 7315742795)) (node (lf 3293449) (lf 945832893064970252) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8560117989505461846028) (lf 1335429)) (node (lf 96218878664843) (lf 927851487487967304) (lf 96218878664843) (lf 96218878664843)) (node (lf 1941725) (lf 6862999537914772619308) (lf 1941725) (lf 1941725)) (node (lf 13429734148749317144620) (lf 115455096930340) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3178841) (lf 828753594659684388) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 8265042144118633463824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426781003847) (lf 9298059832039456702516) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 990893079265796152) (lf 16577896691) (lf 16577896691))) (node (node (lf 945853788618670227) (lf 138551552344099) (lf 909834888277475370) (lf 945853788618670227)) (node (lf 3959840811) (lf 1080949679992602652) (lf 3959840811) (lf 3959840811)) (node (lf 68725718605853) (lf 981897974504915022) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554777) (lf 1062964968028889170) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270351) (lf 837764099630121004) (lf 972888583340490826) (lf 270351)) (node (lf 98531217821735768159698950) (lf 12214501430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 122608700981260) (lf 7852564517) (lf 7852564517)) (node (lf 115457138689183988937637950) (lf 891820487486259208) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 8707908114877520871436) (lf 1409392645)) (node (lf 3020251149) (lf 123158389325908) (lf 3020251149) (lf 3020251149)) (node (lf 13893165199) (lf 94563637657644) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 860280998456541222) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 3514795) (lf 107764488011812) (lf 95118293082253)) (node (lf 3825639445) (lf 100066027552796) (lf 3825639445) (lf 3825639445)) (node (lf 1777753) (lf 9298276005921082507318) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 120959433957468) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 10469531676) (lf 945863685833375794) (lf 14429642899)) (node (lf 8389091381) (lf 1080949679992766492) (lf 8389091381) (lf 8389091381)) (node (lf 139103322218653) (lf 1135030259721961556) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 1062977068226936936) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1826967) (lf 878304193596047406) (lf 7969939304621831503942) (lf 1826967)) (node (lf 1477229061188665352) (lf 138550948364346) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16040911047) (lf 1044957718492545036) (lf 16040911047) (lf 16040911047)) (node (lf 9445859000902036996286) (lf 9002956938666584981512) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 107764085309460) (lf 13355786375)) (node (lf 11745452199) (lf 1135039060579942512) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069697294480) (lf 9150548925446248644652) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040943791) (lf 1044940128051331110) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3342701) (lf 990900775847247908) (lf 13892706443)) (node (lf 31339772796967) (lf 774704903452196892) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 9298239979323086733370) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135041812513980596) (lf 972886377539240006) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118759605141640) (lf 11543085091) (lf 9003074055346641010738) (lf 118759605141640)) (node (lf 11658900732827557789724) (lf 109962706092076) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 12987084341976450662432) (lf 74773166194696) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980598971) (lf 801715503818244104) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 963877534721294388) (lf 9002984000946279481426) (lf 319523)) (node (lf 119310502109321) (lf 136352864600136) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 108858027065364) (lf 136904835915977) (lf 136904835915977)) (node (lf 17249018081) (lf 972854491231715340) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13490004101) (lf 3359055) (lf 127556503011348) (lf 13490004101)) (node (lf 32439284441139) (lf 119856431841296) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 837768492375031860) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194345) (lf 107764958773298) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187981) (lf 3449251) (lf 1099005860212703268) (lf 1187981)) (node (lf 9076653869361651925142) (lf 8855247889082935050268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 1135039055815114816) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 990902975072010314) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143888187405) (lf 13423370312) (lf 8707809059874974351416) (lf 18143888187405)) (node (lf 680003) (lf 100067638165556) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 990866691188293640) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 1044909887320260616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100617059360903) (lf 900827140340645946) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698537163) (lf 136353804124246) (lf 14698537163) (lf 14698537163)) (node (lf 8255266891) (lf 134155384815636) (lf 8255266891) (lf 8255266891)) (node (lf 3260685) (lf 1062926485121433612) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 882798994848563212) (lf 90117)) (node (lf 1035927981531652258) (lf 963877535123947578) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1810635) (lf 131956428636256) (lf 1810635) (lf 1810635)) (node (lf 15906726059) (lf 122607492284452) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812045835) (lf 3227987) (lf 1098989367538040852) (lf 1812045835)) (node (lf 92487031319406406334308386) (lf 6641602564839673528336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995624981) (lf 9297996781644673400884) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 1004418177570586674) (lf 17248952553) (lf 17248952553))) (node (node (lf 1543675923) (lf 3219847) (lf 8117396146029278461990) (lf 1543675923)) (node (lf 66524279136309) (lf 837755298235498524) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 8265069196502723313736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077785) (lf 1062960575552520266) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6241361941) (lf 15033983072) (lf 8560280143281303289912) (lf 6241361941)) (node (lf 15369576645) (lf 12080283700) (lf 15369576645) (lf 15369576645)) (node (lf 1925315) (lf 105012755857420) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 8707628889501600137224) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3326245) (lf 990899679557025804) (lf 1597575)) (node (lf 129205167055019) (lf 1080973874818842696) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611341) (lf 8264952087519248678956) (lf 15906611341) (lf 15906611341)) (node (lf 132507057873069) (lf 120959097602084) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740957921293) (lf 3490139) (lf 909820588183601188) (lf 24740957921293)) (node (lf 1482805) (lf 1008885487811330064) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 1080962874132299828) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 111063829307466) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645083369476) (lf 878301992559493136) (lf 8707755008982864412714) (lf 10182981059645083369476)) (node (lf 855786745484361882) (lf 7896107269240841109532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12839492374438441861204) (lf 8265105228598277226574) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283625) (lf 1044957723592818776) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319067) (lf 900827139401121836) (lf 1062964973934575698) (lf 1319067)) (node (lf 8486466157489772093634) (lf 136351656640566) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676933) (lf 909804096918732812) (lf 15906676933) (lf 15906676933)) (node (lf 2105535) (lf 1062957273326649352) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13153632276) (lf 13221601413)) (node (lf 59926403915789) (lf 1008923977362178134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695889) (lf 1135001672419377196) (lf 1695889) (lf 1695889)) (node (lf 7584211047) (lf 107764958674982) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988677) (lf 3309923) (lf 1044936275599491108) (lf 11610988677)) (node (lf 3557072917) (lf 10469670940) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 1080966172667019322) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028083) (lf 127558315704424) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563860617) (lf 900827138327379996) (lf 8560181060790966075442) (lf 14563860617)) (node (lf 4362510365) (lf 8265123215508996046876) (lf 4362510365) (lf 4362510365)) (node (lf 778327) (lf 9150593984532266614870) (lf 778327) (lf 778327)) (node (lf 2056315) (lf 1099005867393450088) (lf 2056315) (lf 2056315))) (node (node (lf 6509830173) (lf 981891932828155950) (lf 9002983994349209714758) (lf 6509830173)) (node (lf 110514274869385) (lf 14630469696) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 12818087956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067521) (lf 8707854069482969071624) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 107764488011796) (lf 13356032135)) (node (lf 131403384971431) (lf 702640711002193936) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222141603906) (lf 9150485876150976970798) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 107764958707754) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3482023) (lf 972892974139195428) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 6641611578635998052380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 1117002666804314176) (lf 16711885001) (lf 16711885001)) (node (lf 7986896951) (lf 1044957722384859206) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537361555) (lf 13087653934) (lf 990899682509815864) (lf 10537361555)) (node (lf 516151) (lf 123156845821996) (lf 516151) (lf 516151)) (node (lf 843877) (lf 860280996443275272) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 1044909887320129544) (lf 16846119099) (lf 16846119099))) (node (node (lf 1466531) (lf 837769597188259894) (lf 8707854113463434182744) (lf 1466531)) (node (lf 128107668906121) (lf 131955220676686) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465828) (lf 122609640030228) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227907) (lf 747674506507878412) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 6789203536828359393292) (lf 155655)) (node (lf 1400875) (lf 1008913531397734458) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 138554572243056) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 14966882340) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3391829) (lf 1098997064119549972) (lf 5033517067)) (node (lf 100617462112403) (lf 810727103401459728) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327403610133) (lf 981883680853590068) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 1044940128856637490) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 3359103) (lf 1098986072358944806) (lf 5570256915)) (node (lf 1405189058732695604) (lf 9150422815860589019164) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9224371956382669815962) (lf 1117002666804412488) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943320) (lf 972892981051457618) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87971467575436) (lf 16912449571) (lf 9003056044246666379320) (lf 87971467575436)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 76972189581324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548161054703836) (lf 9002812823478508863496) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3162411) (lf 8117459182130410602508) (lf 1335443)) (node (lf 8633859947400709554314) (lf 963883583041880142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43435743043599) (lf 837764092986343468) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 127550328922148) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997285959254020) (lf 3342685) (lf 828760191729549348) (lf 9887652997285959254020)) (node (lf 3557187621) (lf 8265123208911926280208) (lf 3557187621) (lf 3557187621)) (node (lf 135804116164807) (lf 8265123228703135580212) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 115461875032146) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 107212048072720) (lf 8707908131370195288106) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 9298059818845317169180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 1008923970718318676) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 1044956072647655516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1826977) (lf 963877534184423468) (lf 1062968272469459032) (lf 1826977)) (node (lf 8486466157489704943750) (lf 113262180548666) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 972854491702034444) (lf 7047274567) (lf 7047274567)) (node (lf 2056383) (lf 8707754990291166740488) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 120952453365780) (lf 1543577607)) (node (lf 15906218125) (lf 1008926176385433690) (lf 15906218125) (lf 15906218125)) (node (lf 1843401) (lf 9150485875051465343020) (lf 1843401) (lf 1843401)) (node (lf 7449927759) (lf 909818390569893926) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 3309929) (lf 115461874925604) (lf 3154255887)) (node (lf 134702591025331) (lf 131951865233436) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426865737) (lf 9150485882748046737466) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104933028021) (lf 134153573490804) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14564139169) (lf 107212853379100) (lf 7969939293626715226162) (lf 14564139169)) (node (lf 8389140509) (lf 9298239962830412316700) (lf 8389140509) (lf 8389140509)) (node (lf 1827031) (lf 9298240000213807661152) (lf 1827031) (lf 1827031)) (node (lf 8255332411) (lf 630578717038575624) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319069) (lf 878301994975412276) (lf 9003056051943247773766) (lf 1319069)) (node (lf 128107668906183) (lf 16912449600) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738633) (lf 122606686879764) (lf 66527500738633) (lf 66527500738633)) (node (lf 8657969249) (lf 9003074032256896827400) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1188959098322862084) (lf 3457353) (lf 1044936275599491092) (lf 1188959098322862084)) (node (lf 11678351504) (lf 98965710602256) (lf 11678351504) (lf 11678351504)) (node (lf 120410953375891) (lf 819754093865517108) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657386792662171752) (lf 909832139498405930) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 1044953867785797668) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 6862999529118679597084) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 123151745450048) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 13087719478) (lf 8117459206319666413624) (lf 12550627475)) (node (lf 1564847) (lf 98967723868206) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 122608700948488) (lf 942187) (lf 942187)) (node (lf 68727732019293) (lf 801715503818375176) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10773348927598900822020) (lf 107214598209590) (lf 8707908158857985982556) (lf 10773348927598900822020)) (node (lf 50033081278475) (lf 14630469716) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621449416) (lf 120952655151124) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 107761535057932) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 7748461250260765179916) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 5637693504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810629) (lf 6862972516317008347180) (lf 1810629) (lf 1810629)) (node (lf 68727060930605) (lf 111063492804644) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3424599) (lf 1099005860212703252) (lf 11476787339)) (node (lf 102816619585683) (lf 1008885487811166224) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262711230484) (lf 900818887158333492) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8255332435) (lf 122608701341752) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3506559) (lf 7969822195638356869162) (lf 12013756563)) (node (lf 16711622837) (lf 963856087936139292) (lf 16711622837) (lf 16711622837)) (node (lf 53332555816989) (lf 9150566955237920948296) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445145505848) (lf 1044950575089516626) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120956816408716) (lf 810742495423397932) (lf 1044943978355294278) (lf 120956816408716)) (node (lf 98530627489893313900199942) (lf 12214337590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 860285394758287372) (lf 7047258149) (lf 7047258149)) (node (lf 1056879) (lf 8117396129536604045320) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3457327) (lf 8707836057283482812428) (lf 872488965)) (node (lf 3020251173) (lf 1135020368882270286) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 8264979109117012951084) (lf 16040714443) (lf 16040714443)) (node (lf 16175177901) (lf 134153237332004) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537246859) (lf 3440993) (lf 990889780730806308) (lf 10537246859)) (node (lf 64324987412517) (lf 94568469331996) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 1135007169977516086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867061) (lf 118760409915480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1499287) (lf 1135014318145765392) (lf 8117396152626348228658) (lf 1499287)) (node (lf 8389140539) (lf 963856087936303132) (lf 8389140539) (lf 8389140539)) (node (lf 139103053766813) (lf 1117012562409111636) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956054201) (lf 1098999268176199772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1826971) (lf 1008913530458210348) (lf 1062977068562481256) (lf 1826971)) (node (lf 57729259986953) (lf 123157785346106) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1004423672578670604) (lf 16577798375) (lf 16577798375)) (node (lf 1958111) (lf 9002920909869565952008) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 801731996492808212) (lf 9597689991)) (node (lf 61026049810471) (lf 1117015865977405536) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843345) (lf 1116987273641623596) (lf 1843345) (lf 1843345)) (node (lf 16175194319) (lf 1004421475300212774) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3244397) (lf 129755526299684) (lf 9731956871)) (node (lf 16376045746) (lf 6862963500321660567580) (lf 16376045746) (lf 16376045746)) (node (lf 12691900407449987498056) (lf 1116994970223018042) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9298276040563618513076) (lf 909835982755938374) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118759605141654) (lf 1080971123422527516) (lf 8560280139982768406578) (lf 118759605141654)) (node (lf 8388976669) (lf 100067101294636) (lf 8388976669) (lf 8388976669)) (node (lf 12986944728738600517664) (lf 860264503768612872) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980599027) (lf 8117197971152999383048) (lf 16980599027) (lf 16980599027))) (node (node (lf 1843361) (lf 98961684070435) (lf 9003056054142271029322) (lf 1843361)) (node (lf 15638012101) (lf 119860189937736) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 13154902036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 17249050865) (lf 107761534926860) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1188989885118226436) (lf 3260747) (lf 115461874925588) (lf 1188989885118226436)) (node (lf 16107552912) (lf 109960827043856) (lf 16107552912) (lf 16107552912)) (node (lf 981902380672499858) (lf 837768491032854580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192107241) (lf 1044940128319766570) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187983) (lf 3375481) (lf 1062970465587003428) (lf 1187983)) (node (lf 135801968418983) (lf 7896017197248293535772) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825607806998102042) (lf 1080987063388209216) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 972888576562495562) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 1335360) (lf 8117477220718175928376) (lf 14698373275)) (node (lf 1597507) (lf 123156980039726) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 909801897895477256) (lf 1990885) (lf 1990885)) (node (lf 8389566573) (lf 909801896485879816) (lf 8389566573) (lf 8389566573))) (node (node (lf 56628540203047) (lf 1080971125167358006) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 16912449620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742763) (lf 129755190755348) (lf 7315742763) (lf 7315742763)) (node (lf 3326217) (lf 972854491231846412) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 8707691942095406694412) (lf 1597573)) (node (lf 129204361732267) (lf 109964249694280) (lf 129204361732267) (lf 129204361732267)) (node (lf 1810573) (lf 810742495222071340) (lf 1810573) (lf 1810573)) (node (lf 13429788193594314407980) (lf 122609640030244) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 990883183660941348) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 9150485859658302554128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151174) (lf 927840484922605620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846332147) (lf 990896933730746424) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509587) (lf 878287698908119056) (lf 972885283060777002) (lf 46731190509587)) (node (lf 102816351084699) (lf 1116978477548437532) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 1008919572671791182) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554745) (lf 1098993770618060882) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221207) (lf 837764093187670060) (lf 990902981850005578) (lf 221207)) (node (lf 118211393167559) (lf 117659958689846) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 891817738975625228) (lf 15906709733) (lf 15906709733)) (node (lf 2105595) (lf 945863683014803464) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 9003074034455920082956) (lf 2483134469)) (node (lf 7315234859) (lf 131954482479188) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092016033906830) (lf 963864884029161516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 860285396503117862) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537279629) (lf 3539297) (lf 909828284765110308) (lf 10537279629)) (node (lf 7852204085) (lf 102265050841116) (lf 7852204085) (lf 7852204085)) (node (lf 53332287348821) (lf 900822184887844922) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582258228) (lf 120959433171036) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159239) (lf 13087506460) (lf 972885283597647922) (lf 12282159239)) (node (lf 3959791645) (lf 1116978477548601372) (lf 3959791645) (lf 3959791645)) (node (lf 16980353181) (lf 1135043453861691476) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302812229816) (lf 1062977062656868447) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627507527822) (lf 900827139535339566) (lf 8117513257211776352326) (lf 8191210140627507527822)) (node (lf 12101532535098123534344) (lf 13422362688) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911015) (lf 1062954524816015372) (lf 16040911015) (lf 16040911015)) (node (lf 2105473) (lf 8117540244724680163336) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 891810587452260372) (lf 11208351879)) (node (lf 11745452175) (lf 1135043458626453624) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 8855446056262632734764) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1062954526560845862) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3285391) (lf 1044943972181000228) (lf 11745222791)) (node (lf 31339772698647) (lf 8043555121041219354652) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 9298276008120105762874) (lf 14564384969) (lf 14564384969)) (node (lf 1135043461982748852) (lf 1004421477447696454) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269787) (lf 11544059948) (lf 891820490707484728) (lf 1269787)) (node (lf 11658900736126092673052) (lf 113261241024556) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101305049) (lf 105012487553032) (lf 15101305049) (lf 15101305049)) (node (lf 16846315739) (lf 107761266491400) (lf 16846315739) (lf 16846315739))) (node (node (lf 352291) (lf 981891933230809140) (lf 8560280157574954451026) (lf 352291)) (node (lf 128106595131529) (lf 138551887888456) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 122608834625556) (lf 136905372803301) (lf 136905372803301)) (node (lf 1157563659344281824) (lf 990868890009632780) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13490069641) (lf 3440975) (lf 129755526299668) (lf 13490069641)) (node (lf 32439284424723) (lf 123154966773776) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076883) (lf 7896044232040197341236) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974511) (lf 107764085678130) (lf 1974511) (lf 1974511))) (node (node (lf 10805715081) (lf 3473785) (lf 1099008059235991588) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 9297969746852769595420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 1135043453861691456) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 1004423676739420234) (lf 2039929) (lf 2039929))) (node (node (lf 2214830101) (lf 13826023502) (lf 8117540271112959230008) (lf 2214830101)) (node (lf 1614019) (lf 102266661453876) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1004423672310235144) (lf 1990887) (lf 1990887)) (node (lf 139105067245789) (lf 1062924286098178056) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893197963) (lf 138552827412566) (lf 13893197963) (lf 13893197963)) (node (lf 8255266859) (lf 105014500835364) (lf 8255266859) (lf 8255266859)) (node (lf 3293453) (lf 1098955282677268492) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 7305676342096147333132) (lf 155653)) (node (lf 1035923583015338118) (lf 981886984287633466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1941707) (lf 136354475212896) (lf 1941707) (lf 1941707)) (node (lf 16040943819) (lf 122607894986788) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3277139) (lf 972892974139195412) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 774698305040252944) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 900818886352961588) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974505) (lf 972882534818578482) (lf 1974505) (lf 1974505))) (node (node (lf 1812111379) (lf 3375485) (lf 891820489499525158) (lf 1812111379)) (node (lf 66524816023607) (lf 7896044218846057807900) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 9150512912042392404040) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 1062960569982378058) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6241361933) (lf 16107462768) (lf 8707854095871248138296) (lf 6241361933)) (node (lf 13490495621) (lf 117659824472116) (lf 13490495621) (lf 13490495621)) (node (lf 1925283) (lf 76972189450252) (lf 1925283) (lf 1925283)) (node (lf 1153060609606975724) (lf 7305712368694143107080) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1204363) (lf 3162407) (lf 1044942875085570060) (lf 1204363)) (node (lf 129205167022219) (lf 1117002671837872200) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970471896088716) (lf 9297969755648862617644) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 120952655151140) (lf 16980484331) (lf 16980484331))) (node (node (lf 80999653353768227677749252) (lf 3178845) (lf 972870983906312228) (lf 80999653353768227677749252)) (node (lf 3825639475) (lf 1116971880478834704) (lf 3825639475) (lf 3825639475)) (node (lf 119311441748119) (lf 1135006070466052148) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315731) (lf 111063828521034) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840616371454885892) (lf 878304191582781456) (lf 8117540263416377835562) (lf 83418980840616371454885892)) (node (lf 1126004372998078634) (lf 8043681221830785957916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12839366271999406669852) (lf 9298122896727891165262) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956283609) (lf 1062968272133914712) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1319063) (lf 927836092177694764) (lf 1098993770953605202) (lf 1319063)) (node (lf 7896134315035445444742) (lf 138550679928886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 945860934504169484) (lf 16443547845) (lf 16443547845)) (node (lf 2056439) (lf 1098986070345678856) (lf 2056439) (lf 2056439)))) (node (node (node (lf 107761535877253) (lf 3506487) (lf 108856349065236) (lf 107761535877253)) (node (lf 7315234829) (lf 1080981571400237142) (lf 7315234829) (lf 7315234829)) (node (lf 15101190345) (lf 900814489111822380) (lf 15101190345) (lf 15101190345)) (node (lf 7584211023) (lf 107763280371750) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611119757) (lf 3342691) (lf 1062950674377408548) (lf 11611119757)) (node (lf 7852171301) (lf 117658213859356) (lf 7852171301) (lf 7852171301)) (node (lf 66526426882121) (lf 1116994970222854202) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641320629) (lf 129755526979692) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14564139159) (lf 927848736091652124) (lf 9002902918560800620594) (lf 14564139159)) (node (lf 8389140533) (lf 9298140883638609985564) (lf 8389140533) (lf 8389140533)) (node (lf 778319) (lf 9150593986731289870426) (lf 778319) (lf 778319)) (node (lf 8389615707) (lf 1099008064269221996) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346513) (lf 1008913530592428078) (lf 8560280150977884684358) (lf 4362346513)) (node (lf 14564270279) (lf 15033172032) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 6375637012) (lf 1908841) (lf 1908841)) (node (lf 8658034801) (lf 9003001974662858768392) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 909828284765110292) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 702640712344371216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 7896134300734210031662) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 107763548807210) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143082815497) (lf 3506545) (lf 990907372917112868) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 7379481341585722294300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454570696) (lf 1135017065582231616) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986667575) (lf 1062958376529264710) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 12080021539) (lf 1044942878038360120) (lf 10537361547)) (node (lf 516143) (lf 131952938975276) (lf 516143) (lf 516143)) (node (lf 876645) (lf 860285394489851912) (lf 876645) (lf 876645)) (node (lf 9298289549712696230074) (lf 1062924286098046984) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10773132750418740527108) (lf 878304194132918326) (lf 9003002018643323879512) (lf 10773132750418740527108)) (node (lf 8560262138234951729288) (lf 136353267253326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 118760074313748) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260675) (lf 765688905285795852) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 7969795157547918180364) (lf 155659)) (node (lf 32438747504683) (lf 1080971125435793466) (lf 32438747504683) (lf 32438747504683)) (node (lf 13624713357) (lf 138555109113976) (lf 13624713357) (lf 13624713357)) (node (lf 15772246187) (lf 108864469516324) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3424597) (lf 1044956066809085972) (lf 9597722763)) (node (lf 133602945179827) (lf 8264961079325340647440) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 1008905279020466228) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 1062954527366152242) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 3383707) (lf 8707836071577133973542) (lf 5570453523)) (node (lf 12416639157) (lf 9297996768450533867548) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 1135017065582329928) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 1004421478253002834) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990879889489084556) (lf 16912769148) (lf 9003074058645175894072) (lf 990879889489084556)) (node (lf 47834058006599) (lf 136351522422836) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 860278797688422412) (lf 1876069) (lf 1876069)) (node (lf 1153060609204256988) (lf 882806691161636872) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8707754992490189996044) (lf 1597587)) (node (lf 8633913990596238000266) (lf 981897981551394894) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339945998) (lf 7379535393577343860780) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823917) (lf 127558314950692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652997286160605188) (lf 3318163) (lf 107764085309476) (lf 9887652997286160605188)) (node (lf 3557187605) (lf 9298140877041540218896) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 9298140896832749518900) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 122609640964178) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 882806693980209202) (lf 5838921751)) (node (lf 4362559541) (lf 927827290783072284) (lf 4362559541) (lf 4362559541)) (node (lf 123709890977949) (lf 1117010363385823316) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905641107641) (lf 1044957723861254236) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269911) (lf 981879287706239020) (lf 1098997069488488536) (lf 1269911)) (node (lf 1646665) (lf 12482936890) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1004421473555382284) (lf 7047274535) (lf 7047274535)) (node (lf 2023663) (lf 9002902895471056437256) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 127550328438804) (lf 2617319431)) (node (lf 129753983303820) (lf 1080983770423492698) (lf 129753983303820) (lf 129753983303820)) (node (lf 1974473) (lf 9298059827641410191404) (lf 1974473) (lf 1974473)) (node (lf 7449731119) (lf 945860936248999974) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 3342697) (lf 118760409858084) (lf 5301739535)) (node (lf 12349513906) (lf 136349911810076) (lf 12349513906) (lf 12349513906)) (node (lf 66526963769417) (lf 9298059835337991585850) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641205941) (lf 134153572876383) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14564139145) (lf 963877533110681628) (lf 8117540267814424346674) (lf 14564139145)) (node (lf 3557138461) (lf 9298275991627431346204) (lf 3557138461) (lf 3557138461)) (node (lf 1827023) (lf 9298276029010826690656) (lf 1827023) (lf 1827023)) (node (lf 8255266907) (lf 6272523563778688778248) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805813393) (lf 878304193998700596) (lf 9003074066341757288518) (lf 10805813393)) (node (lf 119310502125705) (lf 113263120072776) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 122606955347988) (lf 66528037642313) (lf 66528037642313)) (node (lf 8657969217) (lf 76968230027276) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740205138888510980100) (lf 3162443) (lf 1062950674377408532) (lf 9740205138888510980100)) (node (lf 16107552940) (lf 100065222246416) (lf 16107552940) (lf 16107552940)) (node (lf 133605092909203) (lf 7896026217641687826484) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723052) (lf 909820589593149482) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 3309941) (lf 1062968266563715108) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 810733699129049116) (lf 101717107859607) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 136347495596096) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130743) (lf 945866985240674378) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 12483584058) (lf 8707755016679445807160) (lf 14698111123)) (node (lf 4362543137) (lf 11677466670) (lf 4362543137) (lf 4362543137)) (node (lf 106994141370981130044981282) (lf 891787499385962504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615725) (lf 828737101985251336) (lf 8389615725) (lf 8389615725))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 9003056064037875679324) (lf 88255274414894044026257412)) (node (lf 58829174300683) (lf 15033172052) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925227) (lf 122610311200788) (lf 1925227) (lf 1925227)) (node (lf 3178761) (lf 891789696731217932) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 7969822179145682452492) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 119859854393408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1941701) (lf 783720897457799212) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314408036) (lf 111057050353700) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3473751) (lf 1099008059235991572) (lf 11476885643)) (node (lf 133603213631667) (lf 900799095949033488) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 7896107282434980642868) (lf 1761367) (lf 1761367)) (node (lf 8255332403) (lf 1004411580903374904) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 13086916643) (lf 8707691958588081111082) (lf 14161240211)) (node (lf 136351858475188) (lf 981870486714056732) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605909) (lf 9298140907827865796680) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955257345633878072) (lf 1044957723190165586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120957017759884) (lf 878300894926897196) (lf 1062958376864809030) (lf 120957017759884)) (node (lf 98531217785703672605851654) (lf 109963377180726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 107764958461964) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 8707691939896383438856) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 8560280119092047478796) (lf 1409359877)) (node (lf 24741897609229) (lf 117660831105108) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197967) (lf 9297996777246626889772) (lf 13893197967) (lf 13893197967)) (node (lf 16980484325) (lf 134148203995172) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988683) (lf 3473761) (lf 1044932977064558628) (lf 11610988683)) (node (lf 64324987412501) (lf 95667980976156) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 8265105215404137693238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306045013) (lf 122610043617368) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1761431) (lf 10469269532) (lf 8707691962986127622194) (lf 1761431)) (node (lf 3959857197) (lf 981870486714220572) (lf 3959857197) (lf 3959857197)) (node (lf 16980386013) (lf 1135026961187029076) (lf 16980386013) (lf 16980386013)) (node (lf 136904835801273) (lf 1098999263142862940) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237135) (lf 1135014320024813612) (lf 1099005865581510760) (lf 1237135)) (node (lf 57730333745161) (lf 131953878499386) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1044940126306500620) (lf 15638257863) (lf 15638257863)) (node (lf 1958079) (lf 8117513223126915891208) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 828753594659684372) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 1135030264486920288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1974417) (lf 1135001672419541036) (lf 1974417) (lf 1974417)) (node (lf 16175194287) (lf 990896932522786854) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3260781) (lf 134153572876324) (lf 11745239183)) (node (lf 16376070325) (lf 774704902110019612) (lf 16376070325) (lf 16376070325)) (node (lf 136904298930391) (lf 1135009369000935482) (lf 136904298930391) (lf 136904298930391)) (node (lf 1135043461982863540) (lf 1004413780866187334) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118759605059720) (lf 1116999920441557020) (lf 9003001997752602951730) (lf 118759605059720)) (node (lf 11658630516849915559964) (lf 102266124582956) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 106390194929471084095537184) (lf 630578720997998600) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599019) (lf 8707493781512778776584) (lf 16980599019) (lf 16980599019))) (node (node (lf 15100813457) (lf 98961684193332) (lf 9003074068540780544074) (lf 15100813457)) (node (lf 13490495625) (lf 123158724870216) (lf 13490495625) (lf 13490495625)) (node (lf 13282196222757368004680) (lf 13154115604) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 17249050849) (lf 891789696731086860) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13490004103) (lf 3293515) (lf 118760409858068) (lf 13490004103)) (node (lf 16107536528) (lf 9664364560) (lf 16107536528) (lf 16107536528)) (node (lf 1089988771729391762) (lf 7379535397975390371892) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194349) (lf 1062954526829281322) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3408249) (lf 1098999263142838308) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 8043591149838238384156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 1135030259721961536) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781943) (lf 1004421477716131914) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 548928) (lf 8707773031077955321912) (lf 8043618171440365453450)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 972852292678778888) (lf 1876163) (lf 1876163)) (node (lf 8389501021) (lf 972852292208590856) (lf 8389501021) (lf 8389501021))) (node (node (lf 10847144907794593103878) (lf 1135014320695902262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519691862294538) (lf 123159664394326) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960523) (lf 129749620613140) (lf 7449960523) (lf 7449960523)) (node (lf 3178765) (lf 990868890009763852) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 891820487754694668) (lf 1138823)) (node (lf 102815948431499) (lf 963880284506996808) (lf 102815948431499) (lf 102815948431499)) (node (lf 1941645) (lf 7379508371979579588652) (lf 1941645) (lf 1941645)) (node (lf 13429788191944845590572) (lf 118760074313764) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 3293529) (lf 828755793682972708) (lf 1155085)) (node (lf 8929043885775664726162) (lf 7896134284241535614992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 963869282075836468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 108864806051910) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 13087408144) (lf 990899681570291754) (lf 46732801187861)) (node (lf 138001260109995) (lf 1134992876326354972) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 1117005965339295822) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456473) (lf 1099000918718709842) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 221199) (lf 878304193461829676) (lf 972892981387001938) (lf 221199)) (node (lf 127008023060679) (lf 119858981978166) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 891789698409218060) (lf 16443580645) (lf 16443580645)) (node (lf 2105591) (lf 972885280779075592) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 91262015537172) (lf 2483200005)) (node (lf 59926403964941) (lf 136352529055828) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695945) (lf 981879282807078956) (lf 1695945) (lf 1695945)) (node (lf 9298240007368016167084) (lf 1004400584578973734) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11611021453) (lf 3162467) (lf 945857082320945188) (lf 11611021453)) (node (lf 31339638464533) (lf 10469507100) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603593) (lf 102260219052090) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434528969722038816768052) (lf 122610312052828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 990899682107162674) (lf 14429642887)) (node (lf 8389091373) (lf 1134992876326518812) (lf 8389091373) (lf 8389091373)) (node (lf 1135030266232520860) (lf 8265123247394833252438) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9187586568371679461560) (lf 1062977070374420584) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 927848737299611694) (lf 8560235114981610897478) (lf 1318945)) (node (lf 13490512069) (lf 13825065024) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1062926485121916940) (lf 16577781959) (lf 16577781959)) (node (lf 8658067577) (lf 8707836055084459556872) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 972875381952888852) (lf 13355835527)) (node (lf 16040452267) (lf 85771570872336) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 9150593961442522431532) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1098983323579875366) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3375473) (lf 1062958370958917668) (lf 13892706439)) (node (lf 65424767508519) (lf 8264916049926136627228) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885015) (lf 109956800512064) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 990900782491205702) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 11543273516) (lf 909834889216999480) (lf 3959660571)) (node (lf 1564735) (lf 11543412780) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 74773166325768) (lf 17248821465) (lf 17248821465)) (node (lf 16846315707) (lf 891787497707831304) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 1008913530995081268) (lf 9003002015344788996178) (lf 417827)) (node (lf 15638143177) (lf 13825114190) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 111063492804628) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162371) (lf 1044912086343385100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 900799099506311300) (lf 3457359) (lf 134153572876308) (lf 900799099506311300)) (node (lf 63225878470707) (lf 131951059927056) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327403610195) (lf 8043618184630142189620) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175177961) (lf 122608701292594) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187977) (lf 3506553) (lf 882806693174902822) (lf 1187977)) (node (lf 9076653868811560468630) (lf 6863008536317934354460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 927851480038883400) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440295513) (lf 1044946177043005514) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214830093) (lf 1597524) (lf 8560262128882793775160) (lf 2214830093)) (node (lf 1630403) (lf 12080119860) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1044940126038065160) (lf 1892547) (lf 1892547)) (node (lf 141304224719085) (lf 1098953083654012936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005338427527) (lf 927848738104918074) (lf 127005338427527) (lf 127005338427527)) (node (lf 14698504331) (lf 123159932829786) (lf 14698504331) (lf 14698504331)) (node (lf 7181262891) (lf 122606686879780) (lf 7181262891) (lf 7181262891)) (node (lf 3326221) (lf 6272640659568023879692) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 7969759128750899150860) (lf 286725)) (node (lf 1035927981061849222) (lf 981891933633462330) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663117) (lf 138553498501216) (lf 1663117) (lf 1663117)) (node (lf 16040943787) (lf 13154902052) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3342675) (lf 990907372917112852) (lf 5033271307)) (node (lf 92487031319405306755432466) (lf 8264916043329066860560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 98961684168756) (lf 64327672078421) (lf 64327672078421)) (node (lf 2105585) (lf 990896933328093234) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 3391869) (lf 945863685028069414) (lf 3422724115)) (node (lf 66524816023605) (lf 8264979100320919928860) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 981894675970031688) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528305946681) (lf 1098989372571549770) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572230797) (lf 16107724912) (lf 9003002001051137835064) (lf 121506572230797)) (node (lf 15369543813) (lf 119858847760436) (lf 15369543813) (lf 15369543813)) (node (lf 1990851) (lf 122604941901836) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975708) (lf 7969795155348894924808) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1062957273595084812) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1135017070347386952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 6863008545114027376684) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 122610311200804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652990688889487364) (lf 3277149) (lf 990885382684229668) (lf 9887652990688889487364)) (node (lf 31339638579237) (lf 1134986279256752144) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 8265105214304626065460) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315699) (lf 122609104093258) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645553156100) (lf 900827137522073616) (lf 8707836073776157229098) (lf 10182981059645553156100)) (node (lf 1126004372998078618) (lf 8265042150715703230492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 8265123242996786741326) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283577) (lf 1062968266563772504) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319055) (lf 107213927120940) (lf 990910678431400024) (lf 1319055)) (node (lf 8486430125394151096454) (lf 12482773050) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008067021611204) (lf 1004418175020449804) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056431) (lf 7748524298456525225992) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3211577) (lf 115454224138260) (lf 1105927)) (node (lf 11611234445) (lf 1117010368419266646) (lf 11611234445) (lf 11611234445)) (node (lf 13893181585) (lf 7896107278036934131756) (lf 13893181585) (lf 13893181585)) (node (lf 7584210991) (lf 122608701194278) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 3178857) (lf 1098979471933243428) (lf 6346382602072256233604)) (node (lf 7852171285) (lf 119857237147676) (lf 7852171285) (lf 7852171285)) (node (lf 53332287332425) (lf 1135009369000771642) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 129755526299743) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458889) (lf 85767544397852) (lf 7969903264829696196658) (lf 12416458889)) (node (lf 4362444829) (lf 8855446047466539712540) (lf 4362444829) (lf 4362444829)) (node (lf 1843423) (lf 9298167939321234718810) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 1099008059235991647) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830161) (lf 1080971124630487086) (lf 8707854103567829532742) (lf 6509830161)) (node (lf 15638012103) (lf 16107044928) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 14965571604) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034785) (lf 8707908112678497615880) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3375433) (lf 972878680487821332) (lf 1122313)) (node (lf 11745468561) (lf 8264843985735028801552) (lf 11745468561) (lf 11745468561)) (node (lf 102158438002440724053245970) (lf 6863008549512073887796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 122608701227050) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 1098993765584617508) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 963883575726948416) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 1062958370959122502) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 12080144436) (lf 1062957276547874872) (lf 12550643867)) (node (lf 1564859) (lf 136350985551916) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 107764958429192) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 1098953083653881864) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927599370608674) (lf 900827140072210486) (lf 8707908156658962727000) (lf 10773348927599370608674)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 122610042732564) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 801717702841630732) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 9002812825677532119052) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1135014320964337722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832722061) (lf 6641611587432091074604) (lf 14832722061) (lf 14832722061)) (node (lf 9224444023324234301610) (lf 108858027065380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3359063) (lf 1062970465587003412) (lf 10403029131)) (node (lf 102816485367955) (lf 837748701165731856) (lf 102816485367955) (lf 102816485367955)) (node (lf 12544308438262711230546) (lf 1080962874132135988) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7852679219) (lf 107764958822456) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3408255) (lf 7969795174040592597034) (lf 12013723795)) (node (lf 136901614297269) (lf 900805692213428252) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817045) (lf 8043744296414825070664) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950812216) (lf 990907379560972370) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120957017759898) (lf 16912449603) (lf 972886384317235270) (lf 120957017759898)) (node (lf 56630687948871) (lf 138550545711156) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315726437) (lf 1004393985764278284) (lf 7315726437) (lf 7315726437)) (node (lf 1056891) (lf 7453313342881852227592) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 8117513225325939146764) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 1008919579315667022) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 837764094328520748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980517101) (lf 129755190755364) (lf 16980517101) (lf 16980517101))) (node (node (lf 86321394720907) (lf 3375457) (lf 891810587452260388) (lf 86321394720907)) (node (lf 7852171315) (lf 9150593946049359642640) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002144061571270) (lf 9298167918430513791028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306159701) (lf 118760409858111) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237139) (lf 981891930814890000) (lf 7453313365971596410930) (lf 1237139)) (node (lf 4362559533) (lf 8265069172313467502620) (lf 4362559533) (lf 4362559533)) (node (lf 16980353243) (lf 1135024762163740756) (lf 16980353243) (lf 16980353243)) (node (lf 141303956185305) (lf 1062970465587028060) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269903) (lf 981891932693938220) (lf 1044956072983199836) (lf 1269903)) (node (lf 57730333745223) (lf 117660227125306) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 990896930777956364) (lf 6912794663) (lf 6912794663)) (node (lf 2023647) (lf 8117477194329896861704) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 129749620129812) (lf 4764803079)) (node (lf 1433647) (lf 1135026965952036954) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 963864884029325356) (lf 1646737) (lf 1646737)) (node (lf 16175194347) (lf 1004418176765280294) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3178861) (lf 120959433146404) (lf 5301985295)) (node (lf 134152768102578) (lf 138548935098396) (lf 134152768102578) (lf 134152768102578)) (node (lf 12691792317210438565960) (lf 963872580610719802) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664461493) (lf 134155385471092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165808402568) (lf 981891931620196380) (lf 8560262125584258891826) (lf 101165808402568)) (node (lf 8389042221) (lf 95669054717996) (lf 8389042221) (lf 8389042221)) (node (lf 1843297) (lf 9298276037806919712880) (lf 1843297) (lf 1843297)) (node (lf 8255266875) (lf 882782501905465352) (lf 8255266875) (lf 8255266875))) (node (node (lf 15100813469) (lf 900827139937992756) (lf 8560280153176907939914) (lf 15100813469)) (node (lf 128106595147913) (lf 13422461000) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 122607492284436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8657838145) (lf 747674506507747340) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188989884648439812) (lf 3195211) (lf 1098979471933243412) (lf 1188989884648439812)) (node (lf 131953073684624) (lf 102264245534736) (lf 131953073684624) (lf 131953073684624)) (node (lf 133605361344659) (lf 8855256909476329340980) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200723048) (lf 972882534281707562) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 3342709) (lf 1098997064119549988) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 138546787287104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 945866978798223434) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 13087752250) (lf 9002902921859335503928) (lf 12550627467)) (node (lf 8657575993) (lf 113261375242286) (lf 8657575993) (lf 8657575993)) (node (lf 1892581) (lf 1004411577682149384) (lf 1892581) (lf 1892581)) (node (lf 8658067573) (lf 107761266622472) (lf 8658067573) (lf 8658067573))) (node (node (lf 1368103) (lf 981891933365026870) (lf 9003074085033454960744) (lf 1368103)) (node (lf 12175328519692063694914) (lf 16107044948) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255283307) (lf 127556167467028) (lf 8255283307) (lf 8255283307)) (node (lf 3211529) (lf 909804095509135372) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 8117396131735627300876) (lf 1204357)) (node (lf 102816082665643) (lf 123158389325888) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613965) (lf 6715425585324827770924) (lf 1613965) (lf 1613965)) (node (lf 110016824881924623630630956) (lf 115461539381284) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3490135) (lf 765703198936973348) (lf 13624369291)) (node (lf 133603213598867) (lf 7896107262643771342864) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 8265042163909842763828) (lf 48934106587207) (lf 48934106587207)) (node (lf 7718199347) (lf 1004418177973239864) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 119859854393379) (lf 891820489767960618) (lf 14161436819)) (node (lf 1531963) (lf 1008892084880932892) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 9150593976835685220424) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554793) (lf 1062964973599031378) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270359) (lf 878301994438541356) (lf 1098987173883838534) (lf 270359)) (node (lf 98531217821732469624815622) (lf 113261912113206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 107761535541260) (lf 7315693605) (lf 7315693605)) (node (lf 974959) (lf 9002839845076273135624) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 8707854071681992327180) (lf 2483101701)) (node (lf 59926403964965) (lf 119859854393428) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 900814488306450476) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 134155384815652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321394720901) (lf 3490145) (lf 1098976173398310948) (lf 86321394720901)) (node (lf 3825639461) (lf 98966515908636) (lf 3825639461) (lf 3825639461)) (node (lf 9076798001593970114710) (lf 9150666024534118629430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305913909) (lf 120959433146431) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 10940022812) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 3959857181) (lf 1008892084881096732) (lf 3959857181) (lf 3959857181)) (node (lf 15101304989) (lf 1117015860944044116) (lf 15101304989) (lf 15101304989)) (node (lf 9445854497302812360920) (lf 1099000919389798492) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1564823) (lf 878301994572759086) (lf 1099008064604766316) (lf 1564823)) (node (lf 1477237858288345158) (lf 136351925076026) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 15638257831) (lf 1044912086343999500) (lf 15638257831) (lf 15638257831)) (node (lf 1827007) (lf 8560235080896750436360) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 107763279904788) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 1117024662070427760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079569) (lf 8265105209906579554348) (lf 16175079569) (lf 16175079569)) (node (lf 16040943823) (lf 1004423674323501094) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3309933) (lf 972886377069330468) (lf 11745222795)) (node (lf 1499191) (lf 7379472334386467536924) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 9298167921729048674362) (lf 15101272279) (lf 15101272279)) (node (lf 1117027414004498612) (lf 1004418178912763974) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 972878685320429704) (lf 1135014318951071772) (lf 9003056040948131495986) (lf 972878685320429704)) (node (lf 11658900736126495391788) (lf 11543248940) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 12987084341976450695200) (lf 105012487421960) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599003) (lf 74769206771720) (lf 16980599003) (lf 16980599003))) (node (node (lf 303139) (lf 107214463991860) (lf 8117540285406610391122) (lf 303139)) (node (lf 128107668906181) (lf 131954818023496) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 14966882324) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249018097) (lf 945832893064839180) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907717) (lf 3342667) (lf 120959433146388) (lf 9731907717)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 1089990970752647314) (lf 7600896326860307644468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194345) (lf 1062972119015325738) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3424633) (lf 1062977062656868388) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8264952078723155656732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 1117024657037197376) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 990902981514461258) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1597504) (lf 8117513249515194957880) (lf 1286173)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 990896930509520904) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658419804) (lf 990866690986508296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10847144912192639614982) (lf 900822190994817082) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 131955757547606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 129757338238996) (lf 7449960491) (lf 7449960491)) (node (lf 3244301) (lf 1044912086343516172) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 945863683283238924) (lf 1204359)) (node (lf 129205167038635) (lf 981894683016511560) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906611397) (lf 7600869300864496861228) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314358828) (lf 118753631862820) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559947) (lf 3359067) (lf 107763548373028) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 963849490866536464) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 981883680853753908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 108864805265478) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 878297594512916496) (lf 1044942877098836010) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 7600959364060951412764) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 1135020364117213262) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 990910678095855704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 188431) (lf 107213926957100) (lf 990907379896516690) (lf 188431)) (node (lf 118210990497927) (lf 123157516910646) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 1004411577950584844) (lf 15638241477) (lf 15638241477)) (node (lf 2105583) (lf 990899679288590344) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 97859890610196) (lf 9463472261)) (node (lf 3020201997) (lf 138551552344148) (lf 3020201997) (lf 3020201997)) (node (lf 1843407) (lf 1008900880973955116) (lf 1843407) (lf 1843407)) (node (lf 1957999) (lf 860288695038050342) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 3228003) (lf 972878680487821348) (lf 95118293049477)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882133) (lf 981886979388473402) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676543674628493180980) (lf 127556503724136) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 1098986073164251186) (lf 14429905047)) (node (lf 8389091357) (lf 8265105201110486532124) (lf 8389091357) (lf 8389091357)) (node (lf 794719) (lf 9150566962934502342742) (lf 794719) (lf 794719)) (node (lf 9445854497302006923448) (lf 1099005860212703295) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 2214830097) (lf 107214061338670) (lf 8117540278809540624454) (lf 2214830097)) (node (lf 119310502125765) (lf 688192) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1098983321835044876) (lf 16577781927) (lf 16577781927)) (node (lf 8658067569) (lf 9002983960264349253640) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 1044932977064558612) (lf 11208417415)) (node (lf 11745419407) (lf 6641530507245635469328) (lf 11745419407) (lf 11745419407)) (node (lf 63228026200147) (lf 9298167914032467279916) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 1099000915765919782) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3441009) (lf 1098987168514752548) (lf 13892968591)) (node (lf 30239992635415) (lf 9150359765465805717532) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 963880277192015936) (lf 15101272265) (lf 15101272265)) (node (lf 8121147479) (lf 1004423676470984774) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 13087637548) (lf 945863686236028984) (lf 6107144219)) (node (lf 532543) (lf 117659287601196) (lf 532543) (lf 532543)) (node (lf 15101272225) (lf 860278797419986952) (lf 15101272225) (lf 15101272225)) (node (lf 16846250203) (lf 909801896485748744) (lf 16846250203) (lf 16846250203))) (node (node (lf 1368227) (lf 1080971125033140276) (lf 9003056058540317540434) (lf 1368227)) (node (lf 14564270217) (lf 117661569302606) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803273) (lf 111057050353684) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 1062926485121302540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 3490127) (lf 1044943972181000212) (lf 1138699)) (node (lf 63225878437907) (lf 136349106503696) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972369429) (lf 8264979113515059462196) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248952557) (lf 1004411580500721714) (lf 17248952557) (lf 17248952557))) (node (node (lf 1319057) (lf 3539321) (lf 7453313359374526644262) (lf 1319057)) (node (lf 1515577) (lf 837755296893321244) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 7896134315027861192776) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440295481) (lf 1044946171204460618) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946329101) (lf 14362894422) (lf 8707836081472738623544) (lf 1946329101)) (node (lf 1663171) (lf 109963242962996) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1062954524547579912) (lf 1892515) (lf 1892515)) (node (lf 141304224719069) (lf 8707610875103090622472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 127005875298439) (lf 107214866645050) (lf 127005875298439) (lf 127005875298439)) (node (lf 8634058124478159274122) (lf 131956025983066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 105014769303588) (lf 16040960235) (lf 16040960235)) (node (lf 3375377) (lf 6789149493632830849036) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p34657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8a1d2c37d074911de1c08476895f152c25744b18a9612c22b0c5470ac1142e2a4850a8a0f152428345058a921412284c5490a114be61be92f8a5e70c4497952ed89b64bb2952c38125494a3e0f0928ea443152c910524d83c64932916c3692459186e0ef861a840b1704102480f901e0682981c41d03254c0642288979172225a421c8f910854bfe10b8322a217059c0c55057a0ae442a97ec25b012608aa97dc6210c56162a97cc0630b820eaa97bc1e30eb21d4c15040d781b6035c01752f58afa008c93052f386d21bb409982f8a5e314fc3e78554a5df4bbc23e848b20e54bbe8ce848520e9441e3ab85330f0d11d61c08474a0af441c2429056a5db04d496152eb890a467a974c4852341034606881baa5cf1f1c2a192e308ba227c450890d121222bc448815b032e1272972c59b0bcd4b8e0b0875108ba13ba970c1d1029d4b7e3ac8324a5bb088c19250cfa196410c24190ce8ab314fc2ac52db899212fc5fa438980820e2296cc54b0a8e139296bc5b70bcd4b56328864f0b154b4e1b4813305e94b4645988f791f223da967c53f038614742aa52cd8b6e178a965d07d235a11fc8d252c98f3a1e943c144758d5211d2963c1650162062a962c7d30c621e12961c54b0de60e7425a4475822e11d26a2c5170a3a3512960c15f08ba13b295fc37f0c1a162a95ec24724294aee2a384df03a61f542b0432786ce0c9a95cc1a3035a053a95bc47708e204e426d84b4a56b06ac0dc814ea5674a7c958c1cb035a063a957d2a3254d4ab6865847b21994aae150802f04424aa60b78328a54f015c10352a58a92152c23852a38b7e16ec3dc52a1842e0c92142c1dd05094a7e0e5814ea53b2cec669833119d94a6e3ac8326a4a31f4c9285299870211d2465c5ab009e175403788cb0fe322b43f8415783a2055a94bc13305f544660ef85b7040520c633791191061095e0658256a52b073429d929086530d9c194529386ce1d64194529182ce0642947c60d013208b2946c65d0cb2162a945c1db010a0852944d1a90766463a943c43307fd4a1641587f4a5071e943cd873ea50304d4259527f834606b40a8527d86ce1a6c34f8324a4f7076c04582149f73068c0d681569f6b042401e82c9090a488c65fd21b0245202e456880a905b1a0c33c87b8905320a424684831f7120a67da84851f8920062bc857b0ec91b8e2e08cbe83fb1eac3d381fd04c9056e26485548257071c3e5853f0c8e0d940658317115e22d448688e3101a20c4485880111c249e412b80ed01de19b4337820b0b5a013404280330be6163c10a882f105a22b447887e9117e20a4008856d03ee04ac37181a10f32056c3a18328a4f3191c1b280cb04a949de29f87cb0aad481e2ca9206a4eb165c2f981db010a48dc109882b103149ce93187d10f7149c61be854d0a960eaa38fc71f0e621ee2937c08b042520de480883682b305642cc8597236d0566869859521a905560aa81a502b149b608b847885c70d8c171525586be4952102c1df00c60984102526b85ce32fa934c90d1061499e09a8156a4cb446443c52638eaa1d4c2c5526183be081265fc1df197d497e2ce872b0bc549763ab85330f11496e0af84f0a4b314fc0e492550aae495e42b88b7917222da92ac1c906e1494e1b3876124a3193c3dc524f8a920d9c3b187b8a49b1aa408b829c832b1a642c586e90dad064e0c981a3032948e62b692390c39492e2c981eaa49316bc0288396a48f206c3f7c9030fdd4916162824103d9460685f82c52301490e027806e8e831d643dc473d8e821e7439e52418fa61e0a91fc8d3103948f63b8861ca47715b491cc8cf120222f291bc1d70076090c0f652358be21862919c1cb02a5234e47888d2a4630b14917c7730d7d48b637b813f05f148ae07e807ca453007400a807c90db21b44808818a44f1a9c3b1829ea44b12140848124a447166416481eca4431bdc09f84b2a43f070c0d08555101a2434457521d824a486e40f880991b6202290cc86d12021fd2479c7170e461ee2420c841121a23ca90bc7570a0d485604880c68c3f1c7439787b88c3716dc176805f040d159630f85650c35484e2f8861ca4230dec1eb8388a41f162c330869b0f71429e2a6865f08751e3611d90a68f171e2c3cd878ca41b10f4560520b82660c340a740078476001a904c7990cde242c88cc90d11b92176480886c8fbf1f7c42e482b920220aa003c007000617cc10948c9826a06ea442c5f30be244623f3c7e711091f863f088c8a40f1dcc30e483d8fce20f242fc7e110bd220e43888f1110520e61bd8388904f209c4818838a40b1874901c86d1202233a900c903104d21d634285e48fd71fac43a48259202209241dc83b11e220b28ffc8b523fb238c40051fb827204f4017413b827604dc01751f9826204bc01751f7819603ba65fc063040d1b6e049825b045d1b5636d85730da92e8e65f830706022e8a65fcbc906062e4a618ccbf06820cb46188c330a1e30ba65fd1f7197e0cd461e850f187d32fe660850f197d47de61c8aa5866a32f254fcaa51546130c54f51f5875210f41d551f3834a06b40c851f1834e06bc0c85137a30e0b1486041e983ae07a27e6cfcd05760a9415b90b69f9b3f3415782c521553f3686382ab226d3d268f88f49006600dc7e64f49a3e23d5c01d8f48a3e300d401c803d1e95) (ReplayFast.packedGroup 6 0x14e40e792908bd723049c845e98bd215bc2f5535d819a06fc9ae93d3a3fe03b29e8c167272d4f3e10b8328a79b00fc06353c7a78e05b414c53cb809a07da9e3d24d278e0a6a9e4c1c326b94f1e3538506a78b1e9491382f8a78704dc17a442d885a4f0643e88b4a77f031494853bd85ea1bc414f53bb818a062a9dcc13f09694ede09a84b4a76b0e041bf8504a767059c0c753b18dca0b8a9a9c3fd02e2142243dd35310f54ebe03380eea5c74b8c07752a1809a16b495053ad82be13ba417c011105d4de61b39378a757033c1059374a75304cc0a953a78ae2160436b53a58b3a1b5a9d1c8e10cd54e8645088b0a73f4c7c93d539d819a03b29cdc66304e54e6609a84b6a72f085c949539582c60594017539382d206429c8c8dd0cd94e3e0b39292a71b169436b53738c8e032c45788b524d247f4470927926e603b29c5c79d0f4a1e229c4c61d270f1ff446c5385818a18ec94881910f1205949c1c755045e09329c0c7590f114dfe3178788a6fb1bbc3dc537b8c9a10b29bcc75d064e4dde35187b8a6eb193412a5373847a19b29b8c7e110354dbe42b88b70ab14db6305822ea6d71d8419453698eae14ac3c453678c221e229b2c7dd26c720640f65361819603b29afc7ad04c94d7628f87c10aad4d6e31d87590faa4d6629a8788a6af180c11453558b4a20e2464c54b11914d4e449849ea4cf135c933530ba61619b2468c7e111a14d468ff8558a69f06d40a7534d83a615829a5c21b0c1d4d26067842ea68f1d8c285534589824d0e1c693418dca04b424f533f82660be298bc645262d4cf6066842f076619ba99dd0070486449a99cc16109e14cde0d381b502a14cd62db933380ae4982998c5b724c14cbe0b48508a65b17041d4532b8e8a13c2994c3f90a114c9e2cb9325848648dc991d23f0c394c7698e842ca64305cc3b185088ce31eb425a466b8ce21e4c335531f9006215a98ec3e708494c6e45b8834a63305540998314a62f033421653158b3a179a989c8e10cdd4c463ab8508a61f19141c6842ea61b2164473530ba5ce1562955d2ab00f94c260af8745260f117427752ff8aae4b9e45b88e4a5c721e43ff52dd8b6e4a9a965c0ef100a19ba960c74509dd4ade98292afa3fe03ba955c05300aa06ea950c01110294a5e2cd85e2a50f06844624805900a239a93ac39b096949be06680eea4b71f0428f8554a4b3045c354829e82570d9c095525183c64aaa925c37f250d48f61c092b6a43f14fc90f52318dbe4b9a911c369252d232e1d988caa3ef077c95751f5a5de4b2a7dac5412581056e3e3815a9227166491849118b2a48f2487c35f24b124361b392fe92171504971490986d64b72483c75524a1095e1b2825692070dac950490183ae3ed247cc24324e923c62fe926e91c7150492d48b9807a488a456c1d724950a060ee828083cb075c0f2437186be0dc212ac36504a908460ed8210842b076c10a421383b6084a1fbc37707ed228e0e291f68aaf14fc2ab439186ea0e421cbc375072d0b961b182e483ef07640fb41f583b207d21f9c37707e507ae0eb81ea83cf075c0f3420f83b6083a0f6c1d703d90a1e0ee828685070774141485b86fa47d2233c37908cd0e4e1ba8392872b0dd41ca439986ea0e62231c37908c511961bc846489db150427644f18a8213c2216c5450859204642d881090b3216c42c480590b620120d0c8b9034121fe45c887e909f22e445148039172200a411c84f10451ff642787fc8fe7213c3f94011915a0042454c8ad11512276456889c8ff722b43fd48e191c6238243ec8e310f921ae471886a9067238c419488d91f22232449c8f9112521a647c886891d7242448348a192122282445c9091115230648688c08fd324343f4489f921a227a447c90d111d21e6486887891b7236c47548a791b6229a44dc8db1135213646d884c9097236c425487191e221c23fbc8f10fed211e4818846917b240445e47dd92021f72440c90111011e664878798918b244c3cc48c392221e62460c90b0f3115b6460856c917f22fc2b648bd917a15b240bc8c50ad92056461856c834320540d0481390260682408c8170341203640881a08fd320340d040118fd200423f2c7e500211f8e3f180108fbb1f74008524583ae165492244f38a8213ca277c54109dd126e2a1849a893b150c24e449f8a86127a217c545085d0fc61bb83f087eb0ddc1fa43ef86ee0fba234c37908d1155629f85548aa314fc2a845538a7e154a97ec1e125f94bc60e492f0a5bf0d9c96f438986f60e2290bc549242d4a9e0ef92a6a503152c94052bf83c24afa94dc36725354a5605d9294a4d717049355305838e49da93dc7cf24a907f62fe927a81b7036c0fe526d8d5249b291bc597246d489e0f19226a4930dd4924426586d6099221dc54d0875089e0f0822684570784115422983c208a2281c5490a050ffe1bf83fe85ef0da417b42fb86d20bea17ec36905f911c61c0847086570d9c195432586ce0c92191c3670645081e0ef82068407077c101420983be0822116c1e104591b6e0f086da8533078c14c429d83c60a7223cc38108f111ce1c084728403077c10043a986fa0ea225bc54b096d12d62a584b48967152c25942f586d20bd217cc36905f10a860f182a08537078c14d429f83c60a7a117c1e1045d0eae1be83aa874f0df41d343a386fa)) (q (ReplayFast.packedGroup 6 0xecc027806d03d139d620a8e0c9cab383402380770462395474e9119046a090c20a8e74a23301dc1188e55008e364411b84151b753a7620b8e0d808e383474e8077046239546ca82351cc53a76418804704ae164c03b93db2232019c0f488210fe23a74a429242a233515c03b4e0d906201dc706945704ae01dc9ed8e9d008e3bf62c983b328aa07a2706c077046239540238e63046e37fe20e8ec4906301dca0e947d008d095e03b941d22323afc20b911904ae3ce488c84151d7d095e88c8db5008e35f401b8597048609fc12b8efd010e20c440c8821103a21743fd88d307ea02ac30e85191e56104c75f4831808e090c2cb803703d1095e88c8db528a239cc88c80471afa00dc121859704fe07a404288191042207441587fb11a6084c05386190c3a191c3df883104ad09fe2f985f11ce6514477e404780ee507413f80471ab600cc6c440058632001213fc4171c0d07762d585d2808f381c20a836706d601dc1b482030af2080400e822f1bfe011c88c8e2927b63834703941d1ab60ecc20b8d89010a518470081dd06ea16a4717858f0be608f413f8663089a1864a40947e84ff07741b5827328b2113c3fa827f28fd52166b383b31d39520e0098838a903233c13fc7dd04fe22f2a3fc367175151661b5826d04e608c407180bd28b23622a3ec03d2896355aa3dc69d253148462ce9210a8df17c4a374e438eea390aa3cc3191cc551de2c0822e9e3704241b38369286e0a8434f8f1aa8eb041c0848e01286e385aa39c085010e398ca288ea2a8e31bec2f0546f8cc6186272ac36706d20dac1148e55044d51b675f85931c0d51ae1198e629e1f50dc78754698b421e043685467809e503a72cc70517191b4e2c086d280db208440d87f10fc201b472c85d2a8cb079ca31d3710ba151861b3836906d6080400f82a10af6080aa2fc29b053215ec00f8208a8570d9c1b48ecb285639e2a2ece0704823b12a2dc091045d516604280a6a8af50746b35455809e491aa29c04f0fda01baa28c36706d6513e3068099045d513692381e8a233446403b544b806e00d46e154498fce218a923d24700dd511e92381e89e8316647a05443802220829edc36906d617040318208a2330da41b591189cab15e400e82089c87165c0f6923f2425372604393db015501de03b8dc89c77167443a4e39810e37ee4108d8d8ff602aa1c8c5ab072101de71d8dfb007a01dc1518e391caa390ca2188211016047c0c084171b1950ee02c83a89c7338ec03b82a31bf600f471c88211016047c72184212875511604380aa9cb70cc41a58cd49c7338e46fd803d00ee0a8c0f685971c86107c72d54439bf601dc1518e39282951062d283d5071150fe0c58421031d50f634e86d0a87705fc6c64e4d867e32f271dc109020e3934a1b8e3aa87300f4091543786ce0da4a1ac1170d520a82a19c8d30c2d50c691e80a6800b000c002821510760a1a71ccdfb046209041198e38a85f09249ab542d86ce0dac72e4e399cb638e49abc36706d64d5aa15c69f0535508e1988c82a8434e1c055541f810a02aa91ec7f71039486e5768aeb06662bea72ec091044d0e5e1d985ab009e0e5a728c5a5071138fe01e8c678246486c0f544678d2e04342334c618b4a2ba61ec838880ef0d9c1b48dfb15d238ec14d924d283e1a7c7268dc900ee3974118890095d337ec1558ae900ef0da41b5807718c20d9c6338dfb182e083471c8229044e180c0488e5b04863632574c07706d231a41b38c670f561e8c18c8333066238e46388ae9049214ec3c44d5f897205423dbc3db285501de71f8dfb00ee357c728942d1b921edca1185930b3250823dbc7b70f62122423f848b1c8639547268e5d0b4a1a741c486d9078614bc91e54239b9250bc6fd803d2846048c404881f03da08c4a16836b01fa09aaa17c36706d2040408382991c7550b66af9301836e06a40a84e5981c64e6a6afc07705fe37ec71f86fb284612e439a814d09ba372472c8d5f007a164c4658b850dca04b41729301093d01de71f81b70f4606a43d880770e761ce42718e43029e50ae2cf8388a8531a141394077a84638fc0db81a9029e054c25c84e109c62e2403b93551c8501de5be87cf06d62dac033807714d6228ca13d1ff27f138fea118369171a0c5471f9425860a2df2a11d41f1c760aac6fd541f86ce0da4a0f54219cb21cac72e541f85361a7c6e48e5d059237eaa0ec36906d6506e02b82008e8f0d843a388c0a777069c0d793baa83315ec1d3941788da12da9bbc6a726ed505601e81e4a827074c09a85610f3a12d2a08c6df098a1c2a9d7c5cd0cd54dee2e293af07c92256067937a911f04d40a8442d838e0334216855890fb02ec0e6c1cd03211e4e0668895111e21f4457842f0f264fe2a07c06f281b491c0f5540b82e61d8c28354098fb21ceaa03c7d927f9501698f8370a80718ec3c454018dea0bf29ffc7c10a22155a9fec1cf0ac14fee3e793f8a73b071c9ce53f9838e1562172c6e5025a0b929fbc823102d4fd628f8bf2a7e704ec017828b05f14fc6322866ca7df146428b8d38a7db1e5433453eb8dc20b929f4c5cd18054f9e0c181851fb14f9609f84b6a7c71b7c38753e182c6062a9efc115022206ea9eec3e10bd14f6e28c83f4a7b30d9c0b381baa76304b49d853d78c0608aa9eac75126714e460b3929aa523) (q (ReplayFast.packedGroup 6 0x6cc2038190967f070c917855691cf239c59f8d2188263b0a59fcb3f082e3b0a59fcf2d0a8e152c0d581b30a92348469e8d2b0a2e064459f4d219e5a1ea43d08ce726fe3192673c54b0a92144428d8d2898cb152c2a48d2f0a1e350254ecfb31e29239e90e854b17ee0bfc2a5854d27ca1f2c4738ce70392495442b8855116e23846908a9d04ce31943374d218a9215342a58d210f521e8498293ff0cd614349b38d2491cf0bfc32287cb0cde239c42c927b0a962f029f2c5470a962fd2996c7cd0c8a0714900d20106e131962a5854d0c8e191463253138f964c14917d2e70cdd48762a58b5f243a3cf41208e2ca43b10746dc823f1c59480698988549f97511c0394fc7898a13342658d2a9f671a749524fb1870249b27d5c2c903d5367e6cf92f91b1d3e0e02c83a48a731f5429c93fc9eff01ec13a4f73967a3dae2888b349ecb1d8c0b983289ec3018c9964f5f8a7e146c358815b25a21c3a7aec7d70e7d1d063e987409eaf4f7c94c4d6780a207d212bc08704ad32fe12188b8922308d47c1482990520acc15a8f5690533d641648f6a88c715ac234438f8082116c1c78463082620a2476c5b5074d1fe611f93e488c701042318f7d071e042401888ed1f66021c161823f02fe02ac09288090ff123b602084631efa0e3c0848031081648047e547e5a43a48da231c415071e010401884630fca3dec441c59511d91f96242810900620b244cd82c903ae0424020803106f2220c4888fc70b6e16d47bf8fab00a21f9404384011f61118e1c78385070e010401884631ef6220c43a8fc6922312140848d6691070b242428109197e48ba231c911071e118c209838f090a1a3408480411eee10047b98087110524461c7804108c617c42008f7288c7121408480310592266a1c7c41300823d9c7b08481082a3d940208f5704861a342cc81d700260de420084131ebe3d8404385f10ee224442739239119e16a41bc885d110222f41fb8463084e0e3c24a83ab1eb951fe162823f03d951b6163817f244951ae3ab8502a7cb0b0c0bf921d03d94f2e38185cea45f0b244565205845615e493052018586266a085c087014d020e1bc810b01061f728e0c14b028a06ea768c1690a153afe0e5818a87e7021c1f943958b560ecc027839487e717c41f948ed858e3b440bf88ed1016489273ac3b3238137fe1738206984f16b49e54c138b560ecc2ea499b997e48da417c1350961205e3d2879d0d2b1b3c3c246918dee4f9230bc0870be248141f94411807600dc7a742df843a05bc1914281a402206a108c5990d1e07ac1428837103107ce086869708d105ee2d086d8811302246ca408b808e07641b3836b03e607c440b87dd0bda01fc11740899c0e103c044840f1cf20aac1b38dff245e398a044cdd3007a39e41558d5101163b142cb824103d62064410881f103a20ac41b880b11a605ec426810706323afc044408b820e00f402381d906ce0da41b58e751cc608cc18c824b0822266c6138c131d4607c4045882f03f905ee6ff8e628113041c023835d063217cc1088215050e0d5c1ac82810c2e094c12880890d221a543e6817b05be4a1aa2ec00d050d3afe15183671d7e047aa2cc5f30c39515e410880b023d51561998c1aa8a31cb436a48ff90b223fa917c31916f5446646d88d49e371f2438788ff10b20dc277ec7c906e13ae61a58c349d6315c472ac5810da1359e40481229107139c234888307e916361e385e0881f381ca1b8277081e1634a3685990b2e3654754942b1d963b14151869f1cea374c731803d1caa08cca0a88211016048c241847f1d72359c7584ee58be6186276ec57b0ae6179a75fc34b174d39560808f1a9acf1e0439486d0910b0d9c1b4869f05960a6a207c88504ee3afc6ca8dd31caa103c07182771caa00f402381eb10421fc476e80f51acd3b76026806a9cab0a8c164942a881f39542078ec49cab0dac33e8e54881f00f4a1b8ea906ce0da412081ed1032208440f881d1056202c46d88d31da23b2c34f82a1002e009476e817703063ae42078ea31dca031c1238e629dcb17cc30e833f03f93b76084811e9da31214346922e91df23bc41181ea9d3b01340374dff848e50b26e4c0f700f9221613b8885054650ac1648dd2910b50dc75483791b2a011c2d681d906ce0da41b5888505320a6c0128dd30d12160401e822f115a398c40c88bd0be617f476284111d4522166ca888503ce08c4a16946a910b36541b58821103e207440588db11a637fc6b38e9d110a198c07a8272910b3b14a1b8ea906ce0da46e4945d1d961a7c6e982a1007a009408480f50246047c24181771d724f342078247110a186274ec36b01ea092c1354e55849609c26ffcd951caa37fa73ac36706d6180ca2d4e5580ce207c46d81b70352372476582cb029d3726a1b8ea90d1a37246e94e0d86d609ca6e4c4851225366e12181e8906317cc488425789ce0fd203bc1e700db48fc30c40479c1a105c0368e551c1a20c402382570b2601dc9ed8401082607a473a8819104220746cd8ed11dba21743fd88d31b9139d603b941d00da3954418804704ae164c0f48e751aa6207446988210ff6206442e8e0d0826100472a8831008e095c2c98d771ae2372690985f11b9139d672a804710623bf412b406d9cea3954418804704ae164c03b93db06d63b942d5941d1afe) (ReplayFast.packedGroup 6 0x12142418eeb04224be472383bf0b4a520c1d242119d423b7c2108409083e367c76a8ee90486366c04385f127f9082641f854b0a920e049368fb308e64a946998eeb003e15ec159848d042249c476f82d71d4239242108209083e367c12782591dd223e47344d5f907e048c6b780370b26319e1618c66907f0424083883f1c9e1aa4699456985ce0c522b1c123035606e46af41238ad238440918d9f01ee00fc72480570ac601f26e6c3df02a5048e091857b0b8a164c6e6883f058600f411f817f11cf515c0f6483f8a961524080810908f2393a2b4c3c92921048e4738e110ad234cc41f8e41056e17146c388e71d4215a46998d2f1c9e20fc01e859303d6208440581231db61714a4b4123821211fc0914de1890a1af22b4c8e71c92015c0dc87af04ee15a417c82068ad3239c72492a72666384474a85930562158c1278e4900ae096473485691b3e372601f8dc88ad300f411a808503da20644158837042615ac76b456387aa3a82005c5ad0b56002c6f08563055634ca2b1c5a90b5a16ac2b18d6f0ad220fe473883e8ac7158c25c80671c7b06e40d581509bff0b9c14e801f1bfd34ce2a5854d1c79158e2d585ad1db64f942d585ad0ac615a6720800b056e37822b1c5c51b0e16a4a49800b054616ac2d685631dd61cb42d286d70d3e0ab473f4563858e002e2d585ad0b8a34cc0058edb029a35bc6c385ab0b5a50e477585a900163b6c9f294931c9234cc2b185690a96152401a8de103d62064410883710163b5ca4a8e4f1e7a11caa4ac109090a048aa49c54b0a9a0efc1d154398b564f942d6800b1e463b6a79ec01f040d3b5e16b82e71cfe041c142400b8b5616b40058eeb0e0612e43d785c50f421cdc76b8bf0907f392402b8dfe801716ac2d6800b1f66393a005d3e51dae20fc6f085ad0b5635bc1da8ed70ac6171401b81eb1042202c3f8806f001650e400784171b3d20fe69985ab0b5a15a42d485c524aa392495380571bfe0b5c73f8de1021a0a1441f880b2872361a76bc5ab0b5a3cf47758ed727c93cf62e2848b1b0d3b5e2d585ad0b8a3ecc727847f08f6003c79e84211b3d38f673f92f91c7934ce0dc81ab1a66054a727c54b0a9a393c97c8ed69d2b17146c34d33a56a3a5469785ab102a3b5c6999495292604242b181231012207c0f58de0a92f0f643d087af18c21ce496c54958b5616b424293e518c23baaa49c03d1bc13a560dc87af05f216ac2d685a9256a20549538e489adf152c2a68d6f25f23582720c54b0a9a3a5497c8e409b3f152c2a68d9ea48f00dc92347ed904a1fb26f0c54b0a9a3782a48c54b0a9a3e0aa07c04d281d523e2d086d6a91b010c41c4d87801e361c20b8dd6a9170ebc75a54898be222f2a43c4131b314ffe11c8e77830a02aa007ce77001d37de28c851f1a6137369ff8dcd1bed521604e824c9cef10046eb4dcd9b9a003c7d893ff1cee00ec0c88593290a05dca0f87fb1042366aa42c00f27fe37347d88e77013a1ea43d081b3049a0ca420084030f1252140c28ebca90b00eca0f8ad315c21fec19c8821246d37360078fb11b9952062b2923f246d39de12182351ced4ffe202800ea7fb151c2a48821103a1fec46980ab0c3a05dc6a041f58b5a01340fa53518b2607a2468c8d10ba537f6301822c9bc316b42d58ddb9bfa4be47084b3583921f3c1b8925725e1003e59a800e88c31f7423088bc9b97062c29e4b358826375a007c09d035606cc59a8ded1bc206340078dd69a67152c2a685ad0b56372c97c8dda801f37e40c887a10a8e1ebc0078de70e6e1c0c2438d331a6e144c59d4ee39652144c68b400f8b223b8c6f1868d09020f449a88ddb0b56003a9a8c54b0a9a0e8c2d4800f801e10542f88df69dc7152c2a492a508e615cc673c0171dc520562a5854d19cd1fae06681c726a203ba007c4e706ee095c43987eb0fce20540078468a7cb152c2a685ad0b56391c97c8ea09a6715246994edb8a96153472992f91db53bae2a5854d1cbe4be47754f4381fa116279ec54b0a9a16b42d58e579cae4be476f4f2d8c0618f278ad2e70cd92cd67d9809d035606cc2a48ded1bc206346f184e71e2a2cd423d8dd71bce3c8e63093e49e2b06146f64f018b2600ec0f641f389ce07ca461c70b11ee230a761d2d10e252a76449880c8323064476148e780b249c20c8c413153a3c544738f431e7a18440c88f010f521e842a48f2d0f06120427387711a692a760dc854b0356152423992a5002e15cc41c83d507a20542473ca9d0b4a239c7918ae927cb4ad4396936787a24b62771c3d11071239e47381b9035612e424b8ee302a249562a5854d00b20f0c1d2521d813a06ac0d9854903020634273848316693cf679e84151d8520c611e88309b73160423c41918322101c6dc4e2d8a8e152459e8d350a2634e20c8cfb1080a3cf404e8e2d048609342018f3d013a1ea43d081ab03663cb43c481910eea06145704fb18a92153404cc0990c1a0ffa6f8c69f053d35063b3853c9a7b00740634d2f8a9615247d84d218d3e1b62632c0cf26e9239e4738c651a423cb40dc81ab1be2054c95a848d1e8631847614d25883a1e22673c3cd1f05319676184130a92152c69485471a561ea43d081ab03663cb4673851318ca2ccc6928f0109ce3c54952869d031a10743c14d259e5a152c2a48d290a8e34ac2898b330356)))) (q (q (ReplayFast.packedGroup 6 0x26ce4d889b30b1552de14682f8a96b0c14054415782660c440ab54b3851a4cfaa58c2c721dd42c615a90b0a95f1d440b084ee8f231e4462e84c118b11e4626684c518ad10be066842e8e2b17345b247118e2a1e4438854ad8d72047424854ab8d6e1acc5f9549b896a526c25754a9819e10be096842ea94f1ae45c654a58d661ac45c1442f871a1b94217532f8a664cbaa51c7c70ab15286012801f01c1527e144922ca93b04fc17e50b59c92393c1d98828a15f04b424e4f7d8f8e3022724ce49215e42d487c482990523df285ac2b5059242d27c4cf7905663e2243dc7c10a361552217c87b085d526e09c8476a9330a2494d54978a12140c0b69298a92b1f2c2ac54938f961542857ce492099393e72790aea8db1734a365491833e10ba944d2891f39520e1d990c8a81b5034035546d899a1f2c93385589f9700dc7e547698ed2230241ec5770aea20f21ccc5af0731519e0b9816b08ed0a0614081eaa88f04fc17d543989aa1cfaa19c03700763d52a0ed433103903a68ff80e89acf16bc6b3531d916e21fc2a885590a1a066498e523da7be11da7c5c03b000648f40f44f678e6a17a2414c8291ece0ac47c5486d90da0fd234ac7a70f3e1a52a0cc84305c5505e5e383051741437e02f8206a15f437c82282b5215d3b0e3e38ec2a82705cc19553ff80c649827bec8291ef93b5e3708ed6a7fb018425483a8a7df11dc25b4d3d802634f29f2d0cd1ede0ec486453b9806a3dba99ec3b323294c261ef855b08b14be601280c688f34f7c23c4ec3899a02b6761855881531b843894003815a000c05452d1879e016447652a5a5a21562938c167064d49b647b88dea4cf22d4470866884c7098c3304c35a4ce0d141968c34a4cf30ac19c8c42a4972d5c5b4833316a948c6087829ca43b2f2c19e8ba6a3ef01641d3515797960d4c55e5145824a0034055509396d22acc1a58b56a10300741154e41806e390203bc59700ed1f9601d87e4933700ec4cd4f579f663d5a82dc60524950e7e377839e8373143c0dc47f980761fe276bc7bd1dad3ed626192309ee750748fb4e1b8226386a6edc1c31bb5366e01d8d9a88c700f4231474186ce1d0265fc1d7197d3d7e01c946c9e87144c9f74f3d8a2e4c22794c5171f69056e29f815a9e4700dc9a84f218dde505a78ec4d728253c360e9926692131d8448448f183b623c245cc1d711710e7e2c4858723f600bc1cf84b49deb1bdc9dc4eeb8b3a1ca41f192d69dd316c42d987b89db71a7c16586d69daf13247af42e38dc20b8a76ac2171ec93a5e2ab93c1085d3a562be85750bc13a0e03083a49cff007c09c94189cd316e41d34e5f80ba06ea729ce5320ba0aac8244e5385860ab48584e4f9c9e0acc15890809c9f416c16491449c9339248ab82c920bd392615982b12125391e5c48b7f098e2e0a720d44700d5386e0d981b11c234ddc14f4ddb8a261552091c4c3024536b6196833115ed2bce196833115e5369e32280cd10ae2154401887f11c24cf40774d9f8cae162a487c7cf121d363e0668645085d35be34f86d09ac302441164d5f8f3e1e9c3c14d338fa21cda685c75905120c9c0d682f4907f1914989483da3f2053a344c31302a5175623f848b107a3b3a0dcc4bb12164e842a941238f8e4f8a090c6890baa3ecc41f81211b5a3c3420985c5001e3c8490e84011de904862ea8fb30242048c2098f108247048c2ea8497082617146c38285107e04842a581ab036636cc0c6817f16650486091883f024211ec24b850d0a9606ac0d981b9031a2cca0dcc47b092e151c2a58d0b0a2634aa090c83f0b8a3ecc6d3800f050a060401c81b90242202440f8e1b058608fc7804d298b26232a685c54b0a92125c23d8d28907f105c2ea412785960a72090c12702420a8c0808107107e3a0c70d869f053a0af41738e9699cf144c5504c6797d2130c5f6483f8a96152434e8478907b3ecc75646899e46175670585931d2a0a1401e8fb31d5a042463345639ee62cda231c2bd03d506e62e28d870372391a1f6c4e708c6095a0dcc1b91ca63c8c72f85910372394c09187a10a8e152c3d785c5082e0f446c784e500721bec39c814d119635821cac54b0a924a942398573002e20e20dcc1b90356171425c83ed1c8e158c1ca81508ac7003c2b143ed87da391a2b1c4171b1d102604293fe87db12e40dc81ab07aa05421cac041050a048c1d784b90f421ebc2e293550e6e342c72f87031ca50a162b182c30ac600f42c9840902460a146b583b328cd0a161428fb30ac600f42c984091d5a11fc75a81eb07da1bec1ca43ed90361f842c9800b0a8e15342ea85d1075a198c7a143958a8e152c1ef84e4850b158c01e859303ae102409183750016152c2a4854d1c8e3b3c16484851d5a0e049368473254a39f40808025003e15ec344858107fe3a9c1ca8d6b254e0b5c9308285107a15b412c85fd1ccd0e562c981d706ea013c0f588190fbe1f7445e83ed0729158e7058409881215cc95285a5082620fa204c4130812158c791883f907e3cdc2428f10907f12342418f1c8ac710242a5854919ce11ca204c4091f66158c79b848b1e41158e24684891e511026204848909063c32204cf1108fe3c82104c7850a79048e0918208842300941ff42098a9615346ed41238b8a361c0918d6f006e164c2a5854d0ac63b6c6af82091c9e) (ReplayFast.packedGroup 6 0x111e14492de81a300843d3879f01a216c492f87850bfe099c223866081a3008407c87a70f3e4e2434a87850f12093436382cb03c2181c13394d52aae162c13185b901a2104c1f240d183c203e40e8814501a2034c16f929b02d62d3401753898c76008299dcac306622eb25a6c3d10089098e2dd82628043114ca3687a70f3e56c4aae946d0f4e1e7cad880208fdf30dc4878c488043113cad7946d01f2038cab4826d2ade03fc07984532ab2143417f94e51e9a104c29795b300424cec4478fc680431d9c15187ad1e920084ace939900d61ecc3f786c710360564aaf93891fd5008632f837d1cd200845a655b39776243c5ea55b18d961e12ad7d46d2ab2143417f80f92ade114c20994e52b5b434c11995ab847e4022ad4cb5716ce0c145a955818a1a1e22ab7c25d04d93da6862901b046a44527a6cf691e994cee99d90a5047a3fcaa72cb57121e2d8a7b4c23d04863da2a36c4530f5a113cac094e52ade03e4a3695a58832064a61fc5b9086e1982619cc33187d51b622786110c7e568caa1959f2b4a51b45b395a7959a0d1c5e455a5978e2b2c1a38b64a9cb114ca725543978a2b241a38b62a9cb113cac094e52a865592ad1cbbb16b20d1c55f55a1978a2e7c1828c04ab3f07240e18abca9cb113c2ff80f90f4e1e7c3d684530c6a09b432e865f04ba10643c386c70d960b2ca7292df03264e641c094ef251953961be8e690746008425094e50b155676027804d2209477623f848923b9421e245848708fa421aacdd09f04723faa56ccc3915b20cc46174ffd847e08cc7fe55998a1e2b1aacbd1f925c13ede4808fb6ab2b0b5417382d2ab27164c8f75591931225acac7c30512ed56362c985972365562e2dd9260ab1345a4242915e9f373d6c7d284851f351afe34786beab0f1a3435f5585a196410c24290d4ab0713142658a34ab0316c4abfc59b0bc939060268e40a7334e64272557b8d9e55eaabec7a70f3e1e1434a957b8d8e4b52abccbbb2aef2afcabac3311751505ea0b8c08aae72f145648331176553be4b98937066225b27e3cfc729dd55c65ec92db179d55be3658d32aadb2f3c5ea851d157d55ae5ec8bcf09922f52ab4c26104d93d367a682371e9544ae11a912a92233d544888f7aa67708dc99d5567a1a608cc890556583a2553a9c4d38900663dba9c4d389213d558e1219322aa471aa4a915561807a3d6aaafc59703d555760e8844f2a9d4e262f9823d010a4e240534c3f987e2c5aaadc6cf0b4d555e3d3879f0f0a1a54aab55598f4e1e7c3c455578d8e367aa6ac44729a955563e5922eaaa749a46324c3f99820cec61f555189ca3ee2aa7c14f02aa04d427255398f9254e41b8554da7be11caaa5d4950b9a48ba91ec5cd0cdd1ed63d685b9297a54223d9c7b50f6648f2a72c7a70f5a5392aa4c7cd06e132d636f8cb4aa8f524c973d2e70cd555169b7927aa6171f2c9854c3398662c1c1978adcaa871e7c3d695418d961ce2619c347066230caa9fc6df093554f6a9e833306962c1aa9eccd706622d22a95c2a105a5336e32e8b4d0d8e54aa5a6c7a70f3e1e1434a86c725192c2e5a6833306962c2a5a6cb4d0662336aa9dc1ad036a026c8fc55158f6a1ecc303822f2a2a024c0dd553991fe1c42a9bd2590d2107de02881f6a8071e9c3cf853b28054b0e961858aaa6b1b1c1695533866e0ce458e4a6186860cb453055198f9254629f1c8ff27c554c626b8152a6b318ec9ac4cb399220c0c659552f83921562a96c3a7096d54ae2ff95298c6e162aa93c8eb0eed03a60748556aa4b1e9ca8186310d2a4b52056c7c70dbe130c0565523822e11daa90c52b0f05547ea7a84b6a6b31e9c3cf9358873301441cc551d838e3b0aa8dc5f300ed3f66824803b1fb154663de8cf4aa2f0cdc65d51538d8e0a34167508da11a43c4158915281a31ed43d9950d01a2545604a950caa2700f483a5511962e330419f8cf4a96b23dca5a4cc38d3e0a7257ccaf9191e330c19b8b18aa1f1f1c3e48cf281a7034c032550d8c0e08baa85c5130a3a341aa84c5b9074507560ea85609a9b15bc6a6550799f22c6419f8cc2aa0b46fc8f083b31f75540e36392c4aa030cb41a18345161953ae00e822e99e333c4a7584c5097e33725a0c4c11681337e26684c319bd35362b886608f871f0c6a64cb58dc232d2636c6df18d953fe1a18345169932061a1832d16152be6a7f8af906623202a7fc343065a2c22a6ac57d29a953f62e691aea9f7023c04681baa9f3010c06354f78026005407054f580ba0e9aa48c6df071a524424f54f38c0e08aaa78c279276153be60284c117f153b626d93b6a9d7338c25e8cec99e333c466f84cb19d153a6144929b035a0be290fc51302be487aa73c1c71dad49b69368710a4e30a4493854e58d8e1aaaa71c9a31342162aa70c87f10ad53761c694dd0ab1537e2d885e4a9bb4f049a454db80420e9aa59c30d296553662bd85810cc1535e1c0837d0d2226aa569cad315a20cc460c4ad386860cb45695419a8322032a6ac5830cc1534e2ff863ca9a3059c1448326a99f077c0f182f6a99b1e9c3cf87848f3322843cc54cb8b62178aa64c5b10bc1367e32d8d9ea98f0a4419354c58f7a1ac438754c386a22b52a60c53d084952fe2e694b4904f209c14354bd896612bc09e83a6a9770e041be84aea973078c1c086a90b15)) (q (ReplayFast.packedGroup 6 0x29c2cb84151e61029e6d980870fc635ec75e92551dbe0dd401d966903ae07a4410881d0ff6234c0538e89002201443fb82850f6e0642053c0870a8e153400783db014e038c20a845928de3cc23fbce890ff11f8e3f18efb08023af23f1c7e31e6e16646d9808706ee1fdc01d966903ae151c2a681e91032208475e87dd0ff63a2400780a701c659aa3f1c7e30fef152c2a6804d009e395a3f1cdb30fee3bec7d88e71010a3af47d98f1106f21f8a3fbcdb306ee021c75e87e38fc63a246f647e3807659a40eb85470a9a00443f188210fee3c8c05380e3032259ae34283d308b123be2cc88ef2b0d59a611f82411b66107479856678b3619f431e4e898212041c7448d2f1e214dc6084848508d31a342344c138b263c8c9b88c12accb074c0a95257ac12495caa453ad8a2e4eb2448c8a11121598e1b5865d0f7159862da83a282e31a74940416d82e205b2b2fc1352cbb072c0a8565b8b4a1b42b2bc173268e11d4b2b565982e6595e3b18326acab16d4a1d52758dd6136493a56538aee162436856518b3a1b426c0cec718c236020b6c16d005d593e1898154ac9b194ca6f564bab7a1ee2b24c1b5096d4d1e0b99346ac8f150429f8d308eb71d6c3af858aac8b208c6cd56438b661bbc2c556418a8a14fc68d563f84b24ffab1ed6312c77060443988a70a49480e33a87b88c2b17c41f792030c2958ae1f7962b0a4558e63eb86eb0e6d58de02083c32b85481e1209206ac6b0b24ad756318a8a1504b1845238a8214fc3b885229133150c29f847f099e1194440889887df15142a085f107dd0e462a28543072158ce44d84ceac63021c1f8562f83021492232c5410a860424232562d87e258ae42e88a4a5870dec1c192c2ac53013c1c954198a7657021fac5f107e90416322851d167d01c626e80708207041408181072831589e36186c91b3d447e1b486ed0f71393e0318e4ea22f1bac39c42b5856a0b2415990589f03445c88f83b31f01520e7b7948321a142d60a690b49c9f17041d34e499c920ebc72756258de612d2b11c3b11c9d0ad682182b52159529e9bb829a94b7529c51f8a5b0d6e2782a53d4a7147a1acc4eb54a78d62529a350c6a50d421ee2b10c6ef0f721a9425b484190825312b0fc5b7040d587634d86990f714f8e0e287c927c60dc2b0dc759065558663a285150eed55163e781c92a89585e37486e70b1554a63139528a5f71f5c97d86e70d861ce2b06c1c52c19585609981d30622054a965c1c5019a1f3432292caac270c4c2f456118622488ab07c5df1eb95836a0280eeac0f1764b03560b8eae1d4c3d284d91a661b24a4d839d24c558263e593f8ac0f177493156058fa21e0ab01c3c92b8558063e293f9116622d447b88e10e1657fe3cb866eabfb1b0c6994073895a01841d440718dd612d2000c073000201c2afdc0430b3e20e2afac5790b0257d2afcc0c1032557de2b78573297a526cafac477003e0e9aaf9c3a32a1257c62de87b8abd73ba42f054aba95657aaaf7c5a3107157b63ec84e10ac157ae5c68bf10d723032af4c5cd1715579e0ef8264a4db1734936923ca6bf4d7c17e55e58ade20e2af1c05d07495786323923ca3bf0ce41a28cbca3a7474c8f684e723bd5726ae495df8a6e064a91ec7c52479575632287c50b9a19bc46f88e511265752aeed40501d9576e099814eabb300f4a2b81eaabaf46bc24191a0abab21fca484e558b42395431e55d38d3a11c2617c57b0bc12a9655295d318420cb461755d386820cbc63c4aa598722a9464354db8afe536aae8d5d1183a30dc1a28c4caba357446428349193157461a0834f19c9268e25e8a3c934326844d1802eab9f114413a55cd8d3e0a82ae5c56f0af218f2ae4c4512b8f031405d8274ab8b19142175455835e063a60ccc1928aa3092ae1c05900f9570631d878aaa971f14aa555bf8d961e2a9b7c7c9039249ec266936eab7b176c2eb9262906b319444a887f106904860908190ab77328c6438a8b265a326aadcc5b5079e1792a21d44303c92cfe3e58b3ea38747a41d991c2ab6f0ccc55d559d86fa5672adacabd179654f619f8ba696970ccc5a55511aa7a544267cc7cb0f8233e258ac51d0a1e2c52ad8cbfd180e146456455998a3a5662441c03911053ed62878fb4a553087495442638c0e098aa8cc7c72a31543e3e2950eaa071d4ca8154b78de252da9a4c64d269139fe3778e7eab5f00dc4564d9b8b2e366aa59c6f1296549c63ae9270a65f1d5c99754478dee511a9ffc5c127fd3c8609c8f2088c30de423053858a764e12aaad55529293f1e7e395709cd310dc734559d8b72162aacdc243213916c62d8859f0bc9400e8018243047a427a801d003046e3faaab7ca45149a117451d512ba1ee44ac81c5569848a08ec1208fe4aaaf025418d811302e9539602c8e688cc316c433054d58b460e22a36c0572b154e2604b84fd02e9008607e8020a5ff121480f50979fc608e484b525fab3608cc11f9002804319ec22980209e2b0c145cc4cc98f963c54a494c3f964e0cc466445bb8b76080a5a6c7cb25fe19b234acb6d112a2ef207fcb9106622ae2010c7a70f3e00849c487850d965572068cbbb17b20c145ca4021804203e43d3879f0f5a0bfc06893890d2a1e143c4824d29be1b1c365850d0c0e099cad980f301fe30fc209852f0f664e642578fc72511) (q (ReplayFast.packedGroup 6 0x3adc2758441128913ae4a8853f075a0df41bf8381071a10a44a6869109ba24fc4aa93990f8e1b843d288c10a0613ac4a753b582d24ed2ac4c37b06fa3e7e8d78f9f07664642ab5c37b06fe1092853c0df214d54de0e5818eaa0f27ac3488a34aa0325a4a63c34112ed52ae3528470a9530c449d454a583964f62a51c34b1b19508e6c6950128454e4e0e59392a93b55aca4e8c0509962fb2a4ec4cd098e2fc2a3fc13509ba1a22738d47f058a39c2a3fd47f20a20abc81f547f855a0b1c85b547996f651ce1998b8ea8df5664ad8545d8f7213ec744543f8d9a1cf2a15c4cd19414df62de86f728750ad65b682b517794dce2de86eb2875180643c8b6d26922ef215ad3c12691083e15a820e8bff17fc30087b8a63f168498ac69d0db14b9e845904905664172971c6390c52162a94bcbc9176e0ccc6064cd98fa21cfa5a5c6cd0b4d2c26a838b4b16120d2c66c4b4b86622d2a369c5710da54a464698564827304e4801528b8d3a11da943c7ad0f3e1cfa92ad58d21a6163c868522f8d861b242c5521ba1d61c14877508186a2331a5fcc4c909762fe2830d07d090e41da804c15f0e8a13c2801c6eb09653d7e6b782cc88db0df41ce8139096611b42c54f37a1861c0c8634a6d94e20c145364f31978a0c145cf42158632517410a4f25826a1bac26e84b29e3f085c1324dd382be374a788c0cd09824c3c9e096089e17070c28985569df7071ca514ef18266437a76fc6f72939083e10790d49d97132c9364ec5843e1d841954ebd8b1e232a754c71909c93a8e2188e4e9d1f176cb0b4e898d4211da431d63310c53a162bd85730bc139e634285e89cef169436c4e7185860aac8304e6f854652aa731c45d0f2a4eb272bc6ed2c21389e28e890e9c3b4c7c0754e1b85124bca6f2d5372459374e0e1851324ee4e842774da98fa219dcb254d958ae2160436c4809802206a40d88de5287e20240bf81831b52108478f480990122adc6f282c31c39363690d95012a662bfa404cde51c3a365474294371e1636cc78f848303060424151803d024a202440f9415046236326d9c4130021365670e8d951ba636cc008841f084209326d9cf1f0352374c7378319036237940c781831b65374e6ca8dd30076091c6d44dd386d60d9ca278ef11c36374c7924e1b84923652703c0871ced374e6ca82310546165c72181ed1e3e20843fd8011084236a40438d7b1bc93656151801106ce0dac6c68d951cde4d5ca27942d1e4a3bc46d4803b1c86104c78f4d959b1a0d9c18c8b549b1b09041198f2526ae39ba6a8c0e304e534962a5937c90ab4ddc150419984be4982078c59928fd03ae075819901e11c4e3e2885310aa23dc47095ff0e25305e0d6832691171554249888b116130463ac87d51a4a4a42607c0cd25c6363a278c557274213c24c9c75d298d1dbeae592968bf715bc2bd86d88bef080c10085792101103e973930486bb14ec3c543598eae1e221aac6470f9648bcb0442dd8f964dccb0442dbab12418a141d4a5171d09f6a91869084f7164c0f342798f5a51b417d42539ff208cc804425183c20932114c2451fd1083e15a913f056241f20f8c59322c906860f095e682fb3bd49ff9446814b1bb417c408b85160bd2044d3950315020e80195ac802308a4151808b0462381c0088e630492091c7628d95246e51cc41087fb1af6374a008c2290546022c1188e0706ce0da400883191cf250d42078ea90076374c0bf810928ae0792008ce0706ce0da40448e79286a103c754803b0022221413d8dd31d9620844058f5e80230da41b380891cf250d475483791c0e103c01d947304520a8c0458231008e07646a8835d1d1e079440c8821103e20ac3fd884d041e085412982510bf609e40f882dd05b60044041810105421a7c76580a502fa0684462836f0ede0d5a052c359014a0d543b781c5250d09e61b383691721022613c8e0704f600ec044427b84520a8c045823103ca381a13cc81904f220ac04582312516022213cc819106e08a415180470ad617dc2fd85f305060b841b38ba71d8a35441ae82790d022ed213cc7cd0bd508a67038367045209e41558b7a84f308a4703827b1b2a00ec155827884f7022c123947884f308a404582311c0e0d9c1b583191cc6513c12482471d463b146ca85f10b2e48dca39932510420cfc6c64229811608c4703836706d239e4a1594351d5224046e9408b9c0e0da47138e1b011608a4a39803b1ba609e473c942b0592395c60b4279808e0da4158827d182e076413d827903e2264ca21427d86d20dac6078279182108a67138d95081e50b4a3c8e788117389c7388e7901163654a16947881170da40458c2906d60a8c7138e0706ce09f4731935704523b142f6859706664c9213ece711cf20c64713408b9ce239e41518e2704fa09ec703836706d60c64731928f26ae50b41148ea31d8a36542f683770b2e48dc01d93251032208c199808b182939c66e9836905462d4c72bc36906ce50d475483791c0e011c207803b28e604240ec836b03ca20643ee81f1169d389e1b38b551c37381c12082331d8a4d5c7314ded84da11541354db386ce2aea6bdc03902fe02aa3fcc59700da366a3fbc72926291f8e8d5907b08fe468a1edc13306d21bdca2387b905fa0c3418f8e1a850b1934a5440a79c4e3af420b8ebd014e100477d40a79d7a) (ReplayFast.packedGroup 6 0x25f2845ca35147a253429c84b92116290c0e9856112ee1f541a58a48a11728f44a6851d14a714e41bd8381148f41dc23f919e947b28f44bf84b90a72501c4be84bb130528f6523897d147a268c29c85870aea0dec1c084bf2cda294c95d86d0948f291cae48a42944b11ec83949a39346289425f8a1a934713144d14539883614e20fec69703f9419e0e5818b1d6f06b40a94a3d8976130c51e4a47946a132452349df93be294a4f0c35f12ed276e5259347141527663e6866e93af191432389c5945e25544e249a786f60df49bd866e8a73276c4d389d7129a14e4524897706663abc5014539946a12e429c8a430992291c4bb81cb06f60e04b36818b0d96059c4ec832d1405275e4d389e120ce275c75b5067a0ce12ec29d894aa0cf14ec4a84eb794aa12ec51f49d792ee0ccc75b84bb13ae252a75bc95114163abe0e5910a93af072c4eb49e18a6e252c25e844b1285275e4bb8333221627fa4d3c9a713ae12fc2628a1b0896269c4eb84c313bf12fc51c49d7934e276c4eb8a43099228d24ebd583089628724d3c9db13ae269c4bb834b0a6a29224d3c9d712ee0d1c1a5833113be27fc4d3935b147d26fe4aa89be93bf0d2c25e85350896289a4ebc9db13c23abc51e897706620d2c1a1834713fe28fc4eb89df134d3abe2c385750b0615f425d8a5312ee0cc41a58343068e282c52a89dd13be26ca4f0ca4712ee0cc41a58343068e280c52489d91356277e3ac87d10d9618ec3c249db8972272a4e8c6471461273650193471481272e1be8381105d26be0d987b8932b272c34889d890771a0413a42878dda0bda0fec10d06320a1c41d81fc927b075c01d808726c924760eb85970be24fdc0f647f580fa59da12bc7f510ba095a349d19d090641d2074c0e9075a59dc07e96770046006c03e4499858a0b0c84541f7a946508a074c49903ee1a4c074891d058626ba48ec5870aea0dec1c089cf123a296c4ed89d725de1b5ca5d89d908ba467248ec93d06fe0e044f0833f139a4d1c225853c81d31a4c0fb967700ce24744e78995127a03a44f08921869625da074c37b06fe296c31d89db084a027405e844b087a113449089dd13a2277c0df8513019a1f2c07449af86f641d248ec49905860b1415b81f70b0e00b42ba8e5320ce422c36b831105391a4e1bd837f123a1a4c8cc491d86f60e048ce4693893207dc349891d139e14c44eb89db08ba54044ec491d858a0b0c2c385750a761b64845469386f60dfc9da8eb709ce26bc50f80c5084a112c31d8a4b149e146c4be449986f643320fbc95f06f643341bd837f23325a0c4bb81d7070246741be918f1d5e3acc151967700ce0dcc4bc81f712aa09a4133897b130e2474214842b0f9a54040e292cb01de25fc2d585930ffe12640f388c110321a4c45e41f786f60a8c97a91092d0a446c0fb88192a2607920fbc37b06fe46641be918f0b0e00b4415882503fa07dc18b831905ae0a8489d568586f60df48c792f5221216bc028837f23325a0c0eb8381233a00a42c18249048e08bc8d59021268e165c6cd803b010e26042308818ad0717c42fe91ab0492446ab40c0fd2ced59fe01b859700da07a2b3bd6770aea0dec2be837d2cfe21d49444c1785120bdc17a87a5182d59feb3b8978acfb1f649a6567b943a58cc22e8a1aacf31e943cd873aacef112c1be837b07ca1a144c389830f9659dca978976acef1f2c1be837b07ca171445a88e10cde191421e897a83ef16bc0fb52ef86f60e0497791acaceb1e943c2567393ea1a44524567186c60d944db566f8c8a552ab24d649087559b625c91f481db071c07653d3838e4f4c2ab564b826a592a9d0c51f03861f0425d8f3d27421552295c52b2b3159ae1bd837f017614ec21255b1ab62062ab34c1c71699592e1be838109ae12c2b19c37f070227e49a38a1eac2327c43488a42abff1844336492392461a4449655ed8f8e154426684c3124e540449655e786f60df48c94a57abce294c3e58a56abcf1f143e38a50ab63059c15055ada3e20992154d0f521660aa4860559986fe0e04a35558d8c8a4c2aa5dc6eb2975562614482ceaad709149ce452d8a5a4ed2aa5c4cd2a9554061be8381268b04d426d84b0a253074caf64a5b86fe0e043ab852f0a05285629893b492ab197c4aa4793871a4d14260879292ab0df41bf80df087513ae228897d09d644a44aa83ad142a296c2728eb694b73adc52d95890e6a4aca52dc3ad0046006c03e80bb0325285650a83811e4a25542c385750da20df41c08691005a0dec0e591b1031e296c0b3952aa2530e0426384cb097a294c7928a42942b1a0450a499f8fa61e243ac80290b0608b43c5938b06fa0e049cc86cb133e1e36894878d21e5267e4ce899f065a265275bc37b234d28564aa938b0fa61e243ac8a15098e3adca80878aa25308cc1209128aa030eb41bd837d0702469c9cc86cb232354044af4a17818a109250aca17142a3ade062956a942b282c2c385750b0615f419789b292ab4ed42c385750b060dec2be837f12aa292c28a8a550fa618bc2128789018a1d644d98a0b065e285a4aad3b506f60dfc28d850f149e1f4c31784250f1203143ac89af140e0cbc50a44eb88a225f41bf838112a213ac28d850f12ae51ac4a744eb88a225444be84551236071c2638553115e0dec1be837f0702469c8cf91912336))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc4cb80c5084a09a41338b3526121d3a462c5870aea1b444da89890f8e26444be85390a3624a445888eb2c321d144de88b70a9e24cc2a2837d070259c44db864d118a1b7436f93992a0227b24e0c991068a25da4dac98912fa1ac44c8499f8c8a48f2499c97d1312267c4da86b1146624cc52a49b5933e048c4c4837f070225ec4da8a0b13c2294c52a8441087a4d1c3de8a511442292c4eb85cd0a821d1490449b592f6267c4be85870aea1b444c4853906f61f1c499851b125222cc47b8441087a26d48d6493392aa262429c89c90886110421e893314b2289c4dfc5cd06a926f629c80e9048243ba4dac9890a720df41c0939909ca1b74348870b298a563c9bd49a788ba12740cd92c0933f255c1d6897d0b0e15d43688123131214e41bf838108a210fc5188e95146627f42e686b1268e47a4516855b23a5255e225843f143124be1bd837f233524a63e3855092471d6496249198dc20c1438741618fa61d640b0491782ce54da3ccc22b271d1d3e17f95910dff04cc94f45f58a72161c2ba85830afa26cca6b8929132d13ce1be838114061a444f243618f4a1e1a0b0c6810f0904a64e389d11379048e091833312ed048e37f812913120df41c08a3f12ae048c3488a492b9229547da8a15149d048e09486ff12ae245c09489f50dfe255c3a78989147a28fc1b0853f0f8e248c52781610a1e1e64457889f11824ce4277812314662554279412388be17d42878799116623dc48c837306f60df4322864b085229644bb832f060a26d409186330d6a48e48ca492382521bfc50a8956922f572452a44f389e627223ccc7c726c11d3e1bf83810e861d447688a4e8dff04a419f899089e719343238a3308822962094ca5b06c2262409484f30a821d443a7845108961e6437f8a1b122e28ea3ccc12909e61d3c4c489230896114428b964b125e1d442a08361144628743e286450dbe1e64485492f825213cc491844b0a6a1144b2585171d2a26241bd8381233e46bc2e6956e92471d3c094898908a2112c74a89232b92254c4a1894d0b9a0e34af34923ac9604a248fc37b06fe18ec50b49178f8a19142e692088e9f04a43a7843f102357244a2474f89e604a44c4837b0e9e28a428b853508a2112c5188e9529fa28623a7c43f02511d2e22e8a2a8dff26241be8381124513ce4c484f3149a04a4225843f1d2a287c51685cd2bce0e34b258a4089e71144094c1291301065e7fe9096825304a44c1897d0c5e0c5c014858306f60dfc28781970a76109422680c5045a267c29c80e9224a43a411b91e2832f143c4c48fb50a720df41c093f7129a1a4449f892912ed04a64c38a570ece0d844c4853906e604a451b89171496268c29f8197145a255422189c3125e191c0e3960905ba0d54457930b0b8e1724460874b0e9e48e20cbc53f13460d84322819711821d2c3a78645122e1d9c4bb85392a5e22d447081c906e64c2c337832f0b8e10ae2e49238832f191429c88af11ba4b3cb04894f125e57fcb35412994ae0d844c4853906fa0e042a0875102c21bfc5298a3913ae230446287ff10a2237444b884f123e28bc40889f10d22290c22e953f275a13cc24e842b071a25440948197144226fc49889772a92269c17f83df253d20462a08a5713ae262452988c5112e230446e8a390a7225ac52189d71382113c40849c1aa0211624dfc9d72cd6113c3088a210b9a19a24b5c45d215d247e4eb843d102348f451046ff94ae262429c86ff1022110c48f864514523ed4287897713d224a61828b34923f247c4be49238dbe1b84a83491f94ae1d442a08361131214e47da850f0aa222bc46086e112d520463a8854106c226244958fb50a1e248c3708811118222bcaf648118c8a191c4948955123d1bfe0b087510a820d844c48539038e582445786ff0dbe06e440846ff8a725824457854113120df41c086ff146a1a444f586e1102323043228647137e28a237fc5392c1222bc2a0850f10221bfc37088c10c8a191c515895513811bfe29c9609115e071ca1188c126261bfc92b8976902314e4b0488bb115e071c1be8381280e508c46086dd096e04a440880cb019a277aa11c6450c8e277e4f4895513bd501e29c81c712ee0c1492b53f7866225da4e3c6450c9a271a4d1c37d07021b7c37089a2a76b163c91c53618a7215424f3c37d06fe0e043d287a72c91273e29c870f0e221b849bd49bb8a723bec45a91fd038e0dec1bf89cf13764d8416e809d276a288a4e7c5391df622ec42c824f12ee0cbc93d89f9068e0c143ac8943139e53444f349cf805a008c014801b139e250c4dd89f906824f444d04ddb8f8e376a9dac62f084928f61be83810dbe28f216ec1c705b94dee4f385cd13e51d1e1bf838111821d1c3a289da932b0df41c086df0dc22652957c1c7255d4d9614482cca5771934a6e508b860a4dba529c37d07021b7c3709610938b033406589c493d30df41c089e90d2228aa491c37d0702248a091c7c70a720df41c0870f024628f6370967293bf0df41c089b70d2227024b5c37d070225fc348896a939703140c949a394821a444f74921aa4e22c229cc4b9139612e429c89a32cfa4aec4ef892114a9277e95d84b90a72268cb3e8a39147a2544acc8a4b0a2e294a490c4b90a72268cb3e92bb147a24844a849a3a116268c22592bb13be422a95dd08b0976) (ReplayFast.packedGroup 6 0x48c0168a0b1a16111c12c92f486ff14e43e3815b259e071c48d419b805a262429c8a371296376c51c412992fa0dfc094845d03350dfe1bf8028893710a452d8029024627fc503845d2a02280a094c12312de00a4094837faa0225fa1b9d501148504a6459888d112600b44c485390dbe12740968129147227c4247802d1472262435686b713ba0c34ac441298252066e2148a5b130104a64c485391166224c36f849d033622bc44f84ed09de17e4094837307020dec8cf89890d6a1adc21487670832106c8d1901f264a432a1b9c8af113e14e4459889313121b7c24e819b09de1d2427685f9093622d48fe802908521d9c1b9837b07022454495919f233a11341ee843d083228ec8d08a29234616acab5842a825322bc44f85391166224c4c486df093a066c277874909da17e43e3849b11ee1c2c2d58129122a252c21487670b0e0dcc1bd8381234a467ca3491a312ee0d1c9da41298a7222cc446848e805325e4014837f005a04a44a889890b0e15d42c1857d08aa295c52885cd09d626cc1a3897689d700b44eb89890a720df41c0823101d225dc27289d90d22237ca5a89f08253110c4c485390f8e13ac4a28a29259e22d4470852d08aa28c429585cd04ce25dc09489d88a5b10a44c486110c5e4ebc51844eb89e600b41be8381273217d4275837d070200b427286910f3a1b74214862f13121f1c3ac853912ee54bc45988f70a5a1ab4324c4190f0d14b629c852c8beb26243e3842909d61d64016853906f60df41c084550a5608c413380bd01d225dc4e384e527324c7434886dd0f3a23f43c286ad0a5b273c296870a8a5711544c487c7085213ac3ac802d0a720df41c084f309ca4e6434886dd0f3a14ac2868929116623dc4bb878512761ab44e787470a5b0c149bd452ba70210a2279c5392d0113ae221842914b600b409189890a72282c4a08a0713f227f46ed88b3115e224c47b887912ee13ac22a8a0c89d7048c0168a0b13121f1c29c8645297e5244279437f805200b42148123131214e41bf932f08864a54b35845513fe282c50389f9141a27f43088a570a1e524c2e6864524cd00a629580290852048c29d891f122e2672014c02d085226240148a21124e14ec4dd4029846205dc214853b09d600b421480290b0611644aa87990a5914ae49d802d0a72008c00d852b09ca1fd2295c02d0852262429c857506fa0dfc1c08691026a12dc36e879d0f5a1e94295850d0bea295c20c845912aa10ec29680c9035e069c3c283270d5a3b6c0a7897700ce0704324937b060a2cd4b0689308c9300b452b89890a721c2ca9c88fd060a22dc4f8949313e517d6295837d070204d425b87a50dba1a4424a850d0c9225dc286802d13120d1c2fa474793121f2401685390b0e15d42c1857d0e1623f445b8929068e26ca324c02d0852262429c92c50d5a192447e88b71252260a324c98912ee1f2429c95910e1d14ae1be8381026a12dc3d2879d08524dfc1be8381026a12dc3d6879d005a0dfc22c895513ce10ec0d7852b0a5b00b409189890a72282c4fc8a0d124a26fc4dc452b805a11644aa84290052160c94987890c7608aa016d64b005a14b4214852b13120e0421f89570a6a11442258a29102228b45188e950a2e17348ed452d805a10a4295843f14521d2c516402d885214ac4c48539005a14d4228844b2ade3a5429695c90c92575451a464993121734091837b2bce0e34468894d0a2e53f2296c1232cf500b62968429024600b4011802900360e0422985350896286cb19892713f257249ad80c71286268428b80a3205d14b62148123131200a400d83ad0a5a0e3451a88d114064d6c229853508a226ac4968c111d2a29144a680c70b9a145c05190348a5b0e041be85392372156c8dd83ad085214ac4c484512b923a548de85cd1476293428b89528853048c4c4837d06fe0e044be89330c9210a45078a55268e293c2968a4908ba11442258a591d2a289c2e6838d237914b621486492c962952214c97d024610a446285210a5a1d1c21488c512fa1484ae4894e8e8f25f428a88c488531dac4be89890d621ef432489330a8a161c2ba86d102460df41bf838114162784529934714961454b0c88b1120a1d1c214892f083247523b5c64912fa048c1bf8381118a14544ed88c512fa14543b5852113121ac43de89330a8a161c2ba86d1024614e4228844b1d2a58cc29689a3149a19142e68f3f118514b61bf8381268e14b44a048d186fe0e044e648c591a225f44c486b112fa161c2ba86d10a720dec46292ee91a319244c148c58ab646c23a7c1670396192e20d818a8c9327043a7893f0c920c34462464992ee0df41c0874f0d2214e44c4897d1322146c49488b311ee153ca6282ff0c921e54099864b06960d240748cc909ca0f7c226929f12a522c68e484192399192e4c8876d0c9326244bb8539132225f428d8929116623dc3e389b50e160d7c1be83810e9e1a4445888eb115e153c49985450b0e15d4368877711820d242c789bd0c8a192432584e50c320eb4468493f938225a2462c37d07021a4409189890dba1b7c4ca8a0305124cfa3a7c12312de14e44c4897d1322146c49488b311ee1d3c370958f29891d3e1c0837f268e14e44c4897d1322146c49488b111d626d43e38933084e161c2ba86d106f627bcb0c8611137a23144bb834b0692)) (q (ReplayFast.packedGroup 6 0x26e628681ab0366063a4dbcaa10a362ab24dacc070d6630124d9c68d0d1e3ab46978e7c9363132496749af86221bb472b873f0b6e4ccc0aa482788ee1a743a987868dcb0bec17e830d053d127e37293b11352127c34b88271acd26b60669374935717f439d49a98dca42ba33fc67f2405269631d95be8bfb1b34362858a84af17f412b8e0693471bac39d49a1a48e3c8a4cec7cb0cdd26664888150932f167436c406180c2397a4cac5dd0bb2162a4c8c1730ec6502c23a8326931b138cb0749898a7654da4c3c53b139526160e592b90315260e06e802e93030c349d4453382d214cca9b497f8a9214bc47992c90f7102de4b5821f102e162a057c1cb035a062c05780b7122113c60af81c309e125f60e392b692f74a3c134944e87b706cc1ed49798b2e39024bbc7570f0925ce6f28e4f288d25be3d6879f0e71075e0eb94428b7316e4af84891912214aa00dc01b245d25b600d92e292d7006ca9449698036336a4b1c01b1d1d1d6e00d875a92c3006cb21416d803605b2044c01b0111257e00d939492b7006cb0349578036582a4aac01b2b79254e00d92fa92a3006cb0b494f8036589a4a6c01b2b2d252e00d957a928b006cabe4943803654ea4a0c01b2a4924fe00d8d9e9277006c9f9493780364a32499c01b25a924c600d9250925b006c939419580360652494c01b24c5247e00d920e8277006c09d4911803647e246ec01b23f500be00d802e8b17006c2c548b18b9a504244ac7710ac921d61e585e48aff15dc2bf887490fb078c0ef830f050d0cae3d2832a8ea306c44d74457890e115a323c1c924ad17ae26082848b0b1f3ca9740f1807603c2274c59308c5022e09b808a85c31b9cafe426b8f9e33e206bc01b049e068406b4251898a5242106c4c12575065e34e8f56819f122c8ee402b865a54ca013c5112655006613588b1032e078c0f0891125be266449482510a7621f40b489ad0ea2114c4d887cb0a7e02ec8f981a10c8e0d942c4802b0aee009c2c2857f0886113c4d294db07fe538c06780190c2219b42f588e50dba21fc98793ef1351006649489110a7615dc00c88390849065e0cb81a1041a094449481e1017655a448f841524bd065e0d088b10c8e094449481e303c2244496f836503be02ec229853b10fa55a40cb8a0902d2110c227853f0f9628144fd89f70cda033c47288dd10fe49a444a930f18ca280411982391dbe3f9c7fa89e309d20b842f548b1930a1154128426b9252094405c891103c222c2128c92d0342093c1358251125124be3ea9368925b0684127827292570aac829492983c6078448892df29dd249e0e1927691c7144c471491f83c256ac85449119222247c4b9492582660bf248fc98d066625b248dc24d017a09ca488c91113192456229845104e524460f181e10646059c4b9834b126d242e0b49536834325844b981a112da0cbc199833112b62634485893680e304d4038490b83be078429d9403018a56b2482c0cd2c1923460e48b4c8b0f07143e68586918b0714aa448c3a74623ea0d0c1e303c20c8c19281af0f4e0682448c89112150946062863304a122c631d824c9147031412648478d0a178a408c1e303c24b7a3fac3130db11e6600d8da88247048c9fd476b94fe29dc2618a7a8e9712847b0426d84b209b23a3c7190e4a1ee22fcd2db18cd17d69be92228afb0b2445c803d28ad14e63d6879f0e6d14b637485c289e7069ca2a44ef808201f224ec51f121d115e23e919e8853145c290851d1a8d0e0619f8c9086fb070c0e081bf15250dee340824c81d303a41a28343167903a6652834b15e100a65618bbf06962fca011c7cd2401006e24e84290a72008c074802909de14e401180e90052138400d849d145e14b44ee845700520dec1be83811e4a0c4c521838d22b5006e221849d085214e401180e9005213bc2798955003625dc3e6849d08ae15f44988a2f038a161e6d395488afb14e4011857d01d113ce9cd801a8047127401182310036198c27982748b0703f413a44ed89c213b2296d4c70a5915f627080288a5b14e4074802909c214b22bac3b322b513be2708a208037261c277801b0a5b260c24ec49d12ed13be2268986893b115c29c954489371384b0a4457893a126c139844308ae126e24e849b075a14e4277823101d200a4270895504ce1162295c6e512d5115e4bb802908ae1f3c0e483811e4a126c29c896312fe4aec4bd449d805214e427783811e4a25dc24d826908ae07243e7896312fe4aec220897a88af14e4277823101d2008e01484e11305006e01485390046006c22b849c89df13bc17f802923221b2c16a44ef92be26441a4897689db14d4b3e44eb8876116224ec07d09c259da24dc9790853113429c802909c603a41188f7f2ced0dfe3e8954086e73d34488419b908e206a094c7a70f0d048e8ff88a2805b1bb417d40298052113c2148a5b005a048c1bd8381025214ec4be819b1416281c24d850f233d066e21481290a76245a094c42914b600b4094819b146e252c2898a388337066c287851d129d066e4a88517149504a62148a5b005200b44c485390252066c1bf89e114a624c44a88a4b138a0dcc0af81bf0a8212744f8896b025a2a7224ec02d1262262429c8977093a0bfc18689dd0d6e4f8a24ec977093a00b44c485870aea0dec1c086d713ba0c1c16d449d8852) (q (ReplayFast.packedGroup 6 0x28de01682fb0b66178251ad1770302404a519c599007a3eaa518c5970b3242520c8c243032128be37594bc945b090c2f887f880a301445c6486d8be221b2515c31b049928a640a829c8bcf488c72b85b30bcd289e657834b191914062808a20942b2854513902d046a448a513c23704864012511c67929bd288630483fe917f13fc3a848078eea15923f3c32104591e4e5c28b8116f22dfc5c4879314d515b6190822e89cf114489485e887db04240c0803907da201c0924469810e06421fec5950be20ddc273868d117e15b443887e708d101461fe8050943f090450ec23f20650ff626684c5194d026e0b683fd0135286e97382c90562454250ccfe9218206048204a1785620af48984a159fda437411e90a08f231e446258c47098631220b7c16f141f05ac0174a0d97122e0ca738b789417069c9a749af86d204cc0dd45dd86221bb427187d119b21cec2ec85dd0036152c32c89ae94133d94a9140d583a203540dd4a07861a4a7a255c4ab09ea13dc23c800b1cd128163ea85350ac1280e0e981352a61280606b82648e970f143a549ff80be016c0dd49fda88e11d24fcc6eb09ba1cea4fbd07720e6120483e49f5812a06ea4f7c6d113de1a6434d882c93df30bc36849ed8b2e079a030cba316f250945c6400b801601822dcc00b0b7119fe005867e8f33002c3cc474780161d1a4f4c00b294d17fe00585fe93c7002ca2e49e180163a224efc00b2949187e005861e9393002c8e04855801621524e2c00b2cc52706005954c937f002cb1049b3801638424cdc00b2bd525f600594fa8d43002c350492d8016587248fc00b2be5241e00592aa91e7002c88f48e980163ba2416c00b10591d060058740902b002c9bb47b980164f623d7c00b27bd1e8600593788e3f002c48346bd80164a8a2eac00b1ee51536005871e8a97002c4964549801623ca2a3c00b24a5125e005891e88f3002c3dc41bb801606ea1ebc9e117e10e560e591f302a50e3600586a108f10de6a1a8401264108264a8873a8367002c03083a68357002c0ef87790efa1894951858a814f00ec01c9040801f1a14b09400b93c6382c0058eb513be366410483df001e3b3c24b8395014e151c2a685990356116420184190cc63a9c7649237048648fc91a41ab81fa08220c8d237007650c203dc57b0ae61792028cc9709863252005c00f13de12e476789b30412019c24b83950f42151c2a587af0a9a01440c887370b221c0c4df86bd1a6e3474ab888e900f61f8454f800b019a25f2028c00f13de082424b854b0a9a4b4475083e100a206cc0d58379062632721bcc5470a9a13041c68d1a8357151c2a589c5035506ce00789ef09723b3c3d085470a961ebc749873b0e0e06ae69b8121898234b2028c4b90f42151c2a587af13da1cecab8400f93c6003c4ef8d98801f278c6eb89e3072a029c04e8547035606cc2a4800f13d23b22007c9e3001e3ad42ea8fb31d5a042424b899b1c15003e4f181211382003c01c80508243021c04289c880a33ecc4f18ead0212082440a8ea113820484028814d1d2606440ec83790fba20642748e0a841338f41eb8e0b26ce0f5c95a8e3d1c16277c4fb872d041127a63c08dca87af38f495a89e91b0e0f5c6eb49e993be27d44f48395014e521c1ca80a713f2104c76449f9806e125c91b82431042202c3fd89f902ee27ee055800d023d27e61ca80a708260e5405385470a92350424b9237103a234c2cb89dd264e399c2f88fb11d4d27d61ca89f5014d27de1ca841f014d077640d87e103b927d62098d6a93e7096412649f18ae6178a4f7c5d51bad27b624b85470a96324c189957093d700dca0749e9872a106405349df872a106c05347a987ba17a2104c1ab0366062c1ca80a70f521e842a385490411275e2bd86d687af151c2a5873507ae13924dfc3ad13ad125e24b89bf13c6382a4dfc2c31b0d125e4ef8497137e1cac2ce89e91db6380a4f4c9df0b3a125c39589bf1db60b0c6e749df93be38dc1618df893cf00dc74e49df858a0b1c6e349c7804a08b24dfc9df055e0ab41558e371c0a361c39589bf1b0e388439589c693cb11fc233c3af08cd278e1ca8413014d211e395859d274a15ec42349c78a8e152c4e385f913c32fe460249df85fe125a1f6c85d11020fb23b7c67d0edd277611b9458892f125c16182b71ba1125e70282b91b8d119e24b89cd2892119a4edc5b70bc9002e00593ca93b336e41ff49d7a916152c2a68eb51d420ed47c18d6a93a33b8c68949cf8a222b1a4e6c497249111a61fa800d08d11afe2cc82b30d7d27267538fb11ccd26e62e68acc88171a149664395872a26e42a385490815271e2a3854b0bf22fc2243cb3309862cea205cac317da144c5f543958f52121c3d0850d0f120e547d989c9082a120c20584870c7626e42a48ea709ce382c4e3841d1b31271e11f818515b5102e2058dd6872b1e843d4850d090e0e543c144879372271c2438e2c938f151c2a48429138e143c28a8b48938f15242a38429168a146c5a14395938e27342468394939b105476749c9882a3ab24e3c9b90a1a1ea43d084870f0e38b2243c9b90a8e15242438f6b166d121e2a385491bed0e562438d871bf212046f18dd707ae0e52243c4871bcd27162a3854b2ae213344e1c4c51a55270639489bf87ba4b624dec5f91a7526ee45a91fd01d9) (ReplayFast.packedGroup 6 0x418607081ba852f05ac14b4d3ba54634ec83052a3a34e46b42469074a52b418c23f915e9ccf00647335251861a488a859d29525460d141a58af6855f0b1415790b299bf49441a1835119be33ea09dc2f9299e04ea513ca2715ed3a3e74781df05e9469624191a4a54732341a88b16a52b2d2467a8343195d4a36074927399de0d4458852718d52519c92c52678d4212ca78acbf11e2a2efa14bc019052e0ca24d5c11303750a4614883248217042c9c3923492c7175c3eb89631355270e4e18d36a4c72afc5ed834b1775497e3eb8738a4af04d49db87b1137d494e92b92529b5b2e9c5c88305176d2c1e5838dad191a0cdc6604dad9b5a0d0c63f4b07962e36b45835257ab6a0d2c1988bb8a4a72b3cadb8abc9c930a3c1914b319c92286a573cae726922cc214bc21f052e0c9a1c0c38118e542060159080a4a3494426694ff1635494659184c31651264ea278993257d492646e84b29ccf24cc733495592aa3a82923c095045d17ae5e08bbd172617ac5b6523da3624bac4fb522f8a9e55c4090c4c7099a048264ccaef190a0d2c64c520f8f5e2782490c7c11242155a901c6eb19b148061a28b68a3b7476c61b4da99b5211e28e0cc572381306661a8c1898af315ca618c42a3f71f4c3c451f9a9060b0c69651e99892551461b4e2192a238843bc8478a3c70a8c18a51dd8d3a0b4a8edcad7068630728eac33f1855474e49693a4a28b45148e98c49099631728e9c4c70992312a75cc3311d7147363ac8ea0a373551462e5151a3722fe262ccc4d06962b5a62bc34506862b82629c72905a9313e6278c5318ba12fc62b4c53a2a212ec62c4c4f98a6313c62851c1983630941a58ad0a37750740f651b992a61ba41bf51a38c9e19442fe896ea3231bdc2724e03a81611d4701515783de080c35ec0470d7945462648c4f8986313a56fcc4106862b7a8a2cc4518a6133462851359d064ffca0083a2923b0ddc48e513197b62f5428f8abea25705b428243ed89060fb2893d3f51585448e74a8aed06922bea19dc33b15d9447e5ed83491775445623a91f4a1930c7c08982a0a1630cbc1a38aeaa15f0ca40b58a29064942a61b4813b005e06ec08982fca00f42a480382331fe542a611c823f214942862d0902ea12f56c41695073a8c622b26e8c2891ba1414e28e851b159d40ce3ae867ea05f24b436849bf937e58942c5439d8de60e72816cb97060a2ef280fc3670375407600c801b0f09401626e84e32a113ff601b940c9f671ac45df4fb1959a2ae41828abc968b143c5a24fab8e72318439f4f7394b2059c65d425384a608e411f90a8943f287c7f94ccd8ade15ec3684b1d8466449a586c23322292bfe6668b0d15fe0cf458e4f6b8c1611e250eca1d21d93da611f901a9eb72eecaa28bd49eaf2dfc5dd830117293b3e3eb87370f623b3a702c367063638127a6cb8516f22dac5c485eb17013cfeab4912a9e432f445e784bb17a912a600584a903753ba65569117123d3b3e3eb87372c723b3a768c245192913fe09983690dee1a444df8479022a13fa767c7a5123d3b2676f8e4f1de913fe0d684b709fe11da75acba517960c14606423d9ed23ad411e959a9d6b3fa411b90009d5b0c741674ea7a90632541218dca961b0cbc1a48b0c999b0d1c1a9833b198d32ee6668ce5067a32ea750c7d30f0933361a4832f19993a76496881505a53a561a0834d069e2c72749cb8d2856324a747cd2b05f13a26695933e941b28345c74e7d8c360542734c1a7036a054a733c60f0b15397e0d481b7029d11b604a822c873f0e7c2368f20932b1d843ae89949c83166c7084d4b8f8e1ef46a54e3d925a1b5a71bc7ad0f3e1cea716c5b52c4936e61b384790a8f151c6dc4e0b8f4a382a710c9510e6d38462ff863c9c17183c6954e058376043c5144e038ec6504a6fdc5c30b151b4e2d086d30c7937e635092988bf3002c1d443d78bf20f5a6fbc9ff0401379ea4b84709bcb34ac23c4de3861e17f439c4ddb89b6597a6ebc57b2531346e8628d1b20d93746186933e9b9f1af41034dcba03a40941d98f4e9b8f0bbc23c4db98eba162a6d4cd250de6162a50dd2e7143642c48774da78b0208b26cfd01d075e40926ccd0c9075e43421cec39d0b851fb63f6806e936f26dc2878511154d361e00d896e9ad71a846a3c7af253135068b1848d22d134ee2458489236134be2dc83a69a5b41e47ad83b320e134ae37a86f10b15347611685810541182630484789a370ac489a4cf98bfa0b4266dc71b0e4e11e2664c7210e6611e2653c659126e49c41164c95a3664cf47d14c679a12542c5904c478fae17f4617c9510e71174e46685d29823170c4944bf996761e941bf4a93952618f25f5c1ef008e205417985ff0b1500063f9800096771b2c56dc7d10f092ab63d2879b0e7129665568a59161d2ab61a48347165506260c4818703752a868ab834706922b3a54fc28f005d2a760e588c8852f0a5c2c54a9392a2152a52dc77d125929661a98ce4895312a41d24a57828e05044be4a55828e05040dd4a53828605240dd4a519eba1cf42d0895092bf257c0dd4a4f8b4a4c5251bc1af036a046209bcdf1053604dc51b4a4d8fa224a43c14a4b922248ca524c30517192916326842c948728ec4104a41843e183a51fc75b0a0528f60c1877515f528ee01c880b0ff6451251ccdfb03c9)))) (q (q (ReplayFast.packedGroup 6 0x361e00c864f0ca2361aa6acbc5068a301a900d4a716a248045ab54d1955a3a82325c64b031d533e621954518bd531e18e90d68dcf1ba437340038ff6000aa62c5f300d9530e5388a81066629baa5fc2c522d132665958c98a97729c452e834b150135066a09062a85b50b47b58d608aeb45942ba8f8ca4cf55145e48a7124ce3bea955ca5b0ef216e495554b9980e55145e554a7a94e2f2c1a08b8ea96f2d8c5348b5b15664d745b454b58b8636e2a56c7a50b85529e1a7834916f94aa65df8b3517d942765be8ba706722f2a522cb8d17022dac5c48a6b0f8e29124e7c51f139d2c3684e8b0c953f4aa454f8324a9335264abc54a584d24ffaa51c55324cf47fc790c0ed273a2dbe0658b6e9c5b2f545dd8abf17a6144c48749619c5a162c4b0926680db165c03681ec99bf1a84238405180a2337c8594be997d23c82a48cb3d2a221324585548b843e162a662cbbb16fe0c1c5ec4b15962a2efa585cb0b198948262a087450f7e19141b19208a90f104c89454778b4a52320cdc30b033607aa86bc60b0ec919c672790d682e304d46d486710f5a05c4ace545da55609d28c0cb5716a20cb45aa50efa1de46025cccb99177e0c045c14f99876a3e62a2cc4c9177d422e5b18b6716ae2d4c8458b58a8af04d477a9625040d5156a13939ca80f16d421d407f80fe0642733c1e11ed217f4a034be997d22fd425e8bec97d313042638be88dcf1e943738e6694db29b453f5449970a2e342618b88a88716d42fc543196c655145ab542b917e06ea06ec0dd26615096831848b22d14f5e474858aa1db34ac17d50d7a88e0e8c74185bd05f5401e9eb9006a14b197ca124fbd88aa34f422083a6963b3ef41208b1c9f7b42948764e75a3ce39d47de4f759eea0ecc86b542581be09929b5d36b0b15508e12c8deca73f4e7c07645f784b217da37cc4790b721be217bcd2b05ed427611d82412139507699095229ed3181c3058548961b2c34862422984523da48625413835e099211cc2392139503e4d582a08d830c6c0ba46bb84ea37b407982648453090411445678d82159c35d5265a4ca363a852c23b2149501e3918717280d437e34d877b132d12be7b092210dc612bc25885bf21bd50363758f5ca80f152c4968996a8070dac6f6417d8dda3d7209ec17d04024ffc101813d2c494fee2da85e4a7e71f5c13a50ef856e0aec87753ef93560a7a9dac68504e949ce19283270442283a6a4cb3719d60cc46684ce5aa920dc4a878d48968b10a428d8b4498ff31fc1998cae998b4ed4662833f19f503a60749273190d2cae5958ce506a22c3a96ac1070212452a89dd0cd0d26544c20c8403231e46a48d5919d233244ec2d586971239291e37692d4944b291c2448a24a7d31c9c49693ee954f241455346938d26469a81cc23f20714b5649b93f29cb7160496a4e4da7d2301259ece5b167a393467753f797b62eec1998ba896570d141a18b2a9a2b2f6c1a58abe99eb34244878cdc9983330419c8cf4943f143c28d8d14943b28741228a1e805700ac0fb8cbc9cb7396c59e447d88fa122c8234dfb926e099410d8d2b1bf5357e31d862f04e930466af8c10a1c7438c824848521dd4fd661c890f18a147be2cc91ee84a755a412953f3a6f6152a9f7c76519b54f7e0fb8c869c43189c7104931935624c29ecd13b233a46640fe911aa04741dc81193cb83063f4a9dacb0b163541de0c2817f20ed4ebe3cf8264a7474bac0f64e95835a3a529cdc7b10f461cda9cacbbf2a8a2fb2705c7ad1c1548f614f94d9136526ae08789aaa34b19442e149f7a47a27dc24691a49b33366486653878fb21f5436a53818f621e8c39c537f8b9a46a2995d32b22c118f62d085ff0ef218f29bdc1fb0a594de65be95451711325e64b954519094dde3bd87571443288421248bf917e483a9baccc30d3e407e089810f203e0a6a9b4cb8d2bd22dfa9b3c7cd12094d8664d890515154d3e3e88738a5834b0483c4609a9b224b2302c6050c11400e9459002a67b1dec973533991e6373a1a9c353068e3242997c60b0c0e336a4dfc7810da519c633889bea65745941d7915aa64b182c3f352c5a58a2f1a98ec7d1185d316662c8c36a62b1f443c34de586d23792710c6371c414c4e818817f21114c3e94c91f4a6170d9c9295309863651dc15052fb8c161d1a97ac6f526654bbe2bc85710bc94bae01d803d1fa54b9e3d2879b0e6d4b6e96d944e8d571eb43d386ab127d4b8e0bf8a3aa5b7596404c49f18af627c296ccbad177e0ccc5f94e218fa2388259ecb03167a0ccc58852d58ae618f24dcc9b915954b3e3d287a70b854b162e68bc8a58346d424691aea57f20040f752bba96e25b282fc2c30556417a858cfd900723fca74ac1a50315139e22584e68bbb0da42ee41ab8c6a06aa278c51309e12b4e29094ac8dcb04cc37242578472095a044c019011127764ee8ad298af3a5462b49dd868242c24b4c59713b924663e48918815f006405748b18f8a22c24abc01912d11d764ad895685231d741484d4b8f8a352a92dc1c324b5049e34f812681ab0dac06a4a078266281a4d8c7c71361432635390c8a56f0f3cb2a52b587aa5352955c62b0c421af600c858a83df07bc35e493d86ee24f2081c3630205234632288d08ff3090c3fc493ba99e24ea4a2c01912894a8e91681fb297141be16182c520dd) (q (ReplayFast.packedGroup 6 0x224318cd3b005100ae1e48079028e01d417f831500e2092c04483e101fa0f241ef8067003209241188d5f0c72106421e862912a200ac318931f02f649f434f93df154f289489d46318e6e34ec3dd9361190d00ae6af824b011209cc033824900564c7c0bd927d0d3e394c5128aa70c6234e2553c26b12620d445888a65120a2cb2498ccef154e347a015c24b01120dac9738e7119a200ac953825f0af624c2015c53925ce357c1248265035e0ca40154a09941250d2668d1151ce132ce24c8ff3030a43a2531d52323ba11da318c33919a111261448dd10f4a0c9215ac019056a1f5c3428a631b0e112431889530c5618842968c2f28064aaa224c2b50d0a298ca688db908920ad472b8cb30fae298c1348e6f0d860a6c7e981cb27093f4e5bd82a5056e42b25bdcb7b156e0cc45be4db9856a1a1453194d11cde32cc15a868514c6361ca0181550e8e1dec8c092b3182f27745be834d1579298e6dc86330d0a0ad46dc815509c632cc2248fd3182e298c64a8cfb0ee60aec5c74a638fae4e04531502996f651cc5be4fd38d0a0ad46dc815509c613741348e6f196611246ca8c1724a63f4c0628441049a53ac1d24fd3a906427415b94789cdf1a1415a8e6f1fa6361c49187410e3205527e9c6851cde0d9c65982b50fae00647e986230c5a30bc4a8903302f53f4e33d8e6f06ce32cc34282b50fae395c00c8fd3155a42bc10f85a7185d3f4e34282b51cde055427084e309ba32cc2248e5706ce1f5c49686d90ade3d5c134844107463d3415c8d2c9f4b46d497490789cdf1a0415a868502aa36e46c394d10e321d026dcd201196732cc6dc80192a4a1a1415a915124a536e63408019056a1a14659815509c2454426e91a32a4a0b543eb836704620a8c37d80190cc61c643668747249e36e4a55853d0b52495401490cf28de079c40d87e10ba246ba67dcfa5232e0ecc8da4cb38d0a0ad400c91a30fae055472b94032a520b543a389c705991f9e04a87e6938f182c18e89c710a9305e00c8bf9aa4a498a224c68108912c563ad850a94c71104774444988921a1415a815514c619ec12684e1097242e472f8985162a4de41619062962b2fe416a82cd24a60c743a34a6388920ad40aa84e114c511263428449056a055427080192572397ca7181550972091c60b8d8729a24a4c3a395730eae1decaa28b1522c5305e01492531eca14f4a3791628893112415a868502aa138c26e84551a7a1104ad183a50ae92e8e00c9524850739bc1418b8c94c708a40aa8b5724b62d8a4a0ccb319f518067e992ff20510ad630089850569180615a8449803253ba15ac4510892180484582b50882499c318815509721f4c13484550f124e2c3ac92231f6241dc7d893cb268d0ad660b8155075a156c88f8601211618c43428c1704621d9c224866324ce2e8c15a8c951b96159446c8823246e520a15ac6012116115400c8449182e05542ad83ad09ca499c0308941094e1d041c584410a1a12e413495a11f6236b45318331056a154a9a3d57314da298ca515267a02218c48b386630ece08c42b288d91046366c85c508b8d0218043e984490882422c21287890eae0264a94508b8d0a18040aa844908a2422c60b83ad09ca511c03095a91d4e500c4a281552a4e1dec16a508b8d0a305c2ba9167089240441d68451088219c4122908a94c70df41b681c714c5305e60b8451089a499a97bc4e502a9499e0aa911f01a1496e25c9544982f055425c8451089a3d6a522c5211591180634084630c02499c220826925ee11443429253075a055425c844908aa198c126820b24b619c460b8c9529061fe415b85f11489496ead08fb11d6a496c1a588af16da554c5de52f78d0a112422883ad02aa12e46e58455088219c4a9952678d0a1124300845108c6055434384410aea0eb4126925306ce499c20180990ec6502c250891ea4cf1094272853d09424d1a790c34b17791806226926288c72a8484944498d02112472f8a0b2572118c342841b24ce1f4c134809d08aa006412392930f124e2c3d392231f6201845368dad2ab60b3449492f70b8626ac1c581d30882568479083310c021ffa933c463089209a495c81550972027422a82472526114422092672ae51126228809d0d0a118c224824704d21134118844108aa498c0aa84b90cc654cc3389483192a3e0415b951aaa673ad47d88a6d2b423c848ff925a88931134342846304d2498c2ba95331e1a074c2248e83029d54ce04e81550972110422a92671592301ca97c34b1789118e50595310d0a54bc22695a30ece397c33192552a66520c6968575192a118c40e88d304821592a99c455088211343e98d3d1f7a34bc2bc87591ac154c66f6867b04c954be22a84510882027455094b6aa5337b433d936aaa4f1f4c7508479094e3aa2952c4cd216548fe3e392a50f8e1c2a3d0c7a1291648faa92d4e31309541e5ab8b67060e2d42a80c9290f0953fe6959222a9fb1adca9c54fba6822f02a77d439253d538e05f80b129bb244494f49f58a3a2cd2049c09313e94dae5058264a47f1e849b549ed8aca48fc4f652f9802e4be2a1cc0c10166244288fd44709c93d3e37594389cff39fc0d983a7003a05d265dd0211e9e0ed48124c2d997630dc61683331899316688f8b5894b3296462c49e38946278aa6dcc951f0208dca4154d78e82) (ReplayFast.packedGroup 6 0x2fc63a496b8ef21df4363896a98eb072c4cc4b0b98ea32141988aee96030cb455d4983990e32f419b8b10924b34ac0ea47c189c60c52176c9ff05da41820d3c1af034e062a1c0c2e905d60c7c3a881ba83ef0e046c681f7210116ee9ff82010b76016c21d4497921e2df21c0c1f707023632214d3e1212d0d866a587c10f96353a06cc0d913050d5e1968b00864b071cac641298f3e04a212bc9ab10a908163ce836083fb069485641d5924a0c52015c02b0b4209240fe832504ae18ec98f817b083210142fd8d950e5a1c6c39381d522523654393801908b208148528272840b1a6c10290a704e5075600c826703aa110c24b94bd17d2202212bc325005607f4396871b0b420924125863b0bf64c7c0bd84190896101493e869f003228fc17f928106ae095c63f84291616243c84e4b0b88f64ab4155913884af4e5412b92ad21d10d5e9bc83571613337c650435786ae12ec6448c7b066632a2192c31303f90486090922f099612f46a141fd805610642d08edb0492092c0c9910f03fa0c9431d925283fb00ac0fe910f0aba106412581930b421ab412482ff0c761b4448a869b0d3249f41b584790c7e2cf45858ecb1611443e01581fd05fe004420c824b0326168435682490c761b443ed902f24fa18fc585949124da2c220fec02b03fa1a4e31d86d483fb00ac88781fd0896168431d943d08321a4c5e75115967a1a4e5128692a21f443c88a824b0ab6064c31d9262a22b12e417f8f5aa21f137c0fec02b0546168476d80190492092c118863b287a33343688419080a28fc93e8193167a54445a281fc92d707bc4b550ad9cde12ca683c59b27f533be07484c721652ce676f8b39244100ae20c802a951f2a445328331151d33a61698a0923e9081637182051bc9337e6568c8c863f06ec18f93ee99af1d5ca554cc18b32164c8da402b805657246604cd5a57e4982667c44b0bd10c9619283230f36068c2b04cc18c76330401441fda27a44748cf81fd233533061248cc1203e2ce44fb4cc1998200ac12482d319aa074c6674cd59ce2335426f8f6699ab4b0489484df26d1333e2b0879b064a494a660c02b0faa1e1c3d387ab0eae074c2b084d719be27da656cca50a22327a63fd1df19de0cb466a4b4999422bc428f863b19492cce287851b19592bb6132827286af0d5c214ccc1068a0cb466b402ba21e092c0c9802b049218ec2148b451eca494a4ded12717d90c662888d06855f0eb42f2402b95da092412582ff063200ac64682af251a47cc8f889df25b10abe17f8c8d055e2ce424389bd07ae4aa24dec3110fa242b498a44879e4a488418a402b86322bb4015824904960bfc18683130326447c504930124fe2ccc59e8c7f06522d243d29281137a121c1a591149667092c0c98019049218dc3139293253a35245a484c321162ccc6748331199d422e09a84b30f3a422a88fcaed0632092c0c9831304920bfc31d8b3d18fe1a9419287a52502469c487911599da40c62618ce8991b321c4878ca098ff33ac59b834b1a712d268188b35211205fc58843198496064c18c44579c8e4de21abcc7f19190c661248aed08ae1a9412582310c760c6459c8d8d03ee0abc1c043198d4a544417f82a3061a0c4c5049491161647943589031224a43a48f28b35229a03c418c881f109a0d5a352cf652a461a9222bd1a708ae46c2576c2490496443c0c989f7203e2ce47388aed15f72d2428e851b0c762bea5a4caf70a4218ec6574aed8492443c4fb901f16721a94738824b032612e417f8b49166a2bb4639833f0c763242352c32506461a94a334b49969242ca80fc30d203e0b4a5a4cb490e664c5426e87a70f561d5c66f4b4996922824169831496930c3459c8e71171110a6a888f6508522d0e5a48515168513ae20284ea965b5184596510f849618ec0c98028a15b1e9c3d590a38eb227a2845c7a50f5a36a280fca0913ed33c614e812f02a12ce659c952299670f747b34b399eca4962596c2031bee43240f749319eca4f1a335c115271100ae335802b028e053449887810efa1582498c66b0056051c0a689310626168412486d12b9249f49294931a70e1eee20c85608cd70534015824905fe19ac18682d3141247d412580fd2b92019c21f841920462cb2335c02b2b9200ac80f8b3904ce053417f87bb0c2218ec83b85e926d22e344988c871516328c462930d0cd524c68d484cb19311eee0a6802b203e2ce4738903323ea099c0a380670492092c17f863b20ee0c542b49221214a1064596856119661eec6788345126141de20c9128967303f41394b2d96222ce45329367165940cea918ed524b1407e225802aa01b536474e4631858618c27e9d41f0156021c8514257855640348879147229a452c01d82568c630aac82c42af855e43d41559154805703f4318802b029a051c139831106d20eb400c82490c7618e431487db1a561164202865f01be429485389af1ec222fc9104e6f8f4a1eb43d88da89b73407c14e4d87880a2a9a4e1c6e32149048609089c28c63092c015830d0c6218ec20c8193193118c6015830d04960f7c03c8311028e01d4044863b08321b54318402b849200ac07e8459080a33461398aa7a14a1b8c853402b8492092c11883df079203f41f08079028e01d40448d5f0c72106401582a30626334416586d1287a49f45538b3c99a3))) (q (ReplayFast.packedGroup 6 0x3f260a28ded01aa074407982ff09720c547e486c11e9b39c49bc46c1812a1b049388f4c9f93115465981451bda035467980f3089e0c546f682ff09ca3f242b48e7126d22b4496090889f933b7c1329271025227dc0144cf3882a1e2c1a74b47968e0d0c6794fb79cde12da7d6c5a50daa20e436b938b002615ec34e952c996f32dc8da8595236532de2c78591236d30dea8b8b0e95af32dc56b8343186d32de1a0834d161d31be1808307196d29265248c6e9f4f110c16383269cb30b0472c4f89a9063e0411a8dca9f0f15d4a4182bf19f53e1603185c1089e110c1d34c2b98560cdc56a4f799ede0ed48684f759ec2099485295088bd717ac7ad4f719eb655ccaa292c4910741e48d0888323693b8e4d58a2b1be1276667d87731929025e08a809689fb1e943cd863c812f025c27e89d89377460c835818120311b061b489af13561b02432c9bb10c93b1679f83731c9b0ecc50a4e05a3063e4c1d9916a9a1f277c0c781b102c64fbc18682a09377393477183b11d8921964dd88651c0a43aa432cd0f05663e1c1d99140800300044324a3fa81603e400c8267049a10049238579147d3d8ea2493789ea3167c4ed94df0d751b0604a86c09acf359c81a4f4da8164a3c116875f0a053b8e7c48fc89d8b436c8e582b3228539361d783b51a1e3e141598fac9c0b0acc8a74d67a1e247ac23491ce8e27173438945eb96e655142f54b7396e62fd45cf828517c10e3ead195432b3e55145e08bc9258a02b2193cf4d16fd087699b927f135e0c549738539046200640a88131111e0bfc10e83271c0a2444678924d0fa21f642bd83a924c60e3c24c93789a7f55147264b1b869a2c6a689c2451fed1c565b3871516b1343e7ba83b5075e3dc25a0c1eb2abe47ba1c7c38f16820ec47e48f631f6e3de21c7c3af076a3e9c1c78f509683472c8de907f1202436a591c019064e3b146b34b1982660542289c513099a130c58c451396463b8c2898b409647344c2608d3e96332c8c2898d0e8aab4bc42aa81c316311da63328768823306d408c80d8a12f28046f64bb9865e0d245dc501d8f0a52b4a804f5f838e528a61acc350499337e1b481aa98af1ac49f1434f98ae0d3a514ccdf14513d3ea018e1096372c6c58b84c316253d0e04680e09dd32a44aa28aa29bc7176441d4d238906457a57dc53f0a8615146914a4595f62914603499980ea26624e2c01b12a227120ffc1ff12752c56a6a8b88941f3334a1e8b1481cf0714a0280e685bf0c8c16f8a0e9adf053416a4caf88f2170c3ad4cad83c63a22655c95124bd17662ec8a9f8c663f92352c95704c917662258cad195618e431d86a50546092411885d90da250f46b786992502105420283d727b11766655862900321a9465685fd0bb24a0c97686c50c76092c1248415083210140c994972ba6055403c8075153e4452656c2d50d4932ae35286390c76138c3198f5f126128de7af82d48d4b18cc31d824b049228dc349893120ce07dc07486a5082a47d251bc63304e632ac271815500ea01e431d824902f64c7c2fd869f25e6081c51b83e1250d28de1328a37140132ae271873d16670f840aa4a518cfa294215dd13705760adc87a4515995a2ccc657851519552d1615b94be90fb21f45a249ef83c227ba4b5c1df12d530d604a93088cbb19749bd4469848611a219ac33518690d862a7836099671a146594ca78fb23d3a280c0970a01127e096849e826f1a7c09b439f8ae60e7a4bfc7d112fd2fae9c08ee8968b1bb46f149ef994e53ca1fec48107f9078e0f18bea902316744f740b7902202da5a1d2a3288d2aae3e8901c9263105449845638ac62d145a1493184ea00ac20c89cb05aa09d401584df1abe1f6c13982490c7218a46af84df097200645558f4329fe01849bc8931197a44da7a1c36b04c220547a14aab9f9a3a24555806122c53d0e00c896d03f6018416393789a6b26dc2b18f430146346469a935d1a6142265788347190d32b66568ca0a10330042898c04a0df4c843ab93531bf9331e28f8c50947306140c18fd084270214a0f928504250d4e01d8a38869f47041a99122866b0d0419a834f198d0d4e1a991c0847308fc11c5061938e11e269bcced2a8a34da138c36b04e12b466108c1b1846389c5684f53853a0a6c089929286772774639833b183502fe7a992c7017e292a163c2c720a70adc15d82b920a10b1e83790c7058e4102824c079205701d40174f53aa4a0f7c8334e6f8f3a39ba14bc29d052e0a6a609d02b206a3fd46098f529fdf26ac14c4499893252c48244fe5882a00aa7dfc0172a5511f623e90e708fe414250dd41d24b120a641496231435322e02b84ee99132b2456684c3158916ee37190a70b7531ee0e984df02a129e653d8a791f6a29ba579cc7b15e63222634cc73191631a44488c889d9742248f2848523ad26ee8e18fbe936f26dc4dd4925924a0c526c6c36927360c526b3d2cf0b15353e2ae87da9a97545421d4cc1998243542c890d09a87388c0c08dc2894b1294251942a9a1b463c6b3910899bf0d9c14c4cbda8de26f2636c6e118d92d3676f913480bb0174070499b8ef21df44cd4b498f2a2d3257dd05313792aae57d8b4893772a8c5588515155515464dd85508a6f20ac7f788f11fc9073e0e78537277d32a629b89ca86330c6468640b1816202fc0174c758162) (q (ReplayFast.packedGroup 6 0x5b625c84130b4a3d6c35686c7271612e415184e508aa17a4071894d1ace1c449cc946702da4e52433c08707e905b60b695728e2312e41c584a1147e0edc433886b10f223ec3888d371a8a2b9a4a6cd3f2589250e4dc8abe81a700042be80d301e627243d187ab0f0a4c2a465cd7d1e7225e471440d3800215f40694603921e30fa2bec4551fc90646923824c81a706bc0e881b101a626ac00080bd04ce06441868c34832306bc0e88001017a099c48a84e501a628ac22181b11356115418a9271053e48f4348857b1a9e39fc297946b080227dc30140d3800211547f28001017a099c48a84e501a60b4c18a8edf27fe498434885790af60934a33924681a7053400080bd04ce245425c80d311960b4c22a85e905fe08c40718e7126d2325c8128d2d290633ec64a817f032200342be40d3802605340008267122a13942218455028a104c41c856f1a9a232c069820309fe1e2c6a748cb8002099c48a84e51f0a129c16981d4912315c4817400181fa000213ec27d2459180e5f68bcf17ba2fc45618bef038659ba06ac0d50a3a146c570400181f20002110c77f0ef61d4206acc5f0a422b7203fcaef183a0d1c642400188aa01fc1ee800109c217a2000c00100fe08843019667080a1064837841526ae0f7407980d503a2053caa781350e5227044fb82d5058e2e0a110c07f07ba000406a81d12a9e1ca438e872f03a2397caed81e10e2a104c022894d1bda0974110906105a20b1c19d47158f160b541a7407f88a601fa04dc5710da101fe0008ded04ba03540e8814f026a576c2fb807f08aa180c20a940303c203cc25c8443089e1064741954f0a5a026c54985731a8e27dc9ca82d5173101fe38a81d100fe0354aed814f088600042fb84e309ba3a0ca0181e11bda09743a3852d0c1617f400d834e80ff1c5406a84e309ba00040e8814f08863a0c95c81e101c6568c4488045290632546e58f8700fe2532448caad0802104cb0285091542224238ac0d52ab91bc628587a7195d18f616685fa8253325438a8dca8003114c22a812900020f742bfc7290bd1000609480d508aa0004aae809b8b42500c39287190c7a38442ff8019138a37b2000c44f08aa04a406a81d12bb6053c25c80f3119600642218001008a25340e8954f0df63d2492a86f1029e04d4098809b0afe2242465c1350dc63a0c21b86ba800307440a78135025e51ec95c80e30826100422185051d0615fc000889196d22d745b18ab316be4e845b040019d8a00045ed8bcf17aa2afc9d08bd28aff07440a781351d06553c95c95db01c61b2c9ba961b23023b140008b9517522f3c5ea8abf17a6542c44842058fa21ce420c820483f3511c72b84e48253113c06a82d501aa07440a781f9119615fc20a84050251232e0e8954f029e11544b788cb0fa21aecae58ef091970744aa78aad12de053c09a81312bb6500c079933904ca3e9a0fcc1d12a9e11540a781312bb607e43d38aad2c3e1aea441c56f13ad1bc679f8373119628520d5c763035519ae62d85cd18b9000679f8373142a3b1400083968357502c201850a825301144a140d588a6500c0a281d108aa04a4189830d1bda03cc12780d5034206ac12e8095063619ac6fe860306420b4c72a877d0b4236a422784e48cd70744a018129061a03cc0a28ded01aa06ac18d825d06260bfc25c866b05a6113c37894308e2b0a8c3b386cf0efe1dec6d484790bda129c99394828de3500cad184551542550c3bf877b2a8a567c23c92c517921b7476146c1a366220c812431b812a26ac18d8d1c8cd705140948ded01aa06ac3608cb306260a8c17f84b9272a113c33546c1a51e05cc22180988cd7568c22a80e32a8655149628abd0a3a359a2aac9ab063621521edc4b9255106ae0d5841905fe09b625c8253286106ae094826d0626500c22a83db05963954010953503561aea1edc44f061a0b4c5048313082a407c01484550042081435d86e3273109b60a281291bda035465980f3061a0c4c15182ff04a609b416583db0dc6113c129845501c61c54849825309724e2c96f93990cd6359c56c8c332a8a147456a43db84ca0084849426d84a61e2c849416daa8a147455e4129828a37b406a80f3025205b4188872d07b6098412e826c87b71cb4a0182ff097233248648f4c84db09943d3841903f32b6c1a7416d825237b412781a1028a03540e880f328060bfc25c831502da1b543bf877b0aaa09b412e809503f20f6c49684e50dae0f441e28571008a034c939822c84db11544df825304d915561308dc684db143456886ad08aa099431f8adf089e543c38a91db0e2249b447e8b47116e15520b6c129028a37b406a81d101e6500c17f84b902da3d340fcc0950636369c9f7416d81e637b417f816d0ad239c4568841904a505b6132879f0f4e10643c2834e825305146f680d503a203cc22a81290e5a1b5418a816d04da1b040ea86f1291e4e2a0b6c44f02521cb418a86d51bda093c0d0814501aa32cc079940305fe11542728721008a33cc2b481f904c24b7c0b68c3104a6296c66f4c318e2a2b44618908c99e709949af879f0f4e3b6c31a87888e4310542218fac825305146f680d528063f24094825d012a4c9466441299f920c443998721028a37b406a81d101e6500c17f8cf30252098466488bf219227dc738908915a104a61328129069d) (ReplayFast.packedGroup 6 0x2d863ce967492b700644ad4b5f800217625a6c77f0ef61b2c47485e28e1b1f243864b47809a21aa591c3df120d19367ba90a6885f19342174b0b807e03dc4834ae7887e0262570caad0f052b7e338869095bb00ec71c889095b31cb476d4ad5826a054a568c68113b92a9679b87090e0e43e2550c00104dd2a4e67a83191a11296e20e95a484d706bc0b3826a87030e046dc4a458ae615bc6ff4a3fa19611fc82146738fa616743bc86210ce6296c9eb40bb8f7202ea50ac15f260d27f633189dd800209d24ebc713118927162618efa937f26fc3e58f7c937f300c3e28c04937b401c50e49b98b5a0ff24adc95b15b50eee52289bc82472e24535806707762dac0918b7c87772e245358067077626fc4dc8b7c87772e2453581c716f2019c5c587cb292a1fac4598b8111260eec85383f9170e4de40308071170a14ac5c143bb9166224c43483ad16f2019c1c586e307764d048529369170a04d426e937904ea0bfc10b923316f526fe04e826916fa2d441a394a70e4e2ada4dcc585134b47fc075497996e62f524a6c47905d627a2465d2990222054a448c03b03d121ae01b944c9023078448887ef845a08ac06b89de8f671ca41ee88108f531a143d4475193fa2822393c53b032501f600b801f00f9038602980e08e434f8c5e84119835e0462015c68100551c46a7d8b928de32f1c59a8c028d834a3c2124609a7fe2d32301ce0b05f915f69f393128adb1e5c76144a58fa253348518ada888746e462043dba1e20ecc86c41d193ba305c615833a81774fbc17e40b9902a531c23c40afa3aa310a04dc78325923042010c7290041000604d81b106d6000475f80b91bd9026e00080bb01fa026c0e880af02a1026e22a809b089e17a40008735130902be0578000813703f407c809a84db3d5c7ad41cd89962e3204dc00103a215b404d800103a212e427089851d7e069c17f831106261cb40b38fef1e9906467388c8c813700040e8856d089e00040e8809b2572553c2ad81cc813700040e8845505fe15f488581931d7e156c30184430a7610646a7809b1bda0644136825d112211b20c8c09b05fe00046f68455089e12e42dc84e5032614340d38ebf03a2064412e84a50d81064627284b9032212847d283da832306447c48f728323533c4ec87ee8137000475f81d12216115413386f10c12026c0c846f18002099c50381d108aa403421446038002104c0c945b9929a3d6a2bec001032614ec227855b09ca3afc0e893e1034e115418a8d4f0afa099c900457d8002110c0b3816903a2115491e8edf1f0a13fc34894d90f65064613381908adb02bc0a84457825e054a1abd29522c10b8617a92f5267d09ae236826481e7165cab18d9a800303f40798001260103ce07e80f2843b1d643ea878482af1cf466c86d882432f4425f8bd881e703cc000815481e7000422a826b01e61edc2cf83d300f64bbc41c85e92c2649fc2218453002a005c0ab872b053a04847a8822d25360d3a090c00103a2223c1338e71064d03ce07e826b01e6113c20b8453082a00040e8888f02422fa450e41218002074444782ff17d250c2079c00124fe08740e880f31192099c2278453061a0c4c17f83570886048210ec00124fe09ac00081d108aa099c07c80f3119206ec4d7812f02620c54100844f0afa093410e845305c21694393932f1072110c00a8e830c122c8c11742e185fe39c422b421d9fde330c10e426b81fa0004135844f05c2115407985e902ae584c0e8807b19e21cac447820f1a8e47d48448c2085c3114c227826b05c10e3e2dc83a885c30bfc00081d1111e054493f8133071e593c2b6834f05c233c494d833b18662a942638e528adb0bfc1ab438f88aa0f5c1c74357aada56ca135c0fd04d5048609085ea84d7114c13542859926321c6508c9d09825512135c443000207440a8888f089e04cc13382ff04c72fa42f54221961605b661b834306ad008674293a48003113c0004003a1022b32000c00101fa074401095da800305b426e82630002099c48a80fd01f2110c079802125c2088462982a31d0608c416a86cb24c6038c69694831b965054410817f0005088600082670042074422184dd09720882131c0fd00420744aed816d09ba00041338915088603cc01084b903a2098c39482d50441098e07e80f902da1004209800104ce245407981d10042110c26e81290df6000411884b908aa4ae472f8df70442269400c82d50d5a1c6439285a5032e1bc465e8c1324c600a45b9959f04d6222c0bf8ab9158a2ad41428ac0844317ac19382a505720adc1639375207d05b60008267122a03f40109564812b02543a8860b0ad90086010831109c20bfc25c84dd0002099c22185ea82530e941d180d380265792010c0010afa114c000814d03a211542f4814505fe08c425c80e301e600840dd8367008e3dc446540218362000405e82670886034c22a824d02da008436a87db0596182496d86d1084a15c429e8173248d00860b68001017a09340d880f309ca00640a681d104ce110c06984550bd20bfc13182cb0d8e008496d84250a1a088425386f3016e04a43018bba84c7093418a86f70e224b6c76f842504c60882388c1b11dc505b62728001017a099c22180d30d5a11542f4814505fe12e4071841308021c842d282a31eb625346b3871102da50f436886992731)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b40358ded000205341188d8d1c1a202415186630e065192035c3fd00220d9c1b5859100d6354c6ab8a33104220743fd88d301ca00ec008942f1ac6107c11a941f030235da072c4131afe35dc43688311ae2513c6b1406b8b220ff42b180e500d6350c6f98011082610047db8d8280d700dc023804d0b5a34d4b1a882110361fc43f085d100d6198c1b58d5081cb16442e983fd006e011c0268d3505fe173413882c92c6a3ff440c881d104a21744698c2703ea032c7b887f901ca0b2402385ad002207647d384011c7e36843578ede81cb00dc3fc82c9008e013469a80e5112a090c2a28103127a1fca44ac7f904860fcc3f9c01108263eb444a8ef684e316441fe80371b76004400082711b063f9420087f31be536ee1fe80111b061fe420087f388263eda2e9c3fd1a6a174a3eec09f0fb9174e01b8047009a16b44d08231000201bc13887f30cc6174a2c8c41700210ff600884171b1238cc7b98e290b22011c2d68563002207646a18e2f1b66388c3b884011c260ddc2f883fd1c2e50dc700868f048a48e26a1cf872bde00422b1cf710ac63e142b18f710022010402180310ff134d67b985931e811fe6008804703b21a046dd8d7f1be63d140268a33103210047818377010e1f7408381091d1a50dc78b45639ee2184422a86630022010402180150f560d9c3d181b106d61144220841308021e0c28485630ff217b42f885f3045e39aa3fcc7a30f5618443c181a9036206343fc8d531b5e36fc6c1848d1a6a59fa2b1c011008606a40d8818d1b12350c2b18e229f6f37a44368ddc9f5b10040084fa7820e04246c994371b4927ae2cb89ea9f13164c11a88909f0f0dac000844d04e53e163408e2e9eeb356c6ab8f751ae13df634f807d05413dd60bf8adc9ee70dac00094289ee300047064f69835e05a41c64f518ef61dfc0f74f3791d21cfa528c5a114a224cc3a34ee5894251ea11dc23b2acd2aee55d8ac7158a3ed45644ee39cde492276dcedb1fbe06148474edf86ee522276dc18302fe40da2b3c7730aca44642b34099884a110404c4df7a3561dcc8d640cf9bee033c246848323b13b0e0e08efc906f11347bf4215905620dc34782149d0b01f423b4e7f80b20f0c915423b848208ec84f4e679e9609147bd4e498af652cc1034d678082359a663c58b125217fc3c44c41803e005c1e4922a9227236c48948bf836222fa1cfc581073d2dce00c8c4090db165c4364a1583c22dca28bc5171429193606f864c863f1eac18f49c78f36271a277c7d5198d127e07e84ee8333016c0cc416b82d63922172c49f05c90bb61b482ec99cb49ec6724dfb803237ea523c369148d04de2ce813693c7278c6fc47a180321e82720c367215d38f62d28e3c917f068c45f45898ef24dda1cfc589073d25fe3ab897e863f1a9c18f49c78f4e271a71cca2520e929a60008a689c3b14d4ae04e1180365812705c6711de9331e3ab952090cb42d4432435186a22f2c5c78343159d28e651c901702fe41a2258c4b3096216f41d34c55a87e20e24cec72d1ce1035655980d5198e3152402c0ef100a26726ffc24725f9345e68b87c70f92338268bcd170f9e338a076d42701d937f627281529bef033c7654917a5064a1c307476f922e1dba1a9c18506a528c6518907c9bc313747b04a31a0a2100484184132122105484a84171fc228c44364d9b81fa1762436c0871b3621b42f8824315ba14640794dc790ee208c9a84da7807e580a6b3c05724553536b2288769a8b100c85343f5854e0fd269fc57b003234aca008741053d349691681e3288d018e2d080630b820ea425383a727b6077c39285ff0b161a6c692865f27fd34767b090a52bc63dd246ec8dd1f6d1aae355843a99eb5324a0385e0976719645d94cf39c164cfa678d38b2ab2152a13fc27f1e71337ea988274992359640fb8c718a62064a4cdcb8d18e20c1464846738b4219cc4cd4c838b36572c48b85e081f7483c23b80fb00f931d600c8c7498e700041394c1993ba072c27192c7018a0cf60e580191d7e4f84824927e866b0cd419e8c18984b072c00c818f032649fc0478163007e40aa60ccc91184a0cbc641433d8ece306419e834918e502fe00080bf04e928fe51f90cc817f00640e584e3017d32be0b38367120e00fc8854c9d947e0af4153905899270064a1c4c85a46a021ca1049178e5e1c74720474f8e9e245a330c6851ed2399c21b825d0cc10e0640a838098b717cc91d8ee498a70d8c1af8c28988737c41634c4182de4a4a61fc8171a552ee65dc924a88ff439423f904a986f000423b847100fa223a461c68d1bc11c2e461870a986b4a0c94393389533091ca114a9795362a5c2618a98986753b43b54c31878a393a2d1c5a315d130ae07e83cf2b850fd689f8c2b186a456461890b70b2e30cc40e88d310322174200841322924554043921315ba14641fa4c35882a44fa619d0b71866403c01d8c351ce2079261ad0b7186608fc8074c33882e44fa618d0b7082e403c121841522b130ae20b900e982f015c6e441dd8b263c8c1d981dc89df0f542774c118b260ecc027886a86a330441a88c1386962df2608cab7068a2af25ecc3150d222f4e92c8ede832b11e43a393a703292f4670e88c497671d549a54ba9a63649e25cacba72a8a2eca5bcd065225e0ac485d4b73926e5432576c24715d9) (ReplayFast.packedGroup 6 0x2acc0e081bf150912060678ecb1462120484244538c6a14d42d2878a811f114cae7408d811a023c4614ad78d5a1e2a008c0111ed1295e0088a56954b004479b4a9d8022331a528c01114a129560088a5494a70044a0746618022198207dc01101f51dbe008876e948f004464149ff802233c2339c0110ce5024e0088092832b00440ca49ef80222c2a05dc011017527a60088b4c93c7004461a47b380221eca252c01109492536008894c871f00441c7438180220e022aac0110aa90c6e008831a8173004405c49e180223fba4e4c0112141271e008908a84af004412b49c18022278a4d9c0111c4125860088960831300440c449ab8022271a4bfc0111c7905c600881708df3004437c497d80224fa24b1c0111bf1257e00893ee927b0044a21492d802226aa27ec01109f9247e008932e922b00446a3490780224ce2480c011241d23a60088da891af004481748c980223a72254c011095117e600885f89187004452948bd802234ba45cc0111b9d22560088cda910b0044664487d80222a72255c0110955215600889fe871b00441c641b3802206ca416c01112fd002e008800a8cff004433f479980221e623a3c0110e8d206e00889e88bff00442ff48158022278230fc0110c3d202600889c88ff3004442a47f3802227023f0c01113651ec6008897c8d43004435047af802224b23d5c011123d1e8e00889068f070044464471f802223a2381c0111059065e00881968d8b004440a46c180221eba34bc0110e3d1536008854c8a9700442a545498022152223cc01108f106ee00881ba8d131dec36a460784c251b2302c0111ad517760088f250dd622fc54e45d387f2429a115c0591b91078676e9650808f091c0f085dd008e3ac46b08ccd000202449e68d3d29f20b3414485d283c317740238eb11ac202440608811051e0b32023c011012207843668047039650e43a789ef02a64bec1164047808e000404893cd2c9e1c9438c80110456181c7b5422b80221b34362809103c208ac49b90610599177600080910daa17ec6ca81e31ac21d3ca7c8d3d279a174e10382b504e916c66b086c08b2306d4a8f45378022024c11743fd9ea64b7a0f1c1e306221bb41fe934f0d924bcc34f80190bba395c66c84dd1ec2291c6f641e383c6011c19a421382920c7a0f1c0470e9e0d3a0ccc17b1559011e00886ed062227744c687d72966126c0998e5700020064aca86cb0d9a24cc47981991eba055433e8963008e015c6458dc90c0a1d7ca6041999cae06640fd8dec8333004497986ed062227744c68e572b2a1ca43eb801929661b3449988f30d96198c6e8887d03c617b4302860b033216c42c88031054600040bb8a0701824ccc6458253049e495410990270c3201b429b88ce8427495410991210c3201b446b87fb1fa516c609980190b22281c02b83688b232bfc057cab31d7202ba2b6c77319f507fe2df81fe8ac74b145dd45478f4a151a1fec00127690f06aa585cd0ad90dae36386cf0b150da600881cb12bd0d9e09992328573074c90542b1802212840cb42a5808239fa14dc01100020524591427fa89e352a138c4e10da102260e58088846b092479641f380224fa436a41eb849a160a0dbc06702a906c600891d28353106c126418f8b3e16d41e085e4824b1ca40aa407f95ae01fa08fc11f047e091487d411f9ff6090481d4107856e0a9415c903e82072a9490d90be81cb0f4c2d8406b8cbe09ca023c1cb0d1100466d981a90362063c08187a30f5600447c380e5008e0104af7806a808f011c72f4103808e3e1c00881b70352041a072c0471f0e00440db81a92616040c07281079ca2053a081cde91c46500c11880471ee600441b387a306d21ec47d593810d9635dc08186c3053503966f48f731e56011c74d8e2309d2207c46d82bd0b263ccc72c870505a2230c787406b8f060eec1b58914808f3e1c008806b110a03947008e510022011c20a8e2e808f041c6c480111f0e356ca258dc328ea3dcc71485a5008e07643d581b10b1e104c20088391c26142400b8377010e17c494592a10d2e385a083c0111f0e51da072c0e500d622140088f870b4a3dcc1b3836b1ca252346be947d1aae35946a98593056207ac41087fb047e041c6b1944f1ee9041e6ab80851af50396008806b0b4a3e1c1b3836b1072523400a80e50462089c11f82331b21039603588850022104c00885a51f0e52340728f2310421fec01b81031b0637a47d68e071bb9040e00885a51f0e52340728f2310421fec2c9803706ce0dac0818e871b260604a0f8add1cc2513c74041039e46206444080110206100400885a51f0e52346d78839002e1eac0d88da10a124a2c6d2848303e5040e08382b11e462084405859300223e1c2d28839002e00dc023804d0f5606c449e8fad1dee14240c0928b024a120c77640e5806e3dcc6f78e8b1b6a0ac408381e51042202c6d98f2b0302047a035c56307fa01ac6a18f450b2236fc072801110da104c79940e580221004783406b87fa34d42b18f7300d603946be80371a863ce413f8235020607a211acf7306ce0dac1188243046e36d472e8e72820734d440e88d31ee6004430e877108263caa072cf730022011c0ec836b1bda00046f782311cfe383448088b91dc218cc789881906ea16bc13f9437117a1a3c745406b87fa34d47b9804706d6)) (q (ReplayFast.packedGroup 6 0x6447440878e46265c86f871f0035008601083f109a211fc04b8401082a149ca2080871bbe37d46978dc4810f104c2ca8d430bc2149471280871c29178679780871e0914962a0853f1a5e354477c8821030222a42924595812e16941d68839002e165477c8e251a5e3cba2cac0970912120c2ca86150d3a4a6433084a10bc20ecc6c08d2f1ae519867798d2f1e4d18567778d2f1e3117867738d2f1da5165604b8d5d1c3e38641d9869d2532128470745279dfe3cec6978e2a88ff134420084d1004211fc20985271bea3c1476d80390c2a08fc7184527882a134223fc4d107e2008404b85a5075a104c293868513b6025c6ef8ef91c9600e40c1847f048a229445587df0ffa0e64a0f8ed31cda16d433085e08a4f025c2a285410a7e0fcc69788731b8a38944538181010e149c24487670f66387a157c685012e167415744efa9a61d1c72a446589061192268c4ef1d760084704803b0b2a3b1c11f840509a23a922caccdb1c1113be2ca802108063a946978e0887e313bc21e889b00420fc427788770a8a150429f8c711a4d226e22584ee90ef375422585450a7e10f40bf8b2e89df0fc46ea802110ee226c75d818109dd226e2a28541113610fc2948d00913721dc29f83f11baa00840bf8b2690ef150429f95c918e234421f8c41303260fc230ad631243251121f8c02107e205fc277c5450a7e1854225843d165d0fc643b8413080210542a28deb1bea377cb18886f10be218c6ec83bd0c2a13bc2908dc50b2e0fc243bc09710ee51046ac48778826100404b94411af2350c0c084890c2a0f446ba439389120e4a30ac5450a7e2c7c21f8b268b2b106476344d1ac6221dc3fe8e0688ff150429f81850eea149a010c0211b090f1e2da83c71c76025a010c09709a216546db83dd0b3a1ecc394876708fe36f46cb9441080207f46c58da30b2e185400086630042116467a9613141516562ca8d55006a365c20084151b46362c6de83ef0482371a2cac0972882365a268cdab1b2e16546d88489012e150c29f94410b4a35541c98d9d077a100441c8da3082a004c2778dbd076a0fbc6db88730b6a23b444d844128e213422cac4131b2d025e04b859511aa290c2098db09487025c46a8d851a8e36f42ca8cf1091a58ac2008da291ab105c2ca48638a8a150cb14483187de3a922cac595012e351c6788d971d8e3aec418962b080e3a92418c5951d7633c42468dd48b2b025c6a3841b080636f46d185f107de217446780971b16025c6a38dbd240e33c2291ccbf0592290a277c5450a7e342421f8cfc812f165404b8cf110c613bc20084131c2a3be46ef85231a6a32fa30bc001154513be4318ea50b2a025c6a38cf10a8a185c75d87710a46229c46a88311cca2bec57384ef07f2347a57dd64707f2590230bc61710c7165467880970a8a0fcc43988a70a46218c75d85450a822bec294843f1a312bee2a0853f1a6214bc3b98d3890c7104c2a283f310e6229c2918e250a8a0fcc43b8823197e37aa30bc4031d49165667880970b2a151457d8d4b10c6100c75282450c2d0e662a285430731218e57d88631d75352e6788773012d2bee431809719e22bec35c84130a8a389491b881910ba0fcc6ab4afb812e33c42ca88630a8a104c2008e2507e23be2431ccf1091a025c67887710b2a375420085451b8a377c1f8c2430c2d025e6a38cf11d8e025c2098f2f091a37d2043c0870a8a1504b168d4a872715142a1853f0762013c4318392812f351c76384011e0a021c6a38ec70a8a15041f88873114e37d46a584131e5d002e2508431074a2bec04b855f0015355e2008ef89aa70ef41e38ec09aa3090c7914d47882a33c46a3841d1b2e58c443b882301e238226a6cec1076635a26a3cd47080a377a6a3ccf1082a10742028d469a97150429f962e9a8f365c6a58d471d49352e24684191d75351e2a0853f083258c4b1d8eba9a87150429f8d732c7a35e269ac8231155135626a87d9134533c66788f47082a3b32678ce351d9a33c420b8dc09a5f15146a683f299e3104c2008f3510da3c2266dc5410a7e1dd40c285272c8a22aa66cc7a5063e0be2664c4d725024edc0e987d9095644a2663cc7f190e31e41998ca4993b4c64b2e4999802600744cc4c839f8a43d460891c8984f2314a708d8e91cf00f44734a17838a577206bc01901ae0864613433d9d7e059419e41f39b2a07ca13fd0a704fd061e01f81870f450d5e83883af20f10a9e1ab8a3f193a0a9c50b905c986b2d349444c27922206ea5a6cb4d07620ebc7d04b4d9f32464a38bd27f039631d40c5469b8e2e265c2ce87230d36593423c4b418dd255fa57fc135246519ce20b83e48ac352cc22480b71ba112a65618bed177e12745f9445387a6114a240d4ed189d11fe00c867288a71a1439585e883fb14d43ea934d15fe07f420b844b011e484400a872926b618ec3ea87f70bd21c7c134938283fb105c23f808f0c7614d43ea87890eaa24bc9ac8aff0d8e4d6c22980192b92093436d844b087e20e400a801702ea4e0c9458259161604a424081fd0ac112062af84a888ff13b424041e98b2e4c8c0f4447b88fe11ec244904689032bfc22987d509022c8e3d786d696174e2c2e18a9c890314d4047863b2ab1033e24080cf210e28c257fc535082a1e2a456c8ad168118d68808fff20aa43fc1f691028383) (q (ReplayFast.packedGroup 6 0x1b3449988950a8616a41d18a2f0eb6298a046c417083611042038451089a06cc293838f003e1c6c727853700421f5c27486d90bf60e8cafb93211be20bfc046438f84561a043eb8663071e23b41d385a90a7e1cdc01085fb0a871bec1519255219a3e748d494632b5d14fe26e83a48a4f11342208e4f082e0ad49688f8309ba14fa0d9c44d045606ca157c44d0882149a0d9c543097211342208e4f082e00640d9853700420abc9314543897211342208e4f08a2105c3eb81b30a6e008429f83130e36150c3d385450bf60e8a2a2c5fb29ea177467745438fae150633d84788a7f3d749b982b48a6f1cac96882b4836711342208e4f0fae006476785d70bb619dc9689661036628bc15a89610a9a1d7cafa45278d0a3b3a292d1b3076a3e8a1c7c7a50dd60e3a28cce510e7913a63d7869d0ca61ed2269cf5504823d2a268c053087507360e68e92836706b40d28441036500de01b9560899f28b47d744a7807a28cc410880b1032220416488ef26e2146491243e38be246620f0ceeb07c6053422a87290b3a1fdc76e807d03c219442d988830bce1d0415082cc891308c41148b0d08cb02449e643f7800229aa1f7cb7b066f0f1c55e8337174d0f1e1a18b00878b0094149822e877f129c37c43bda17e45ec8bf901510da45c217dc0210dda1e6217cc59d0e3e17920d8c69f03621b3c17c829f02c6262217cc167271e06c4367857103963afc6ff89af26e909be17985bf040e007c3fc41b18a76064c07c869f0dae1a7c16582fa832b1e0498140f98d9203e43bc8019032a18844a8867e832b00043e886cb01f21de413781b100321b240ca89b304e909be07c86c30d920494000863b04dd059600c8932824b093c0d0893681f31d3c3e886c30d921b2c1de80f903263a543bd81a7003200040e58ebf130a419c4af81650e32065417c8a150baa093466f40f9877e03e402b8dc91832177c01040f9877a2e8c07c8124877f0efc1de80190d861b241e28ba3024a11546f689370d750496092802104e90f161df80c501ea14ec2798cde877f006436482471ac215e429d89fe877b0ef406283bd0396000438d8e95077e09cc34b853704990efe38d87d100321b0c3648937077d0ef638d80190d861b243e883bd13ba24cc1dfc4790ef6064a1dec72b0042277217dc1cb27164ac427993b325661ec4529803f1276015c17d400980121da21ccc00910190e4e004880e87230024409438180121fa219dc00911810bb63d882ec8127072c0498810836315240d842d9aa0e2d440f18b5706022d4a159d2dd1cf9048e42a820681ef461c86082b32265015655689068087048c5bf40218d920064361893300421c6c3a087d7008650b444a87570a961cb499e82ff225237b402a844d291a03dc61a8e2d055f50e4b2e40f78b824cdc13240558d021f5c22a80191266113402a40438d92115400c86c31266008444a872d267a1c6c34087d70d9609a41888043007e580ca0d8b0a80874cf48948455003209a44998741089a1d5c17f809d18ea38b40218b07172a55149bc83371579010e58384c700850236729937880872dc44c18a8f01964e7a010c6c90d021f5c22a80190d8624cc021841700421e943bd87590d96263402a82b5294a4acc11091f916f5015600c803f2c06372402b8b0a8043010c3bd87590eaa115400c86c912524a0c3d287d70d8624cca168055011a4f3427981e319be0084a0d40558d961b2400c80430ef6105c49482b50b824acc02a40978aea01be58691e880ab1d64226807f23f20cea021c6c90d861f5c00c893308f21a0420d938a806b1de4528402189c600fc6e4922900fa015406d87ef1a79002e1c08e708013002c1e3800880170e441f7802080130e4401083ef0016025c2a1800900860e647488ebb006a3aac2508ee50e9611d472293c31cf60b645cd40358012010c7608e090b26002c74880350012010c6ea4035857a04242418e3e801700d404b80090e5a010c7608e0907323aec6ea800b1d56119444388230b19002e1cc83c5012e1a742508ee5001611c400f8115262233341d440438042025c02183bf26a900d604b8009006a318427440358722008404b8d6d09a235a2004c009012e3acc2d280090722008476c83bd1d6500261c8802107de149c01080091ad203dc6d340098a4e14940108097006a01bc76085b51c120e4c3958e91057a1074763955f055e00221c9c0970d0a0e4a037c5271c1214941da858d0013025c293852511323aac34e80350b2a15142a085430a7e2064410885d0fe222744f3806f099e134c722800909121bec7518ebb1d4a51a41fb85f11d8d165629385250792354c6b48e090cc2163616195ae8a4f008426880968a4b0e4401080971baa3764268c5a5077b0ef4a4643ef882e3a7a1ccc41b00410e4e2ce85b50b190e461c983ef0a4a3b0475983af0b2a0e421c9c3ef0a4a008420d8eb31d76149c437885f073239146ea839309a235a21f7c0970c2a1ca41f783ad0b3a1494293886f10be0e6496b8e448c2b0fbc30a852509d33b040a68e911c12375427486619032217429346158a4a35322f0c7290f510fbe29283ef1ad2218c2cac86110e2149e010841d080e20c476343ef8a4a008404b841d080e3b1c75283ef10de217c1cc83911c8a3bac7604525882e0082268c3e1182d11fe3758cc887e3) (ReplayFast.packedGroup 6 0xe9c26c83aa8ceb4f3c10b94128cc3195432994a08c6b08e418f8228847308e480082331fd118ae23c88c9077d188651b86d48c2b4a1c296457f8f5e39da0f0c1e10afd17ee39e87b702a9179e2f3903921ed179e1208d1289a3016426843fb88b20fec21d45e581b2026a2efc1550032419c01f8a4a8733033444983988bbb291496643cb8b6a0f2a1c8cf51199909561c8883304a916ce3bc85b28bb7113c12b45d9826648c22e9c01927760da20b7c07500f205ba291cfe504e90ef60008930857f567c1be8b1685530bfc15f82a8836f04acb04400da2c206dc7c880fd001a0ef2210c6850b05003641d800d084245ea006c00d049645fc85f87750a4600f42ea4523a17e00341239113049645fc4b488d91046165c11884a703d910868b08421001b174c2918249202a45f485f917f0b2e00ec118935110421fec2ea82c302fe35ec00695d88ba706dc7c887b722c1148e12681b71f224ad48b044a7858617521dec4130802105c1de448d8b2e459a242cd2322c5120e2e9845887970f2c9fe4469807a4ee21fad1f3253d0fce01c811b0fb9002e151800b058d0ba616a82d3125a0ba415042c585860b145184379807a09041618e42846f08dca6242bf857e0fd2164cbb9243a492a0bcc1c71009042613a821b04e503ce26e92988013002407984171fd103ce209841701e6175400490172026120c25394410bb103ce2ea800907aa03f464587b7256a39442ec80f30212207c46d8417202e12343b886bf2016548c23a944706f10426164803d115903ce95a8417203500261ea80fd19161edc95a80670baa027472885d9082604242cc8401001246148ba818104522b72004c5d5059200e41218cbf10421fec0048a3b288a12348b940098baa32fc40e88d31032217412182c90b3200e404e818102f226ec74c910322e616b42f88469123a0fcc91a80f30d1649bc33380090ffd042620983d51ca2176404e85d52182286424683d5071215cc084809d01fa2b0c9c98e848213510408443ed8b2e090c56e410987da0f5407e8c8b0f6e176420984010baa04248bb848d0a4504262ea8039013a042434684850bb6090c16487e50c6a06044dd85ad123a45ca2edd0c12186426485d81d91371148e04e8a35217a090c29143ed8baa51042ec92b522f2104c200918522ea0fb416490c48bb30b1c16a8413230e175420b8415032646343c58a3c8bab175420990628bab418c2ea8fd1208241a420a906d10da100483245d5882e418a2d9c77d08f116567278c348b1b16d443a4035803216349a7803516c1163600c867d12a9159e07c878a8a9b19d44a2454b8ef61dfc23c45498fa6441c0ca925c8a8f3d842ba403592a61884315857b006a4c72261c4c32c11151610b82748a872df459a8b888a7f1f240668a168a6f068c75b431f84922b4217dc7d52699095e2ec824c81bb351422c409b880210ea04bc91523e9024e4d28efa811b2dfc5ed83451775008621d90a701b900460088020808f2c748f44021808e024c20b80968023023420b844d008e1a1400880930e5a30d40108c588127113460b867b007e0044023844d08aa024c03e909681271f5c22a8465012200fc00c807d12221d3c049942d123e1c645254011808e1134228841b082e023434087d708aa006433d809b007e48a46e480c7122201c40f180530f161d3c0e581bb04ae00440b482d313ee2e6417d409b882e011c04d8097812e0ad204dc313011a105c20d8407089a011c3428ded0cf60c7c29686810fae00642d3809b0a7e14dc37394b5066914de00c86c50b1614dc111894c8a7f1a043eb80190b4e026c6f6853f035e096c19183348a7f1a043eb84550032169c04d852d19be14dc4428c3518b114de00c87a50a8e50b218fc7d70d0a1a0420b80470b4e101c046841b08a2113433d8ded04b21b9c39b847904be0c4c25c82ff0fae1a0437d866300e205140a58605063e3d6c4fb8e7129b614fa17dce711611011e34280470dda0bec1888f5c85f7106c02382fb018a14dc396835126ca494a29bc0470dda1a143eb87390622011e13482470d0a113422884070882105c04686810fae011c2d386e70e7214dc39b453f992a159c67d453789720bfc03885ea808f091c33d8685018a113422884070836105c0468681004214dc29f87190e5a011a29fc52d003214fc2a181f7264232f467791a68a87006464c853f8626245c2fe45378cf61f5c3d78685004209a4226845108820234101856f00e21fd41348c17018a115404e815509720eec4bc8f5f29750bee340801905f61e2a02dc05b1e85025e2268c170d0a19ec34384510d02023420b841b0882101c29b802102aa14fc60b815509722a6404b8747059a078c86495368a7f14dc54c802108aa027497c8d3d1b92115426e92b928f6141465e878d296d14de22a80190e722ab402a85270dda1754009801d04d253740634097812e5744a6d82d88a4f1ce455686ed22ad011e34286870e720084023867b08f2105c15a9223007e149c14d90c9059a03141a8452788aa37240298cde89d31f2450b40ed8f8e03b21c7d19911e2446a157c7f905a506ce00f87e0811b1f5c20b841b0882114422681b30a4e0bfc1c7801f011a1cb426e900512c627dc9ca408d855e105c220844d0366149c1c7801f0456393c34087d70032198c2748537011a)))) (q (q (ReplayFast.packedGroup 6 0x2772079c0fd029a16846af862080c71684000806303de03cc39287190d023d3a079c063000207bc02b85a107f1018e21a85a100ae05340ef8eeb06421d1c38c85b3033200046cd807d01e6138403187250c66116420c84eb080a06bc06f85bb0a0a4d9466a443580ae168431d83f883bf077c2bd841f040d10ceaeb907883df015c3bc877d117207bc00c85a1029a517420fc5810d3e3a221fcc6d51c921b42039c4ad1bae01ca1a4cf61056906b650180012ba651ec23784f7122a232c00b8a0b09be1e8a001c003180a06b4ae48acd17920d1c1988b6726b62eda0d6c003180a57241fc400386920fe42a7841f00022f24219843516ce0d242338ed50006243c56689bf18023c2c45a91fd05fe4e5c0d681a314fe18ec0a7821700ce52140754467883e31ca21ac3492b4d10ce1a48acd176e0cc45e4441f86922b345f8851d083d05be0b78fb8883f107c5e444318dea15821a4c43518122f242198431069110d621989fc845b0974116875508f110ce4c380c51d5e4a5a1a4cc0d0a9e2fc428d83488863153c0008275086630045e484310a1e2fc2219c0010a9209d21a4c431181a0d2c1a49297159a2d9c0628eae8863301420fc7cf08aa29fc0e38557121e22bc45a82ff24d247f42208be5273a49bc04e80670e4e2b341a3833116ce2edc95c9293272e082c4d68b7487f32b345e4834b181902de8a994e9088e1bd405b43a1a72206c48e64321824a562a181c31503a62c62153c4d3047e399a142c5a515b109e60598a4a8413367c810417b971a338c1a18b2882af055c0bd41eb849a095c972417b9962323c1818cf682af31bc5244137a6da093207bc7af02f5025e3388f6107423492043c1f70087085c126402181fa00843cf872f0e621a143ec8459010e14dc3e8879b01ee010c9948cbc808700843ec86850f6e1cbc39180f71a7603f439884590086025c2db957f084a10c48d3807117d103de07e80210f3e1cbc39886850fb21164043853700861f443cd84030a7a142c9f9827320663242053d4250019025e72b8b99058e3232043c5371cd20e5443e8403256e10ea021c0210e621c8c16a402181fa010c18980210d0a01f404386cd29be276c72b8e6904e609d413282cd042e1fe2043c04306260b52021c0210d0a01ec97780fd00fa1edc00c80a72252021c04b82ff0622010c14e80fd0f6e171421f820f2b75025e00c868500f64bbc0539129010e0084b3c8e370e76268c47986dd1cd203f403e868500f60a740e9801925de44a404387b70b8a025c21f85350a52083c64d8ca318d6327c9048ca4814f1a1407e8459004201ec977807d0f6e0064053872b0b3a0be434d808729be276cadc87790eb203e44168e57026e01c44138583046203dc51287e3054e433c71c857d0b2e4b5447340f7973228e41428b03065a2c42053c68501fa01ec03e87b7014e03dc17f8311028e0a740ab8e71191a0a1428680711a0e10920abc2ff08b210c4219843500e2002c14240f7814e1a1407e845900424bbc03e80191cd20824b3c8e370e7615bc2cd88f314524dcc21d83e708060fe41ca8e11197a03dc5458ca11946327c5788ca5037e1f2c80440a781fa1a14010807b00fa1edc021d30f23ea34ec03889f908ee051c25540218d0a03f425c872909c21cd40a184590042197c13c82d50085008639a872905aa03f403e868500f603cc39487b709c2187c05387630eb21d3c29e89f7197a137495b84590e6a12e42e281eb086a037c01081571cae28a407b41eb81fa230c275832103d5029e07e868509c201f403d87350e5212e4053829f25e603f4021c2c70085055e5b88a8b19420d5465140a781fa1ca403e82af0e3a1ca4aca925081371ba42eb91a4807b10447b780331fd500e62b7857b0dd2055a00dc2a90826006a018c5d5014e00f47f4401b813600c42708f4905521004574857318c2006c3db8aad09ba525c2bb8571083e15bc7088039032632f201cc039007a00ec7ed40399fea00e4825441f85523d2404d85a30061026e1548f490f6e026c00d84b9055214647a4409b85520f547a4401b85523d241ea801a80633f6401e90b080373d2407e803100360aa4a4384588063107c1548f490f6e00c4233801900fa0364152809b1ca214e2233c0fd1e91107e0a68f4887b303f403e43c38032179422c401b85523d243db8313003214b4328864f0786053429c801b149d0f0e32887ad0fae0aa47a487b707860f640a6873687b3169434f816487873d2415486510ca60f0c188852d254e198c3db80310df6107c01e803b1f9e3f5c7ee8fd50b5a164c2e888c70fbe0f640a693550a710f661548f49075a0f644e68fd8883f3d2415486510ca60f0c20f868a87870f0ca72441f8d7e0aa47a487b70d760c4429692a70cc61bec2d586d7207e40f40a690b1075e119c4e6847b0fbe107c463867f0b1e173a36bc2a91e921edc35d83110a5a4a9c01c8fe71fc627940a68ff28cff3fe401c904e8ca33d2415487d70f6e19441ea84550062051c91580532c6e01c4189831100fa28a40a682ff0802104c228867f10711afe82380391fe11aee82680391fed1a2e7f68039208919fe2b985a5122a4b9c06792410a062a4c5988b088ca30aa4018844d2bdd14b622a865107aa1edc64596370a590aa69758feb0072410a07bc2a901ed19f633e876e8757) (q (ReplayFast.packedGroup 6 0x113e1bc85d4817b02f422c41eb8b3607ac2b8844f26620074342822f123506a612c81a8889f166c12c824d08361e2a0f5c5b70eb2166c2b88aab124617a43c5841b089e07aa133c2670a450abe157831483ab49640ea43c5878a1b92399c99525051cc626093f88e5f04d493a472987be14aa393c00115211c8e3c787950cdd1c7e57b8af10a1e2bd238ec7330fb51c6e37387868e1f0b9c59647038e5a235a378ca9f15a113ee52e8a7b0a3e2a02108c9c109f60842373c1d10eb20d3a36cc94f29990b0615b90d50582410a291cd5f00c62b6c3ac82d507dd018e00c86d70ace148c13a952500c614aa291c5670dae148a2b3c53b0acd1b5e07c868106b915162a290a48d7f044c16946bb80ea01e4044462383a6135c4474621a8763ee42fc45dfa7fe1b8c7b08b432441153649f84ea88cb13d438140f581ea1192295c1cb258e177a0bcc0cd0c8a05e2256c3e10b1d0f36203843a87331a041294333895a206a0d5cbef03562b2cae48c0307322ffc287800114fa071c5e383cd181614ac001815b09920ccc35888b3176a0d1447b8b8b123215345d0452b879a302c0d58acb0e9e2ed41cc8bff000229f4ae48c03038e072c5f781b906722fdca3f8b8a879b00040d58acb04ea0f3400180f928310f360d58acb000209d413993d1176a072c9638bef2b92300c1cc8bff0a1e1bec2648fb50de22fdc17f941704fa2e8c2ef83cd04561c9a1ccc1ab15960b960b485312a6d06ae0d58399176906ae36c81ab0d76302a0d5c00104ea14ac60187d5178e1d641728bf70356000c36f8bef097e000453e81bf0862505c78d86ad0c4514ae5e38bef05ca2fdc0d58003097e153c28e834716ca10c4a0b86f087330cc45e341ab978e1b5c35f8b8b000229f40df8bef05ca2fdc1cc8c03097614742a988b31126386c5d0852b13522ffc22d81aa87330b945fb8bef08962f5c25e8bc706be44a40008a7d037e126c5d0812d0a5210fc5ff839917c50b965e382e50696302a172c2e50c421b665c586bf86862f1a310c6bb1816300c5f786bf0992000c18986208d7f1aec6058bc717de300c28e800114fa06fc97888bb10b21afc31086d9282e339236cc6bb18162f1c1a38b6508621b5e1988bb48d7f2f1c6018bef0a3a4bc445d8859000229f40df82ff0626339235dc34b178d1a8610b84488d3712e40aa442d8c8a1f2c216468b84f6505483c44ad853212b44f042958b020a54117467f94ae4f3233bc147245201f40ba89ee8cc3182c3f3465389c62cca328d2dd13c5193e16f941a8c931a142c746338b2e564a088c38502224b0a317c239286107ae2db827304ea09640f5462d89b611d2313caa319ce29921ccc52b02be0e62172c4d703a62812086d3b11352043417246238c921e12310c7d10d9627e230fd2591d9110be52e8ab5158a2afc55c842f158117fe5f38f211581111e223852f08c5111e534853d156625645b1895d0a1a111c5b293051176216420c8b57118a0cc416c8b550eb204ac59d8b4f2b523744144890905e9111e5ae853d16c614343178b5715660d0c1988b5116aa1d6459d800309922cd417f95a91bda342c12c84468bcb11045ad45d79d6a2ae41a58b928b9f1dec29e45b384321ec412b45ab9b5a2e522a6c30d26c914ce22d8f24865f57245e2418b8316072c0a9801904f23a520c5c079039649fc0c5807905c7072c6498150833f00644cc40a985fe57242d594310002067c538819f03960cbc885809d02ce16ac186831305fe57240018bc50f8e3bec07680931166032444988f70f062e4c05483b30e21067e0e5832f276614342d5830d06260bfcae48001166a29ec00181cb2766143459a910b013a57245cf81c51dfa214c47b88430f92246435682d304ee0b8c0cf8a16865f14cc2d582ff2b920cbc5ca45338b6616ac186831305fe2e4c0008a710dc20eb4ae481cb178a1f1c9fc951d038e22cc2dc88f70e1e1ab45df8ed7179614cc3e9854d11920b4c5e1842914a6143c04e80c90aa1170e2208bbc8b670c4c00145ab86260eb4ae4949c805700ac12645a38f7227822c7c4f70bd1162e20982b48b074ef4911457d8002378a023cc35008d15de64191ec8ac3520c15b85748aab266c4a08301060e32e22a4c759083647ea29cc34306822aca296c44d1f79107e2b9841e886310c46e845138ec2290227bc3e1004109be3ce826e873f1ba455241a3835e068a0d8c1af117d0446377839e80e704440394195832a06c2072c67701c9134e3138bb2833306bc0cc44ad88aa198207dc6a101f512ae2b78d3e88f70624687446f80324072233c04d1341076e0ed8c5a886b2bb413a43f9846226f20d5c17303550c862a785128637594c50742f5803230fa170c7d115c10b7e09982e08347068c2aa41ef80320b7a0f0cf79219906660d1831a81fb0a2417a40f38d02018e2c18001003205346cd806301e6137427080fd08b2101418f864d04e503f6311862d01f903ce079814d0332018c16392b51b3618cc9ee936922c9066631c81430292053400080f300c218cc31d86291a9e0064876827304be181c66c8de481fb1a1465540f380c635ba035c7470da1018e0a685a100c61c943be862080c70f7c07e801903c2050c0a680630b421a040798719005a13842ff8459033201ac3d784790b161b642e184391186432416641998c76) (ReplayFast.packedGroup 6 0x9e4342823105920d9429b86610e8d0d9622a95c30d0208c475f829b05a3091452c86cb00fd0b2622a95c30d02024412982790d0a031c118811d04aa0a6c12242ad859a26ac22088bc848b28742f383af041209148ca411f81221a0434386850bce031c2288455023e1c1416a82c7171a445c220879284f3024434082310826064c72887148123105c0484257a4524f32048c681047608c401f8455242a024422880c70312006413c801104ae07e412ac06103320b320c4c0571b9208c422a839900ae09649149204818f08c413a8455007e006434092291b9224440638b0d00a6277c0c482550cde08c41644285a6e611047ae84dd1f0509d6340822884af006414d8a4a84ab115403e881083cb3504a3d848483430af411b4197803224420a8cb5916ae4dbc5b1412fa48a1d6c40f856b122503461b28254816f0474000812f01a204cc17f929f04ea2eec55f834b17b602dcabb412f8002047406882ff025e305c0a8836701e627cc13a41519776034417f8abf26ca55d2097c0d12966000408e85e905fe488c2fa87ad025e09d422c80df214a37ec21a824901ba205c0a7c19324c504be0e980d1130203cc17f95c924461eb43ce85f5296604742f4824f0342498c40b855b1615049e2648b70823b034417f8cc5023a48b4a4f812727ee065416a41279776034466282ff023a527cabb411d88a23f1c08e80671a2e11545398bd50fd611045e6411d88a203440998cc505fe4a7caa8949924c5046692b8fc6820f06fc0e28b0e81cb079413d803b2049035e2c99072819f1bc40aa40b9820e175416182ad215501ce0678413225200046398073054a010403e84590cbe0f0a039c00104ea104c4e5807306260bfc05c84132252035c25c872d1e99035e039800104ea31cc18980b924fe24341f740cf93ba138c00083d524fe0544097841704ae09cc1c280d680e701cc2718155033e127a039c519082644a4000840108b202e4067807318c21342039c4dd01ca0004209912908b210dc05c8401082e10540a792b923e60f2c03993fd0a0a04643a3863d0d961d641f7411985a23f34170811881cb02e400084132252116420080cf09ba12e420b8415003210ec3d386570cb6384467c80e50d5a31840cb814f2572141c8f98cbd03560464014811d1112223444f88b329262b245fa8c071e7a2ff208ec493024e047456241278926123c08e845d158d04665c38ab717122e145c193a1171d039620991290002100422c80b9019e10ec3d384dd00320e1c26886ab257214243f940cf89ba104c00c8a0b00822ba463087b7023215cc3b440b98826006431980b9295203942fd86f1062636e44f0924d0af615cc3a780cf149a03a2072d4a9125a049ca208154817318cc49684132252000400c84dd09c611d422c840101ca178414287190e4a169434f9441029e576c2ec893f07f60dfc05c8cd081cb100400084132252138c22c84dd08ea105c319892d09a20fec072874f23e64a7c189831113c10fee282850325720c4c91340e588020004209912909c6116431980e506222024aab8cd081cb18cc00084132252138c22c84d1080213740a792b907f624f4072843a87f700048948459026225bc21d885b0af60b542ec43878002104c89484e308b2134495c84dd0ade167c1c385f912de0fec41e44d1880213740a68ae90f6e25bc2b7843b09a2216a319c001082644a43b884e308b2037c63945998b3218ca3b8c001035e4cdc1ea80410f45125e24b8b888a3305543db85188ed32ab46f3470f83f632b22e8cfc709ca003223ec47d21c5150e387876920ae47d40a68f9b0de2198c1188fa5196e150c2d685d1119a208c79195848ed332cc8fa470fa3ea1c3c1078769171a150e37d91f505fe27dc286966d0ee2156c2a1477180061adc51882c32b091da618891f50e1e0bfc4fb850d2cda0c5473884e10a851c3e13485690fae052c38746018c021da411f95848ed30b6416d43cf8d0a0f3c3b4476f848201b23adc2410ee61d6a251c6851ecd11964b1881509461192245c48b21991da611584ac8ec355e49cb92628ebf2d24490474b998e442c0744335869e059c19a473b8aea325a31bc6372ab51cae2e680028d1f00046af4597849a00749b642958b2e07b210ac29529160a7a035c80100d500163478005042a4d8a27ed31727824c12277d18b1f2e431c0ee916e8917410c24590d4827350d409c829881e3092c80890b904924444078840990421fec20440f181e23e248b4859d22c9102601d84090832458a119c4fd0b4213ba10ac233042911b6923826908d91b4603e87a3245205d234cc31d0499178e01b81ec896750f436886990965167600084530bc216742f1872b02aa39a460b8a230d0a10d205ec0bd083644a2395c5e30bc2114c32481548bc7114c2f08b3288a71674395868508a61d2c42344538e561a142f485e10bc6114c1f093368bc70f8493f44538d0a000439589f1274a167496694cb086a17842f18ccd05f6309415192ed0b6a0eb43788a5508a61cec8118c888e773d247ce90cd0e7646aa386c70d11fe3bf23adc597237516c612385b0844b00741128b728e9727c44f486d08e77557c41087f113d6490c8824485890a17522dbc6450b6d11a623490428e73338c665833116511cde17982cc8cdf4e2c34b45b78f8a19ba291c5e102a9))) (q (ReplayFast.packedGroup 6 0x1a14220845101820ad472781ff0402007c02f81b12c4a30d408e85d0818308ac60b91a48167011c0628dec808f113434084550caa0044134817d008e030405981cb193a1e8c60b866f04d502ce02380c100321a04059891107421f4c32a84170f5e1b3c8fd866f271613cc54e85b101b5011e0be86810b3a09a40b382ff0caa105c22880110882113422a92f90cfe06342a491fb0cde4e2c3ab85b114c64cdc94082651f8e3d84023418d88aa19fc97c8d3d0fa60c5409980e3186a393c45e852d0eaa12aa0bec1670d0212e413482ff082e11442a4866f0b6208eca1840db81b60da20b3c59d04d2195420b845100221104226817d02aa0ad425c8e4f031a06540b380b9059a1cea0c6c17d02aa0ad422a8d3d25f206343d2875703634a2c9cc418d8fa611e48c888b882fb1154018825681c72eec071845117a9049e099812681c7038c099812702f9038e18881e32a8a243c28680e30a9e1a0400081df031a0c34aac84b90fa61d0423c875706424884220861e831b1f4c34083a10cf611e43a984b90266072cb2e807d0dca305c7e3818d036248820efc1e3121e14340718681271505f60f19545121e14340718681271612e40be850d0fa6153c340955908f21d5c0ef89d082fb1a140be41e381c60bfc08e86d70d0a1bb41bf94d70441038e68a813301c60bfc093c031253d038e0998d1500021f3c0e4854f06e255140358857097222dcb2e806701c62a5c482844103c5038e68a81332a8a12e4b2e8bdb121e1444286806b0a9e3bd4071822b27261104680406b8022153c487850d024e01ac4874127a72644c2071c1350002109c22c87cf0972047409380e3120a019cb2e826914b1049e0008a9b09922a52071c0e3084e116425c8245040e0474487850d0d0212e4093838b27164eda122c0e3084e116425c8bdb026a091408e8905121e1274033851b2cba2c82122c135038a01c41c5824505fe0dc4482849d10ae019c43f965d26922b92122c6eb00221f5c39f84f702a9081e36b86850dd634cc7ae867b05fe225448787572a16319c2878b24824f071408e837110ae21fc9a4812718c5078e6828d03138a33fa0efc4c918cd06660e381072b9233820c4c59d194d061e4c389dc82cf0bfc95940858002050c130825f049200040428001049209840b385a112d62d7c378801901e6015c03e81df0a6e0b344b681fb05420ca43cd92831391059e37882d4810b2d7c37880190c7218a404281630b821b8c2ef93fd2575058e340843f09d502165af80191c9e18ec5af82310de20a8c5fc841508323e046e594831f3e02141a941498de2000456882490c7218ec0a1814924a60a44092936a82931bc45d18ad082871a041394091859a43243a382d480d7287c18c405584b6085c4af403180aa00c4048806100d6029600886ba812301ac0e581331b9901ae035802d006201544e582d880d700c40e5805508a201ac0488061026648b46fe4091839611540c3910b08aa01f4016803100aa0a6414f81330b0615ec02b926104d20b62035c45500fa01543eb86850e9e01ac6f8814880d70154228868508820a14038806b25e611543c9406b88aa01f434287d70e9e01540b18df1017100c60e5805502ee1a0422a8663089a00b403e8091014a01ac29d8531030e11040a187d70d0a1d3c209840302c637c401892551a362de4642901082c701f47e6814992de1f820a1c14308aa01f40e5805508a21b542e88fcd2a462b7c14e85a30af61a8c2c8406b889a0294048845500fa48a40e58055029227bc0b3806a8293110400481cb00aa1a040c69393084a059c280905b07fe160414f8fcd0e8e4e9a052c0910972015422880a5029200246a080c68293114402a802d012212e40638531014a05244c381cb018a442c22a807d0012110416d847309ba25cc5c68a0d298502962288055005a024425c8149130e072c062910b0286115403e8df10daa1374052826908820c9a0a4cc232a8a306a063cca12a8a321a048c451001a2bfc5f4406b988602e202ac0c700d6024405881492b5201ac22881cb00aa511c2728980829311440358091018e047e8a281510885031e01683df031600b2035c06b01630f7c0c5406b8e9e1f5c22a807d0122078c00c868523461fe416640558122006434080570c0e37b412f8e490162050c461836913be05a402080c70fae078c3428567169601540358206818f006402b80911bda097c058814306d201e401684b908a250c400c8057012237b412f80b102860da403c802d1186392422895a902d2058c272847708822b7a058c1cb0122054c1b386851de216fc7ae80b12b52062c0c440b1839602440a986851de216fc7ae942306ce1b8c57f80b10316305a058c00d08a21a0411e84810f21024604880b103961a0422a8269182e32bc999824d1d7e15e492340b18122015c00c82692666506c2b785791d120a2c03c80b101110246394852b08aa072c657845105aa0b340fc84551ef900b604881890d0a031c228811f026600b42fa811d04f21a040fc8244823f024434280c704621a0408f804104a637b433d868704b609541428071055a052446186050cc206643a382d30c022e62156c6810462419c168873c84ab0244340811f04a608c46f6825b0d0e01040098685018e0474030825511860ab4122411f823e0244340867b04a6) (q (ReplayFast.packedGroup 6 0x55c34984e1019d073e067812309c2055c2d086810de21a4c36986250531055e06781230aba1bc40ab81cf0c7218a4190828705330d4c0304287835e10540e782310de2055c660841d083242e480893a30baa35049718820839f048c0e795c9069d073e06781230aba10640e74157819e048c2ae86810afa10640ab8a47039f572438d4157824618ec0ab80e9039e331a0abc57d035e106420a8123050e18a431d859b0b8a033c25c86810de218444ed82f709c2135c5c6855502ae1ac43de8c6d0e150a1e2e286810de235041fd41b5863e08e20d7c6f10171048e2be841e821f2e041fb83251711033e08780cf0de22cca087c10f019e1a046838c7302c609ca087c0cf01ee1a04378844b021e2d04a04410f819e1a0466740cf81f603dc08786f11f9a0c7c2be8b7f0de215f40678361082a048c9958a031a39048e07b86f10e7a15f4067836100c2074c9d440f78d02277431d86d50b3a1a0463980f70b421a0411a812313ba2d7c1ca40f78de24a1c3ec80f68247043c378922d0b42048c5af862905ee3a3c7b081a5036a1b545af86810de206bc2ce928708e506be3ec87ba8247043c34086f10da6396c1648286821f0a340d7852d021e0a742bd86f103a6048a146c681051906be296810f053a1a9c14c8681035e0a3614684b2835f1a040e989dd18e609249e781af275e1eea091d2a71f72048a087c6f1021e15140aa86f12cca0d822a2cb5f0d021bc47bf81548a5b15f437893a903a612ca164c68113ba0b24280c1fb18e512ce378836102a9107e340827286c32b443408c7306c2092434083959b0e09ca1b0c361072a167431c862901e61bc472b841f01f6177c32e82c886c31bc431d86390c521a043ed836106ce181c28080fa86c303cc378852b0c76092403384b3001a1a0463995a106d2361c1b087eb0bfd12ce7e380f30c760e5431c813509650e5637882d50de20b1c1258681095a1a0407986f10832092c1ca863b0e7a4da45c692b523524a9464c451b8b9a551a28cd2af2c110a365af89dc810b02140a442338d0208ca116c4050b75089e37886290c720b24146835282c7197c06f8162817f08b411340a5817e02940aa4511824a31ca284c7d10f11141e4da8b888a0b0c340934469829601ca0bac531139503660e28174806f00dc234401980321b62000c00101b1036e00080da8a07006482441638002058a280c0190e1d046600c811889f700043684215803208520b7c01902dd13de000854489d7006439944d180023ba2255c00109f5018e0008062893f0004657449d800216ca20fc019083d044600c811089270004313442f800210ba1b5c01906d5122600092bc857f000415f41098002042206ec00101b9120e0008482890300042444473800213aa0e0c001038111c600c8cf288df000466f44598032237221ac001086911560008c3281c3000407042f780320bda221c019225510ee00089b6884f000453c43ff803224921fdc0012b750f2e00c89c6878700647374399800233421c3c001151d0dfe00092f886fb00644b04369800229b21b3c01929fd0d9600094ba82e300640b84359800248a21abc01921510d4e00c8e88869300646954321803230ba18cc019188d0bb600c85fc85a300041be42c9803225b2158c0190eb90ab600c8950854300045304291800253da145c019127d09e600c892884e7000422c426b80022a2a130c001151100be00c802e84bf000453b42578002297212ac00114e109160008a8284770004543423780022a12110c00114dd081e0008aae83ff000454a41eb800229ca0f1c0011551077e0008a648367000453a41b180021daa0cac00114f506360008a8c8313000452f417d80022a020bac00114cd059e0008ab0828716740f5413b8312135208ac35720e9036600c81170d5203642a641019e2a4e5207dc0010285036e12c827281830a141a440b38d0211447e384e5235501f6220867080bb0c1c00140478836011a02dc5a708dd011e340878b00b61154226804700fa017402f8c17245200fc00c89110b063724029822b00220184228845500fa1f4c340955923f64e2c3ab80fb0ba206c4417404780ba016c0598047089a1a0422a91fb0cde4e2c3ac945b0b3a110400880db08a20ad47278101018602d40608c350441030625c82b51c9e1a04331811528be038ca418c951f0215840604115827602e4030873a8203006469e92f9040249846f8856f1d11036e226947680bb036c20b805c81b702cc22687d30d02115401f814700be0d64368405f8d021d648fd405d80b61a1400883150fa61104023844d0d0201742b7955923f611443ac845501c6017c1d381b30c11017e61a84e5028a052c5ec84ff05d9017602d80110fa61a04aac8b2280b702cc023844d013a1f4c3b3845500321a0415186cb12961b3c363948d00be0bfc34282cb088211448fd866f271637b412384070eae1d6411880c3016a19dc488805b0c062c2c02e8115104e0404a4e8e2d01b6078208acee31f8e17aa02ec45500ba0bfc25c814b10120ac40ba810101b6433c9ca40db8d02495422a86630bc62074469856520f616acaec95730662060c7af8a70818300dc11b405ba91a0064727805b018206c4404811527310306a4d811908e24f6202fc44d0d9e523400c86cb008e1a046f680c3016a47ec9c587571252) (ReplayFast.packedGroup 6 0xab43758747112a23cc01c86c30d9603e40e883fd039a082c30682232cae03441a68b1301ee14dc94d40f7853a0dfc1fc84bb1542114458b40d1956630546298237038230a461d8c3d019604b40af839301a222847314039824613b436481710fa200e423c86cb0e8e03dc374889511e606e436180f9173214340aa80b909020a5c9fa41238d9605c401c874701ee142201cc6cb0d921b0c145812302e21f44ac086c30d9205940d5812516e206e407c818903be251c4a48b11038a00e43e683410a7207fc9ad8b3683ff04ac2ab41898d861b24092816503562dc436581b901f20d0c1a68a111306284c3938c3926b606245f641b982e21b0c36486cb01f21f445788c87068e0cc46108c7903e60a2c09187890a1a4d6c0dc41f391e611e4720821f055906e665089d513a609ac092816516e206ac0c4c12b124d05c63658171190e03e45788759066231e20b8c7590d9603e4075c98300730cb41a18b02803303e41e380190d9603e41e3817115e6072457581b915ea153c00087d10eae14bc3c440198d9600e407c817115e61614457889f066200643a187570a2e31f200cc0f90d9600e40b88af303120cc42c288b523fa551417f86ad0a9e00043e8878903e605fc075939d00ce31dc0aa80190e8d07ce198851d0b0a22cc446849108ba14bc63e418983120cc413041718072551417f86c30d921b2c07c81c90fa21bac0b884790c7e059457c95550b8a1374901417180721614457889f0d9603e42a787430eae05c4575871f15ea14cca574171866231f429993ac80731b2436580f90fa212e426384bb15e604d40b887a70eaa09e4158837d00722bbc17f8e2682e312e436487d10dd605c423c86970cb231ca0f1c1cb2b92553a0eac57d12b506660e28198839b005411241bf8d0219ba0ddc759120506de1f08648835f1eb413741a78d0247ea0d2ca5b06b906463408ea0819f0a8c0674087810e0d3a0c6c2dd036d062e0d282e8830f0efc23c4167875a0732076c4cd01d90266340809882c707fc684864719b902a60a2871713ba11340544145861a572400081cb02c60b4c0a283a1008e1f4c4a293e10ff10516189830d05fe05140b3832f02d3000c5c9825529ce2f2a0b3c14502ce05a405484b91bb60c4c17f95c9166a000c5fa8c57180d05a60a280a905a618b42868193082e27da0b3c0a905a609dc25c8ddb06260c3417f95c902ce2cd4286890b0875059e0f1820702ce063465a8841276105160b1814509720b4c189830d05fe57240e586870cf634dc26886c52a3210a423d809d019213cc274850d0aa20cba0b1c0a905a60c4c18695c913ba31ccae38ebf0bb609740d194190fb504fe09f81630d0a27741ee871682c70f8409fc02b1ece277438b80c50b1d04e61d680bb815200ac17f80bb0272572400181ab011a2c541e0936f038e095209cc02b030d02ee03180a905fe02ec25c95c9005609cc0e5874f062202a47238be91e4a01c409a81392cbe10e40dd83d902d24a2c73840bb8e9e5724a5c937906722e52054c02b05fe572400081cb2c260c3418982730152272c06289870a1a14c420184132776442c74a824d0fb6042413f843711921d9423c83bf035656cc001949d26fd02a601589dc80b31104258402b839600ac188874f0fae0c4c031833300223afc02c927f0e5a39c481440598056004475f8169034e072c188874f06261f5c199813f0826018c28695c9029a19ec17f890103e647d40c8402b827e14ec015830d2b9200040e5841b0c964f848858059049a1a1c33d846d1d620aba02cc0a9185900ae09f81cb0a7614c436a802b08363afc88581a7066a331c20981cb0d0e19ec2a1831509fe0e32015c13f08363afc015813f0a760cd2015c1a70396442c18a813302c6053402c82a526fa02ec015963f03a9058e75f813f2b9249fc27284a1082604fc29d95c91d7e49fc25c86d50a1a0bfc2a192a8818f150c06340bb8396121c25783a90af602ea09fc9cb0326011c09f41498d0e150209fc13f0152072c9d98c2c827f0cd4a9b40fba0ee0002079c99f07164992000c681051a00042cd858d051a091426e82450002166c340868f051a03cc523862907861bc44ed9447046a16740b1939881e70004146868f035d0006000823115a10006146868f048a1a040008b5f09b208cc1de4001882a0d8407d868101e6052413982450c5218e41e1824b06c203ec34086f1045a089c09f922d0b8212dc022800081e70a3412284dd01e62acc0c581c3037e08ea0c5c68f01e603543408b650c22062c6228c4918963134358875e83170a34347823301e6035425c86810c22062c628866b18ba317c358841923d9062e5b2872b2a8d058e3478a0902c503ce981842304920d84079818a84931bc44c240fb8d1e03ea0c5c6f1031509163408c730afa0912042c681010a2772122c681080a09cc18f864c81b30b4406c40858496021206cd59f01b20afa0b1c6f1059e03ee04b843d0245025e0918ad101f610fc34086f10fb6092463982450c72197c0b180971b0d03ee5688123048a03ec0b18de1019d09163408c73049242920e7c6f12b92072c1b0954e835f2d7c33e412395a2092c09184190326101420a86390c7634840748a1b13ed055e0128df0824706bc2be86810de210740e781230c6a30745b28245183e161c60d41238246))))) (q (q (q (ReplayFast.packedGroup 6 0xc400590d301cb0eec20990f281830a8c342844108a20304033803106260a1401681d100e2002c06b80e5103e212c094800481cb0044340827b03ce03948f38c610b3104a637d830906160b5c220834b08c609a421740d7a972301c5e5817d17ce0dbc3f540c18d0a110422880110d02030406b82ff03a2002c6038bcb02fa2f9c1b7836d0ab25154457823f24d22da4134824d27562dda06bc00b08a20774a5c40c188821a143b381dd01ae077c17f81550d020044a1986fb08a213740f883bb0182104c09491eb1f8634a48e340c18d02030464a41f18d024a7c0da8e83082632520efc2ff24c62e8c62c41dd8d0a076e18981d189721144a068be881af1a04008943305461a1422086fb08a2198c7ad81d103b61cb40b2918922ce0ecc06b935522da16a400983aa83b71a0400894330cc639d48f38e4f01ae16b488641d188a21a147ad868108821f5c1898beb02ca46241d9916c839b06840e68be10a7e2f120e6c7c7121e4f4c0668bbc836300440c940eb836203ac8e241a184aa243c0ca40a780221a04753409980220dea023c0110d02020a00fc011013225ea008c011003e1134018c02b0061004600f844d007e00442208451008e027424481a100060d949298351014e54642248f310bfe1334a2a41a1889a011c931415f97a64882097c6810cc6520c3b78c9480df07448f0401f88a2113400f802b00de0c4c17f8003014f1104023809d24c60d942ff80cd01da07345e2406f808e0d4400f844d0055007e008844d08a2007c20b82b50d0a029c3408ded04b201bc08e815f025e536a0afc1272b5104be20b82b5025e029a037c01f02aa105c15a8ded04b21a1405384b900de15d4097c6ff0dc501be340806e814f007c0aa8047014e105c342844d088229640af82b4814f007c34086631bda105c342844d08820ad401b811d1c9e09647c08c951a5a0684a41401f882e007c053844d0239029e15a94a50d0a1a0412382310cc63e0464a94830ac2546a00fc41704d20ad40ee86790d06167499881db025e007c16d8465014d077615a94a50462011c34081df0b4e07720efc2b5294a15d41348047199a080c22680e283bb198c2778a370505076e6a0812f806e1a0416391672172198c097916883a346fc7dd81dd21d101b63408663235643341f1806c813305cc2018098839b0274023801109d21f0c50b41c18f5e596a0dcc2a7076a28720dac02b0312324c1fa41b1876a0ebc7d4418980564a7a0c0c01526a901de2f882412cfe01dc0bfc2b70009044e005834e821713d40a440eb9f820ec48f040cf98e6277412c88a2815739c4163810b05d60a8c05592592a461d8c0a480f0815739c4163810b05d60c449108113058e051c24c80cf05460b1423e80ab2b9203a410e80ea815702ac7e383410686140c62792c71911044e0859221058e0bac188814700ce12648298293022624b406482c508fa31fc07595c91d7e02ac0d8809d008e0cb407381ab0f8a334a075c2a301d5042e16382a3249a0c5400582a3058a11f4074874f18fd03c64ee8ed518e502ae6758ced250240c2040c17f10161fec4fd4009a46a042c64283f3119d00160b28009007602ac0db80810cc642e4000848d22ce1084118803f1856456c1ba8269266a43f42ce82470b5e45a488885f303b62d14002868d225a1d448af4081a17200048b38081095902ae01d816508a212b420d84e6807700240789167217200ec040901102fe1752040c4070836457422791628077002401d9011083603c4203916722c642e4227915c807700240c09163001203c48b38775217200ec0c481f122ca22447c58821103e20743fd884d11a602ac40380810cce5834253835a830303c48b390b908060fb48ae40f1831242e48b2841d063e444407890110002296c55981b5019e156c2ea818122c506d680884091e0106260c4841d0369062685c824122cd0026004816482e30a8c66141659f1a059420a8f9482cb3db42ea8f8d02ca3e341bc84011f1d05962098f9282bf30c42ba414ba4de4cb46088c26824718842da85bd0e7d03e626b934c81ef002c5c640f5848614948d540c78daa220c02382a90ece1134228811d018e165415a40c78d02495433191f7005a366408a82bd03da059c40e92912355008e3cb802280c7006410282e0806b09cc20090a680170064005803513ba099c639400b8626002c00c857d03aa2d842718d32801713b400c868f0f162b6c031841301ea12e426e8cd7001600d417f8311094a1b9c10780c680171a3c00c8adb01ea1e2c3e884ed0a1a53344ee8c7301ee2ab417f814b04e6037c005849681ef006439a826681eb1a3c00c878b09da2b6cb3c8311094a0bfc2868e71092d006600c9129000200643e887890eb21b2c07c83ee81a3051c03940398132093200cc6c30d92006400dc1650a210066364877b0fa211e415685ed0dd61d1c44a88f30f0200e436186cb01f21d9c00c81f307fa1834b2b95d3082605543f180f5147e006c12081e8803314d4365877b0fa211e437580d101f22bcc479850d00722c1c25d80190a5e31a200cc01900710346364877b0fa211e43758747112a23cc01c86cb01f2034429c832d068607cc5828afd060203da068c77b0fa211e4374889511e61b0c36486cb01a20a5c05c40f7801a12ec29a8b0681a31b243bd87d108f2) (ReplayFast.packedGroup 6 0x20240c583a508ee0162040c68100da004400686870cf609a434285a7049a110402882ff08a2020405380c704c5035e01282ae818f004434084250d0e19ec006806300a2031c30580d70a16068c16940d788d60aba063c46d0db60fc41e1880909ea4a02053c763043e0fc4b2b40818cf61a1c00f840312f6264c4c886f3249d01de4878c0706962b22036c0110d020034228806300a200ac06c8269049a0aa416584530d5a0bfc15184410d0e19ec07588c9084a01dc3bd854b0dba02042f6851300da12e40a68187025e1ce478d8bba80db004400682cb00c611040758451055208c4151949d00d90206028800d08a61a04aad82ff08a20fc4131407788a63334758853d2cb208bc92386db003a0d6440483a7186a498a028c30d001900f6031845100062d645348b63099a1f1c3f585e4801b110401e868500ee018c22880110d02038c006808104a6179c6f6825b00a2029c37b80c7005a053417f8a1d1ec614e458d40c780ee00f4071800d0102004434086850bce37b4129825b014e1bdc031845109ca06e2053c6810022094c0a486612446202452a81b8801b01dc071803d0d0a018c22880110d020934134800d05fe029c06386f50dee0bac1d180d7274e0d242d28ea91b320b0c08a40d790ca42d405540c78266052417e86a70c160c741e240a780c611445c68b7d26de2e22006c45100c601dc01e805101b209a40719447001a2e345be87c916d62e145c0820d1711003601e807708a2488c028867b0d0e1a0400682b508264e2c2bf83bb057500362288077007a511c0318fc724461bd4969826900221a04126867b0d0e1a141ac83d901c21f8410a8a2b118643bc00685a5018d0206031845105b2047a028c03101c900f603b8063088204a401e82f3029204dc36a80110eb2055c2c4403d807a0144220845100ee038c0318b8d245a2df43e480d701b22adc5c08b8907de2e141a38351041a2d440dd8b6a807b018c0288b8d02521104727807701c6114400882ff05de052409b803d16fa0d64018936f0b1242ca01ec6850d024954008803d014e520c6e581ed10420204696413780c619ec343897f0251014633d868702521ebc2208e4f00ee038c342806300a24e348fc405180ee11047278129026e02e4177814900c6114400883590062015c6b3814d0b12394ca2b8050826f19ec34381290f5e1104727807701c61a1403182e705e60bc40a48689026e4e342b0413780221a041ac83d91ace4f14510412980ee04a473882e7058d04a634086850252104c2d384030882393c03b814f02ce069409b864f04b211c20d2cb7d00c62e3403b80e308a20bfc9b7802b144d059e5be868100ee038c0318451034a05845b08167267e0bfcaa28b06829f110472781290cf61a1c03b82f3026e0f640e887410fc104de209807701c61a143408663014e520c64a89d913d904a6340878b025103ae008868101d504a60d8835081d709a496d824c81cb004474a818880ef018c18a845100221a0403b80610452000c072809b02a203ac089c067000903ae15a8ba30826017c1f740e580c6000c228826902a1026e3e980110d02455c1008ded0eb2165a03bc063062a01da035c0eb2a09018e035800b00c601da048c031036901de06b835080d7018c00580e480c7002c031404180824d5416a40638d0a19ec189806b00c6359c0208e5718aa024414d406388a21104342867b03ba0c4c06b80d900d6104c04d840100c61f5c34083bb059a118c118826924a601dc70d851308f21bac37487ab12f20bb42a9857711661dcc4498be717f64d0c5d240d7802200c44c2409b8022053a03bc0110d02118c34c925280d71a14035800b03b601ac189809b0d0a01dc134867b08821f5c22882b51c9e055429387471746498c1dd8f9f0a7a1d8c929409b80ee09a4035867b0fae004434083590136506c4798e1b026d026e342806b06260a14038868116964954228844100ce035c018807704d208c415180630cc6026c72b83190bd617b4094861911a6212203bc0770062002c231407780d60c4c03b40c188a207c203bc6851bda093c03582a300c61104008800b056a316472794231b963e0447c948280d71a14228801103ce01dc6f6811300d61a6c15a82590c5e0b6405380c080d7044c03541f1969a029ca18411380ee00c4089407783ce1a1433d844108a209a403b835900e203840f8820503e60c9a102c7d70dda0b7c479813304263d720f9c07703e20f643eb867b145202e20f8c2690882079c038845105fe0c44131407780d61f5c3428269056a149c00c81e700c6110400886810cc60934105808d2906158403b8b81106a2daa035c00b03ce018c342845105fe01ac61a8b4d0e5a15b4a5c41e78882079c7c18e830312077a0f3c68509ba503401584dd2c7200641a841df80160d42060c0e31ead018e005806301820746018835080c70304342844108a21a040e8869b00c60ad47278c9501c609b2031c1d10d0a104c03180c1036a0d420e8c00b01820396015835080d70bfc0058451177601ac5ea40c1862607440608685001603940f3868121ee3dec86290dd0766077a0f3c6850fae11047278beb056a4d5420995f881cb114400581d10182110434081e71c9e039415a41e78d0a002c93181d101821a0464a84130d0211441dd83db1ef5074606084510d02)) (q (ReplayFast.packedGroup 6 0xeec0538bcb014a2b3c22580af00ee05f41a38b691316263c3e580d90aae494c095816f09d64f3c5bb40af8016301a053c0a50896036403b87bf0ece02bc49a8ac91272095c55e80a7017e184c55992530eea05bc27581ff279e2ad205fc0770ece2344929809b139d02be052844b01b201dc37d80af0696095405980bd887a2ef2059d3c9116a23848fe851f0f7e1914066935d107e3a5c93793f101423af2057c44b2a5d029e1a5920c81472f145fa93e30329027e395807680130024067409b801203c204cc00908d1025600480d0812300242804035801200d2041c00901b501ce00480728103002405e407d80121c7203dc00909ed01de00481aa80df0024084406d80120372035c009090501a600482f880c700240c7405f8012306202dc0090869016600485b880af00244a140518012158a023c009073100f60048ce4807300249b44031801201ea016c00913e100ae0048af8804b0024139401f80121f6a00ec00913b9005600485dc80270024639401184f2183c35e4009889a0022006c003084e097a004c685004a0054031800d00ce00b400495a900210026006803100ce0024286802508a209a406c801300c61144a4e95a106d2154c22088b523fa03bc9378b6e802700340338011802a0012006c009004a00540318451001a09a40aa84e5141604d40c48447002217dc2c5401184d2009400a806300221a04237823d1e7e0dcc3718e4d0239003600680151bda002401280630132004c3438413056a080c8ab83911d59004e6f680250012143404c820b08a2018ca4e801500264aa45d180d92ae6018c001815b166a22bc5b6926918ca170a009c01500c62e8c00f841301360ad2004c0091bda114403180090122004c012800d016e56a4ad083691f620d1c051844100062ef406680ec80130074009802500c611441188269023a3c54a4e95a101223ec428e80090dc6080c10080d31f3d0026012806306d202447d884512b42047428e8441002a3d7c04f80a10006071c2a988af10f2003415186810cc60ad4200802b00d200248e890e10d2a0d2c4f640098f8e1474340866306ee00e4878909b21e61c142e581d90012222a01cc3770f8e14743408663145a075c8f5811b0e0a222a015c6810cc63ddc2678fc2803b004c012806308a2019c018801d04d2036478a949d2b423ec41b4851d0aa6000c45a84410f8e47f43f58b6f01dd007600a802d0026009403195a88027005408980150026055425c801d002209d200ec4512861004e00a845100c6174401280110d0209a40898013005600e412640138cf61a1c220801500221a0421282b51d46080c100813d22ae15bc2bc8013003a084422c402b8cf61a1c00a806308a2024400183bb293a4e54a5c86b1230e07048b14025802a114401e806303f2011ca52800d0056009408985d104fa1bdc282814901c61d5c1dd8e04808f00ac0068451007a018c2828015004a174437b81f90022508c028827d029208e407181131c0a1d5c06a402b802a009403e801508a2018c01585d0807b009400a806308a217442208e0a804b018c228803d09ca0094031811d002a11043388451007a011c016805702660034a5983d90ece0a8c3408fc700b2359c72880fd25921b9202cc0110d02198c6cc8209290246aa02bc767001a0a8c03184510022198c20984e501663664a408208808f016401ec0250882005433886f702921d5c13e4025802a049c0998015001a009407e9252804b00540068737004a016c00a80470806104c343800d296600b403381491ba2015c134803c80af015c1ec806308a24ccc66a856f09f20c6c272930f1679016e0238059802a018c22892f6808f009400a807d002a00ae37b827d02161a42012c015004a019c016803d001a009400a826905be0a249294025802a11440128cbd0056011ca2394a504f9011e031811d08a2011c028c01500f9011e272806a80570054006806308a200ac144949f25a6554499f9423065500ae00a815508a2004434080e3015e11043388ec5284607e2012c441002a19c4071802508024c849294025801a0a8c00886810cc6520c7cf8c951b963b443ba89ec803f3ec475a833f1b59005601282310056118c01286810022094c118801f08261f4c340878b034e4e2c9aa8759002a02fa012c01f004a09a40088681049a104c01c867b0d0a1004343844100c601440e080470ae2016406b822e80b3018c00f80110d02093420980390802014401582ff08a24c8465e84a900ee05a45e2404780c6007c008800d0d02093401c81c100a200ac228866310720e2416988c900263efc14881a3063a029c2898809117a32f408c806e80731a0402f878b037e0604117402580c60bfc228811e803f007c22880631a2e00ac06c82ff00062eec55f8bd506e2215c45b89b1179d007e012806305fe11440018039003e1a1402c8150803f0094033803d008e0094033803d00c6000c6f6802b05fe114412d8a5500221a04220801f084a14340d081cd01462b244878abc80b3004434081e101ea32ea01cc01100c60144006814d05fe009422884b9286237b432a868119661a1c060808304b62024330862a804b00ac040802508a20044340853d00710096220806d00a2003400886810fa65334a81819102c22d84342824d04d2182c9b6809501361b6c00e802500b6) (q (ReplayFast.packedGroup 6 0x9542a78001038e014401387c502ee013c92983ef00d62f0c3ab843d0a5e2ef49c5878b019a191427e8e970d8e0f9c1c594ed292d01c631b86bd03f637ea035c04f174e01dc12a9305115e227c9ea94af067e22d4470801d0462014401387c512e225d4071843d177e2ef4082845f27e20fa4215404f80ee0954013801d00d6038c7b28bc3260a22d4470823112e225d402787950e8a1d243a68723085659a2027c07704aa009c03580e31eca2f0c4b89305116a23848fe81c700a20eb43e284f11ba610f45de80cd0c8a3a5c2db939d24de0fac1f4804f0b920284230945280db14745df406b84160074013825500ee085c5b69459021501460368bc100ee009c37d8051177601c45e58007178a133412a8efb116621a4012806b07160eda036c077004e1bec0288bbb00e22f2c0038bc5099a09541aa8b6d1df622cc47b8893038e000424a80ad11620bfc356878b00da2d841c58f6124461c42038c0771776009c37d805100e202cc30880bd1782572455e8bbf0f8a1ac4290941111ea23ec47588e127da1dda059c071017a2f0403b80b30c262d5c01386fb00a22eec3e295c9157a2efc3588521282223f447d8897109e2384075833f2bc22f0c5d38b6d0a5202fa05ec07700e209545dd8027087e2ef407984d703a604d425a8f1d105e1bbc2948c36816701dc5dd80270df6014473c87c5087e2ef4322866911be2394449887f04a22f0405984d723cd02ce0138bbb09962efa038cbc500ee009c37d80511776133412a8fb32c01009e00180b31776002c5e580c100e22f0426080c716ae009c03380bd157a2efc9d08bc32a7a25c44ba825500ee3b540c68b6c817b04e45d140b3818201c45e0800304aa01dc27180a505fe0c441898b93007202cc55e874f174e53c442288b72c1212ec5df40b3817a01c45e0800309c602941888b93025a0d8c060854f000201dc12a81c70f9603340598bcb0fa203745e18bbf0976487a060cbc5089601c45e08003178a126c5c98007065e10fc5dd825500ee2ef4060802880e3000c03884dd1e4a032c5e281d3093601cc56a831300724934225847f0c463104945820e8197000c038838b09ba04d412a80770a9e1f2c0e380cb07362ef40668645181e3a5c033965d00160eea065c0cb1776131c5df40cb800601c41c5825500ee043c0018f2508b61374065832f178a2af400381d317962b54189803915a62efa065c00300e20e2c26e813504aa01dc2a79609115e21e46c78bbd0e5e009c0058067179659741dd800309ba01c45df811501be1ae40658039079e593a08ac0710716095403b810f9112223443c88b31b1e58245de843f1789037e5df80031e4a116c247402797760954001800b1796071c013807107162efc263887b116621a41dc40cb8d5a1ae439e83130071009e5dd82550006002c5e580770f96153c5e084c10e623c4428c88b3115e2ef40ce80cb1126227c5b6802707163d8472b871080d7037c0388002804f429c03583e7004e2f0a06fc115177609542a786fb099a027c73c960906aa22bc5b6889f01be429c03583e7006a01b45e1810f177e143c8f093d511862e9c96084330d3a519a087c10f1f8104565dd82550a9e019c03880031cf20144266835516da01ac01a806d17863e7c087c50f177d042e5d49608821327cc0094103803e235a04fc6fb013d03f600384e10da903e616680b9007103de169803881e30b14ac240ef8cbe037c1e640ed858e0b5401c40eb8dbe12fc4d340e582e64e5a05fc2171c0500e601c95c90072001c1a840938a1a2b5a030d2830b3a59e201ccb83018e2d4405f8b6b171203ac5c684c900722df40728001121e0bfc03083f7174614ac03383df012607e404e89f281d700e4005874f205100e601c8ab681cb00745c4850f017e00e40728ae315ea3b541f740e5930e05d428a4039807205dc1a8403981ee0fdc5c480770a3a038c2648c130072172435a960081c7171c3218b3e80732e240e180770a3a49dc076896712ca132437d88b511c247f4457889f10f2031c0789601007203bc072861d119e1f7c42e80e3038610b46c7926f273a219c1cb80eb0a2d03d61f38f2881cb039403b40ef971201dc3e5864101de19b2078c51d0d5e1c142078b3f0c8248e2077c5f1085a038a076cb8909922df44fa8b8881d717bc3a287492471039621e810e81c710f45c040e1899a146a06ec01912ed023e0058b14809b07d402687ec800f14d4047935b08965724abc808f03fa18ec49780dd049a030c3ea80f91c3a0bec2f0855f26b6112c11895c90ece004c1278d1d09f632547c0948312d2233c46c882b1046001c8fc829481bb2b9c123842481b7093406bc21700250356089905307be035c08180d481af044c1ef80d707aa036c38387092369036e8d487052359035e08982b707be035639e82d51719034e3e281790e121faa068c00b03ed033e062801c818f08c400e40afa252106c05783130de257240438012815f13840aa87d909c2074c1ec80af0246031c0398bdb0a6e27bc010932b1b32045415e8b8e818f2f6c0e98073225213843ec849b0546115c057812302aa054c29b813113de194401086150e7a366410482ed035a17b407d93270fc62fca060c4bd2b8902be270847f026a02ba05fc24f002502be80184d4814f2e5c5c084311755029600580a50896) (ReplayFast.packedGroup 6 0xc5202fc053004a0034188806b000a1c5c009927f0daa4e5c1f74053804a00e40068053062a49343e0800b0e5a03c405d802880a7003425c802500720bfc188802300d603f47ad84db013d009600e80250026009c00682cb05fe001403b830d06261c5c011805323ea2f3c0d98ac307ca0e2c9358c2717ba0cc403d8bac804b001400686f124aa0a8c2f18819104a0092029c11714c63b54a1a402585960014189814500460094020c00709be498a012c013004e0c4c01180250596001425c86f105fe093c7ad862d008227dc20d8108804b01dc25c82ff179e06cc26f864717d9003600e8053000a055400684b905aa004c013800525722e8c012805f0ec2137c26d84e30006010c14793cf1daa4e5c2e781e5060a175a021c02701fe494c021957280bf12e45e784df09c60402012c0051746004c50580850d3e0eb4011800b09ba01843669253024a085c012824d1a3a0f32006c28909720b5434f82a30026009c0028077010a1a2c95c8ba30572207c425805f00da55e431684db09c6000c92989570c6e01c4242938b242e02fc928800d157658240fd8259066222bc0088baf1762227c07a407192ae152c20184d305e901b616b83ad004607e437d84dd0612151a02fd33b004d010682b8fa503ea3e6a01dc2cb05461bc41eb8475235a46746fb9586800b01041ea8005007200ec020806d0c621a7c02f807700061f14009807500f205040a382ff0072019c00e8027062a15a424e805505d6140c1ab85db0526032404e80e7065a088202fc01900be0d42036c00500d70b1401c404180820072029c039056e129a020c0050072019c020809d056e014c01181eb00ee2f440134053982e091c00990a50101010601d8005012e093400980bb042e0fba01dc0050072019c0bf4005803a001406382a300a600ec1ea868b103220ac1e483130026093c03a8079004e000c03b8141029a1bc417f8067087a112c2e98041013a091c20d840717a207341c78455271612aa020c03b000a051c0a083130026112c24e85030546014c37883d524aa0f24127814d13e6176c020825b0d824d141eb403b800a0c4c05d8027000601dc17f806700462afc0f581071d86215c401926f179a2f4421f81852b650016002883700750106a8982811a190016002844b0075001601d83d500760f7c05280030026019c002806b00ee08c415180530d162074469857d087a0f2402083692b42034c81640419cd2495411894b326ca3bd4929876700e20f5c2f6861d235500ee02080c7017a01b401d40bd817a5724036800700a60a8c37d80af225203ec063841b24aa2acc08982a90696066a036c0bd1952001c02982d50d5a280c03080270006008c049802902421c840f5406183a60b543ec84e109361b3429b845700c24a1c036839f0f4102f600e8025017a0f64033801300f602c40498004817b0004028405387c2014a034c3130ca5014e0078e79036e014c010802480a73724029822b079a1e7c3d3806905a902c672b806c814f004c4f9801c8127004c01180b6811b4f3c929404d849e0132031c007004e065412b81b31c4e0d0c1988369007210c411040438392153c00086e1060a3c6c0498b3480631bf4332833a802f0f4c00e859d01da023405387b7016200e400b80631051005e05886f10b3e004c01895fb1072005c021829e816339e42cf80b0811b39e42cf80ed011a02c620b830f00621bc41268013042e3efc41c408d81620232059c345004d02c6003801300c600d2053c4a30bc203b204bc001000e025a04fc003004e0174aa293950d6e028a01dcb590047000c04f80232b92009c01d80770162095c96580a68163008c01d8077013e009c1a5800702fa4b2c21f8be6807701dc01180b105fe00ec01389d70996572400380288163019c013809f00463c3401d80b1265a275c262843f17bd02c60118013003a009cae48007060a494c013805d00721a842eb40a7887e2b0201dd5c9000e0d92011c027003a004c01d80d90006027c03b80a700460c1c01c80b10f2e1c04aaa80b28163009c04f80d900ee008c1838039016202ce79886a12ae502c6266923e8047008c38640a7804e00ec00180a7016200e402e80b28163029c03b8027003a004c01d80030162494c76a8cbd017a0d2c3b980e1159102f60138c071d6a4dba058c0a7003a004c01d86a124a5029e3568077004e0074009803b01b2000c00080b1060a1c1c3c58b610a1a02fc978954b115e1e54322889f014e030455c40a780020074013830716c202fc18280130662029c06080ff017a03941f388e3173903060008b6105fe1e2c0d49222817f009c183803905fe3cc4a74957281630eb477e949d016102ce03b80390a0e0f0435982d1159d01b603680ec80770eb473c806b075a04e40f18067007502c603b8713000501ae00e82ff0a56009c02e803901620bfcae481cf016601ac05040b1804e017401c82ff016202ca05ec217154d02ce17f80c7140e2e8cad440ad8286102a050c1cb174614ac1ec849f1ade01b6ae680f880d707e4028cc170211013e00e8f1f00250086894841b0041009e0138bc508960142013c0270a1a007403689cb1579009e00e804f157a261c5e5804f157a01dc12a9305115e227c4598893003a0144013806b1786031435d8bbf1bb603ac5e0406b809e0b9455e404f80ee)))) (q (q (ReplayFast.packedGroup 6 0xeb44f98fe9213200cc018400d80ba009a004c00500120a8c006802f029a00dc01180950026366409c822b0016021a01bc00d017601040058041000e00bc009801d001a051c0a6800905460bfc18a803701560144022869f00aa2ce47e34045837605b2020c00d16560022017c02f027200340048027003a0d144c38bda805f003400482ff005e01040228023004e00141518f792a8a023a022c007004602cc0574041801a002415182ff008201140058c98808b007401380d900ee0a8c022927f0972058c02c94fd02f50116151801319324e5c0b64041801200341518007193100be15182ff005e0104011800b011e009c677954480830a8c0b6807f082e036a01bc00500b243aa017c00703a632640398022801b00bc00683df003a031419e402f800a0024151800d07be019c17f801d004e004c0a3819f00f200bc04e848907aa00dc8198a3f00ee106c203844b17a2110c249890f0c2d00de01381ef078d00be00e80130012093410b8336801b00bc067800c805f001400482a3001a00bc0209451006e072c107862d2b0a1d2a020c987003900de1e8802f801a0b8c19e800d801a12e426d84df09c6027c004402b854603a2006c00d00120a8c015933724fe007c068402b804e003400482a305fe0c54181933724fe036401e8857116e007c196834302be00ac6408b070542130c582401f803a004c10b83290f4e013a006c009054600343e082e7133a003400482a30f820b9c0098259004e39c436a92df078d0036053800d06221b8c339400d814e2a6400482a30ad2009c93f8323078d002600f814d00720c4c00480bb00720c4c004801f05fe00bc35684b9004e000cae484db001900be01c831301520026004801f00720bfc186802300060104009801d097200bc04e8247214a073428683bb008655643ac8674805f093410b80428013007c01c82ff00260c341898023001212e40228003049e009c25c84db09be036401e804310a6551418b889310862fd40868b9e803f00e417f801f0626008c0178037017601167ad800724c500de00283d5219900be01c801f0626008c009802700ee007403382ff005e014405d81eb038a231442b880324de2f3403d9578805f00e400f8141028e0c4c009802700ee007403382ff00f201d424e802f006e0274123816b018a494c5e88062806f00e400f8141028e004c00e849d00f201d40178313049a0cf410d821704b6295436086bf24a6001c36783cb07ad00c60268012803f007438b8039062649fc00980230ec2007c123809d00720c4c001801324fe4cdc1868031006e4e5c02283e50dc6106caac8264808b02d406181970006103402184d302220f5a01bc2ff048e004c01b83e50dc609943d3808c806f02742069253008e026c65e81cc8063009c03b87cd05fe001c2228365142e03342ff401f8072004c1898003061a009c126821700a6010cab984c92675001600286f101010036aa280a2800b007400680f9003e001420b800d06260192002c04b001a01c4022805f003e091c0258231075a004c038830d00060bfc062809d001a001422580490dc603bc0e683bb006e4b7c018404980ee009c06c954910a6210c428925500060274118800d214a07341dd92df00c601245e840658c6200e2025c417003f003400f80f88077138c052401f803e0c4c00f800d0076011622982d28077007c002804b008a09340098219032e097412d8217061a1044041823100be0eb417f844b00621c5c05481930112376c29d817500fa1ebc03290d70df100c692a802700ee1f34001835f000a036401e885310a2210c0248fa31f42010c01d80308097017c1c1801f049a020c002801300de097410c804b0e2e02a44c395df00fa1c0a025c00300ee0e140cb80270706005c17f800500961ab463d810301b20dac77e839d10ae0f5c45b94950145012e00682d280932d1c1af800310d63f2c024804b038a4fac1c08b9102ba2ae202fc00d01f201ac0368231048e0bfc03b8313061a008c013801303d6231442b880300be270c077406d80d600e420b806c80d701ac040c00d01f101ae126806b0026085c05d9578803f007c038c03900db0034318401f802e007c01c824d001a004c4f9821b07fe1694162406b80460c4c011824d0026085c12e821b0072002c162808718e225f200fc099002627cc00f405f80ee009c0f58bcd0332052a008c6c70c6e004201dc5ef0eda07a200fc039001a394c82f801f076a00ec063846680770034161892a803f003400282c305563d62006c01f00761a7c0068e7700324e3201dc06b003f007c20b800c803f0074002801300761bc4165824d042e02a400f8053800e494a00fc01300761bc41268217061a50d400282cb01520c4c00f925316c24a0400183d70085007e1898005059602a4186801304ba096c37888092aae068c00f852f0f1500ee006800505aa1a7c2d2803b000e09c40aa403b801a0b542d28013000a000412689f300de085c0aa898506ce12e4929800b0086000a006c03b001a1674035403b818e0a8c006859d0026001402986f102b2178c1868313027e207c013801d11b632cc93f933700be085c9e7824d19d21e943d3805b24d60acc30d84b503a600ea02fd43523ea4cea029c00d0b3a0b52012c00124a20bd4929400d818e0074012800d000a014c38b805f03be) (q (ReplayFast.packedGroup 4 0x478c0998c7b266e49fc2298e71093200548f1801f006a0f5a014c029009e000a014c0031966000c2298017000a00b45af802705fe00bc99b927f01ee01dc01d81bd03a600f442b88b70052007c59e83871a921e2c2869304805302b4014403b8566007c529400380062d7c004803a80072d7c001405582e202e201cc0a10071014e0308038809f01a401c404d8546025a025c093007100d6151815e802b0a8c00a4013806a004a002c0050915012600980b70071011e68e8012808b2804009404385463312020c005217100de0028d98801f003c01c4033800a520a018c00527c900be1868038804b1b3401c4011800a430a001c0050062004c004801107be00bc00680391416009c5d192b901f203b43168045272e255c001805b035e152c867933a800700441ef80092572004c0178ba3001a01149cb803909be12e42ed89f300de000c012804280630f44008c033001214ac0178013001a00e4734803101aa010412380450d4a00140188607005e003401c80090a56004c02280330082091c07c80d500ea0f242039457002211d40488036808b003401c802724a64d947d8834b1d690106002800d007203e42ed89f30432140c0458117006f28fc78a403387aa00c60048154805f00bc0028009217100be20b80050012430c009811302ca) (ReplayFast.packedGroup 3 0xc076800f0032000406b80831cae00e49294001800a03b407c869f001e009400d80090002000c126801507b2014401f8044802b00540048001049a105c00784dd0006011c00280ed004e00642ce8ba30066345200ac005001e002400080031cd2055429b83d900a2007c058400f8006008c00280ed0b3a0024013804b002217545ea80590972243c295818300ad00260028003000e572401380ed0b3a014c011804917b600441a58056800b1bc400480031cf21674251800b027e0014007400380060f8400a80030a4603b200ac00307c2000c09f800308a600540ea87350052001600b800500550056014800307ba))) (q (ReplayFast.packedGroup 2 0x494a007c009000a0552006c047001e005c2ce800c801f004c0194009800e000c000804d000a0f640288e570021001e00180092b92001c0118b2b000100260018e790002001400784b90011004602a80ec801f008c0018e79000200142958043004e00441a18056801b0b040204009801a01640084001800a) (q (ReplayFast.packedGroup 1 0x1c00280031746002c9314001800e001400180010fb2074c270813b024601cc01b8021006100060038001000a000c0048ba30016003c26e800d01ae) (ReplayFast.packedGroup 0 0xe80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34657 : (runProg 6 (evenMask 217) (s34657,get4 s34657 0) p34657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h34 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z6934,(R u1 Z3 1)⟩,⟨(R Z964 u84 84),Z4490,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5305 u20 20) u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2731 113),(R Z6182 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3697,(R Z7144 u74 74),(R u1 Z195 1)⟩,⟨Z1256,(R (R Z4783 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2142,Z5529,Z2142,Z2142⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6418,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z406,Z3866,Z7337,Z406⟩,⟨Z1395,Z5128,Z1395,Z1395⟩,⟨Z2341,Z5763,Z2341,Z2341⟩,⟨Z3081,Z6620,Z3081,Z3081⟩⟩,⟨⟨Z689,(R (R Z4236 u20 20) u84 84),Z7681,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5227 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6023,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3220,(R Z6783 u34 34),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R Z6996 u34 34),(R u65 Z26 65)⟩,⟨Z1063,Z4576,Z1063,Z1063⟩,⟨(R u102 Z1968 102),(R Z5333 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,(R Z6216 u82 82),Z2781,Z2781⟩⟩,⟨⟨Z258,Z3735,(R Z7193 u82 82),Z258⟩,⟨Z1287,(R Z4884 u106 106),Z1287,Z1287⟩,⟨Z2217,(R Z5568 u106 106),Z2217,Z2217⟩,⟨(R u113 Z2952 113),(R Z6536 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3996,(R Z7451 u34 34),(R Z481 u12 12)⟩,⟨Z1493,(R Z5150 u106 106),Z1493,Z1493⟩,⟨Z2367,Z5823,Z2367,Z2367⟩,⟨Z3107,Z6676,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z741 15),Z4274,(R Z7756 u34 34),(R u15 Z741 15)⟩,⟨Z1808,(R (R Z5244 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2572 113),Z6070,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3251 127),(R Z6845 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R (R Z7041 u74 74) u82 82),(R u65 Z65 65)⟩,⟨(R u30 Z1094 30),Z4676,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5371 u96 96),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2808 63),Z6248,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3771,(R Z7234 u82 82),(R u102 Z291 102)⟩,⟨Z1304,(R (R Z5065 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2247,(R Z5659 u96 96),Z2247,Z2247⟩,⟨Z2991,(R Z6559 u34 34),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z599 76),Z4144,Z7600,(R u76 Z599 76)⟩,⟨(R u30 Z1511 30),Z5181,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5856,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3123,Z6706,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z761 15),Z4348,Z7789,(R u15 Z761 15)⟩,⟨Z1847,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2636 113),Z6099,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3267 63),Z6878,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z7106 u74 74),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),Z4756,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,Z5418,Z2102,Z2102⟩,⟨Z2855,Z6298,Z2855,Z2855⟩⟩,⟨⟨Z349,Z3829,(R Z7268 u82 82),Z349⟩,⟨Z1356,Z5087,Z1356,Z1356⟩,⟨(R u76 Z2287 76),(R Z5713 u96 96),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3025 63),Z6590,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4194 u20 20) u84 84),(R Z7647 u34 34),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5203 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z5968,Z2503,Z2503⟩,⟨(R u127 Z3165 127),(R Z6744 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4420,Z7843,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1863 104),(R (R Z5288 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2694,(R Z6140 u74 74),Z2694,Z2694⟩,⟨Z3320,(R Z6900 u74 74),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z6944,(R u1 Z8 1)⟩,⟨Z969,Z4498,Z969,Z969⟩,⟨(R u102 Z1955 102),(R (R Z5310 u20 20) u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),(R (R Z6195 u34 34) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3707,(R Z7163 u74 74),(R u1 Z211 1)⟩,⟨Z1262,Z4814,Z1262,Z1262⟩,⟨Z2149,(R Z5536 u96 96),Z2149,Z2149⟩,⟨Z2912,Z6436,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R Z7357 u34 34),(R u1 Z415 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5135,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2345,(R Z5770 u106 106),Z2345,Z2345⟩,⟨Z3091,Z6627,Z3091,Z3091⟩⟩,⟨⟨Z712,(R (R Z4248 u20 20) u84 84),Z7685,Z712⟩,⟨(R Z1762 u106 106),(R (R Z5231 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2538 113),(R Z6034 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3227 u94 94),Z6815,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R Z7000 u34 34),(R u65 Z30 65)⟩,⟨Z1071,(R Z4624 u106 106),Z1071,Z1071⟩,⟨Z1989,(R Z5341 u96 96),Z1989,Z1989⟩,⟨(R u102 Z2789 102),(R Z6222 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3747,(R Z7200 u82 82),(R Z271 u38 38)⟩,⟨Z1292,Z4890,Z1292,Z1292⟩,⟨Z2224,Z5576,Z2224,Z2224⟩,⟨(R u113 Z2958 113),(R Z6546 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4020,Z7484,Z512⟩,⟨(R Z1497 u94 94),Z5155,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2376 102),(R Z5838 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3111,Z6688,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z745 79),Z4290,(R Z7760 u34 34),(R u79 Z745 79)⟩,⟨Z1815,(R (R Z5248 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2594,Z6082,Z2594,Z2594⟩,⟨(R u127 Z3255 127),Z6852,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3583,(R (R Z7048 u74 74) u82 82),(R u1 Z89 1)⟩,⟨(R u88 Z1106 88),Z4692,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 Z2064 104),Z5378,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2820 63),Z6260,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z300,Z3794,(R (R Z7248 u34 34) u82 82),Z300⟩,⟨Z1308,(R (R Z5069 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2254,Z5668,Z2254,Z2254⟩,⟨Z3002,(R Z6564 u34 34),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z609 76),(R Z4163 u106 106),Z7611,(R u76 Z609 76)⟩,⟨(R u30 Z1515 30),Z5189,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5869,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3136 63),(R Z6713 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4368,Z7793,(R u15 Z768 15)⟩,⟨(R u104 Z1851 104),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2658,(R Z6106 u74 74),Z2658,Z2658⟩,⟨(R u63 Z3271 63),Z6882,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z148,Z3654,(R Z7114 u74 74),Z148⟩,⟨(R u88 Z1212 88),(R (R Z4768 u20 20) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2108,(R Z5510 u96 96),Z2108,Z2108⟩,⟨(R Z2880 u40 40),Z6316,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3843,(R Z7283 u82 82),(R Z375 u40 40)⟩,⟨Z1370,Z5102,Z1370,Z1370⟩,⟨Z2303,(R (R Z5732 u96 96) u106 106),Z2303,Z2303⟩,⟨(R u127 Z3049 127),Z6596,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4200 u20 20) u84 84),(R Z7651 u34 34),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5207 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z5991 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3182,(R Z6749 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z887 u20 20),Z4440,Z7847,(R Z887 u20 20)⟩,⟨Z1885,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1885,Z1885⟩,⟨(R Z2698 u84 84),(R Z6154 u74 74),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3325,(R Z6905 u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z6972 u34 34),(R u1 Z18 1)⟩,⟨Z1045,(R (R Z4525 u96 96) u106 106),Z1045,Z1045⟩,⟨(R u102 Z1960 102),Z5314,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2753,(R Z6200 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R Z7169 u74 74),(R u65 Z226 65)⟩,⟨Z1268,(R (R Z4852 u96 96) u106 106),Z1268,Z1268⟩,⟨Z2159,(R Z5541 u96 96),Z2159,Z2159⟩,⟨(R u49 Z2927 49),(R Z6455 u34 34),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R Z7424 u34 34),(R u65 Z447 65)⟩,⟨(R u76 Z1430 76),(R (R Z5141 u96 96) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2351,Z5779,Z2351,Z2351⟩,⟨Z3095,Z6660,Z3095,Z3095⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4252 u20 20) u84 84),(R Z7737 u34 34),(R Z721 u94 94)⟩,⟨Z1786,(R (R Z5235 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u49 Z2543 49),Z6042,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3233 63),Z6824,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7027,Z35⟩,⟨Z1076,Z4640,Z1076,Z1076⟩,⟨(R u104 Z2004 104),Z5358,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2794,(R Z6227 u82 82),Z2794,Z2794⟩⟩,⟨⟨Z281,Z3759,(R Z7222 u82 82),Z281⟩,⟨Z1296,Z4900,Z1296,Z1296⟩,⟨Z2237,(R Z5605 u96 96),Z2237,Z2237⟩,⟨Z2977,(R Z6550 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4036,Z7573,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 Z1503 30),Z5170,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u102 Z2383 102),(R Z5843 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3115,Z6696,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z749 79),Z4298,(R Z7765 u34 34),(R u79 Z749 79)⟩,⟨Z1827,(R (R Z5253 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2621 113),Z6087,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3259 127),Z6861,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R (R Z7052 u74 74) u82 82),(R u1 Z104 1)⟩,⟨Z1141,Z4712,Z1141,Z1141⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5399 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2837 127),Z6274,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3811,(R (R Z7254 u34 34) u82 82),(R u79 Z328 79)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5074,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R Z2265 u12 12),(R Z5689 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3012 u106 106),Z6570,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4176,Z7626,(R u76 (R Z613 u74 74) 76)⟩,⟨(R u30 Z1519 30),(R (R Z5194 u20 20) u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2475 u40 40),(R Z5915 u34 34),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3140 63),Z6722,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4392,Z7813,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z1855 104),(R (R Z5271 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2669 u20 20),(R Z6124 u74 74),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3291 127),(R Z6889 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3665,(R (R Z7128 u34 34) u74 74),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R (R Z4773 u20 20) u84 84) u96 96),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R Z2130 u106 106),Z5520,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6336,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3854,(R Z7287 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R Z5108 u106 106),Z1381,Z1381⟩,⟨Z2319,(R Z5741 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z6610,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4209 u20 20) u84 84) u96 96),Z7662,(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),Z5998,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3194,(R Z6755 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z934,Z4456,Z934,Z934⟩,⟨(R Z1893 u38 38),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6160 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3357,(R Z6911 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z6979,(R u65 Z22 65)⟩,⟨Z1052,Z4560,Z1052,Z1052⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5328,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2776 u38 38),(R Z6211 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3725,(R Z7176 u82 82),(R u65 Z239 65)⟩,⟨Z1282,Z4864,Z1282,Z1282⟩,⟨Z2203,Z5550,Z2203,Z2203⟩,⟨(R u113 Z2940 113),Z6477,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3970,(R Z7445 u34 34),(R Z455 u74 74)⟩,⟨(R u30 Z1452 30),(R Z5145 u96 96),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2358,(R Z5818 u106 106),Z2358,Z2358⟩,⟨Z3100,Z6667,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z728 15),Z4266,(R Z7743 u34 34),(R u15 Z728 15)⟩,⟨Z1791,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1791,Z1791⟩,⟨(R u49 Z2550 49),(R Z6064 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3247 63),(R Z6839 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,Z7034,(R u1 Z40 1)⟩,⟨(R u30 Z1084 30),(R Z4660 u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u104 Z2010 104),(R (R Z5366 u96 96) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2798 102),Z6234,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z287,Z3763,(R (R Z7228 u34 34) u82 82),Z287⟩,⟨(R u30 Z1300 30),(R (R Z5060 u20 20) u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2242,Z5652,Z2242,Z2242⟩,⟨Z2984,(R Z6554 u34 34),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4123 u20 20) u84 84),(R Z7591 u34 34),(R u79 Z551 79)⟩,⟨(R u30 Z1507 30),(R Z5175 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2390,(R Z5849 u106 106),Z2390,Z2390⟩,⟨Z3119,Z6702,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z753 79),Z4324,Z7782,(R u79 Z753 79)⟩,⟨(R (R Z1840 u34 34) u40 40),(R (R Z5257 u20 20) u84 84),(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨(R u113 Z2632 113),Z6092,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3263 127),Z6873,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R Z7097 u34 34) u74 74),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),Z4728,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2081 104),Z5406,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2847 127),Z6282,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R Z7261 u82 82),(R u79 Z341 79)⟩,⟨Z1343,(R Z5081 u106 106),Z1343,Z1343⟩,⟨Z2276,Z5706,Z2276,Z2276⟩,⟨(R Z3016 u106 106),Z6583,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (R Z4189 u20 20) u84 84),Z7632,(R u76 (R Z617 u74 74) 76)⟩,⟨(R u30 Z1525 30),(R (R Z5198 u20 20) u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2479 u40 40),(R Z5959 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3154 127),(R Z6735 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4400,Z7836,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1859,(R (R Z5275 u20 20) u84 84),Z1859,Z1859⟩,⟨Z2681,(R Z6135 u74 74),Z2681,Z2681⟩,⟨(R u127 Z3296 127),(R Z6896 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3680,(R (R Z7134 u34 34) u74 74),(R u76 Z182 76)⟩,⟨Z1236,(R (R Z4779 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2135,(R Z5525 u106 106),Z2135,Z2135⟩,⟨(R u88 Z2892 88),(R Z6410 u34 34),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3861,(R Z7291 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1390,Z5112,Z1390,Z1390⟩,⟨Z2331,(R Z5751 u96 96),Z2331,Z2331⟩,⟨Z3068,Z6615,Z3068,Z3068⟩⟩,⟨⟨Z682,(R (R Z4216 u20 20) u84 84),Z7676,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5222 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3208,(R Z6761 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z960,Z4476,Z960,Z960⟩,⟨(R u102 Z1899 102),(R (R Z5301 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2717 49),(R Z6168 u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3376,(R Z6915 u82 82),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R Z6936 u34 34),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),Z4492,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5307 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2733 113),(R Z6184 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3701,(R Z7151 u74 74),(R u1 Z199 1)⟩,⟨Z1257,Z4785,Z1257,Z1257⟩,⟨Z2143,Z5531,Z2143,Z2143⟩,⟨(R u88 Z2903 88),Z6428,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7339,(R u1 Z408 1)⟩,⟨Z1398,(R Z5131 u106 106),Z1398,Z1398⟩,⟨Z2342,Z5764,Z2342,Z2342⟩,⟨Z3085,Z6622,Z3085,Z3085⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4240 u20 20) u84 84),Z7682,(R u30 Z690 30)⟩,⟨(R u102 Z1750 102),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2535 113),(R Z6030 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3224,Z6791,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R Z6997 u34 34),(R u65 Z27 65)⟩,⟨Z1064,Z4580,Z1064,Z1064⟩,⟨(R u102 Z1970 102),Z5336,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2783,(R Z6218 u82 82),Z2783,Z2783⟩⟩,⟨⟨Z261,Z3739,(R Z7194 u82 82),Z261⟩,⟨Z1288,(R Z4885 u106 106),Z1288,Z1288⟩,⟨Z2218,(R Z5569 u106 106),Z2218,Z2218⟩,⟨(R u113 Z2953 113),(R Z6538 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4000,Z7459,(R Z483 u12 12)⟩,⟨(R Z1494 u94 94),Z5151,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2369 u38 38),Z5824,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3108,Z6680,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z742 79),Z4276,(R Z7757 u34 34),(R u79 Z742 79)⟩,⟨Z1812,(R (R Z5245 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2573 113),Z6071,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3252 127),(R Z6846 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R (R Z7043 u34 34) u74 74) u82 82),(R u65 Z68 65)⟩,⟨Z1095,Z4680,Z1095,Z1095⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5372 u96 96),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2811 63),(R Z6254 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3773,(R Z7235 u82 82),(R u102 Z292 102)⟩,⟨(R u30 Z1305 30),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,(R Z5660 u96 96),Z2248,Z2248⟩,⟨Z2992,(R Z6560 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z600 76),Z4152,Z7602,(R u76 Z600 76)⟩,⟨(R u30 Z1512 30),Z5183,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5858,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3124,Z6708,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z762 15),Z4352,Z7790,(R u15 Z762 15)⟩,⟨Z1848,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1848,Z1848⟩,⟨Z2645,(R (R Z6102 u74 74) u82 82),Z2645,Z2645⟩,⟨(R u63 Z3268 63),Z6879,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R (R Z7108 u34 34) u74 74),(R u65 Z130 65)⟩,⟨Z1168,(R Z4757 u96 96),Z1168,Z1168⟩,⟨Z2104,Z5471,Z2104,Z2104⟩,⟨Z2859,(R Z6310 u34 34),Z2859,Z2859⟩⟩,⟨⟨Z353,Z3830,(R Z7278 u82 82),Z353⟩,⟨Z1364,Z5088,Z1364,Z1364⟩,⟨(R u76 Z2288 76),(R Z5715 u96 96),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3031 63),Z6592,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4196 u20 20) u84 84),(R Z7648 u34 34),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5204 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z5970,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),(R Z6745 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4422,Z7844,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1864,(R (R Z5289 u20 20) u84 84),Z1864,Z1864⟩,⟨(R Z2695 u84 84),(R Z6148 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3321,(R Z6901 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z6959,(R u1 Z9 1)⟩,⟨Z1023,Z4500,Z1023,Z1023⟩,⟨(R u102 Z1956 102),(R (R Z5311 u20 20) u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),(R (R Z6196 u34 34) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3708,(R Z7166 u74 74),(R u1 Z213 1)⟩,⟨Z1264,(R Z4819 u106 106),Z1264,Z1264⟩,⟨Z2152,(R Z5537 u96 96),Z2152,Z2152⟩,⟨(R u49 Z2914 49),Z6438,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,(R Z7361 u34 34),(R u1 Z424 1)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5136,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2347,(R Z5772 u106 106),Z2347,Z2347⟩,⟨Z3092,Z6654,Z3092,Z3092⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4249 u20 20) u84 84),Z7686,(R (R Z718 u74 74) u94 94)⟩,⟨Z1765,(R (R Z5232 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2540 113),(R Z6035 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3228 u94 94),Z6817,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7005,(R u65 Z31 65)⟩,⟨Z1072,Z4628,Z1072,Z1072⟩,⟨Z1990,(R Z5352 u96 96),Z1990,Z1990⟩,⟨Z2790,(R Z6223 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u38 38),Z3749,(R Z7215 u82 82),(R Z272 u38 38)⟩,⟨(R u30 Z1293 30),Z4894,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2229,Z5577,Z2229,Z2229⟩,⟨Z2961,(R Z6547 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),(R Z4024 u106 106),Z7486,(R u15 Z524 15)⟩,⟨Z1499,Z5156,Z1499,Z1499⟩,⟨Z2377,(R Z5839 u106 106),Z2377,Z2377⟩,⟨Z3112,Z6690,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z746 79),Z4292,(R Z7761 u34 34),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5250 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6083,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3256 127),Z6854,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R (R Z7049 u74 74) u82 82),(R u1 Z90 1)⟩,⟨(R u88 Z1118 88),Z4696,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5380,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z2823 63),Z6263,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R (R Z7251 u34 34) u82 82),(R u15 Z308 15)⟩,⟨Z1318,(R (R Z5070 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2256,Z5670,Z2256,Z2256⟩,⟨Z3004,(R Z6566 u34 34),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z610 76),(R Z4164 u106 106),Z7618,(R u76 Z610 76)⟩,⟨(R u30 Z1516 30),Z5191,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5870,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3137 63),(R Z6714 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4372,Z7795,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1852,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1852,Z1852⟩,⟨Z2661,(R Z6108 u74 74),Z2661,Z2661⟩,⟨(R u63 Z3272 63),Z6883,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3656,(R Z7115 u74 74),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z4770 u20 20) u84 84),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2122,(R Z5514 u106 106),Z2122,Z2122⟩,⟨(R (R Z2882 u24 24) u40 40),Z6318,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3847,(R Z7284 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,Z5103,Z1371,Z1371⟩,⟨Z2312,(R (R Z5734 u96 96) u106 106),Z2312,Z2312⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4204 u20 20) u84 84),Z7656,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5208 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z5992 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3185,(R Z6751 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R Z888 u20 20),(R Z4444 u106 106),Z7849,(R Z888 u20 20)⟩,⟨Z1886,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1886,Z1886⟩,⟨(R Z2699 u84 84),(R Z6155 u74 74),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3326,(R (R Z6907 u34 34) u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z6976,(R u65 Z19 65)⟩,⟨Z1046,(R (R Z4527 u96 96) u106 106),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5315,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2768,(R Z6202 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7171 u74 74),(R u65 Z232 65)⟩,⟨Z1273,(R Z4855 u96 96),Z1273,Z1273⟩,⟨(R Z2162 u34 34),(R Z5544 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u49 Z2929 49),(R Z6456 u34 34),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,Z7429,(R u65 Z449 65)⟩,⟨(R u76 Z1436 76),(R Z5142 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2352,Z5781,Z2352,Z2352⟩,⟨Z3096,Z6662,Z3096,Z3096⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4259,(R Z7738 u34 34),(R (R Z722 u74 74) u94 94)⟩,⟨Z1787,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1787,Z1787⟩,⟨(R u49 Z2545 49),Z6050,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3234 63),Z6825,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7029,(R u1 Z36 1)⟩,⟨(R u30 Z1081 30),Z4648,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u104 Z2006 104),Z5359,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2795 102),(R Z6230 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3760,(R Z7223 u82 82),(R u102 Z282 102)⟩,⟨Z1297,(R (R Z5057 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2238,(R Z5607 u96 96),Z2238,Z2238⟩,⟨Z2978,(R Z6551 u34 34),Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4048,Z7574,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1504 30),(R Z5172 u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2384,(R Z5845 u106 106),Z2384,Z2384⟩,⟨Z3116,Z6698,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z750 79),Z4300,(R Z7766 u34 34),(R u79 Z750 79)⟩,⟨Z1828,(R (R Z5254 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2622 113),Z6088,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3260 127),Z6862,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R Z7055 u74 74),(R u65 Z115 65)⟩,⟨Z1142,Z4716,Z1142,Z1142⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5401 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2840 127),Z6276,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R (R Z7255 u34 34) u82 82),(R u79 Z331 79)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5076,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R Z2267 u12 12),(R Z5691 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3013,Z6571,Z3013,Z3013⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4180,Z7627,(R u76 (R Z614 u74 74) 76)⟩,⟨(R u30 Z1520 30),(R (R Z5195 u20 20) u84 84),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2476 u40 40),Z5954,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3151 127),Z6727,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4393 u106 106),Z7816,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1856 104),(R (R Z5272 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2670 u20 20),(R (R Z6130 u34 34) u74 74),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨(R u127 Z3292 127),(R (R Z6891 u34 34) u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3666,(R (R Z7131 u34 34) u74 74),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4774 u20 20) u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2131 u106 106),(R Z5521 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2886,Z6338,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3858,(R Z7288 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1382,Z5109,Z1382,Z1382⟩,⟨Z2321,(R Z5747 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3061 127),Z6611,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7663,(R u79 Z660 79)⟩,⟨Z1659,(R (R Z5218 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2527 113),Z5999,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u30 Z3195 30),(R Z6756 u82 82),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z935,Z4460,Z935,Z935⟩,⟨(R Z1894 u38 38),(R (R (R Z5297 u20 20) u84 84) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6162 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3359,(R Z6912 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6980,(R u65 Z23 65)⟩,⟨Z1053,(R Z4564 u106 106),Z1053,Z1053⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5329 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2777 u38 38),(R Z6212 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z244,Z3729,(R Z7184 u82 82),Z244⟩,⟨Z1283,Z4866,Z1283,Z1283⟩,⟨Z2210,(R Z5559 u106 106),Z2210,Z2210⟩,⟨(R u113 Z2943 113),Z6478,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z466,Z3980,(R Z7448 u34 34),Z466⟩,⟨Z1490,(R Z5146 u96 96),Z1490,Z1490⟩,⟨Z2360,(R Z5819 u106 106),Z2360,Z2360⟩,⟨Z3101,Z6670,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z731 15),Z4267,(R Z7744 u34 34),(R u15 Z731 15)⟩,⟨Z1796,(R (R Z5241 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2568 113),Z6066,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3248 127),(R Z6842 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z7036,(R u1 Z41 1)⟩,⟨(R u30 Z1085 30),(R Z4664 u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2029,(R Z5367 u96 96),Z2029,Z2029⟩,⟨(R u102 Z2799 102),Z6242,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3764,(R Z7230 u82 82),(R u102 Z288 102)⟩,⟨(R u30 Z1301 30),(R (R Z5061 u20 20) u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2243,(R Z5653 u96 96),Z2243,Z2243⟩,⟨Z2988,(R Z6555 u34 34),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4124 u20 20) u84 84),(R Z7592 u34 34),(R u79 Z555 79)⟩,⟨(R u30 Z1508 30),(R Z5176 u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u102 Z2394 102),(R Z5852 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3120,Z6703,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z757 79),Z4332,Z7783,(R u79 Z757 79)⟩,⟨(R Z1843 u40 40),(R (R (R Z5258 u20 20) u84 84) u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2633 113),Z6094,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3264,Z6874,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7098 u74 74),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),Z4732,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,Z5412,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6286,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R Z7262 u82 82),(R u79 Z343 79)⟩,⟨Z1349,Z5083,Z1349,Z1349⟩,⟨(R u76 Z2277 76),Z5707,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3017 u106 106),Z6584,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z618,(R (R Z4190 u20 20) u84 84),(R Z7643 u34 34),Z618⟩,⟨(R u30 Z1526 30),(R (R Z5200 u20 20) u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u104 Z2491 104),(R Z5962 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3162 127),(R (R Z6738 u34 34) u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4404,Z7837,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1860,(R (R Z5276 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2684,(R Z6136 u74 74),Z2684,Z2684⟩,⟨(R Z3316 u96 96),(R Z6897 u74 74),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3683,(R (R Z7135 u34 34) u74 74),(R u76 Z185 76)⟩,⟨Z1247,(R (R Z4780 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2137,Z5526,Z2137,Z2137⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6411 u34 34),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z396 88),Z3862,(R Z7292 u82 82),(R u88 Z396 88)⟩,⟨Z1392,Z5114,Z1392,Z1392⟩,⟨Z2338,(R Z5752 u96 96),Z2338,Z2338⟩,⟨Z3071,Z6616,Z3071,Z3071⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4224 u20 20) u84 84),Z7678,(R u30 Z683 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5223 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6016,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3209,(R Z6762 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z961,Z4482,Z961,Z961⟩,⟨(R u102 Z1901 102),(R (R Z5302 u20 20) u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2718 49),(R Z6170 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3378,(R Z6916 u82 82),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z6937,(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z4494,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5308 u20 20) u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6188 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7158 u74 74),(R u1 Z200 1)⟩,⟨Z1259,(R Z4788 u96 96),Z1259,Z1259⟩,⟨Z2146,(R Z5532 u96 96),Z2146,Z2146⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6430,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,(R Z7353 u34 34),(R u1 Z411 1)⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨Z2343,Z5766,Z2343,Z2343⟩,⟨Z3086,Z6623,Z3086,Z3086⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4242 u20 20) u84 84),Z7683,(R u30 Z691 30)⟩,⟨(R u102 Z1751 102),(R (R Z5229 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2536 113),(R Z6031 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3225 u94 94),Z6809,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R Z6998 u34 34),(R u65 Z28 65)⟩,⟨Z1069,Z4584,Z1069,Z1069⟩,⟨(R u102 Z1975 102),Z5339,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2787 102),(R Z6219 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z268,Z3742,(R Z7197 u82 82),Z268⟩,⟨(R u30 Z1289 30),(R Z4887 u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2219,(R Z5571 u106 106),Z2219,Z2219⟩,⟨(R u113 Z2955 113),(R Z6539 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z484,Z4004,Z7479,Z484⟩,⟨(R Z1495 u94 94),Z5152,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2370 u38 38),Z5827,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3109,Z6682,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z743 79),Z4282,(R Z7758 u34 34),(R u79 Z743 79)⟩,⟨Z1813,(R (R Z5246 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2575 113),Z6078,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3253 127),(R Z6847 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3578,(R (R Z7044 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u30 Z1096 30),Z4684,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u104 Z2061 104),(R Z5375 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2814 63),(R Z6255 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3774,(R Z7236 u82 82),(R u102 Z293 102)⟩,⟨(R u30 Z1306 30),(R (R Z5067 u20 20) u84 84),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2250,(R Z5661 u96 96),Z2250,Z2250⟩,⟨Z2995,(R Z6562 u34 34),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z601 76),Z4160,Z7604,(R u76 Z601 76)⟩,⟨(R u30 Z1513 30),Z5186,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5864,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3127 63),Z6710,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4356,Z7791,(R u15 Z766 15)⟩,⟨(R u104 Z1849 104),(R (R (R Z5264 u20 20) u84 84) u96 96),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2647,(R (R Z6103 u74 74) u82 82),Z2647,Z2647⟩,⟨(R u63 Z3269 63),Z6880,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R Z7110 u74 74),Z139⟩,⟨Z1181,(R Z4761 u106 106),Z1181,Z1181⟩,⟨Z2105,Z5482,Z2105,Z2105⟩,⟨Z2860,(R Z6311 u34 34),Z2860,Z2860⟩⟩,⟨⟨Z364,Z3831,(R Z7279 u82 82),Z364⟩,⟨Z1366,Z5092,Z1366,Z1366⟩,⟨(R Z2289 u106 106),(R Z5716 u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3037 63),Z6594,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4197 u20 20) u84 84),(R Z7649 u34 34),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5205 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z5978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3175,(R Z6746 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z885 u20 20),Z4424,Z7845,(R Z885 u20 20)⟩,⟨Z1868,(R (R Z5290 u20 20) u84 84),Z1868,Z1868⟩,⟨(R Z2696 u84 84),(R Z6150 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3323,(R Z6902 u82 82),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,Z6966,(R u1 Z12 1)⟩,⟨Z1025,Z4504,Z1025,Z1025⟩,⟨(R u102 Z1957 102),(R (R Z5312 u20 20) u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2745 113),(R Z6198 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7167 u74 74),(R u65 Z221 65)⟩,⟨Z1265,Z4834,Z1265,Z1265⟩,⟨Z2155,(R Z5538 u96 96),Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6442,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,Z7390,(R u1 Z426 1)⟩,⟨(R u76 Z1423 76),Z5137,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2348,(R Z5773 u106 106),Z2348,Z2348⟩,⟨Z3093,Z6656,Z3093,Z3093⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4250 u20 20) u84 84),Z7687,(R Z719 u74 74)⟩,⟨Z1770,(R (R Z5233 u20 20) u84 84),Z1770,Z1770⟩,⟨Z2541,Z6038,Z2541,Z2541⟩,⟨(R Z3229 u94 94),(R Z6819 u34 34),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7007,(R u65 Z32 65)⟩,⟨Z1074,Z4632,Z1074,Z1074⟩,⟨(R Z2001 u40 40),Z5353,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2792,(R Z6224 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z273 u38 38),Z3756,(R (R Z7217 u34 34) u82 82),(R Z273 u38 38)⟩,⟨(R u30 Z1294 30),Z4897,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2230,Z5580,Z2230,Z2230⟩,⟨Z2965,(R Z6548 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R Z7568 u34 34),(R u15 Z531 15)⟩,⟨(R u30 Z1501 30),(R Z5165 u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2378,(R Z5841 u106 106),Z2378,Z2378⟩,⟨Z3113,Z6692,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z747 79),Z4294,(R Z7762 u34 34),(R u79 Z747 79)⟩,⟨Z1818,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2598 49),Z6084,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3257 127),Z6855,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R (R Z7050 u74 74) u82 82),(R u1 Z91 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4700,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5381,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z2826 63),Z6270,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3800,(R (R Z7252 u34 34) u82 82),(R u15 Z309 15)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5071 u20 20) u84 84),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2259,Z5671,Z2259,Z2259⟩,⟨Z3006,(R Z6567 u34 34),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z611 76),Z4168,Z7623,(R u76 Z611 76)⟩,⟨(R u30 Z1517 30),Z5192,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5871,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3138 63),Z6716,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4376,Z7796,(R u79 Z786 79)⟩,⟨Z1853,(R (R Z5269 u20 20) u84 84),Z1853,Z1853⟩,⟨Z2664,(R Z6112 u74 74),Z2664,Z2664⟩,⟨(R u63 Z3273 63),(R (R Z6884 u74 74) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3661,(R Z7116 u74 74),(R Z164 u20 20)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z4771 u20 20) u84 84),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2125,Z5515,Z2125,Z2125⟩,⟨(R (R Z2883 u24 24) u40 40),Z6319,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3848,(R Z7285 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,(R Z5104 u96 96),Z1375,Z1375⟩,⟨Z2317,(R (R Z5736 u96 96) u106 106),Z2317,Z2317⟩,⟨(R u127 Z3051 127),Z6606,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4206 u20 20) u84 84),Z7658,(R u79 Z657 79)⟩,⟨(R u30 Z1618 30),(R (R (R Z5211 u20 20) u84 84) u96 96),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2524 49),Z5995,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u30 Z3186 30),(R Z6752 u82 82),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨Z889,Z4448,Z7850,Z889⟩,⟨Z1887,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1887,Z1887⟩,⟨Z2700,(R Z6156 u74 74),Z2700,Z2700⟩,⟨Z3351,(R Z6908 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z6977,(R u65 Z20 65)⟩,⟨Z1048,(R Z4536 u96 96),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5316 u96 96),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2774 u38 38),(R Z6203 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,(R Z7172 u74 74),(R u65 Z237 65)⟩,⟨Z1274,(R Z4861 u106 106),Z1274,Z1274⟩,⟨Z2189,Z5545,Z2189,Z2189⟩,⟨(R u49 Z2930 49),Z6460,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3946 u106 106),Z7432,(R u65 Z450 65)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5143 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2354,Z5782,Z2354,Z2354⟩,⟨Z3097,Z6664,Z3097,Z3097⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4260,(R Z7739 u34 34),(R (R Z723 u74 74) u94 94)⟩,⟨Z1788,(R (R Z5237 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2546 49),(R Z6062 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),Z6827,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z7031,(R u1 Z37 1)⟩,⟨Z1082,(R Z4652 u106 106),Z1082,Z1082⟩,⟨(R u104 Z2007 104),Z5362,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u102 Z2796 102),(R Z6231 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3761,(R Z7224 u82 82),(R u102 Z283 102)⟩,⟨Z1298,(R (R Z5058 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2240,Z5639,Z2240,Z2240⟩,⟨Z2979,(R Z6552 u34 34),Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4121 u20 20) u84 84),Z7576,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1505 30),(R Z5173 u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u102 Z2388 102),(R Z5846 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3117,Z6699,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z751 79),Z4312,(R Z7767 u34 34),(R u79 Z751 79)⟩,⟨Z1838,(R (R Z5255 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2623 113),Z6090,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3261 127),Z6870,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7056 u74 74),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),Z4720,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5402 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2841 127),Z6278,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R (R Z7256 u34 34) u82 82),(R u79 Z334 79)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5077 u96 96),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2274,(R Z5692 u106 106),Z2274,Z2274⟩,⟨(R Z3014 u106 106),Z6572,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4184,Z7629,(R u76 (R Z615 u74 74) 76)⟩,⟨(R u30 Z1521 30),(R (R Z5196 u20 20) u84 84),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2477,Z5955,Z2477,Z2477⟩,⟨(R u127 Z3152 127),Z6729,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4395 u106 106),Z7817,(R u79 Z793 79)⟩,⟨(R u104 Z1857 104),(R (R Z5273 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2671 u20 20),(R (R Z6131 u34 34) u74 74),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨(R u127 Z3293 127),(R Z6892 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3668,(R (R Z7132 u34 34) u74 74),(R u76 Z176 76)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R Z2133 u106 106),Z5522,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2889 88),Z6342,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3859,(R Z7289 u82 82),(R u88 Z391 88)⟩,⟨Z1388,Z5110,Z1388,Z1388⟩,⟨Z2327,(R Z5749 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3062 127),Z6612,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,(R (R (R Z4211 u20 20) u84 84) u96 96),Z7665,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6011,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u30 Z3197 30),(R Z6759 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R Z940 u20 20),Z4468,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5299 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6163 u74 74),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3372,(R Z6913 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z6992 u34 34),(R u65 Z24 65)⟩,⟨Z1057,Z4568,Z1057,Z1057⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5330,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2778 u38 38),(R Z6214 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,Z3730,(R Z7190 u82 82),Z247⟩,⟨Z1285,Z4877,Z1285,Z1285⟩,⟨Z2212,(R Z5566 u106 106),Z2212,Z2212⟩,⟨(R u113 Z2946 113),(R Z6534 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z478,(R (R Z3984 u20 20) u84 84),(R Z7449 u34 34),Z478⟩,⟨Z1491,(R Z5147 u96 96),Z1491,Z1491⟩,⟨Z2361,(R Z5821 u106 106),Z2361,Z2361⟩,⟨Z3105,Z6672,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z732 15),Z4268,(R Z7754 u34 34),(R u15 Z732 15)⟩,⟨Z1799,(R (R Z5242 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2569 113),Z6067,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3249 127),(R Z6843 u34 34),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R (R Z7037 u74 74) u82 82),(R u1 Z43 1)⟩,⟨Z1086,(R Z4668 u106 106),Z1086,Z1086⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5368 u96 96),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2801,Z6244,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z289 102),Z3765,(R Z7232 u82 82),(R u102 Z289 102)⟩,⟨Z1302,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1302,Z1302⟩,⟨Z2244,(R (R Z5656 u96 96) u106 106),Z2244,Z2244⟩,⟨Z2989,(R Z6556 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z556 79),Z4136,(R Z7593 u34 34),(R u79 Z556 79)⟩,⟨(R u30 Z1509 30),(R Z5177 u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2397 u106 106),Z5853,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3121,Z6704,Z3121,Z3121⟩⟩,⟨⟨Z758,Z4340,Z7784,Z758⟩,⟨(R u104 Z1845 104),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2634 113),Z6095,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3265 63),Z6876,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7102 u74 74),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R (R Z4751 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,Z5413,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6290,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,(R Z7263 u82 82),(R u79 Z344 79)⟩,⟨Z1350,Z5084,Z1350,Z1350⟩,⟨(R u76 Z2278 76),(R (R Z5710 u96 96) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3018,Z6586,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4191 u20 20) u84 84),(R Z7644 u34 34),(R u15 Z621 15)⟩,⟨Z1553,(R (R (R Z5201 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R u104 Z2497 104),(R Z5963 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3163 127),(R Z6739 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4408,Z7839,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1861 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2687,(R Z6138 u74 74),Z2687,Z2687⟩,⟨Z3317,(R Z6898 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3684,(R (R Z7136 u34 34) u74 74),(R Z190 u84 84)⟩,⟨Z1248,(R (R Z4781 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2139,Z5527,Z2139,Z2139⟩,⟨(R u88 Z2898 88),(R Z6412 u34 34),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3863,(R Z7333 u34 34),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,Z5115,Z1393,Z1393⟩,⟨Z2339,(R Z5761 u106 106),Z2339,Z2339⟩,⟨Z3079,Z6618,Z3079,Z3079⟩⟩,⟨⟨(R u30 Z685 30),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7679,(R u30 Z685 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5224 u20 20) u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z6018,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3214,(R Z6763 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z962,Z4484,Z962,Z962⟩,⟨(R u102 Z1906 102),(R (R Z5303 u20 20) u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2719 49),(R Z6172 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,Z6941,(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z4496,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5309 u20 20) u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2739 113),(R (R Z6194 u34 34) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,(R Z7159 u74 74),(R u1 Z201 1)⟩,⟨Z1260,Z4795,Z1260,Z1260⟩,⟨Z2148,(R (R Z5535 u96 96) u106 106),Z2148,Z2148⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6434,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R Z7356 u34 34),(R u1 Z414 1)⟩,⟨Z1407,Z5134,Z1407,Z1407⟩,⟨Z2344,(R Z5769 u106 106),Z2344,Z2344⟩,⟨Z3087,Z6626,Z3087,Z3087⟩⟩,⟨⟨Z706,(R (R Z4244 u20 20) u84 84),Z7684,Z706⟩,⟨(R u102 Z1757 102),(R (R Z5230 u20 20) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2537 113),(R Z6032 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3226 u94 94),Z6813,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z6999 u34 34),(R u65 Z29 65)⟩,⟨Z1070,Z4588,Z1070,Z1070⟩,⟨Z1977,Z5340,Z1977,Z1977⟩,⟨Z2788,(R Z6220 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R Z270 u38 38),Z3746,(R Z7198 u82 82),(R Z270 u38 38)⟩,⟨Z1290,(R Z4888 u106 106),Z1290,Z1290⟩,⟨Z2223,Z5573,Z2223,Z2223⟩,⟨(R u113 Z2956 113),(R Z6540 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4012,Z7481,(R Z485 u12 12)⟩,⟨(R Z1496 u94 94),Z5153,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2372 u38 38),Z5828,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3110,Z6683,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z744 79),(R Z4288 u106 106),(R Z7759 u34 34),(R u79 Z744 79)⟩,⟨Z1814,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1814,Z1814⟩,⟨(R Z2593 u82 82),Z6080,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3254 127),Z6850,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R (R Z7047 u74 74) u82 82),Z88⟩,⟨(R u88 Z1105 88),Z4688,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 Z2063 104),Z5376,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z2815 63),(R Z6256 u34 34),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z294,Z3793,(R Z7237 u82 82),Z294⟩,⟨(R u30 Z1307 30),(R (R Z5068 u20 20) u84 84),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2253,(R Z5662 u96 96),Z2253,Z2253⟩,⟨Z2998,(R Z6563 u34 34),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z608 76),(R Z4161 u106 106),Z7607,(R u76 Z608 76)⟩,⟨(R u30 Z1514 30),Z5187,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5865,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3128 63),Z6711,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4360,Z7792,(R u15 Z767 15)⟩,⟨(R u104 Z1850 104),(R (R (R Z5265 u20 20) u84 84) u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2652,(R (R Z6104 u74 74) u82 82),Z2652,Z2652⟩,⟨(R u63 Z3270 63),Z6881,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R Z7113 u74 74),Z141⟩,⟨(R u88 Z1211 88),Z4764,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2107,Z5509,Z2107,Z2107⟩,⟨Z2870,(R Z6312 u34 34),Z2870,Z2870⟩⟩,⟨⟨(R Z374 u24 24),Z3832,(R Z7282 u82 82),(R Z374 u24 24)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2300,(R Z5726 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3045 127),Z6595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4199 u20 20) u84 84),(R Z7650 u34 34),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5206 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z5990 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3177,(R Z6747 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R Z886 u20 20),Z4432,Z7846,(R Z886 u20 20)⟩,⟨Z1871,(R (R Z5291 u20 20) u84 84),Z1871,Z1871⟩,⟨(R Z2697 u84 84),(R Z6152 u74 74),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3324,(R Z6904 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,Z6970,(R u1 Z15 1)⟩,⟨Z1044,Z4512,Z1044,Z1044⟩,⟨(R u102 Z1959 102),Z5313,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2750,(R Z6199 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R Z7168 u74 74),(R u65 Z225 65)⟩,⟨Z1267,(R Z4842 u106 106),Z1267,Z1267⟩,⟨(R Z2157 u34 34),(R Z5539 u96 96),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u49 Z2921 49),(R Z6454 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7418,(R u65 Z446 65)⟩,⟨Z1424,(R Z5138 u96 96),Z1424,Z1424⟩,⟨Z2349,Z5774,Z2349,Z2349⟩,⟨Z3094,Z6658,Z3094,Z3094⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4251 u20 20) u84 84),(R Z7736 u34 34),(R (R Z720 u74 74) u94 94)⟩,⟨Z1782,(R (R Z5234 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2542 49),Z6040,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3232 63),Z6821,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z7023,(R u65 Z34 65)⟩,⟨Z1075,Z4636,Z1075,Z1075⟩,⟨(R Z2002 u40 40),(R Z5356 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2793 102),(R Z6226 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z275,Z3758,(R Z7218 u82 82),Z275⟩,⟨(R u30 Z1295 30),Z4899,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2236,Z5583,Z2236,Z2236⟩,⟨Z2968,(R Z6549 u34 34),Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4032,Z7570,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1502 30),Z5168,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u102 Z2382 102),(R Z5842 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3114,Z6695,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z748 79),Z4296,(R Z7763 u34 34),(R u79 Z748 79)⟩,⟨Z1826,(R (R Z5252 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2610 49),Z6086,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3258 127),Z6859,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R (R Z7051 u74 74) u82 82),(R u1 Z92 1)⟩,⟨Z1129,Z4708,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5397 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z2834 127),Z6272,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,(R (R Z7253 u34 34) u82 82),(R u15 Z320 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5072 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2264 u12 12),(R Z5687 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3009,(R Z6568 u34 34),Z3009,Z3009⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4172,Z7624,(R u76 (R Z612 u74 74) 76)⟩,⟨(R u30 Z1518 30),(R (R Z5193 u20 20) u84 84),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2454,Z5872,Z2454,Z2454⟩,⟨(R u63 Z3139 63),(R Z6721 u34 34),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4384,Z7812,(R u79 Z788 79)⟩,⟨Z1854,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1854,Z1854⟩,⟨Z2668,(R Z6120 u74 74),Z2668,Z2668⟩,⟨(R u63 Z3274 63),(R Z6885 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3663,(R Z7117 u74 74),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4772 u20 20) u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2128,Z5518,Z2128,Z2128⟩,⟨(R (R Z2884 u24 24) u40 40),Z6330,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3849,(R Z7286 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,Z5105,Z1376,Z1376⟩,⟨Z2318,(R (R Z5737 u96 96) u106 106),Z2318,Z2318⟩,⟨(R u127 Z3056 127),Z6607,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4208 u20 20) u84 84),Z7659,(R u79 Z658 79)⟩,⟨(R u30 Z1619 30),(R (R Z5214 u20 20) u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u113 Z2525 113),Z5996,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u30 Z3190 30),(R (R Z6754 u34 34) u82 82),(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨Z917,Z4452,Z7852,Z917⟩,⟨(R Z1892 u38 38),(R (R (R Z5295 u20 20) u84 84) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6158 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3352,(R Z6909 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z6978,(R u65 Z21 65)⟩,⟨Z1051,(R Z4540 u96 96),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5327,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2775,(R Z6210 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3722,(R Z7173 u82 82),(R u65 Z238 65)⟩,⟨Z1280,Z4862,Z1280,Z1280⟩,⟨Z2191,Z5547,Z2191,Z2191⟩,⟨(R u49 Z2932 49),Z6472,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3954,(R Z7444 u34 34),(R u65 Z452 65)⟩,⟨Z1447,(R Z5144 u96 96),Z1447,Z1447⟩,⟨Z2355,Z5784,Z2355,Z2355⟩,⟨Z3099,Z6666,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z727 15),Z4264,(R Z7740 u34 34),(R u15 Z727 15)⟩,⟨Z1789,(R (R Z5239 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2548 49),(R Z6063 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3241 63),Z6828,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7032,(R u1 Z38 1)⟩,⟨Z1083,(R Z4656 u106 106),Z1083,Z1083⟩,⟨(R u104 Z2009 104),(R Z5363 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2797,(R Z6232 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z284,Z3762,(R Z7226 u82 82),Z284⟩,⟨(R u30 Z1299 30),(R (R Z5059 u20 20) u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2241,Z5650,Z2241,Z2241⟩,⟨Z2981,(R Z6553 u34 34),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4122 u20 20) u84 84),Z7577,(R u79 Z550 79)⟩,⟨(R u30 Z1506 30),(R Z5174 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u102 Z2389 102),(R Z5848 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3118,Z6700,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z752 79),Z4320,(R Z7768 u34 34),(R u79 Z752 79)⟩,⟨(R (R Z1839 u34 34) u40 40),(R (R Z5256 u20 20) u84 84),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u113 Z2624 113),Z6091,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3262 127),Z6871,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R Z7058 u34 34) u74 74),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),Z4724,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2076 104),Z5404,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2846 127),Z6280,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,(R Z7260 u82 82),(R u79 Z340 79)⟩,⟨Z1341,Z5078,Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z5704,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3015 u106 106),Z6580,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z616 76),Z4188,Z7631,(R u76 Z616 76)⟩,⟨(R u30 Z1522 30),(R (R (R Z5197 u20 20) u84 84) u96 96),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R Z2478 u40 40),(R Z5958 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3153 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4396 u106 106),Z7833,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1858,(R (R Z5274 u20 20) u84 84),Z1858,Z1858⟩,⟨Z2678,(R (R Z6132 u34 34) u74 74),Z2678,Z2678⟩,⟨(R u127 Z3295 127),(R Z6895 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3670,(R (R Z7133 u34 34) u74 74),(R u76 Z178 76)⟩,⟨Z1235,(R (R Z4778 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2134 u106 106),Z5524,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 Z2891 104),Z6344,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3860,(R Z7290 u82 82),(R u104 Z392 104)⟩,⟨Z1389,Z5111,Z1389,Z1389⟩,⟨Z2328,(R Z5750 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3063 127),Z6614,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R (R (R Z4212 u20 20) u84 84) u96 96),Z7674,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6014,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3198,(R Z6760 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z941 u20 20),Z4474,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,(R (R Z5300 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u49 Z2713 49),(R Z6164 u74 74),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3375,(R Z6914 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z6995 u34 34),(R u65 Z25 65)⟩,⟨Z1058,Z4572,Z1058,Z1058⟩,⟨(R u102 Z1967 102),Z5332,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2779 u38 38),(R Z6215 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z249,Z3733,(R (R Z7192 u34 34) u82 82),Z249⟩,⟨Z1286,(R Z4883 u106 106),Z1286,Z1286⟩,⟨Z2214,(R Z5567 u106 106),Z2214,Z2214⟩,⟨(R u113 Z2947 113),(R Z6535 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3992,(R Z7450 u34 34),(R Z480 u12 12)⟩,⟨Z1492,Z5149,Z1492,Z1492⟩,⟨Z2364,(R Z5822 u106 106),Z2364,Z2364⟩,⟨Z3106,Z6674,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z735 15),(R Z4272 u96 96),(R Z7755 u34 34),(R u15 Z735 15)⟩,⟨Z1800,(R (R Z5243 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2570 113),Z6068,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3250 127),(R Z6844 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R (R Z7040 u74 74) u82 82),(R u65 Z62 65)⟩,⟨(R u30 Z1093 30),(R Z4672 u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5369 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2806,Z6246,Z2806,Z2806⟩⟩,⟨⟨Z290,Z3769,(R Z7233 u82 82),Z290⟩,⟨Z1303,(R (R Z5063 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2245,(R Z5658 u96 96),Z2245,Z2245⟩,⟨Z2990,(R Z6558 u34 34),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),Z4140,(R Z7596 u34 34),(R u79 Z557 79)⟩,⟨(R u30 Z1510 30),Z5179,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5855,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3122,Z6705,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z760 15),(R Z4344 u106 106),Z7787,(R u15 Z760 15)⟩,⟨Z1846,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2635 113),Z6098,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3266 63),Z6877,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7104 u74 74),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),Z4754,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2089,Z5414,Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6292,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R Z7264 u82 82),(R u79 Z346 79)⟩,⟨Z1355,Z5086,Z1355,Z1355⟩,⟨(R u76 Z2286 76),(R Z5711 u96 96),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3024 63),Z6588,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4192 u20 20) u84 84),(R Z7646 u34 34),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5202 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 Z2498 104),Z5966,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3164 127),(R Z6740 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4412,Z7841,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1862 104),(R (R Z5286 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2690,(R Z6139 u74 74),Z2690,Z2690⟩,⟨Z3318,(R Z6899 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z194,Z3686,(R Z7142 u74 74),Z194⟩,⟨Z1254,(R (R Z4782 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2140,Z5528,Z2140,Z2140⟩,⟨(R u88 Z2900 88),Z6416,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3864,Z7335,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R Z5127 u96 96),Z1394,Z1394⟩,⟨Z2340,Z5762,Z2340,Z2340⟩,⟨Z3080,Z6619,Z3080,Z3080⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4232 u20 20) u84 84),Z7680,(R u30 Z688 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5225 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6022,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3215,Z6777,Z3215,Z3215⟩⟩,⟨⟨Z963,(R Z4488 u106 106),Z963,Z963⟩,⟨Z1923,(R (R Z5304 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R Z6174 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3392,Z6920,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34657 ok34657)
