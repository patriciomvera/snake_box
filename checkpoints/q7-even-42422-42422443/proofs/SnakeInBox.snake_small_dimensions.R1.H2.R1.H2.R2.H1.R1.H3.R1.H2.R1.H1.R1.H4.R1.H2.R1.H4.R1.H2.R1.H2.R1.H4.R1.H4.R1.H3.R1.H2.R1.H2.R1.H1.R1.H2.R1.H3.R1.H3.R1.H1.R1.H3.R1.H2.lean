import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227987) (lf 8117477213021594533930) (lf 90117)) (node (lf 4362346525) (lf 9298086840443081441308) (lf 9003002014245277368400) (lf 4362346525)) (node (lf 1035941177349128326) (lf 105015708942384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986896947) (lf 882780301003620360) (lf 7986896947) (lf 7986896947))) (node (node (lf 756683911430455428) (lf 107212047810576) (lf 1098987168514752560) (lf 756683911430455428)) (node (lf 1400973) (lf 1116992771199516724) (lf 1400973) (lf 1400973)) (node (lf 1712209) (lf 1004417078730031164) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 990868890009862156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 44533509398541) (lf 864770297587499024) (lf 7674692312553558081592) (lf 44533509398541)) (node (lf 101717107957927) (lf 1004403881100640264) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644776150) (lf 122609505992784) (lf 16644776150) (lf 16644776150)) (node (lf 1958111) (lf 801722100888240148) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345582600) (lf 819747494782369816) (lf 9002947960054632546364) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 1004410478975811604) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 8117233999950018412552) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 891803990382477350) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1098971775352274986) (lf 1597587)) (node (lf 56628003282983) (lf 9297942731852075089960) (lf 1098999263142936668) (lf 56628003282983)) (node (lf 1663051) (lf 120959097602096) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 972892977360420872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 115455700910128) (lf 11476885643)) (node (lf 35737416622097) (lf 14630469684) (lf 35737416622097) (lf 35737416622097)) (node (lf 14698569875) (lf 1004413780731969604) (lf 14698569875) (lf 14698569875)) (node (lf 16846250203) (lf 7305757406889440149516) (lf 16846250203) (lf 16846250203))) (node (node (lf 936836693155217544) (lf 7084306408210998558736) (lf 8117459206319666413624) (lf 936836693155217544)) (node (lf 31339772813337) (lf 1004423672310235144) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 14497079400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 7674647256766074994708) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069845) (lf 136347495333912) (lf 891820485607211076) (lf 51129237069845)) (node (lf 16980123837) (lf 105013293449236) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 8117333079141820743688) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 882796793409601574) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 936849882931986480) (lf 13221666949)) (node (lf 1035923583082487942) (lf 117659019165736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832722117) (lf 1004406082942500914) (lf 14832722117) (lf 14832722117)) (node (lf 2023543) (lf 6789068428839538032652) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 107214597963828) (lf 8117396152626348228658) (lf 86321394720901)) (node (lf 133603213598867) (lf 9298276008120105762874) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832836805) (lf 1098986074036666436) (lf 14832836805) (lf 14832836805)) (node (lf 139105067049149) (lf 909804097522712588) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15944596496403) (lf 927820693310439440) (lf 990910677626093624) (lf 15944596496403)) (node (lf 66524816023577) (lf 122604942131212) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 134153237332072) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 9002857866071852417044) (lf 3375377) (lf 3375377))) (node (node (lf 6936696433977169445004) (lf 16912449560) (lf 990899677409542212) (lf 6936696433977169445004)) (node (lf 96718788228421268288176160) (lf 122610043371558) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943819) (lf 6936777487219280986120) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1098969576329019430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 1098981670956531760) (lf 13356032135)) (node (lf 12416524425) (lf 102266258800686) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929465414) (lf 1004417078461595704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 70926621122665) (lf 7305676342096147333132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5301985295) (lf 13087801408) (lf 7674737345251296985138) (lf 5301985295)) (node (lf 11363464596172608782356) (lf 138555109113976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1761367) (lf 118760812568650) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 1098955282677858316) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 119856431841296) (lf 882808888305942588) (lf 5838659603)) (node (lf 103916399648939) (lf 76972794044428) (lf 103916399648939) (lf 103916399648939)) (node (lf 876611) (lf 972854494452875272) (lf 876611) (lf 876611)) (node (lf 3375389) (lf 9002947938064399990804) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 864776894657495068) (lf 990900776652734534) (lf 1319063)) (node (lf 1663171) (lf 882798991828877354) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 828737105475076104) (lf 16040911023) (lf 16040911023)) (node (lf 3375433) (lf 801734199140040746) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 936842188229836842) (lf 155659)) (node (lf 10805813393) (lf 119857237147676) (lf 118761349513298) (lf 10805813393)) (node (lf 7047012421) (lf 107758515421232) (lf 7047012421) (lf 7047012421)) (node (lf 16846332147) (lf 8117459179931387346952) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 85766403489816) (lf 990902974870536240) (lf 1138699)) (node (lf 1433647) (lf 1135009369000722484) (lf 1433647) (lf 1433647)) (node (lf 663569) (lf 1004423675799896124) (lf 663569) (lf 663569)) (node (lf 1153058410180837560) (lf 801717706465624076) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 82209907429036952849055752) (lf 6420169578360718196752) (lf 846777891995222072) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 1004410478170505224) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978123) (lf 1099000918584492112) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067577) (lf 891794094777827348) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1116985074618007576) (lf 118759873118268) (lf 10537361555)) (node (lf 68723839311925) (lf 1004413777510744084) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 747672308155727880) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 118758396264486) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 891810587452260400) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 11274715176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 12818645040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681396) (lf 990910674404868104) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1155085) (lf 1116999920441557020) (lf 14496366640) (lf 1155085)) (node (lf 3288670225) (lf 9150449851752004452406) (lf 3288670225) (lf 3288670225)) (node (lf 133605092909203) (lf 1004418178778546244) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 846753702739410956) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 783705503489703952) (lf 7748542339243313807416) (lf 5570453523)) (node (lf 66524816023607) (lf 74774038962184) (lf 66524816023607) (lf 66524816023607)) (node (lf 191321265094684) (lf 14496399455) (lf 191321265094684) (lf 191321265094684)) (node (lf 3285391) (lf 7674674278363839266836) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 1116992771199516696) (lf 9002920942854914785348) (lf 51129237020685)) (node (lf 532543) (lf 1099000914557960212) (lf 532543) (lf 532543)) (node (lf 8121032807) (lf 828737101985349640) (lf 8121032807) (lf 8121032807)) (node (lf 3408183) (lf 909818391442309158) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 101162049536048) (lf 4764803079)) (node (lf 26940786663433) (lf 9298275998224501112872) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027366541) (lf 1004418177570586674) (lf 14027366541) (lf 14027366541)) (node (lf 7986667575) (lf 666609717644263436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 1597492) (lf 7231970451485188653106) (lf 1187981)) (node (lf 133053390676114) (lf 9298140903429819285568) (lf 133053390676114) (lf 133053390676114)) (node (lf 14564237461) (lf 122610043633734) (lf 14564237461) (lf 14564237461)) (node (lf 139104664395965) (lf 936825695555420172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 29139004465157) (lf 100065222246416) (lf 990893080339775544) (lf 29139004465157)) (node (lf 136901614297257) (lf 882810539720867852) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 134148204101727) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 882786897804951572) (lf 3490065) (lf 3490065))) (node (node (lf 8117414155484147122316) (lf 6862945485923151052828) (lf 1098986069003436100) (lf 8117414155484147122316)) (node (lf 141300197695649) (lf 122606687420454) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772246187) (lf 7748434226463977652232) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 882798990016774186) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666164743) (lf 3391869) (lf 945863679390810160) (lf 22541666164743)) (node (lf 10994520702000933650442) (lf 105564793733166) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405666967755) (lf 105015709335608) (lf 131405666967755) (lf 131405666967755)) (node (lf 13872528070710259515448) (lf 765688909446594572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892722831) (lf 14631329882) (lf 972892980178993202) (lf 13892722831)) (node (lf 11363716799950966136852) (lf 12818645087) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12618104422856248573974) (lf 111063493050442) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105595) (lf 747678908983590932) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 9298275985030361579536) (lf 972886383780216892) (lf 12282159239)) (node (lf 102816351084699) (lf 122604942622732) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 9002641686692668473352) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1098997066267262996) (lf 3490077) (lf 3490077))) (node (node (lf 1269911) (lf 8043600157037493141532) (lf 1098987168515063878) (lf 1269911)) (node (lf 1876165) (lf 945860936517435434) (lf 1876165) (lf 1876165)) (node (lf 7315726417) (lf 7674692286165279014920) (lf 7315726417) (lf 7315726417)) (node (lf 3195211) (lf 972878685990748202) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 945849387484594218) (lf 1138821)) (node (lf 319523) (lf 138548935098396) (lf 115455969525842) (lf 319523)) (node (lf 7047012361) (lf 111057050353712) (lf 7047012361) (lf 7047012361)) (node (lf 16577880243) (lf 972888579313844232) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 107214866432024) (lf 945870276460675120) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1116998268757737524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512453668972421186) (lf 105015977803836) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255266875) (lf 7453313345080875483148) (lf 8255266875) (lf 8255266875))) (node (node (lf 114908697043081) (lf 7084252365015470014480) (lf 7674728341350577111096) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 909801897895477256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 115455701016658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 118757188304916) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 864786790262095896) (lf 990895279363031100) (lf 12550627475)) (node (lf 11658900734477227950108) (lf 1004418175557320724) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7449944167) (lf 8117315064743311228936) (lf 7449944167) (lf 7449944167)) (node (lf 3522863) (lf 1098969576328527910) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 990889780730806320) (lf 4630683653)) (node (lf 127005338443943) (lf 9150404808059149271080) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 7248535600) (lf 13893197963) (lf 13893197963)) (node (lf 139104933028083) (lf 990866691792273416) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206973497100812292) (lf 878301994170105896) (lf 120953527566384) (lf 1206973497100812292)) (node (lf 32439284441139) (lf 119858981978166) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443449555) (lf 1004423676336767044) (lf 16443449555) (lf 16443449555)) (node (lf 70926889558109) (lf 972885281047347212) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14161191059) (lf 7895990169053459496976) (lf 7748569360841078079544) (lf 14161191059)) (node (lf 35737953542185) (lf 1098983321566609416) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 120953259155548) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 1135009369000722456) (lf 936856481880997956) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 1004403883113906214) (lf 1581247) (lf 1581247)) (node (lf 8121032745) (lf 909801896485978120) (lf 8121032745) (lf 8121032745)) (node (lf 3359035) (lf 945847188461338662) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 891816085010481200) (lf 9597689991)) (node (lf 31339370061833) (lf 927837185984856110) (lf 31339370061833) (lf 31339370061833)) (node (lf 990906280788394124) (lf 122607492726834) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16712130743) (lf 747674507178983436) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286285) (lf 927848737836482614) (lf 846774593728774194) (lf 1286285)) (node (lf 64325255864371) (lf 119860592590926) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482261) (lf 108858631249990) (lf 16443482261) (lf 16443482261)) (node (lf 1153060609606779068) (lf 990910674673303564) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10182836931262867980292) (lf 9297996761853464100880) (lf 1098979471933669432) (lf 10182836931262867980292)) (node (lf 136351858475176) (lf 909804096918732812) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 6272523563778688778248) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 891794097059708948) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 9297915703657241051164) (lf 936857581124190278) (lf 778273)) (node (lf 1153027620231151776) (lf 1099000915765919782) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1957999) (lf 801715507710803976) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 945849385739485226) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677860873) (lf 3359103) (lf 107759387836464) (lf 1677860873)) (node (lf 11745452171) (lf 119858445107246) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 122607895412792) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905775554777) (lf 828739301008605196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706439) (lf 16913031292) (lf 990889781536456754) (lf 13892706439)) (node (lf 65424767508531) (lf 1004384089891045384) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441649815) (lf 122609103372362) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105535) (lf 7305676346494193844244) (lf 2105535) (lf 2105535))) (node (node (lf 13745439023113) (lf 864776894657298456) (lf 8117477222917199183932) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 860280997248581652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 6567707497755597504520) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1098959680724336660) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 9150422815860589019164) (lf 111057923014730) (lf 1237135)) (node (lf 47834057990151) (lf 122606955855914) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047094321) (lf 846751503716155400) (lf 7047094321) (lf 7047094321)) (node (lf 3342667) (lf 846770195682263082) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 990885383489945642) (lf 1204359)) (node (lf 1876137) (lf 6862972514117985091624) (lf 14496399464) (lf 1876137)) (node (lf 7047094281) (lf 115461539381296) (lf 7047094281) (lf 7047094281)) (node (lf 9224480056519836713138) (lf 8117504215927661133832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 136352529055768) (lf 114356457701424) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1135020364117164084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14698602707) (lf 891820491177246788) (lf 14698602707) (lf 14698602707)) (node (lf 16980599003) (lf 8117396131735627300876) (lf 16980599003) (lf 16980599003))) (node (node (lf 7674566190327676371080) (lf 9297861653864642740240) (lf 882806689282687032) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 1004417075240370184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1099000918718709842) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 1098959680723877908) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698373275) (lf 100059182432280) (lf 7674737355146901635140) (lf 14698373275)) (node (lf 12685107357) (lf 1004423673115541524) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 765686706665242632) (lf 7986798631) (lf 7986798631)) (node (lf 3195187) (lf 8117414160427787976742) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 846777889042399280) (lf 13221568645)) (node (lf 100617059360903) (lf 105564391079976) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 134155384815664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582645) (lf 1098953083654569992) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321394720907) (lf 11677319203) (lf 134148204101680) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 105565599039546) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787605) (lf 107759387836479) (lf 14832787605) (lf 14832787605)) (node (lf 68726792364093) (lf 972886380558991372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 9297942718657935556624) (lf 9002947957855609290808) (lf 14161240211)) (node (lf 66524279119913) (lf 1004393985764278284) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 1099000919389798492) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 7748479269057321205780) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 13825064984) (lf 118760409989188) (lf 88521223348365)) (node (lf 1581121) (lf 1004411579695415334) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 990866690986606600) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 990883184466690086) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 118759872757808) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 7084369475098456277038) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120960239304844) (lf 860290895269298232) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577781943) (lf 747674510937079820) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 1135014320695902262) (lf 972885283597484082) (lf 3154255887)) (node (lf 33538930286613) (lf 136353804124246) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269854691476) (lf 122608834936902) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1056879) (lf 990868891083964428) (lf 1056879) (lf 1056879))) (node (node (lf 85771907383428) (lf 9150449830861283524624) (lf 7748515319844572790844) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 122610043158540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 972891878654083092) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 9150368772665060474908) (lf 990910678565617734) (lf 188431)) (node (lf 614467) (lf 860288695306485802) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 7305739390291907379208) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 93465736511530) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 118760543928368) (lf 92918464454791)) (node (lf 15771984011) (lf 9298276001523035996206) (lf 15771984011) (lf 15771984011)) (node (lf 8191291231262545068174) (lf 882808887433527356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956283577) (lf 909804095509233676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 26939175854093) (lf 783705503086870544) (lf 1098976173398786098) (lf 26939175854093)) (node (lf 65424633258023) (lf 1004396184519131144) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 990906273606893648) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056383) (lf 8117333085738890510356) (lf 2056383) (lf 2056383))) (node (node (lf 10330320810210796666888) (lf 1116978477548142616) (lf 972891881338437692) (lf 10330320810210796666888)) (node (lf 1548349) (lf 860285395295158292) (lf 1548349) (lf 1548349)) (node (lf 1089999768121016514) (lf 7453151213295266594824) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227943) (lf 765703203366191142) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627507527822) (lf 105563585773596) (lf 118761215328336) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 1098983323848310826) (lf 127007486173319) (lf 127007486173319)) (node (lf 13577380158383141290032) (lf 7674728314962298044424) (lf 13577380158383141290032) (lf 13577380158383141290032)) (node (lf 3490127) (lf 882798992701292586) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 909820590197129258) (lf 155653)) (node (lf 2214797329) (lf 8043744272225569259548) (lf 114356457898064) (lf 2214797329)) (node (lf 1035945575395639430) (lf 105015977410608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255332403) (lf 9002893888271801679880) (lf 8255332403) (lf 8255332403))) (node (node (lf 92368171745412) (lf 878301992559493136) (lf 936859778536783920) (lf 92368171745412)) (node (lf 12684976269) (lf 1135007169977434164) (lf 12684976269) (lf 12684976269)) (node (lf 663631) (lf 945860937725395004) (lf 663631) (lf 663631)) (node (lf 9445854497302812229816) (lf 76972793659404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 44533509398537) (lf 9663873040) (lf 7748479288848530505784) (lf 44533509398537)) (node (lf 101717107957911) (lf 860290892048072712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 114362027966544) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 828743699055116308) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 864783491727163416) (lf 945859282820808764) (lf 3959660571)) (node (lf 68723570860085) (lf 891794096455729172) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 666607518621007880) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 909818389160394790) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873778601320824964) (lf 3514795) (lf 828760191729549360) (lf 873778601320824964)) (node (lf 56628540203047) (lf 819747494782468136) (lf 134148204101736) (lf 56628540203047)) (node (lf 12175328519692063694914) (lf 120952655151152) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528306044981) (lf 945830695518486536) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13624369291) (lf 981870486713819164) (lf 115455969345584) (lf 13624369291)) (node (lf 4362477615) (lf 16643981364) (lf 4362477615) (lf 4362477615)) (node (lf 16309182611) (lf 936856481008582724) (lf 16309182611) (lf 16309182611)) (node (lf 16846250171) (lf 7674692288364302270476) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 92368640737296) (lf 891813888269008952) (lf 1204243)) (node (lf 66524279136309) (lf 105012488110088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 14496366687) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 972875385979420692) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 138546787024920) (lf 9002902928456405270596) (lf 18143888187405)) (node (lf 139101174472861) (lf 81371108990996) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 765686710423339016) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 882796793678037030) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3457393) (lf 945857082320945200) (lf 1613957)) (node (lf 1035927981128999046) (lf 119858042454056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13624713357) (lf 882810542271004722) (lf 13624713357) (lf 13624713357)) (node (lf 8121147507) (lf 7674512144379207122956) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940485) (lf 107214866432052) (lf 828760194950823986) (lf 9731940485)) (node (lf 102266796662930) (lf 113262583201856) (lf 102266796662930) (lf 102266796662930)) (node (lf 16443482329) (lf 1099000917779185732) (lf 16443482329) (lf 16443482329)) (node (lf 141304224719069) (lf 909804097791148044) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29139004465171) (lf 9664102416) (lf 118759604682808) (lf 29139004465171)) (node (lf 66524279021593) (lf 1004400582834143244) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 134148204068959) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 7305793440084505690132) (lf 3408145) (lf 3408145))) (node (node (lf 8117288054694580748428) (lf 1135043453861691416) (lf 9003002007648207601732) (lf 8117288054694580748428)) (node (lf 96718788228421268019740704) (lf 1004423674323501094) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943787) (lf 7231925392399170682888) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 801734195516145706) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 891820483057057840) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 9150422825756193669166) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 1004418177973239864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528306077753) (lf 7453250294686092181516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 13826023502) (lf 891810589734125618) (lf 9731956875)) (node (lf 11363716799950966136882) (lf 122604673818632) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003847) (lf 122610043666506) (lf 65426781003847) (lf 65426781003847)) (node (lf 974943) (lf 747678905225494548) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 9298140877041540218896) (lf 9002893916859104002108) (lf 5838921751)) (node (lf 103916399648923) (lf 122604942589964) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 8117197971152999383048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 990910675210174484) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 10469408796) (lf 990900776921169990) (lf 1319055)) (node (lf 1728707) (lf 1004410480452206634) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 7231970428395444469768) (lf 16040714415) (lf 16040714415)) (node (lf 3490121) (lf 6936804527508742930474) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 972892979642122282) (lf 286739)) (node (lf 12953329821) (lf 9150566931048665137180) (lf 118761349546066) (lf 12953329821)) (node (lf 4765294601) (lf 122608700391472) (lf 4765294601) (lf 4765294601)) (node (lf 16443662547) (lf 891787499989942280) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739467) (lf 107214061027352) (lf 111057654333488) (lf 1006739467)) (node (lf 26941189349415) (lf 927847081589604404) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448465) (lf 103361072848956) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 6936804511016068513804) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059469) (lf 702640710196887568) (lf 846777892263657528) (lf 114908697059469)) (node (lf 100617327796375) (lf 891817738707189768) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 122610043732050) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056893) (lf 909808493555744788) (lf 1056893) (lf 1056893))) (node (node (lf 10537361547) (lf 1134999473395925016) (lf 118759873151036) (lf 10537361547)) (node (lf 68723839311901) (lf 936830092729516052) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 6936723444023752441864) (lf 2007269) (lf 2007269)) (node (lf 3359023) (lf 990883183661023270) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 936846584397054000) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1134999473396023336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 6980100144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724918087124272316468) (lf 118756383457288) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944059559941) (lf 1135014318951071772) (lf 14496399408) (lf 15944059559941)) (node (lf 4362477585) (lf 8043708257722201391158) (lf 4362477585) (lf 4362477585)) (node (lf 8929206034056095482002) (lf 118760409915460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084845) (lf 846753703007846412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 6715398548333900709904) (lf 972888582535069752) (lf 10134659219)) (node (lf 31339772715033) (lf 105012488142856) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846287716380) (lf 14967046252) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3293443) (lf 8117396136133673811988) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 1135007169977434136) (lf 972891881875308612) (lf 51131384569877)) (node (lf 516155) (lf 1004396186532397094) (lf 516155) (lf 516155)) (node (lf 860261) (lf 846751500763267080) (lf 860261) (lf 860261)) (node (lf 3424567) (lf 936839988938145830) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3228021) (lf 101162317971504) (lf 2617368583)) (node (lf 57727649128487) (lf 819750793317351470) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832771213) (lf 122610043469874) (lf 14832771213) (lf 14832771213)) (node (lf 16712130803) (lf 666609717912698892) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537246853) (lf 138546787147828) (lf 7674692309255023198258) (lf 10537246853)) (node (lf 1089973376620322962) (lf 136352327729216) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16443449493) (lf 990900776048754758) (lf 16443449493) (lf 16443449493)) (node (lf 1153060609606975708) (lf 8117513225325939146764) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182728842672787832836) (lf 9150404794865009737744) (lf 9003002001051137835064) (lf 10182728842672787832836)) (node (lf 136902151184553) (lf 882782499154460684) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827035) (lf 134155384815724) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 882786898073387028) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615890572) (lf 7084306414808068325404) (lf 972888583474593862) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 105014501408806) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1126030764498567338) (lf 972875385174114312) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506497) (lf 891806189405732906) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1677795335) (lf 3416479) (lf 118760409694256) (lf 1677795335)) (node (lf 10994736874783047434250) (lf 9150449847353957941294) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 122607895380024) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543863466164280) (lf 765688909715030028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222795) (lf 1117012562409111587) (lf 118759202029618) (lf 11745222795)) (node (lf 1499191) (lf 860264503768612872) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 111057654505546) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105591) (lf 747678909252026388) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 756690501989793816) (lf 8117459208518689669180) (lf 14429642887)) (node (lf 138001260109995) (lf 1098983321835044876) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 6124985639985762959368) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 990873288862040084) (lf 3522845) (lf 3522845))) (node (node (lf 1269903) (lf 100066027552796) (lf 936859780415881290) (lf 1269903)) (node (lf 1613957) (lf 122610043404330) (lf 1613957) (lf 1613957)) (node (lf 7315726385) (lf 7748479262460251439112) (lf 7315726385) (lf 7315726385)) (node (lf 3244363) (lf 8117396148228301717546) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 990910676686569514) (lf 1204357)) (node (lf 352291) (lf 9298275991627431346204) (lf 1098993765584797778) (lf 352291)) (node (lf 7047094341) (lf 122609103093808) (lf 7047094341) (lf 7047094341)) (node (lf 16846315731) (lf 909801898767892488) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 113262784528408) (lf 118761215098928) (lf 2885804043)) (node (lf 131403384971431) (lf 1135012667535654964) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470404365078690807826) (lf 122608163848252) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255135803) (lf 7674674273965792755724) (lf 8255135803) (lf 8255135803))) (node (node (lf 114909770817677) (lf 8043483056850111528976) (lf 972885284000137272) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 1004413776705437704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 122609640210514) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056833) (lf 990873288056373268) (lf 1056833) (lf 1056833))) (node (node (lf 14698111123) (lf 11677319192) (lf 103361341620284) (lf 14698111123)) (node (lf 12953559227) (lf 118757188689940) (lf 12953559227) (lf 12953559227)) (node (lf 7986815079) (lf 747672311913824264) (lf 7986815079) (lf 7986815079)) (node (lf 3211569) (lf 6789203551122010554406) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 97863514603568) (lf 9463472261)) (node (lf 100616656707719) (lf 7084387486198430908456) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772377291) (lf 14966161456) (lf 15772377291) (lf 15772377291)) (node (lf 16712114419) (lf 990866692060708872) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206980094371930122) (lf 13087604776) (lf 1098999263142838320) (lf 1206980094371930122)) (node (lf 32439150206995) (lf 136351656640566) (lf 32439150206995) (lf 32439150206995)) (node (lf 14564352149) (lf 107764958167108) (lf 14564352149) (lf 14564352149)) (node (lf 68727329366109) (lf 882782499758440460) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 8043564121643404345360) (lf 972891881070002232) (lf 12013723795)) (node (lf 35737953542169) (lf 1099000913752653832) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 122610311299164) (lf 14832853149) (lf 14832853149)) (node (lf 3178761) (lf 7231970434992514236436) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 12885426200) (lf 9002947964452679057476) (lf 86322065875085)) (node (lf 1564859) (lf 1004406082137194534) (lf 1564859) (lf 1564859)) (node (lf 860201) (lf 936823494652854280) (lf 860201) (lf 860201)) (node (lf 3391803) (lf 990910676418134054) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 909830483788398640) (lf 10134560903)) (node (lf 57728186064937) (lf 981880382318608430) (lf 57728186064937) (lf 57728186064937)) (node (lf 114362766885004) (lf 105015306715186) (lf 114362766885004) (lf 114362766885004)) (node (lf 16577880279) (lf 7453232280287582666764) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 963877534855512118) (lf 9002857882564526833714) (lf 1171471)) (node (lf 33538661834773) (lf 136353267253326) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443285653) (lf 122608834904134) (lf 16443285653) (lf 16443285653)) (node (lf 1139548161054572732) (lf 118756651892748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10182836931263069331460) (lf 7896071233846752313360) (lf 7305793462074738245692) (lf 10182836931263069331460)) (node (lf 136352328261800) (lf 1004417075508805644) (lf 136352328261800) (lf 136352328261800)) (node (lf 876645) (lf 630578717843881992) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 891794097328144404) (lf 3326229) (lf 3326229))) (node (node (lf 221207) (lf 783712100559470620) (lf 936857581392625734) (lf 221207)) (node (lf 1153027620231119008) (lf 105014769352746) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 909391) (lf 9002812823478508863496) (lf 909391) (lf 909391)) (node (lf 3227973) (lf 118758664699946) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 1098986069003108400) (lf 2751602697)) (node (lf 15772016811) (lf 9298140893534214635566) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717255) (lf 1098983324787834936) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554745) (lf 846753699786522636) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892968591) (lf 1135043458626453624) (lf 990889781804892210) (lf 13892968591)) (node (lf 31339772698647) (lf 747672311309844488) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 945870277333106768) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 7453250299084138692628) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 927827290380009496) (lf 909830485801779260) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 105013292957716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 6936642379230459625480) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1098959680724369428) (lf 3522847) (lf 3522847))) (node (node (lf 1826967) (lf 9297996768450533867548) (lf 1098989367538286666) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 105014769844266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380159482921549904) (lf 846751503984590856) (lf 13577380159482921549904) (lf 13577380159482921549904)) (node (lf 3359055) (lf 7305793452179133595690) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 990885383758381098) (lf 1597575)) (node (lf 1876101) (lf 7600842277067709333544) (lf 134154915053672) (lf 1876101)) (node (lf 1477224662940811272) (lf 122609640030256) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 2007157) (lf 936823496263729160) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 138551552344088) (lf 1098992666072973360) (lf 11476770955)) (node (lf 1071961176664227982) (lf 981902372551442484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 891820484734795844) (lf 16309215443) (lf 16309215443)) (node (lf 16980598971) (lf 828739304229896204) (lf 16980598971) (lf 16980598971))) (node (node (lf 936828446616682632) (lf 756683905725431824) (lf 9002893914660080746552) (lf 936828446616682632)) (node (lf 1515577) (lf 1004418174752014344) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 120960775348316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304157634752) (lf 6789203541226405904404) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 8043618171440365453450) (lf 102258474123288) (lf 972886384317087812) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 105013293416468) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 7231889363602151653384) (lf 6912794663) (lf 6912794663)) (node (lf 3309875) (lf 846767996390572070) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 882806686598234160) (lf 10000375941)) (node (lf 127005875364007) (lf 9150449844055423057960) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415749) (lf 860288695843356722) (lf 14027415749) (lf 14027415749)) (node (lf 16712114405) (lf 1098953083654602760) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940491) (lf 11677491246) (lf 6936804531906789441586) (lf 9731940491)) (node (lf 102816619585683) (lf 113262180548666) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400389) (lf 107764958199876) (lf 16443400389) (lf 16443400389)) (node (lf 114852675792889672658288700) (lf 891789699013197836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 819734300642934800) (lf 8117513249515194957880) (lf 14161436819)) (node (lf 66524279119897) (lf 860280996711710732) (lf 66524279119897) (lf 66524279119897)) (node (lf 2072797) (lf 12818677864) (lf 2072797) (lf 2072797)) (node (lf 3260685) (lf 972880883537641492) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 14362001432) (lf 118760410021956) (lf 103914654638229)) (node (lf 35738222010417) (lf 1004413778718703654) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742763) (lf 74773770403848) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 990883184735125542) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 990895278289027120) (lf 13355835527)) (node (lf 12416524455) (lf 100067235512366) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 1004406083345154104) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 747674511205515276) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 13087752250) (lf 8117450195821876772914) (lf 5301739535)) (node (lf 64325524332597) (lf 138552827412566) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098997070428668052) (lf 1099000917913403462) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1056863) (lf 9003001976861882023948) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 9298023783451228373008) (lf 972885284268572732) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 990868890211549196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 7305541231908302716936) (lf 942183) (lf 942183)) (node (lf 3473689) (lf 8117504222524730900500) (lf 3473689) (lf 3473689))) (node (node (lf 778263) (lf 9297942725255005323292) (lf 118760544206918) (lf 778263)) (node (lf 680003) (lf 1004403883382341674) (lf 680003) (lf 680003)) (node (lf 16040943823) (lf 7674674271766769500168) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 1098971775351783466) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 990900775847247920) (lf 92918464454789)) (node (lf 129205167022219) (lf 837769590141796404) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 1004410481660166204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641107641) (lf 936825693676109836) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26939175854089) (lf 79168327057424) (lf 7231970454783723536440) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 105012487651336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 1004423677142073424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023663) (lf 765693307493105684) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598996) (lf 1134992876326060056) (lf 8117504244514963456060) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 860288693830090772) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 7674512142180183867400) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 801731996492890150) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9298023790048298139676) (lf 1098997070293794896) (lf 1318945)) (node (lf 127008023044231) (lf 1099000916034355242) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990771) (lf 972885280778911752) (lf 1990771) (lf 1990771)) (node (lf 3539279) (lf 8117459198623085019178) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90119) (lf 3293523) (lf 909820590465564714) (lf 90119)) (node (lf 4362346521) (lf 117658213859356) (lf 1098992666073170000) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 122608163455024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 7674737322161552801800) (lf 7718199347) (lf 7718199347))) (node (node (lf 92368641532038) (lf 13087408144) (lf 945866977925742640) (lf 92368641532038)) (node (lf 1548429) (lf 864793387331960884) (lf 1548429) (lf 1548429)) (node (lf 5436465169) (lf 122610043551804) (lf 5436465169) (lf 5436465169)) (node (lf 1121531563521802424) (lf 76973062094860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 82209907429028706310520840) (lf 1116971880478343184) (lf 972880885953560632) (lf 82209907429028706310520840)) (node (lf 135802102669491) (lf 882810539452432392) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 114356457824336) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 846758097833033748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 981877083783626776) (lf 945859283089244220) (lf 6107144219)) (node (lf 68723570860061) (lf 1004411578487455764) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 666607518889443336) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 936839987327270950) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3162467) (lf 846774590507466800) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 837761893560385576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175256455500754599946) (lf 122610311200816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936103172250681444) (lf 945830695786921992) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624500363) (lf 10469269532) (lf 1098993765584617520) (lf 13624500363)) (node (lf 3288719377) (lf 16912449588) (lf 3288719377) (lf 3288719377)) (node (lf 133605361377491) (lf 1004417079266902084) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 972880883000770572) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 9150341744470226436112) (lf 891813888537444408) (lf 3422724115)) (node (lf 35737953558569) (lf 74773770788872) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 14967046248) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227907) (lf 801722104512135188) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 864791188308672536) (lf 909834883848290372) (lf 51129505521677)) (node (lf 16980091037) (lf 122605479493652) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 765686710691774472) (lf 15503777959) (lf 15503777959)) (node (lf 3506485) (lf 891803992664358950) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3482023) (lf 118759604289584) (lf 1105927)) (node (lf 1035927981531652230) (lf 136350717116456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832722061) (lf 1004410480989077554) (lf 14832722061) (lf 14832722061)) (node (lf 8121147479) (lf 972858892767887372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537279629) (lf 113254932578339) (lf 828760195219259442) (lf 10537279629)) (node (lf 133053390700723) (lf 117660629778496) (lf 133053390700723) (lf 133053390700723)) (node (lf 14832836757) (lf 1004417079401119814) (lf 14832836757) (lf 14832836757)) (node (lf 141304224719037) (lf 8117504218126684389388) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 29139004497941) (lf 1134986279256490000) (lf 118759604715576) (lf 29139004497941)) (node (lf 106115288719529) (lf 860288693293219852) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 134155384815720) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 7674728321559367811092) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615939732) (lf 6420223628153316507676) (lf 107759388131396) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 105014501376038) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250187) (lf 7305712368694143107080) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 828755793683021866) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3219847) (lf 909834881834975280) (lf 1122313)) (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 118760075100216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710259515496) (lf 7748398199865981878284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956871) (lf 1135020368882270286) (lf 936846586007912498) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 14967046207) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 990902975072010314) (lf 47834326425623) (lf 47834326425623)) (node (lf 909407) (lf 6936723450620822208532) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 136349106503696) (lf 7453376421863937851452) (lf 12282159251)) (node (lf 138001394393267) (lf 105012756578316) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 630578721601978376) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 118757188763668) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 1134992876326256668) (lf 108858899759174) (lf 1564833)) (node (lf 1613893) (lf 1004411579963850794) (lf 1613893) (lf 1613893)) (node (lf 1076488969238724782) (lf 7305757404690416893960) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3539273) (lf 7453313361573549899818) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 8117513241818613563434) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 9298140883638609985564) (lf 990907373722501202) (lf 12953329809)) (node (lf 7047094343) (lf 108864469516336) (lf 7047094343) (lf 7047094343)) (node (lf 16443662515) (lf 891787500258377736) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812045835) (lf 13086654488) (lf 111057922768944) (lf 1812045835)) (node (lf 61026049810471) (lf 963875879145439284) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027440272) (lf 105015977771068) (lf 14027440272) (lf 14027440272)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059465) (lf 6715317483540607893520) (lf 9002857885863061717048) (lf 114908697059465)) (node (lf 135801968418983) (lf 891787499385962504) (lf 135801968418983) (lf 135801968418983)) (node (lf 50033349713947) (lf 990907373118521426) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067521) (lf 936830091722620948) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 95661001654296) (lf 1098997068951617596) (lf 12550643867)) (node (lf 68723570810909) (lf 1004417076045676564) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876165) (lf 7231871349203642138632) (lf 1876165) (lf 1876165)) (node (lf 3408175) (lf 91266444820518) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 945853783786012720) (lf 1409392645)) (node (lf 100617059377319) (lf 7084369471799921393704) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 14966128688) (lf 14698537163) (lf 14698537163)) (node (lf 13724936101522781798452) (lf 118756383490056) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887580933094851559428) (lf 92363473453096) (lf 134154915053616) (lf 9887580933094851559428)) (node (lf 11215908654132681310224) (lf 113261912113206) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14832836819) (lf 122610043617348) (lf 14832836819) (lf 14832836819)) (node (lf 68727732084829) (lf 9002857861673805905932) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10403094675) (lf 6862972500923845558288) (lf 909828286778523704) (lf 10403094675)) (node (lf 66524279136297) (lf 74774039224328) (lf 66524279136297) (lf 66524279136297)) (node (lf 191323345494044) (lf 134155385634932) (lf 191323345494044) (lf 191323345494044)) (node (lf 3318163) (lf 828743702276407316) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 864793387331960856) (lf 8117504248913009967172) (lf 51131384569869)) (node (lf 516151) (lf 105014500917286) (lf 516151) (lf 516151)) (node (lf 8121032805) (lf 882780298319101960) (lf 8121032805) (lf 8121032805)) (node (lf 3506487) (lf 936839989206581286) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 1098979471933243440) (lf 2617434119)) (node (lf 57728185999399) (lf 837765192095268910) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832672909) (lf 1004423675128807474) (lf 14832672909) (lf 14832672909)) (node (lf 16712130791) (lf 9002677717688710758412) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246853) (lf 138551552344116) (lf 972880885550907442) (lf 10537246853)) (node (lf 33538930286643) (lf 138551351017536) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443482309) (lf 1004423676470984774) (lf 16443482309) (lf 16443482309)) (node (lf 1153060609606975676) (lf 945832894541742092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10182836931263069331474) (lf 7084387473004291375120) (lf 101162318364728) (lf 10182836931263069331474)) (node (lf 105565532897448) (lf 1004410478438940684) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827031) (lf 5460866824533992112136) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7674737328758622568468) (lf 3178773) (lf 3178773))) (node (node (lf 270359) (lf 92369446043676) (lf 972891882009526342) (lf 270359)) (node (lf 1153027620231151800) (lf 91266713640998) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389501029) (lf 8117369107938839773192) (lf 8389501029) (lf 8389501029)) (node (lf 3522881) (lf 909820588183650346) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1677795333) (lf 3506557) (lf 990899676335603760) (lf 1677795333)) (node (lf 10994736881380117200906) (lf 9298023799943902789678) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 105015709368376) (lf 131405666967751) (lf 131405666967751)) (node (lf 13872528070710259417144) (lf 9002776796880513089548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706443) (lf 1135026965952036954) (lf 118759202062386) (lf 13892706443)) (node (lf 31339772796967) (lf 1004379691844468744) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 122609103339594) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105583) (lf 765693303735009300) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 85765396856856) (lf 891816087292264508) (lf 14429905047)) (node (lf 138001260044443) (lf 1099000914021089292) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 6272559592575707807752) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 990873289130475540) (lf 3359007) (lf 3359007))) (node (node (lf 1564827) (lf 7084387479601361141788) (lf 118760812642378) (lf 1564827)) (node (lf 1630279) (lf 990885382885965866) (lf 1630279) (lf 1630279)) (node (lf 8657936433) (lf 972880882732335112) (lf 8657936433) (lf 8657936433)) (node (lf 3260747) (lf 828755796904312874) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 118758665158698) (lf 1597573)) (node (lf 417827) (lf 783718697629237288) (lf 120960775422044) (lf 417827)) (node (lf 5436383241) (lf 114355585286192) (lf 5436383241) (lf 5436383241)) (node (lf 16846315699) (lf 9002920909869565952008) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 117660831105048) (lf 990906273405468720) (lf 5033517067)) (node (lf 855780147877691534) (lf 981897974504865844) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469747699730) (lf 1098983325056270396) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599027) (lf 7748461250260765179916) (lf 16980599027) (lf 16980599027))) (node (node (lf 114909770817673) (lf 85771570872336) (lf 8117450199120411656248) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 936853734980976648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 115455969452114) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 81370840170516) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 1116988373152940056) (lf 1098981670956892220) (lf 12550627467)) (node (lf 106115557187741) (lf 122610043224084) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274567) (lf 747672312182259720) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 801732000116785190) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3260781) (lf 97863783039024) (lf 10000343173)) (node (lf 127005875314855) (lf 102265856147496) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 134153237332016) (lf 14698504331) (lf 14698504331)) (node (lf 16980549875) (lf 9003001974662858768392) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094170578948) (lf 107214061076526) (lf 7248609328) (lf 1206980094170578948)) (node (lf 63225878454323) (lf 138550679928886) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832787653) (lf 107759119622212) (lf 14832787653) (lf 14832787653)) (node (lf 68727329366077) (lf 882782500026875916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 95667175669776) (lf 936849884542795832) (lf 14161207443)) (node (lf 66524816023605) (lf 860268902083624972) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353243) (lf 120953527591004) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 7453331363877431509012) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 1116998268757737496) (lf 945863680867319876) (lf 103914386186389)) (node (lf 1564855) (lf 882796792805621798) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 945830694041813000) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 118758396723238) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 936852081955274800) (lf 11208302727)) (node (lf 57727649128457) (lf 11677368366) (lf 57727649128457) (lf 57727649128457)) (node (lf 120960239353996) (lf 122607492759602) (lf 120960239353996) (lf 120960239353996)) (node (lf 16577880247) (lf 7748380185467472363532) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 13087719478) (lf 7305793456577180106802) (lf 1140973579)) (node (lf 64325524299827) (lf 138552290541646) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269854691524) (lf 108864469827654) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1153060609204125884) (lf 118756651925516) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537312403) (lf 8043645186436697161744) (lf 7453367414664683094076) (lf 10537312403)) (node (lf 1531963) (lf 945832893937762316) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 6789032397843495747592) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 972888580119150612) (lf 3375385) (lf 3375385))) (node (node (lf 221199) (lf 7084333436405832597532) (lf 9002947965552190685254) (lf 221199)) (node (lf 565315) (lf 122606955397162) (lf 565315) (lf 565315)) (node (lf 909359) (lf 6936804508817045258248) (lf 909359) (lf 909359)) (node (lf 3260741) (lf 990885382684278826) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2751668233) (lf 3408255) (lf 936857579513495600) (lf 2751668233)) (node (lf 12550758539) (lf 136351119769646) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1099000916973879352) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775325369) (lf 882782497342357516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842263877932630150) (lf 702640708586242064) (lf 97863783481394) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 1004393985495842824) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 118761215221840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056431) (lf 7748398204264028389396) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 963856087935844376) (lf 909830486070214716) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 81370236190740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 7231790284410349322248) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 765703199339659302) (lf 3162407) (lf 3162407))) (node (node (lf 1564815) (lf 7600923335263932383260) (lf 945870278205522000) (lf 1564815)) (node (lf 127008023109831) (lf 93465736896554) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577299093589848621104) (lf 9002857859474782650376) (lf 13577299093589848621104) (lf 13577299093589848621104)) (node (lf 3440975) (lf 8117450191423830261802) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 93465736970282) (lf 1204363)) (node (lf 15302197380) (lf 95668786282536) (lf 134154915053676) (lf 15302197380)) (node (lf 1477237857751449608) (lf 14497079344) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 66528306159669) (lf 936823496532164616) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 118761349333040) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 14362001460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1004411581708681284) (lf 14430134419) (lf 14430134419)) (node (lf 16846315739) (lf 828739304498331660) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155233932) (lf 6715371526736136437776) (lf 7674737348549831868472) (lf 936836693155233932)) (node (lf 35737953558581) (lf 122610043125768) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 122610312216668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 6936777493816350752788) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 105557411659800) (lf 8117459212916736180292) (lf 1286173)) (node (lf 139100906021021) (lf 81370840555540) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 7305676339897124077576) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 846767996659007526) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155205) (lf 3375473) (lf 891813885987192880) (lf 1155205)) (node (lf 819750800968704134) (lf 9298023796645367906344) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832771275) (lf 1004403883919212594) (lf 14832771275) (lf 14832771275)) (node (lf 16980549861) (lf 6124985642184786214924) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537246859) (lf 13087653934) (lf 7231952437086679138354) (lf 10537246859)) (node (lf 133603213631667) (lf 119859250413626) (lf 133603213631667) (lf 133603213631667)) (node (lf 14161584277) (lf 107759388057668) (lf 14161584277) (lf 14161584277)) (node (lf 139105067245789) (lf 891789699281633292) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7748434236364146507923) (lf 837748699420852240) (lf 945857083797553208) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 105012756086796) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810589) (lf 7248609375) (lf 1810589) (lf 1810589)) (node (lf 3293453) (lf 846758100785922068) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 14630469656) (lf 1098997069488488516) (lf 121506572181645)) (node (lf 96716463925156082222497824) (lf 1004417077253636134) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 74774038839304) (lf 7181262891) (lf 7181262891)) (node (lf 3309885) (lf 91266713714726) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11208417415) (lf 3473785) (lf 103361072824368) (lf 11208417415)) (node (lf 11342766217) (lf 9150404811357684154414) (lf 11342766217) (lf 11342766217)) (node (lf 61028197556295) (lf 1004410481391730744) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 9002758782482003574796) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 1116999922454822970) (lf 882803390479368242) (lf 5301723147)) (node (lf 64325255864341) (lf 136354072559706) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269451923604) (lf 936859779543466058) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1007735) (lf 76973062553612) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 113259361976336) (lf 8117450201319434911804) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 1004423672578670604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 7453115184498247565320) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 936830093333495828) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 819740897712701468) (lf 118760544239686) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 860290894329774122) (lf 1614019) (lf 1614019)) (node (lf 16040943791) (lf 8117396129536604045320) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 6789203553321033809962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 756683911430455428) (lf 107214597963811) (lf 108858631045168) (lf 756683911430455428)) (node (lf 1053944579064422538) (lf 864791188308672564) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8781650092566125265038) (lf 1004411581171810364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303956054201) (lf 945832893065068556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 26939175837705) (lf 819734300642705424) (lf 7305757431078695960632) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 860285394489851912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 114362027933776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 765693307761541140) (lf 2023647) (lf 2023647))) (node (node (lf 10330428896601853558792) (lf 783718697226534936) (lf 936852083566051388) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 860290892853379092) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 7748299118475156291592) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 846767993437683750) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 8043708243428550230044) (lf 990906274210873424) (lf 2214830105)) (node (lf 1035945575865442498) (lf 105015306240048) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679251) (lf 8117450172732132589576) (lf 7852679251) (lf 7852679251)) (node (lf 3162451) (lf 891806191687614506) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 936842187961401386) (lf 155655)) (node (lf 4362346513) (lf 9298122869240100470812) (lf 1098992666073202768) (lf 4362346513)) (node (lf 5436399685) (lf 107764957872176) (lf 5436399685) (lf 5436399685)) (node (lf 16577896691) (lf 972886380290555912) (lf 16577896691) (lf 16577896691))) (node (node (lf 92368641532036) (lf 85764256006168) (lf 118760812396592) (lf 92368641532036)) (node (lf 12617859212) (lf 12482723892) (lf 12617859212) (lf 12617859212)) (node (lf 5436465169) (lf 990895278490615868) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315055288) (lf 1098955282677366796) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072136) (lf 1134986279256260624) (lf 8117414170323392626744) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 882780300131205128) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978131) (lf 122609506025552) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105473) (lf 882786895388868628) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 11274616856) (lf 990910677894529084) (lf 6107389979)) (node (lf 35738221977629) (lf 909808494965243924) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 9002677715489687502856) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 945847186716229670) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3228003) (lf 882803388063301680) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 864783491727261736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 6979838000) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 112434676557187077582389300) (lf 9002956938666584981512) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 120960775323696) (lf 7453250302387237781643)) (node (lf 4362477609) (lf 105565330604086) (lf 4362477609) (lf 4362477609)) (node (lf 120410953375891) (lf 945863680263340100) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 8117414146134136815628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 9297915697060171284496) (lf 9002902921859335503928) (lf 5570207763)) (node (lf 35737953558553) (lf 122604674154504) (lf 35737953558553) (lf 35737953558553)) (node (lf 191323345494106) (lf 14497079404) (lf 191323345494106) (lf 191323345494106)) (node (lf 3260675) (lf 6936804515414115024916) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 12214255640) (lf 909834884116725828) (lf 33537050976269)) (node (lf 1135012671898730652) (lf 1098983322371915796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1108016365720617126) (lf 801715503818473480) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359031) (lf 909818391173873702) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 990893079265738800) (lf 2617319431)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (node (lf 14832771269) (lf 1004411580500721714) (lf 14832771269) (lf 14832771269)) (node (lf 8121147447) (lf 8117234002149041668108) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537279629) (lf 117653515960355) (lf 9002839868166017318962) (lf 10537279629)) (node (lf 133053122240658) (lf 119859653066816) (lf 133053122240658) (lf 133053122240658)) (node (lf 16443449541) (lf 1004418178912763974) (lf 16443449541) (lf 16443449541)) (node (lf 141304224522429) (lf 936825695286984716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29138736029701) (lf 7084369458605781860368) (lf 990893080071340088) (lf 29138736029701)) (node (lf 136902151184567) (lf 1004403881369075724) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 134153237332076) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 972885281584218132) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939724) (lf 756690502795198492) (lf 1098986069003403332) (lf 8117414157133615939724)) (node (lf 141300197728441) (lf 91266445205542) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846250155) (lf 7674647250169005228040) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 846770192460939306) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1140924423) (lf 3375485) (lf 936856480001851440) (lf 1140924423)) (node (lf 32438747488267) (lf 7896071250339426730030) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300615) (lf 122610043519032) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445950943288) (lf 972870987395973132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745239183) (lf 14362894422) (lf 9002947954557074407474) (lf 11745239183)) (node (lf 11363716799950764785684) (lf 14966128703) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104422856248672278) (lf 1004423676739420234) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 115457138689183988937637950) (lf 972868788909555732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 138548129792016) (lf 7674737350748855124028) (lf 14429642899)) (node (lf 138001394393259) (lf 76973062479884) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 630578721870413832) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 118757188796436) (lf 3473693) (lf 3473693))) (node (node (lf 1826977) (lf 7084369465202851627036) (lf 1098987168515031110) (lf 1826977)) (node (lf 1459221259480481796) (lf 1004417077522071594) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449944113) (lf 7453331357280361742344) (lf 7449944113) (lf 7449944113)) (node (lf 3162443) (lf 7674674290458467172394) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 945849387216158762) (lf 1106053)) (node (lf 105563922071696) (lf 136349911810076) (lf 990907373990936658) (lf 105563922071696)) (node (lf 5436399625) (lf 122608834625584) (lf 5436399625) (lf 5436399625)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 107214597963800) (lf 1098989367538040880) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 12885426228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 122608163815484) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 7305739392490930634764) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 6862891436130552741904) (lf 7305793459875714990136) (lf 88520417976457)) (node (lf 135801968418967) (lf 1004411577682149384) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357961242) (lf 1004423677276291154) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056889) (lf 945837291111579668) (lf 1056889) (lf 1056889))) (node (node (lf 14698127515) (lf 819750793317302296) (lf 990895279094595644) (lf 14698127515)) (node (lf 11658630518499585720348) (lf 945837291984273428) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1892455) (lf 972868788104249352) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 91266713255974) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 118759201587248) (lf 4630618117)) (node (lf 96218610196615) (lf 100066832859176) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 12818677808) (lf 15772278987) (lf 15772278987)) (node (lf 13724936103172250566708) (lf 1098997065461956616) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9887580933094851559428) (lf 107213658423336) (lf 120953259130928) (lf 9887580933094851559428)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 990899676537126980) (lf 14564352197) (lf 14564352197)) (node (lf 70926889558125) (lf 7305793435686459179020) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 909828287046959160) (lf 12013707411)) (node (lf 66524279136281) (lf 122604674187272) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810651) (lf 120959097700444) (lf 1810651) (lf 1810651)) (node (lf 3326211) (lf 828743702544842772) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 12482723864) (lf 936856481612562500) (lf 85835946946058649289785356)) (node (lf 516143) (lf 1004400584578973734) (lf 516143) (lf 516143)) (node (lf 991337) (lf 891787497708060680) (lf 991337) (lf 991337)) (node (lf 3522871) (lf 945847188192903206) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 882808885621522480) (lf 4765048839)) (node (lf 57727112241161) (lf 864786790262145070) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960239354052) (lf 105015306682418) (lf 120960239354052) (lf 120960239354052)) (node (lf 16712130775) (lf 6272640659568023879692) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155205) (lf 878304194132918326) (lf 846774593460338738) (lf 1155205)) (node (lf 31339638579221) (lf 117661569302606) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832672917) (lf 108864469794886) (lf 14832672917) (lf 14832672917)) (node (lf 9445872513900345000124) (lf 945832894810177548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182836929063844724740) (lf 102264245534736) (lf 1098979471933636664) (lf 10182836929063844724740)) (node (lf 136352328261814) (lf 1004411577950584844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 6124949611188743929864) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 972886381095862292) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 9150341751067296202780) (lf 8117504250012521594950) (lf 270351)) (node (lf 9445602264933595545760) (lf 122606687453222) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1639378441399517284) (lf 801715507442368520) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3547567) (lf 936842186350526506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 107759119401008) (lf 22541666230281)) (node (lf 12550791339) (lf 113261375242286) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 101162318291000) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872528070710125199416) (lf 801717702841729036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745222791) (lf 16644595832) (lf 1098997068280528946) (lf 11745222791)) (node (lf 31339772796951) (lf 666607518017028104) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 111057922941002) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105567) (lf 6567806583544469602324) (lf 2105567) (lf 2105567))) (node (node (lf 963870385950048390) (lf 819740897712504856) (lf 891816087560699964) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 1004393986301149204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 666607514862911496) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 81371109064724) (lf 3440927) (lf 3440927))) (node (node (lf 1826971) (lf 102265050841116) (lf 118760812675146) (lf 1826971)) (node (lf 5839118407) (lf 105014769811498) (lf 5839118407) (lf 5839118407)) (node (lf 7315529777) (lf 8117414143935113560072) (lf 7315529777) (lf 7315529777)) (node (lf 3293515) (lf 846770195413827626) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 118758665191466) (lf 1138823)) (node (lf 1384581) (lf 6715398561528040243240) (lf 120960775454812) (lf 1384581)) (node (lf 7046995977) (lf 122609505796144) (lf 7046995977) (lf 7046995977)) (node (lf 16309182643) (lf 972891877848776712) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 1597464) (lf 114356189265968) (lf 9597722763)) (node (lf 1071961176664260774) (lf 13825065012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512453668770955282) (lf 1099000917242314812) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599019) (lf 972878683977482252) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 9150287701274697891856) (lf 882806689014251576) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 936823495659749384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 122609640243282) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050817) (lf 81371108605972) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 1135002771930857496) (lf 1098981670956924988) (lf 14698111115)) (node (lf 139101174472891) (lf 990873288258060308) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 9002758780282980319240) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 972878685722312742) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122437) (lf 3309933) (lf 1098976173398310960) (lf 1122437)) (node (lf 127004935774343) (lf 9297996775047603634216) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772246155) (lf 134148203995184) (lf 15772246155) (lf 15772246155)) (node (lf 139104933028069) (lf 74774039298056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094371930116) (lf 878301994572759086) (lf 134148204068912) (lf 1206980094371930116)) (node (lf 92487031301390908245950482) (lf 9298276005921082507318) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482323) (lf 122608700686404) (lf 16443482323) (lf 16443482323)) (node (lf 68727329235005) (lf 9002893890470824935436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 9150368766067990708240) (lf 936849884811231288) (lf 12013756563)) (node (lf 31339638497305) (lf 666609717040283660) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832853149) (lf 122610311331932) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7674692292762348781588) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1135012667535654936) (lf 945863681135755332) (lf 121506572230805)) (node (lf 1564847) (lf 1004410480183771174) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 118756382998536) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 118758396756006) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 945859281344233520) (lf 13355786375)) (node (lf 57728185999369) (lf 1135002771930906670) (lf 57728185999369) (lf 57728185999369)) (node (lf 120959836651660) (lf 1099000916571226162) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577781975) (lf 972868788372684812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 1116999922186387510) (lf 7674728338052042227762) (lf 1140973575)) (node (lf 64324987412501) (lf 119861129461846) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679371776148) (lf 108858899685446) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1056887) (lf 990868890815528972) (lf 1056887) (lf 1056887))) (node (node (lf 10537312389) (lf 105562780467216) (lf 7674728343549600366652) (lf 10537312389)) (node (lf 33539064487979) (lf 118756651819020) (lf 33539064487979) (lf 33539064487979)) (node (lf 827459) (lf 6936606350433440595976) (lf 827459) (lf 827459)) (node (lf 3408153) (lf 909808495569223700) (lf 3408153) (lf 3408153))) (node (node (lf 778267) (lf 95667980976156) (lf 972892981521170502) (lf 778267)) (node (lf 581699) (lf 860285396771553322) (lf 581699) (lf 581699)) (node (lf 7449960495) (lf 7231952413996934955016) (lf 7449960495) (lf 7449960495)) (node (lf 3293509) (lf 93465468076074) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 945864778902454320) (lf 79790579942186610048679940)) (node (lf 15772115115) (lf 138550143057966) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 882810542942093372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956283609) (lf 891789696731316236) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187857) (lf 756683904919994384) (lf 1098976173398753330) (lf 1187857)) (node (lf 65424767508503) (lf 860280996443275272) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 122610043715664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056415) (lf 972870987932844052) (lf 2056415) (lf 2056415))) (node (node (lf 84626873552489231146975240) (lf 10469212184) (lf 7748569363040101335100) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 122605479002132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 7305577260705321746440) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 765703203097755686) (lf 3211559) (lf 3211559))) (node (node (lf 1826959) (lf 7896071240443822080028) (lf 118761215295568) (lf 1826959)) (node (lf 118211393151111) (lf 122606955888682) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380159482652917808) (lf 7305793433487435923464) (lf 13577380159482652917808) (lf 13577380159482652917808)) (node (lf 3457359) (lf 882798992432857130) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3293533) (lf 1098971775352242218) (lf 1597579)) (node (lf 1368103) (lf 9150368779262130241576) (lf 120953527664732) (lf 1368103)) (node (lf 1477237857751433224) (lf 14967046192) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 68727329415221) (lf 9002947931467330224136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624270987) (lf 878304192388087836) (lf 990907372917112880) (lf 13624270987)) (node (lf 3288719401) (lf 1135024762163740724) (lf 3288719401) (lf 3288719401)) (node (lf 16309248211) (lf 909834883244310596) (lf 16309248211) (lf 16309248211)) (node (lf 16846315707) (lf 7231970430594467725324) (lf 16846315707) (lf 16846315707))) (node (node (lf 936836693155233928) (lf 6862945479326081286160) (lf 972886383511781432) (lf 936836693155233928)) (node (lf 31339772813353) (lf 990866691188293640) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 14496366655) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 7231925398996240449556) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 426008) (lf 891820485338775620) (lf 15944730714125)) (node (lf 12953559197) (lf 122605479460884) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 972870987127537672) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1220741) (lf 3408241) (lf 909828284765110320) (lf 1220741)) (node (lf 1035927981531660455) (lf 113260972589096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027415693) (lf 860290894866645042) (lf 14027415693) (lf 14027415693)) (node (lf 1135043461982863588) (lf 666609713886167052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155211) (lf 1116999921649516590) (lf 972878686527619122) (lf 1155211)) (node (lf 133602945163411) (lf 138550948364346) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443400341) (lf 122608700719172) (lf 16443400341) (lf 16443400341)) (node (lf 139105067245757) (lf 9002902897670079692812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1220629) (lf 864770297587728400) (lf 945857084065988664) (lf 1220629)) (node (lf 66524816023593) (lf 76972189679628) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 14966161512) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 846758101054357524) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730837) (lf 16643981336) (lf 990899677141106756) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 1004418176765280294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 109412288176133265261412394) (lf 1098953083654111240) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326269) (lf 1098969576328986662) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 103361341259824) (lf 13355901063)) (node (lf 101716168335497) (lf 7084387489496965791790) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 1004411580903374904) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 765688905688498188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723143) (lf 1135014320964337722) (lf 882803390747803698) (lf 5301723143)) (node (lf 64325524299797) (lf 138553095848026) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269854576788) (lf 945866978798223434) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1007711) (lf 1098955282677825548) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 117657408552976) (lf 882808888037507132) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 105012756545548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 7748263089678137262088) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 936830093601931284) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 837755296490618908) (lf 1098997069622706246) (lf 1319067)) (node (lf 1630403) (lf 882810541734133802) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 828737105206640648) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 972875387455815722) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 783705504496336912) (lf 108858899480624) (lf 79174032212100)) (node (lf 1548459) (lf 12214255668) (lf 1548459) (lf 1548459)) (node (lf 8781650092016033906830) (lf 909830485197799484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284696) (lf 118756651433996) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 44531361882121) (lf 837748699420622864) (lf 7453331383668640809016) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 1004400582565707784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 114356189388880) (lf 16711885015) (lf 16711885015)) (node (lf 2023615) (lf 9002776801278559600660) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598984) (lf 92362466721816) (lf 936852083834486844) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 882786897200971796) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 972858892499451912) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 882796790993518630) (lf 3457321) (lf 3457321))) (node (node (lf 2214830097) (lf 113260167282716) (lf 990906274479308880) (lf 2214830097)) (node (lf 963883583311200390) (lf 122607492284464) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852679219) (lf 882780300735184904) (lf 7852679219) (lf 7852679219)) (node (lf 3195219) (lf 891806191956049962) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p37805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bfa960c61725ad4a461ea9290a5730eac95c52538a964b0229cc53924a50a5e1db8296853b0edc14e447f8a9e11fa28cc54b0a3110e61f0843888f3153c23c44778a9e11da23ec54f08f90c4e1da8312862f0ed418b4319876a0c621bbc3b306ed0dc61d9837086df0ecc1b744ab87c612aa201c3df080513f62a684fc89f7153427d44f98a9a13e2188c3b506210c561da8314a49b0ecc926440587be1012200c3df08010ff61ef83fc87ff0f7c1ff44f58a9a13d227bc54d09ed0f361d883cc879f0ec41e743cb87620f2a290c54b0a4114762a5851c8a37152c28d451f8a96147a9a7c3df269d4d962c592daa5d3082c974528b8a9a4a2a94cc3b525314d8e43588690d751d6642d8758853308f4121859f05314d862b7863e8f57216c3d5535f84de0dba9aec18d03814d6e11e823f26b3003c2b2821ca6af1f5c427535584160f429a9c751109d4d462d18680a69f01842d28404a69b03bc0758022a6973c4c82d81a71d0148c60ca92308ed71f3c3b553498d360dc242cc85b10b14d1e6f88d65034e360a6a6d347269206ac0d68d4ca69336040d38d62a68f35cc6ab81a91bdd4d1637586f30d954d0e0c581f8a6830f842e48578a67f26fc522806f12c90dce1d98372a67b00dc02a807ca67716ec047856304d620b43c4c7c10f114ce602a8242a66f168c2cf8704a66b09bc1b842b7842a0ada535c2a514d54cce34d8372a66316ec10992a4907b1c5c1e7478b8bee20f43c5532f81b20a4217cc5990c020be42b182290e6220b21bac3b306e94cb61d9869b06e94cae0c681c6a6531c2431086baa64f0824062811c85370edc14d53258762082c1e5532395224c6a134c213011e09a2990c5bb0b7a469a98fc297263b17842ee8578a637084c047826ca6334c648dc841123354c6620b840b23b54c5e74b81751c894c5612d831504894c4e21c846908b12a46933873695032aa49898a9114fa0d045404a91864e0cbc5485313955226844cc832913394c4601f8158a61f1bcc3748686a61b09541248e58a61736546de824b1c6d4c2638586baa60f3dfc127906ea60b0ecc304860d06ed498e1ec85bd24c64bfa981c02f25f54c061d986090c1a0dc297fc213012a09b297ec60b09ad4bee2c283e6a5f316142dd83d50426023c017826d0f020f9a3ebc8210fad4bde2c6804304394bd62c5863e8ea320843a852f3868618aa978c3d503524a4495792ef8fb21d4e3e08752a5db15b42b786a6a49f169492752eb8e2e1b42147c5d5075e0a9406c828ea5d30e8c973c71707a14b9638683bea5c708341e852e19cea0a1482752a7811e4a9a401c58310054b7e34a87150e094b761ef854f0a9a10123cbc09504d504864318796823704840f1811aa5b700fc10e52d981d2046296bc13b09550bf61d682fca5ab0f7c02d80f308094b4e180924ea5a3008c92a82bf06294b3e439878aa59b07940fa81188ec721ac3b146958d2e1a542bc52cb841a039c08f52c98b8217921e9c3b10e320d1c1e952c787620f4a962c20d02414b0e0c2851088f7153c079847aa5831a7424f851ca57f0e9436952bd87421b3295dc03b24e2008a95cc693030e0d7295bc54b07661a9438252b5843a010c01f84dea567185c09d82c6a563039c0e5c20d022d07260e481df03954a962b192a50b9d4abe16b812502a14a5605085710ada09f40c880228d134a548a146858d121bac34252ad833a0562955c80910e61d52954c6b30b9d4a9e01380ff01614a96418886310494a8e359862ca54303dc03f5295a52a451294fc03700fd444e2049112a53b173c94dc7d31067214c41952978d6a18b23c0d2970f011ca6394884d0c594a6632d816d06291f9e3f3929790c61f4294ac5eb20894a4e00b801100fd4a462c3803107cd4a3e30a86a505914a360938150a517196c0b684f8a513041c434886b0e851d3e41d874ea50f1f9c4318736a50b06a405b528382be1914940c17f24ff19b493ec75d1046217a93dc1e303c20a6c37d8316a4f30eb40ae864705fe19b43d3887310a9021e34c851c810b021c0078084860f0c1c93bc05d048549d69388158a4e716e42e75271825a04ac0fc526f8f2e218c424447b8bc611ea936c3b705311b562a785e308fd1b4e36986e90da91df62a7847a8e631cc43be526b8dce17dc438883d90e620f2934c8490fb7218c3f3471f8e3e1f6a933c8630f01200e35a85ce8fbb1ca440147238e461f72932c7eb10a62002931c42724c31cb43c3525f8b9e49763f388631061496e22490548eef21943bb47ef8b1a471214ac3b705291cb639687eea4b31ddc43287828eeb218c3ba478590a61e123a3c8450e8d495e0b3816b004549560b4816500450f461d883d0a4a71a640c7851ca4a303641508106a49f0184121524d872a082c1e8524b8f6221cc43343c187520f02924c12f058d491e03c807b00452aa69238aa906760c8c4d24aa9a48e2aa419089b4a48f0cd418e83331351491674c80fd1bb9490e2f885ef22994906097923f8c1a0b1a91ec1e103d2071a91dc57f0cc6189291cc1e303d6071a91bc409082e381a91ac301069d48ce2b782bd048948c637886e904ea0dd2917c2a3125b0aac496522da45a17bc2f4905ca45b417c2f89192a45748ac81a85f121e948ae2f785e9206548a619983351131489e02c805d03f1489615182ab126d) (ReplayFast.packedGroup 6 0x4400b8082a88f08141c4870d06660efaa22c3b3031a07e2a21c18d06e951060c784330a3d50fe03893caa87b14f40668189004550ee2418ad2a87325942438ad2a86f178c079847ca6ef03b49bb540782c6501aa1ac1bb24e150c6a1883c0a8670d7ca18c7b30f8950be2a086d0a85b063497f52cf840e0a3c38992cf0f860f0aa15c43908ad50a607782390535509e15a82b30e4e1f7424b53c583fe051403893c5030103ee24c84f881f3060c1d581ff01f606bc07c80fd0eda1d640bb40fb8eca1d843ac872f01f605daa0fd41f03260b0aa12c047045150262f19408a84701c40bf541fa566507c1625421828a07f40d847ad8eba1eb29fcd3f90361507e30a851ca83b00d403f541b82ca0c42995c0d107324caa0c4c18902aa070aa0cc2b106b9505e3d08756a82b1e841745413825e0b0aa08c16d09f5503e25584dca81b4d3414d5405a80a1264379851ca8170f8c1f0851aa81303cc14d54078c920bf2a02c4990a3613e421a9256a80710d40cb851ea80300d403f93fd803205629cdc42d27f91fd69cd87f4a7ff09fc98a531fa63e041a9fec6e90dda147c9fdc1eb0ef91d9e083876703614fb61a292c70dd61bb49f653758a5e4dd29fcc7690f6d1e363d9878ca7ef1d643b653f584820c5a9f9c0470b2e4a8a9f8c27124d94fbe1d587b10e5e0d740ad82af06294fae1168297052a1bec9f553ed845a0a6c9f5c1f1062d4fa62d2806108054e961c993a4a7cf09bc98ac0f326294f9605893e38e7e1f629f0c72b0f0d4f7e3f58724a7bb1be436853db818e4b629ecc6a327af09dc1ba53bb87664eea9e8c0352552008a9d3c27527a14e969d3826f07a2077c0f193a4a7ab1bd49c153d383c60f429e8c2bb00454f3e0c4818b248d4e860c193a0a79b06240c58022a7430e149d053cb82ba05fa9e4c20d25cd4f1e0c781c6a62716cc0399312a78b1d1408353c38dd61bcc36853c18b9e4efe39f8838a77b194c38244638bb2118a9ddc69f06e64ee63088704a76f082c99553b5a6ce115a9d9c6ed05354ec63968770a75f00bc05a53ad80ae01fa9d5c5c704f94ea63518374a74f09bc37486ed06ea07ac9c153a5a7061bd41ba53a383064e86347835ea73f098408d484d909a1f129cec82b2737202c274539980e2041a9bcc18f26f10336066815703851d163ac8744a72f0a3c9cad2cf0e814e4e1df932f02fd4e4692a8316a71f0384232538d818602ec011538b8c92058c274538981b6119420885f6a70f1a7c0c882c106ed4e16073938384de49b2437c43908a51dae3b5886ea7030154120537f82be05fa9bec18f0a3d4dee0f581188a230614292868d0a211f8e3f1886ca6f310b428f53778862029a9bac42d0db30664352851e8bf3032408e45f58bf21b642fa537384024dc638983c0a6df1d243e5536d81ce49b29b5c03704394da60d48f14a6bf032422c533b8ba60fbc23253358f9a211a997c75d0f954a169428106a63f1fcc3a053158bc649b2989c107250a17da3b3c7470ecd4bee01b8082a5e31f743ea52e58fae1dc2968c7890ee54b0e8258fc520764be473852af84164b1a954c05100a607e2951c72b0ee120b60ee882ca50b1d2c423527b8276185c164527984264cea931c3e12625494698a824090f70ed496842f984220be243cc3b7263d21de016928490eb160c95148738b064aa2438c32f24f121ae1d9935e90d302549314865875e4cba431c3b72669216e1d492e490a70f5497d484580624bc23cbc5bd0f2d208e2a292c29043079493d481580624aba1e1c3a9078509b6109826c84d7084c135442b87b210aa3e7c20724a10bfe1d682fe8453084411442278422089a112c211044908ae108822a85230ebc148442787b2109a17dc3ad05f50d6e1d5835a8573085415c43bf87520efa1dec3a907790f9e1ea83e6892b0f6c24a43f387ae0fca248c3db0921124e1ed84928a23151428844638a92118a3b7c7cf0edd1f363e787cc8f731f3c3dc47af8f9e1eba3c8c7cf0f211d7e3e7875e8e971f3c3a541dd904607723b4c8230ed11fe641187f88fc7208c40a474990461d223e0c8230fc51d76411875c801b1f0400647bf8f821efa39fc7c10e7d1cd63e087348f3b1f043ce472b90421caa40fc821103d1cf6410873c900b20844024843908a210a3fbc8450fed1dfe422877e8f47216c3d1480b90b6202a2dfc86b0b7d213643588688f6721ac3d947a190d61e82414c87310511cbe439872e902321cc408480990e620223f9c8730fe51ec643987b08f4f21cc3d3483b9076213240ec83b1039206e429881a8fd7214c3f5479590a61e5239cc8530e711e4e4328792904b218c412471d90c61c723fec8630ff91b9e43d86e6905f21d4373482d90f21b9a415c8770dcd20a643886e68b7f20bc2df45639052158a413c8270ac5209641285628ee720b42b147719056158a0eec77103b91dbe3b981dc8edb1dbc0ee472f8eda0772006c72f00191cae395800c8e4f1c9c00647258e4a0032390c72100191c7638e800ca6cf10e49a4c46708b10d661d5835886bb0eac1ae435f87560d7a287c5450a1d139e2a384e689d3151c27444618a921182232c54908c910961ec842488530f64214442387b2108a24bc3db092d4cf61d99348810f152c043533384ba4cf241ec3b110794bfe1d99332a5a7169496952d78b7a)) (q (ReplayFast.packedGroup 6 0x53c61458226a9df04c425554ed825e4c42a75c3e3258153a632e8500969f2d3c9a78b38a9cf015c1ff54e58c8a057c388834107861f1c3ac880b10b205fc27484110cd9538e352819906e9180e301868f05714dee0ef937aa9c31ecc1ae54d58abe125a3a7c1510e9e1cea40fc127035214145e584970ffa1cda296c873106e207c0d486b30a5952f6402879aa96b1a6428c54a58ade090aa50c09101614a5e0c78520884f02442dc842699fb0b7c67e81a7109e1d44946525f882247726a3c301048535062cb9424999f1ddc3904c9586020b1a641c753029d31de32d944e98e702442dc925f084d310e13a819506dd1e563ca877898334bc41f34bf9957e0ac455a4be9857220541c2862c97bf1c441df8bdd969219a25d3c72f0f852e861768c6c96fb04a4302849696d7002415c4b658b76173a5a4c7cd10c12d1641d88348f770ae409087ba9677054459ac74f0faa0f9a049c2110126012c0064b3187660ed41d88a7b14fa0df44ee4b038a0a125a465c71d0e99189e94b88370b9d088e58283b3076a0edc66a8d2f05860b14a43801d0ae609f41118c43174e2dac5fc8285192a30d4145832918e6098459884171a810ca61db83b105b25352111c3b3076a0b0c1628573076e007413e85fb02462d946978cd5297a2c145818b3504460a145a48b3b167a0a2c194422399aa34bc5b283b507660b142b983b70586007413e8b03166a17ec09194bd294a1be437886cd04462f7c5f48ba117b9088e16e8b050b76088c35a8c7706520a2c601432980620b741da83b70762292ca508a4e84472c1410883b5076e0ec452b8a931506232c1118329104a21243134b35960a1be437883b7166a2dc414286cd16fa2dcc16d8b4496072d9466a8b0316e617ac5cd4b0387660ed416182c50ae60edc00e827d0246521c5b28d2f297a529458286f90de22c0c5a48bdf050a1b3463b8ccf180d2d1635a828b14ad2c0e58286f90de20edc5a282850d9a2c0c60c8c8317d2333e14582df0d6a295a5a2d4e316892c0e37c86f10d9a2e8462c82611606105c6464ba180620ecc1d882df0d6a33f45448a93109e0df4a5a4b659a5e351c66a8cbb17422d94a728c6d05ba2c141d983b5076e0ec41628573199e0a145f98c9129c230baa72d48704c22cac20b8d3aa9c70984575841716bd538614594d58776293aa69c7d5252152f6a5e85870b0632eaa5ec3b3076a310c2c2949d1a8d52be2fd82c4a52f1f5c9484d2f87660ed4a4e4d038b76173c1c292d699fb17f494b4c43855e310a66ac3b3076a504a667c3b3076e52f2606c6630c552eb62dd8872964702442828428962b12c43434b0b8122109a582cbad199e2c14a718b5f29a6009c5914b05999e2eb4a578cd5160a00ac5854b05960a2c5467e8c28962b2c145d694af162a53946064b1599aa2eb4a5794d5082210342248b1499ab534c5d64b05999e2eb4a698b0516ca009c5954b05975a52bc58284491a0634ec2068cd4960b2eb4a698b0500562caa582cb051759333e5d68ccf1a5e538461794e7160b2c1465954e78892340c2f88d3aa9c32eb4a5794e729a6538461454e79a5e333ca72c5eb19fb32cc22485ef19f934be6678bad29a6538c6598b23185234ec5af80fd0bde33f4223843b1a5e33a42dc809101621cfc41c88731a82131c69054e3975a534ca718bad295e33542088b2aa9c72eb4a6994af0bd65386606841115f5537e9df9272a9bb0154a0e54db8f0e1cf45e54ccf975a534c5d694af199e2c2aa6cc2a505562642667cbad295e105c2058ccea9af1acc9394c998b7a4b4496b4b05a95e3264a698b04a9ab3264582c4111609534e12e9482a9a31eac3b654cf82521c72a66c1112839532e93e817aa99320ec31554c78cc62a8aa62c63f2987132c34354c18ae618fa585cb2308122c2aa5fc2c5058615bc660c0190489310e1d983b51982527462154bd813609f2a5dc08f016152e62e480a504f952de2dd8824a96b1d440a854b38b7a109aa58c25b25b552be1da83b7295b16940308244a957015c20154a9812a16f421454a7812202d2a52c3b3076a04ec30b82caa94720cc2e754a186520c9ca4f52f38bfe0494a5082b70f3604843a8884925e6053aa50c32b065a527e0a793530c55527630682c4a93721cc9df80b4a6372a4c1518a569797023c05a4bc58b764c6a5d6cbcb175a17ac5e25499876a0ec4a4bc67b069d52561d8834e93bf27844ef837f13c92a161948a84a92718140948494a9231aa40ce83a6a91f0ed41d8834ca91b1bc41da86ff07620d34340548b806e52262c5821ca90f0ecc1da82c5058615a4a42c0130439520e1da83b72903015411e547f8712216a414c3ab0d1e20a2a3ec7a70f8551ee2b78401095312a427e53b98c2a4ee2a3cc62122714fc6011934d27e151de31a863d263951d6936829b04e608c42bc54738c8a1992a38c5d509120a942fb446381c2118aa37c0c70412071aa36c1990d4a1472a35c0e301ca008a9b7d36f078551a60c1868f06b9519e1cd932ca8cb0e6c36854638cb20c62a30c39f07a1517e106945d86965152a2dc15f0c8a139aa2cc7ab0f69515e83e840b20dd515638c92c6a8a712c427e52bb81364aea17fc32f02ba191c17f5451835606b4722544f82da13f2a26c6450cd104e68c585eb231104d609c813503f1512e24c84f4a893) (q (ReplayFast.packedGroup 6 0x4f8c429445f8c0632dc049845f0a9a349425884c30996344c6998b9f0a0219ec6358175164e1dbc02b84e519a614142038ced087e34023b7c0931a4a132c5cf845f0a9a140433d8c6b02ea2c9c0198603196e153c1ff807f19a604442038d0089cb024c69284cb173e117c2a685010cf631ac0ba8b2709ca07cc37e854b0a9e015c02a8cd3062e0fbc5558321152913963b78ced087e1394680481390b220aa272c60309ca32da3b7c603196e024c69284cb173e130c69984b11a26049c28284932a1a34fa3b6c6b90b7616142e746038126131c69243f1985a33b20d0c5fd26a64a32049cd450dee1bbc2a58093196e0684692844d1a6612bc689844319da34fc36585050d662b7a0d0c093196e35140d08d2525de334c5b1854d03ce07bc2a5854f098212bc2648d331a262e7c0e181a907e233b4296c50513fa0fbc50143f189922e7c2608d33185a2fc469f85bb0a5906860498cb7034233b46928b270c0634cc5b181f703ce07bc2648b9f038606a421d8d01023203fc48a41a196c62c9c0138093196e351422f81e703de152c1ec809103420fc46998d25095e13246898b9f038617f428281270352228c24b806b0e4f1f7439343f18126545a0d0cb2716c6024c65b81f703ce340408c80ff07e206846998603898234920d0c5050342344a1f8c54b12c106862578d2481bb1c943f58426812735142c38093005e00c45b18b9f1a4a12cc68985fd034231ac06e82850cba34fc64782810d6a2fc431282b98b76528c42541a19a4a1bbc2a686fd063653fa06ec02b164e00bc5b186ef03ce098414283d106a5024e6a2858708be0f9c3ea883b012617f406e812703421894315814505be0ae46a2950b1a650ae61f387d10ffa12543ec8c8f0e7e0f5429e82b919da54742a78091114a27fc38e83f12a0e334a15ccc2d088a2fc45e58b6281bb03740d0c65d0a9a531206ecb9f1a8a024c2fe858707ce1f5441d86252a16530a049c0dd1a8a161c1f387d510761f4409087d908be2b9c2a685430a96344c1f192c118a2024c5cf84b31a49024e2ff87530b0e0f5416b8815024a18b431581fd030a180c15c82b70a4a143c1c2815d1026205c3d587b90ede0bfc04993a281bb35142c383e70faa20ec3ec87530fa204841ea845f15ce15342a594e91a260f8c9608c51042a17fca8c8d331a4a12cc5cf82d7102a049431581fd03420adc2a685430a96153c56b8ad102c6516c06e880b0ed954662568d24a9d335142c383e70fa21ff42fe8497024e2e7ca7494c3a98634caa74cd450b0e0f9c3ea883b091e17f469f85230b0e0f942a686b30c4a53a426a55158fce214aa86c5b910021f743f587d50852000442955078a9a153c9a783ff17920114108800ca5bb015c96e54078b72141421152ef8a9a153ca7347298e521f52641cc830fb129ce1518a72985b152c2a78823814a172421c47318c1a0b22272c4072a19138e016812707b64bbc981445f8e6230b429195150d52349426284c1095a130ca8c8b9f196e344c6a28127006217f494887d10fb21ff43a98497029e1a3416e82d718d6117c6768823088a204c40b8b630f561f340d1940728fe269c4d983472a0d117e6168d252a3212b468984c31a8a17f42628b9f024e130465b92910fa21ff424b81852a2a1a343ed803107aa1cc4573854d0a86153ca8d8d0108962d8c69f81a301221abc213845d19a64d3c5e483ff0422011438e445d89ca138c22f845d1059546e6168d25098a2e7c2618d45095a344c09384c1196e00c494887d90ea6053ca8a9519071a323c240951b2a3b0a145b1551b884202a42295519898a130425684c3173e32dc6898d4500624a4409392eeaa2f111c65b40df8986349206ec0dd01be1c72a8acc2d0a762702a61c4c51a4930b6699854b2986540c0f381ef185a5402a89c02f183130b6616951189963492616cd331a8a30b4a85c6b31a7d30b6a858d330a96530ca81870103ee30b413f839f24da26dc1518996aa1734cca61854b2a06079c0f780d1038d530ea618b9f29fa34cc0f381ef050a2d8c0e1950aaa1f15342a594eaaa1b334ca82c54d0a96153c1fe83ff0ada005c21c54c3a9fa530ca8286f703e61bbc37e93110d9604bc2c58639074252c4a84c319069d53f637b86ef0da14d4e9a9862ca987530ca8494fd1a89542637786fd29861a046a295079382267c31089bea987530c4cf550392ee26f429289c0a98b140469254c39a665424a8381f30dde1bf42c5950329860c5430694c4a987541c63586ef0dfa490462882cd191e0e7ca618a80aa0f31ac37781e70dfa541c4bb8c8f050a2d8c0d48b9f09964c4401f8687003a008400c92f510f62aa69638aa8aa1334cca828c6b2a0e323c1428b632a122e7ca85c1a912ed54260f986ef0dfa132c9888687025e0e8418a8a80aa0f0b641668b9f29da3142a82c6f70dde0e94368550383ce07bca80c1c3050a0712a7fc6810a0153f637b86ef0c361b2aa7dc11709194bbe977814aa9f3214c9f194a0a9ef1ce439254f589062b3a398c54d137516b62a6854b0a9e349458e85a90b5a106420b841119ee32b4664934f07fe0ff45e08045002e00642b6856f042210e42558ce31a16111c22483d91a3a34ac5ac85050b72009c04884290fe21cb4398800d0ee2350409381290bfa0bac5ca8c4b248234b2a79c0550105) (ReplayFast.packedGroup 6 0x131c2c9950f0b2a4bbc6638081024e165c2ca92ef0986228c59a8151035606a463e8c25850a2d3a59ac5511669020601285970b2a4bbc5dc80550d6209740168b4f019202025ffc5970b2a163c0f986fd062a2fac4528bff177230940148c81161d30962cb859517fe2ee40f986fd062a163c6128c8184ba4ce2612cbeb114a16542cb8bb117fe311c0928af5180b05d42ca85970aa2156c20b814f0b261d44263884f181a2c9a5ffc58f17cd2bd62a6854f161e4d3c57a4beb89961bbc2a686fd29fd2f9e2a6854f07f92ec62a6854f18be4d3c5d84b4f8a9a153c5a74b8584be4ce2564c21305161e5a475ccf7081a33223b7c30105891ac63b785ad81262b2435885ad0afa16042268cbe8b5b1ac425c84c51a161ac4564844b099e024c5c285ad198a104c64e45ad87b61bbc22586fd09a2131433f81f70a9a079c2a783fd07fe15942c7805725b60a141238281023e16b4a1c8d071a1232044758be6970b1ac426284cf15cb024c2048cac9593037c5724a73842615f4a5b46b181be024c37b86ef0d621b441428ac88d631dbc06f8a730d612da6145835714c12d062f58c0495cb2b240494a73812629cc564cb690bd62d02539c28514e62b242658d2b190a1ae468e4ac99a9634e435c8c9694e729cc35986b716d20a146494a7396ba34dc35a8285191127f616383768d631dbc06f8093170a27f435885eb1a6d27f638081f70dde079c2a585eb16d20a1414083d124da29cc56446b1970a15342a585eb0be22da43588d07050a0a0421f8c9317ee33c4572821307b20f8c96084bd13fa315465f85fb06ae160464c4be582f62f5699783be970b2d046198c25050a0a042be8c0517aa2e14609843f171b17a460b4b858b7649cc04a883124ce1f6c96b842906ae14145ff950f18352b9667885051a2d037e0498b8517ca037c5728b81087617a45c64be581262e1406f8c8f17ca12e45f58cd3098a342a669c5fd09a213146964beb97d617a421e8ca497d730b45f583d50afa084c2dd84c526061f4468c882497d713145f54be5991e30b46698be3185a024c204950517c93406359862499a7323c0498d011a2617ec4fe8cd31a5a32b42fd89fd1a161814625845f06aa4be2689cd01191e024c6568d131a33165c2ca8b769a2715f46764d01991e024c6808bf197e2302a680c093191e12cc6698d010afa33b42fd84cb1a32181497c8c5706aa0fc2680c0930b2e16542658b2699db0f542dd821319d9334e2dd82130afa334c1ea8cb71146343c2fe8ceda5ca4c0a669c5bb042615f4654859319620f6c35985fd254932de1ea8bad25364c0a647c4d3099234b42648c2d17d6134c26784c90b1a12f40548093196e323c6854cb78dfa134c37784c90cfe024c21d81f703ce153c08e94390bd6305a647c5fd07b616ec109857d0e4e3474a5886b31782165c9524b8581262e1406f4ba5848e4bda5c2cb8517491ac62a6854f0b2e16543584b85aa0a33642048d2b099232fa572cae508122e12635c7d90e7e52ea628c2e50f461ed25f8c5eb197d14360ce80b482c304bc0ac40df81be05842868093005e2fc4267802f0ecd2fc62678cbe8a1b037c0b0850d098a34aa5d4c2a514bd2e661f393e3016914360b080df012614342688b918bd630e25c4c5eb18351d9e2f58c0a8a1b037c0b084c50a1a16e4671450d812614342f58c128a1b037c0b084c5099e024c25c8523015207dc0f3854f195a14342f485eb00ca53ec60b450d812215f41f387d10fb21f4c2f485eb0fb61cfc4198c1b084e10a4a5080b51006143406d81ff0ecd2dbe2cb8047049e089a475c5fd0d6a4cc2358ccd9269e2f3a301c4170812104c66292ef1631058606f81610c062e0420480928c07111c049840d1719058606f8093170a4bbc5788161082e2e020b0c44702c1037e049860301be2e645c486b1170223ac5c28ae5a5de105c57848eb88122e02452c54d0a9e165c2ca8b6f269e2e12358cba901262e542bf84af172217f44528b850b2a1ac2452c54d0a9e0ff42c786b18d5a16e45d24161971a10345c292ef08322bc206fc603114a037c3588c51099212f404986ef0dfa19fc2a1854b15ca34b4685850511d62fc40b04c51914a180c06f86b1097a024c2648d2d0afe342c2fe80930b521ab45f8c5b91a552e7e2068cf68e4f34b43318c668d63132467146ad8a0a0f6459187ed0e5a1f743b8800b092d164e2a6854f0b2e16542c8cbb7269e32720b0c5050bfa15fc1ec8b230fda1cb441d87dd0ee2189424884970b22164c2ca86ad0d6205849ce450b87b2205c09487268a13142c284882c96ef15342a78bc1269e33225b1c03504be53ca593c54d0a9e2f449a78cda93fb15342a594ee914b180c0498d3913fa2294658857f07ce1f6439f8ce7012202a42a78451091a03dc0584ae78a9a1402555cb2114074bbc66649fd805e32c4452c4c91a39228e2a6854f0b2e1654415cbc3269e3332301c6030edf1dbc5d248178a0a2df23b7c0930bd62dda301c4d301bd117e30683f1825e0b2206fc0a908ad024e04980df102e180c65b845f16c60f541f893031a7d0fc622f882b1a662e7c3018cb716c600bc3ec873f0ede02d45f8809107e120aea888092902f024c40b9511173d205e22f8b63012606a406f8d32902b09849b5476f88be2d8c3018cb7005e06a45e544e59796)))) (q (q (ReplayFast.packedGroup 6 0x558e197833b1275252e4a58aa306422412ab0cd551d36105c7465243a48644dc2f59134aa5b54b48a65393840a4e4aaafd27b0631557602984fcaab714d4365555983320dda93fc0610481382e323927f1c15555e3d087a8813703ac04d547d8e220814a3e51bd9c5e486c20b91bca46f38ac91b8dfaaaab383c71c84091c05554e02f84f1080555461b182c8aa9b17ac8d8554baa9a552aaa7d1f70bd647e2aa6c5f10bde3dbaaa5cf5f0bd63d72aa4c48d1bed551e38486210cd15516323815d1059550e02a805306315506224811eaa7f496411347958f2a0ab2a9ec28b24f154ee18c834caa7311b40308400a8fb0bfca3e83be8f03516c3c09302aa6f486c7b282d721d5026e04d8294aa6b3b7c72482d71d11549ea93953383e2045aa98c411082e4682a97c20d258d54b688c84171bc154ae6c284171e954c2e12a930aaa531cf4a5055278ace1594381950d022e349407385e4aa4b02cca91c7390ef102de323866c816702dc00080b2a9f300bca7c5521882a45f2a8fc209018e045aa8ecfbf049238e2a8dd4a122e5210642c8840aa33112c08b551781ce0a52a88c5af1545232e4658150aa1b077c0f58116aa1708240e0550780ae1002a77c5e3254953a623692a4a9ab105c71a54c782a2002405a54c58412045aa61c1250a592ffe1808bff1a8d51d68d984171c3d32662448c988a17085428552f385ba4bcaa1fd31d28e9498e2e0926290f715dc43d4c0d8afe3032680c5831a0133b62c28cec99fb160c67e4e0b840650fa6a2ce0b1a8952de01783e6a947161493952cf85564b3a066c53d01994cee241933a9c0b05a47024cf18cb633c25d7c48b175d51ee1278d408953194c2545469870a51a2a20c53728814de629b9378a6070f54981479784261e5a2d6c13f0b5914e62a5853897932bd45e45007a00e0a2c7d5546183be07ac08e545b811e16ec135544f886203b423c54118cb650429f1c20b28c14f6e32382fca74709bca71539da3da48542829208a713063c28e535380be0ffa99cd339082a103c8cd53399c0e101c6fd533183d207840e152e58032059ca3d495d8912120c4ae52c18b8210e2952c59d08014a6e38186fb0a9a05ac27d919980b607e2702c233062d37e610480e503f137de6fb8df91c1610447024df99bee35146fc840d1bfd37de8cc8df6a3a3098404251999c1646647024df79a8a37da8ccce0b08324662702ce05235d382e20a8e0aa33f467c20484072409467e8f3841323a93e962cb82269c17105c20591d09c0b1064207919e9a8b351470d84091c09351620984071c1534fe20b840b1f4934ce9dc82c89a4b153c07481f89a3308140bd4d1387be169434a4cf1a89e05b425884fa912b22542bc4cd390362002662c37b06fa278a172c2b105c932662e980db0f961f243a487f910864e240834c8f87424f22644c5db0af1320606d84870ba61192623c42708b61232612c6ed0dea1b2a5e7c7150cfd2f0624580e90bf308342fc4baf84124f6a451c20b079d14b62ff82b681bf16440f381ef175e228c25d8bc116b2342c06f813f179e070c06f8d1d035215342a5854f173e10ec2968ce2979f111c69585e919ed2f065d788a30b220fb4475c44911d52c0e0938b02977f15342a58bbd8c1612aa5ddc2a9020d2ee633d8bb18c1a18fa5d7c4c71147228c57a859118fa10445844bab939a05145144b77a89a202442a4b278b162c9a59cc58b007a2c9e12d821c95eb16445938af4966b1414a6a8b22964f2c9c5df8bc10102131c2608bd1178615fc2fe8b3508922ce421d8bbb179e2d3e2dc86ac966b16442068bbc964f2f042c884af15eb10245db48a584c2020a451c4090b21164e2b4821c8b23164c2bf8b270b02323c2c845938b262bd435880290a9a153c64483dd19322c9c5d78b77098212bc45188a502ea2ec4640934f178654144d08bbb166a0a145a7827f103e2eaa4d0c2df188d22966448b77095e228c26083dd19322c9c5d7859315ea1ac401486ef0dfa4bdc452825b17621a0433182dd134122964528bb917863094a82874d17761ff45814c999912323e2638b76984b22940a581ab0352309459a4c898b262bd420b859097d719ec57345918a9a153c2c848a5824e04945f588a30c2e229259ac54d0a9e2cd22c9d2ef0b252fae2a6854b0246049c25588a2975f15342a585fd0bfe228c96088a48b272ee42c9856504ba4daa2c9c6ef0dfa4b745dc8593114a2ebc5d886b118fa2c9c3408be785ba531a2c9d2dd177201540f986fd055e164c18a825d0485164e96e8bea8103163c2cb85950b262bd496e86b10b2e16542c98af50102163c5dc825d26d631f42b48b2705ba0b7c16b8bb117ce229263ec25d29152ffe00c82c697cf1c040fb8bb918fa0c0416382c500320d849368244914b15342a788a48b2716542cb8b7717ce105c2c94be78b2a165c5f38bb117fe131c5934bff81020b743584be78b1e2f9c2ca8597190102062cb859501022ffc2c9858f17ce32066028bb8988f06ac35b81a0980b096c97b4bff8b2a165c040858f0a9a153c20b83fd15ea2fae5dc8bb384c200dca794bafa5de2ee412f80551a8d2cd663e934f17652296623934f175d020668c85970b2a2ec45ff950f01022bd435880291146049c60248a38a9a153c5df934f198d0206377854d0dfa53fc5ff8beb114a) (q (ReplayFast.packedGroup 6 0x14bcb1c42e385c658ba8e6d3391c2e46ac20591ccac53385c8fb8411239946ceb1489f8a18f385c8d5841723ed3d660ba8f5885c7122c64787c50dea1bb437d91b30da21b2c1bc839b074a186c064962b2a6612ec26984f905c6564cae2817528050b8e171825b1e9f450c2f5914485c758dc37d90c7055e3d3c1719618ac6f16741fe562b8df6032422b92c92c2254ccb1894ed24f6135aa99c1e12a6557e6072816900c546ce22391b2ab9b1594b1551b38f8a57c48d992a5246d46ce64791b3088e48daa26c017001e08cc92a8062a3671bd437686fb0b3a017c1fe84f92bf20e6c25b86cca18f5424131485785a6431a3d0d10d1e4e0b5c85d42e38e220b8c10283bf0f8e2164ae642e3ac6e1c4417187a30f421f1c42b91b3289a25d23e2c0c90f8958de151898cac171bd437686350d992b6637d8ad8abf31bec95280610032098c1649630a80758dc4d947c58a02085c10c94032bba57e408b951f041a1f12afcc0e501c64a94aba540382361bec074846d022e078456cc4fd2bf20f8c64447c5842e140437a86fb2bba2b64aba80e3022e07ec0f095672c1613f46129403095e115c96480a52c220a1cb188379055e0c6c3e255758a021bec92b956709fa12bc24c957495b3543428086f50df61674952955300c2585427585e52592005c13181170a42170c56c831b2c6207ec14382af06f21f16b1c95032c32581cb1496170e2205148d982e10f421f12b1cd6192c0e58a4b0b87112ae258de1518992ac0f2a3c56689f91366581c56351d9a3b248542088e28ac6b46248b484111bd921ee702887a8cdf56e433749f386f60e1c1c489f2abeb28444f189ff13ae51fcafa938eac6726cc0fe89f89e9f26cc5618ac513f22a3c1f781451e9d58c6af7834eac131bec95283fd00c213e413182192c120d3ab17c0c9023558b6143837304f9589e0979626ac57159c2f256298546275ab13d46b0aee0b1ab12d6212c47274c1c58a56abbb15c4aee56218546587e1c3838913b5584e38186f50e021bb4b09561d86ee0e9ab0dd1e1081646fab0ccacb054629d2b0bc2a314a92b6637a853b184a12c4263851d24c6115a232c60d25e902665698ad908ca2aca04bc099012e07e21b1c13706c60b0ab0ac05b0801584e99b8244ac23167c131560f89ae137c305863eac1b13540988158ac17514c2805609a7da0c6254dc33b144d2a5620b8d608daf2a5436b8a9aac0f05143b556058a5e1462af2c1e12bc9580e0a281fd0e121884af65601a4f60c523b5c68d0a4a06143b55415a82a215a3cfc79f05c557fe297946cabfb0cbc5254841908219aaafdc5af243157e624d84fcab3314ccacc55f78a461372afac7f90f9557ce2ce9538a36708041c383bea33f467c8d955f18ade15cc2f25571828a0e1c0fe9571077d57be12d8318aae31f1c3e587590ed255c23b5c1b10ed64ca2af6c15d0c8e532aaf5c1e109f157a618a831302d20902af3c0c70a7a046c08e94610312070c01a946aabcb07c408e4bdd8682511c3108bdcabc71edc1ae55e1870203e2aefc49b09f157762ba85e4abb7100463b55d9841203a4063848b02391eb60a282b102f61eb49ed55d7893e10b428c55d58b5e19b2ae9c03b02b1574629e81c8ab9f14ec3675571aae205ea433c8290d1e0e1443386baa7f351a41c2818327f157362d7866aab970d14a9755c98b5e02da644c5df1911570e0b695c318ed2f961998be4ab8f3cbc2f58f2cab8b3d9c2f58f64ab33127c9c446d78dae56625f2c20517c9570e30b8318ab7b13fcade55c186662a8a5f2c145070e2f92adfc22d0692098aadec49b2b7713e427a816b080156e61f183df09e94fb61f186170af120861a293ed045a208236bc64510122154336466fa4ae13ea335c66f0dae19aaadbc53b184956d68fb91ab08124732070c0e108cb058c23255b38d1a061435d876b036156c60ae8a5a88cb0fbc3248464ab5f1eac17e55a7ab4e1402ad6cd3f1f4156ae89a911d08124442ad4c4af09f9467e8cf91c7081a468aad3c49918ed56962c6858b239153dea7b80b4a997532c33455a394b60ac453042fb8f4e0beaad0d56708ad0d6e00e801901e90bee3d882fb05160d6aacfc16d063156761a38680a677024466748138dda1bec1a586808feb1a3440944658fea1192955c2091a49203e955817e901b123c09f84dc8fef05741f7864909d2203440787f70ebe4cec0e7817ea367467c8d9559982be5662acdc15d27b556661f793198c8a13a291bd319246d21c62d78870ab2f49c40b7559589062b0aac9ce2b0bd638b29fbd3f702f52f561028145070e2f540be5591826e07e2ac7c6b90d6a452aac6c4990a01562e2708500ab13166c1f95587824e484293ec17f24fa19a2ac2c28b1f59560e0b683169cc3354473084111cd121c638788709fff40747fc84091ffd55ce76e95731d69560676e8d6708223af2abfce37238a102c8f2557d9c3a480c20891d2aaf7369420b8ff8aaa304dcaa8485b84020e2c42d55799be610448b755779ea610447b741cd828a05da0c0c66f10be1d740bec181039a05f2abad2c108ad55ce2048ebcaae3074c0d8552baa563dbaab7c621028a3d02ab6d34f25aa0a52ab5c40101de0a52a77d27f00c253baab4c53d08ad559e28084ad09f955960c89246aac71c449c9494b9296558c47d832311f9) (ReplayFast.packedGroup 6 0x274a3b5cb490cd51b5e4ad838d127d174693d8c7685cb013c114409981321bb417293e324490b9604c86f50dda1bec1729651068a0f34963837907260e840fd81df03c20c54157927b0ba2584436b82a513ad1b5ea6c82a52c960cec0a28a7714c2188462894688ba3584448a8965128605142e885230a3a259c3b589608ba3259c9fc894e85ff591448842e58132299c1bc8ba907260e8417f85d12c220b941528a5a85cb0a944eb82a50dae592c0a28621065e2984ad182e52aae566a36bc15d065e295c53281450562060caf0959b0dbe53843d445d1920a591c55182a502ba0c8453189d914f20ac40a294692bc21ed437195ae85ff17444a5896505fe23f447a88fb11fe241c38783ad0c8e0ac434794690f6a1ecc3d5882f03b64f6a17fc94902ba2594323894b05fe24244858919121e551c15886d685ff1c3c3d69603125224f417f88552b911eb60fe815d128a1eb44a84ba994ce0de404c8a6b11f224aca3e962525fe0e6c101815d065e3bdcb20814502f61d543d3959b05622ea297fd47d2c4a026447c8a6b1256299c1bc92ff1dee29b217fc7a70f620bfc14593a0a8fb026447c892b14d6299c1bc960728fa0e6cb29815d065e3bdc48887ad129951f6495870f2c0e593c323832f17ba580c48852ff8e12191c1978bdd2c06590295ec32f2c053bde0ae832f2ac651f4032821f2cb5299e3768a6706360f345404a67a57a3bdc04c92252c22592c15289d7028a296c38782032bea299caf652bda9b23bde04c86ed12964af49129611122a0f440fe81df1ded4af604c89649def25240ae8943122a051495e817b0eaa1e9cacd82af05624bfc4a7492bac7a24aa773cee705163bda4fdc381070627eab2dc34f04c559661c6876aacaf0e3455f56558be217bc9115653840a07f4488511f828a447ab28c0992449593e4a9895a94cf186c533563d855658f2b26c3a10a764baab25c2a514a95926152898cac8f0a9452e564585462422b21d61509f9590615289d494db0a945365589809e5622b1fc03300fd24ae4958946ac7b0a9452c563987424baab18d63107120e2c485563192320e1c4a255f5854a275cafa8a5492570a8c4955607ac0e24a2b14c3f700c520a63848828ac4b0aac1528a4eac0f0a8c49f48298a8e20a2afaca5b2c0629daa6cc2a514e94af64b3890312862524b01891494cf1bd437692bc92a70a8c49c493194ce254c4985225a44a581a533c2a514cd4896155962494cf0aac53349538546254a535d5f5244a29aa482c995054a241247cd4d912020a8c47c5625854a29a2b08c993054a240ab04c52f0956136ab03c9350546255aafad22512b1399e72b80fd1b3e0a2c6c74e579cae0a2c73351339d7210447694f59a58e078418b4e179c2e3d6489955dd835a2462aecc60b25e955d62809236a8e70a945385143838e13140e0511f85624fe2889d11f2226450a9a1c31b2a5e2a027a7c48313711b5e34782fb10a902de53f89e30c8e05742d781fd2501026604c86ed016e0984a9740b7816e1b5ca0148298c8a1884414885528e502dea0195d92bba026403c92a5019202dc104807b0e061c04b0382612bea3d3c08693432ae9581e04c80c9016e5864b03870f00ca391480985af0c42060409f853d26615766aec80b6ac0f0e94b0355c784ea029aab2c1952ac956c688585eb221154e638983bea5070984a9c40b7a80602dc36bd6190676391205bd4030132586436b960706f257d403d80650df6043408a963d016e098412e83172b8e56c4ae540b78e1e056cab189f90b5e07f4941817f158a1d740b6885f016e2a9ab03c6f50dda1b34368826109863d3a36bc0990dae57d613092428daf0264b0c807b00ca1bec08681152c7a098412e8f4f2b8e1404ac195cb0dae56c6ab182a32b61572e547814513f154e612e8316aa6f17bc90f55278e220efa99cc9f915720e14566529ba2fe17ac8be5013959a0a8c53b4e45ac2e2a3a703ce070be217ac70e4e079c3617bc71b4d1f81d211e23e2c35710d11b5e15196248c470394031461da9da0e641f84509804e00a472242f9893a13e2171d62905c610642068e0685c738ac20791da82e7553c2f885ef24310266b1780c92a66543499c848105c61f1412387030dea1bb42e886fb20264b8c9f1820d2a5e572c1c981172a4e349418d80d301ca57c49529613058a18fc223843b09f6147c04c41719f6e0a2c80b4099a3b2540c0b884bd01322a8c2d7870f273a1b5a04cc0990b5e48648f6921b23b63b4c7da92090b721874311859b0d5905c694d8aa32b2657142d7870f00d605cc0b88d1f243247b4691921b1f6a43ac36b83d90b72160c17c8508a53754dcac985eb24bd404e24595332a1a4ce41ee82e30f8a1c0c37a8701088e10ec28f90130412547c6fc80e32879404eaf895cd0c7e1bd437d901309f654e4b0885e50b860a1c1d3929b06ed54e6b18929ba9da53ac26c5013890217441f6859d080254e41fe9609001e0064131929b0b86056418d81fb050e0de4b1c95032c32581cafa9617028a57127d9d01305163eca99cc0c9267158f6381870124e94ce624587c52672115c964859d246d4ce60649338ac7746248ad84171bd958ae2e1827ca6731f1491b95332a1a0b8c3e287030e02167423684012a720ff42f28df904c64a6c2e1831b03f6083414383790a46))) (q (ReplayFast.packedGroup 6 0x5b5623b83df2da95b5e688895f0dea1264b02495f8a8e12046888549159e025cb6b877d01d212244af56d78a8e1524567854515ae239c37a8c89093e5812b6ac4770efa13ac1fa81eb0a42534e34e86a10af134462a485472dae10b456796d729a6108c698842309325b5468856d98c422a5ab6bd4d3084634c4b6796d51a2213ac2578cd199a2101c65a56d588465aac2938d3cada71884550528180ea4a02b68c0e908f95b3e2a2854715ad5b362a48547085a2b3a940c3432501534ea698441084632d2b65c33b15414a0637181d103b61b6c94056c98df611cc27e54d3895a1314a6956c78a92151456854d388465aac6888b9d15d21f74a6956c5882a2c92b61c0392759108e2f48423082632f2b5ac40d193531be20c8b0688475aac2a28d2908462d9c6378cd319de110469a84c9095e2e8c68a81a92d6a2ba2637cd2918de5aaa211cd292d56108c637c7ed0fba2ba42578d148847113469a844319de34a4b5585490a8a108c2af840d0832335c59684c9095e015c5d18d1516061ff442496b9114a31bab60c805109d10ae2a48545012a16f421556bf851252b2452c03711495ae616e8c0c812f163404b56adad765ab40874097812e5aaa669c5490a8a5ae25abcb55166e12cc5ab4ae98a8a151c2fe8490812f15ac2bd85650a8a150c2a38cd3082a104c2038b2515d2348c66895072aa6015ca5584eb1a2217f424887dd0faa5b0407483e7252200940178b9d16c2025cb5f56c180fe00941f34cd3996a17c460445278a8a151c2fe810f19a61242087c5450a4d025e04b810f2c7d5af62a285470bfa5af442945278d66149ab5fc023021e49c2b5ed2f109215aee2a485450b72108ab5cc09108495ade0d496b12d6b334c29456abad563522b59c1a90a515ac62a28547024e124ab57c4252d5b1f6c40c56ab8bde30dab54c605056d4afe2a092bead4f1c5c1e644298b7210a29c0d36b0aca4e02968c21325a15a861da86510e09489e03096a09fe7489c1224d9b9fe63fdc2088d9a9d733ac475c84091da55a960d481a0ad47246c038897ead431694200569f80ea01cc47d569d8cae13ea500d3b90589184e1f78a008c1f184c3078704a4971c2434793a124961aeab4dc6090c0e1c12aebc69d2bad319e0aa8157269931966338c6503f15a66326864b0af15a5e1e181d90f8e1d64997536f840e4dbab4ac64f09fe19fab49d4a1250e109a9b7d36f020d4c660af9318a8471c64a97532f8406508a628d32f18a15a4638a86ca8dc31b842fb568f8c622f3ab46c64f09f514ae94896510a552f561998bd4ad17175406c9312ad1336dc854841720d558de1fe96372d0f1684382568584c24bdab12c01707fd1ab62fe86acac0f5894b035683a7d20a6c2f19636ad03008c9a68055053559fe51d82ab12492506244848312812ef626f8bbd09ad0f0610383c09933081c3898c9907814cd63879334908321042fb4deba2b2460c20b8deaaccf599c7ae567d8b5e4e72b3dc56f2c2959e61fe840300b61df23d5d06d082e36e217ec39f25c5074e3e387c30f561ec40e982fcacef14fc36956758a761b4ab39c0d10391054e916905481bf037c049414d82a6000c0a649c5938a0a8c4e551dfa43610448ef5671835206b47825369a6d23a0ab33cf4508123d3299cc3df2ccd25464a89338aca727e45668525158d568e52385251399558ead19562ab5742bc83d840920d917d62d985f4a88f56aca239117080e448a67ec02d19f9577e1019652ab87194caef559b865e566aaccc65b2b854e3e2ec938ea5cb194c97255838d3a5662a20c65b2b0549fe2d2927e8953059c254542d8d4251021cec39d285911762a4845ca84f0f6ca135405a8165012989c489262559be824903b081240f2aaec0572ab953be2cf94eeacdb015c029966b89fa1402b34c57d20e9599e2ce8578accb004c00c8082acc7144c0cd566180ae4a92b2fc407082645b20bfc17f077b4cbc1de565d83d21472b2dc5272ca3206c3e9564781ce045ab22c59f047d2abe0ae815f155d568e15395a2a5a316f49688796aac7558c51c564193060a8c4be563d8afe41d2b19c59d08da1792b08d0492076105c6d44d5b9ab610246b255f5882e102c8f354e5840a5392a59c095296557b678a9033108a42ba951c04f254557262cf82409b9317f42ff8dc8ab5f17f431655a9a0f236dc20890a893230a7c4c855a3853e29a2ab1c2a31439515ea2b95579b66425c20b9066a8af515c20984191b59515e6dd841520dd36bea2b8dbb1b5e10246d65457a8ae104420b9062a22344446ed8417226954867a484151b055386a708df11bc6104c6f454e1a9c2106420b9156a9c354848af54d98afa16148dc53c18b723f32964c473259141d62dd808f278202c25d4d075175241bc203907ca0eb419c83a8409212d274e4e99632a8fb56a42805447ab56104c206910ea7b70cbcaf653358b5e17da97fc6fb0b3a56ecb1b4ef7a0f242a4204906a98a31c4c1e14ba9881a104c8314a6da08a42a433190ac94cf102c75d4a63a66a4dc24ecc1e103e204624e9c205040225da4a8c95106fe0e2c4f74951957e0df4508493d893a1402483c26f031a0e641ba450f8d1a0614292850e8f831f043db49058262186247fc7ad2c420e34b2047b3a7b6074e0e9835c8f5b0aac536476b8c421daca2347a98542) (q (ReplayFast.packedGroup 6 0x17c4aa651afa35e17bc8e24d0f8e32343a4d6c9b7070626b252ec32114b92566b3f82a9054e256250fd22d2535249650f82a5124957fe1d38286abd709843424fa5851616ec7d2800504d556ee130948aab5f0a2c73453e5a60600bc9f247738ee623e2acfc53b09bd565e32784f8a79715cc9e5559183c60a6a7cbcf9705163fa2a9fd60909bd549e37595ea96d70d5c5b5826ca63349ec94c480f82be203c98c54db81ce0a6aa68c65b2b3d527ea6d8bc4a89709dca19c6a306ed4f2e1398878999b33349a753bd88ce4d4a9cdc467244d4dce1458c4ca5fb08b414d478b82ba5344acd428f8f160a3a2e8c5d12531349e19393ca983b307449382ab1479348690a85eb242d307615382a912b527ee97e863e93e7349c60e85eb1a4127b6145945a93bf06ac4ef89f313f627b298fc28b16dd4bae1d083d0a1770ac485d52a38a9a4ef2940c4992bfd0d660c18358a4fb17f4093949e839f064c250851a82133f1481183572071041608281cf02111b86370866c9903081c15580db263e32028abc37d26e6060ca194e0b8d364baa69cc3a12d4d34de6df90b7082e41ca691c71927c534761c187a69a1f0d1c3288686825304a4b544cfba2be455c206915299cf565c0fc4ccf8b0a16042c39222999b4a2c9274cbb876a0594ac88cb38ca20c52658d3cd038131366678226980f0b3453d4bc381fa02c25d7c02d034e02d25aeccbb180e17ac6594b21803a00440ac45d9840a081c48140e18bb20382555d6711c7e06ac7394a0383ee079c2a7811d12b90036049800d081a1064555400d99f60034658809319a2280c5904b498426023c38e4773864224aa006c0931a6e10ec67385b908922d7404883d9010215f43588b49005a003459092ef199a1dcc69c8baf10562f0c12e92f6905708449514773898e3472006c44916ba1ac40168b491a6e15f4040843b19ce16e404883d90a9a152c2a7882b082233342c8821107fa0ffc390800d0ade00643bb8773095651ec68782eb0c0a0b1c6264a038812280a415c54d0a9e011c024882a99a3105c0494c6fa96e4d5cad74b49824e04945a44baf8bfe17f45a4cc4d2a1e343a56bc639179d257e09384978bfa125a3d9d53f04d51e9e19182b10d1e18843cf87a70f621eca333d27f01e6489a329c1e1258d129632784f488e718ec319857887870edc2f08704832f065cadd40978ca6151c2a483c3159e025c30d86e303a2076c36d922708e6348c27f89b915a6199c032927d06360cbca208aac88e70f0c2a4847311c6151c567854515a2025c26384cd09320fac25294050cae07a407d465388e615241e188e30a8e2b3c2a28ad1012e257c69184bb099a194ca25495f878615242a38acf012e186c37181d103b61b6c4dc895f15a6131c6788b492daa2ab24afc3c30a92151c27f8ace88e7025c2c4856507863344a8386668787120423983c30a5e4e6a23ac48912290f0e2a2847507865b2c4de4669841a0f2a1e1c47508e615144af866915be1c5c1e18ac68cd311d433488610f9a15140e88baf15ae2b1a5d7c54509122f044b04669812e186c37186db0cd12b5ea3f8aa092bf11d42d78d3c8787025c30d86e303a21b6c2f485ef078511d623996cf08ea1bb404b8545090223a456e86772d5612244b080e92d6a4a043be484d8d762134a93447588ea025c305857708e61bb437585450a8e120456b895f09f24a2c0f481e103e22ac44de877d0862495c31a8633019a2a8456f8add257a28224afc47508e6025c33b84c70a8a025c37181d103b61b6c333806515ba186c4de96cb24f911d604b860b08e61bb43748481085a11dc23a877c8a87130c27c447388e6025c26684c31a4511ce63780970dc615142a186db12be23a45d78e0b07ea11ccb6296d72d564a02b6bc09718de15144af86db0dc6186c0e881db098e13fc4de8add0cce2a84032833b24f95b1631a86332d362a8456f8add137a0ec45ee8ac69c1715144af8c6f012e186c37181d103b61b6c2408cf115625b14319860b15422b7470589bd0646131c5a4927cad8b31bc4af85452d8a2ebc47480970902322423e81f1085e15e432b94532d395b1604b858919a12ebe4af8545012e186c37181d103b61b6cb62863315422b744de833b299649f40a2806500e228245d78960ad8b257cb6b854511d23224b6256d7812e12042c4844ead8b257c2a284812db21df2637cc6f0a8e151456b895f812e1204216895f0976113a637c5470a8a14bc56b419983321a941b94b49882a103c64d466798de5b1465a43c387862d243334c6f882631bab6ac32f24f95ad62ef83f508f9334666884132d695b4e1f09280ad57025c2c48d239956104c69155bb8326008a329c657094b534c252857908661462252c4a50ca656eab02c4332c094fee216877c88eb07ac23a85209c1713dc27a81f10df611f2211c32f1c15025e04b84231a454a0621785789a2311dc23c86fb03e213f24afc5190a361bd49fd40979a2215242a396ab2502025c5678ad5093214c4a5a409792be13fc24080971a224a04b6a92812b1a344437a9604a503344421185490a8a151c2408ad715a211ec27f89bd15ba4a04b6d8a430efa026461556abad5615144af96d709fe5b4c56e56db8a8a152456896d981d212244b056d792be5aac2a496d709fe5b6456956d78902025c688895f2dae) (ReplayFast.packedGroup 6 0x9f400a807f119e0e7444188b7107a23a43a18763113a060c101887d004200541ef83e107c623040ac8381028a35b4a108d6b1af235f46bb8d71035e099c282804f0156509a41ec83d02f523a646080d9040600841ee801507be22740ac81451ada35ac6ba8d770516101c08348dda4b24b5a36ec6dd11af0ccc464488b864e0ccc46046dd863605ec47087190dba0f323d7c651062d1b761c988e08d271c641c983cc8c8f1c3c2d784228a631bec27e43a99bfa38242048e3082f705ec477439d80e2220a0bdc88b0dba0f7c1f1864711ce31dc46a8897065e515446b839d114e05ec3ae885f2ba905ee44b81fd07be0f8c63b88d502ba23740bd439d91aa14c447485450752191c2bb802111920b1c1ce88db0d260ac437387af2b3523760a288c8917f140426a45318a6252d2454c7172a5d228610480c52c8d222eac587a6909b102478347f58a76113a36ec8f1112e222c45388c90dba222c4508709109a0ebc5dd85d51152074432388e90fea551a454c8c9111622843108709109a15dc2b5863f0a7a0f741f184dd027e191cb7f94ca914322a41ee83e101a255a2445c8c9109a15dc2b5863f1116238438691aa911715dc2b5863f002a00840ce815911922134b7b814511160d14477960311a9222e798862111dd2136477833b112d1b7646486dd2452058c445833b117d1b7647788c90aee15ac31f88dd112e0e24310870907ba0f845ee91ab040a1b74450884d0a465bc28d5c02107ba00541f1819d2ae20564afb5169866e0d0c551511f81ce4bf275cc2a926252eee299940a8c8f0f7c1f186450c8e56e2479c40923c51aee06d80d90d7522861ef83e30c8a191c45048e58e2e4baa46fc2a311790ea61d483af11bb058c45e48d987de4e3a2fbc713054617da46bc5d30baa1aee47196f5117906c6100818503611a36346870d0d7521460f787048f3b161c2ff81290f3a214431548cd8ca20c4a3ccc2ed02521e643bb82e4912b22548dc47a78f4e0f748dc906b112b17ac8dd47a787be0f843d391cb081247b23d3c7a70b0a160490c47a78f4e006c00a92a1112a024401788c381621cfc3ec94b6913f06341b74895913e0f7475891b9112a0f741ef919b0f4e044420691aa913f227c44a48aba2d210248c4489f8f4e0f741ef8eb90222226eada84070826476a44cc7370fb62c8a44ad6f30f4d224e38c92e291234a3c28c47a787ba0f7c91b47578e320f32397c4db0d92135a1e9c4d108ad0bf628294a885cb166c17242838d02061e37986cc82c70bf40b1818711c2008400a815905062324453820d07a215dc2b587190c7e4e941e988f111de55bc44b43d3871a0e0446f4283802a083400d85710e5e51741e982432a2e0a0c04192b08e5f005401081590aee4e942b583dd07c618fc3978aa3115223cc46e889903fa1e9c46b95f7223d1cbe44b85770ad618fc00a802102b20f741f184dd0a460de446493a500360cec06492b100ca020c410872f028a230c0be81830eae1d8ca10472f913e22ac68e889c85fb058c64788e0830f058c470856b002a55142b880e705fa547c94d86ed170a0a6a0b1c8e102c61cbc45388c905d62214b7a83e107c64e9497493e30dd21c6494b818711de347446d488fa7c61c641a8488d840601bc5dd472f8e5e2382436c20b28b91cbe2b588d5002a55120b1c8e12df6221429196f507be0f8c0ff9701274a058c446888f0f4e234446088cf0a92036c1c181450756060c34781b10ec21da4397886d02b6057c99488d311ae193c27e488f8ad60054aa288d8911b058c9d288852dea00842bb82eb0596067444688e5119a237a446c8db03fe148c88f88c882c72214b7a816301b6224a0b1c88502c6223c3d3c8212ded058eb7a87a7274a058c0c188908f4f15244494163a74a0eb40ff889b11220e140b181dd0f6e51a4158888c82c715dc2b585750ae20f7c1f1815b02c6225427e864f11321e9c44657038df60a5ab80c53b2df55bfe1ef83e302ba057cadcc8d518ee239aaa2c8210439515638788ee91db13fcadc483d841651521d1c20b074620f20c3c8df11ca23b4479889b11b2174c38783ab030e152406d869304065512b7ec3a10da5230e467889111ba230cb0188deadf75bd41ee83e12df3123422748a1913a31dc45056f78ad6005410e55e18dd20f426afcd631abe14146ae54b587c20f8ca5a48cd8a92233415888ab0042005444d815902ba051419095e11e013b6e76d8e3501fa42caadcc64f2b715bd62f183df07c203cc23f56f38036005403f56f181a2115aa05c18f28155bbe8df8dfd233b10448ce46d581e61b52b76c73124f604dc04356eb868e0f32b74c3470ca20c540f083d2adcf493ca0456e58cce49b2b71c6770e355b861558a38adbf14ec26e52a5a8124a9414d56dd841a0f4a9aec39926b95b6e18b94ab8b42196ca5555c7832a571ab6cc7150c721a021b3c5c706ce09f297dc05725f55b5eb6b8a26945b0c8451656d785462852a02c52f280925f649182a5143923de4be82a511ed5646ac883d0acff59fc15482a712015b56b6a893f0552289ab6ac2a70556246ab65c6e90c315b1638a8686a983159ca6056b5a9a204ec94556ab83c61bb493656a9893a135ab3fc8f70556260ab38c1672b2d0be632782f8ac131bec3768686aa9b18c431b8578a5370e7c99251afa35e))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc3948b2e96a7024c0fb81e70a9e2d4c08f844929f5047e0fb81e70a9e047c4ae8b1896a707dc0f3854f16a6112408f895d182e17ac6834b538a4607dc0f381ef0a9e070c08b848d12ba2d4c60b81a9281b03f448a49df977a277c0f3826103ee0a1408b85230a9e5034263848d08b150365de89df03ce09840fb8285022e153c4ae848d19ed277ea068bbd03ce16b45f586ef07a2148c0f781c50d621c0437b854d0a9e32144ef837306ea11943068349058e09dc00c847328430ffc35d540d8a4653f2652c3ff0b4d2ef629186f703e61bbc2a686fd0a9632942d6940d0b164bdc10e8013177a0d3433d831908ca5194398540d994a1bf40f985ad281a54ea4e7c5af0b66273aa06c5230a9a152ca7592f709b9502e2c0803107cd4f4e4ae8c1699074a440188c82994b16b4291854d0a964bdc65284df177a162ca424ca58b5a148c97b93d309ba15342a58ca526d659942b484aa994b024c0fb854f27e212344ae8ca5082e2c629f8c0c903954f4e97b85230dee152c2a7858b0cf60874b268011019e5304a1553d1995a4f3e20b8b1c972b319458e81751729074e324831d0562074c1df4ce399c6141468553cd98aa0b5c6a553cb808e01242c853c79952543c62253a78a7618e49a2476b86761daa9cacd3f25bd2dae2ff85830d6a16ec316884924ce04845b5527d85ba05d493e5391824e1252394c5870d661ca4429538f93c61494550538d8e6e2f2a9c0c64f0d0522be0c288aea69b5344202525d96ca4974a54519980be46629a5cd1f03854cae10480c70a7a4ca694b81c2a63b03c40114a8d818e542a545c805106d27de5278a8b14fa038454649f593aa279c4fa80e113ed4c4e2e8922728814bf637d86ed0d014a161018071250a4cd2979c3a503914bae306858b0e620b14009822d04394ba62ce9686802b0054aa652df802a5032963c015279511ce00a8472a5770054a694197802a065a658c01519614a8600a968098cf00546335297802a4f3292bc0152d31495600a9390a48f00549d35229802a55928d5c015279d443e00a944c991300546444f9f802a579a713c01528ed37f600a93f09bc70054a354dc9802a50fa6bcc015287935ae00a92ba9a7f005498e4d1f802a4f4268cc015271921e600a88789a0b005496f4695802a1a5267fc01524a933e600a925699eb00549234023802a008a2bcc0150af133ce29e932a99bb21dc359873b0e7e20ec41c862d1947157c4394c998bfa2d165d68b451a0132061cc8158982b021c1d346438c8620920bfc20502fd22d645a845290a307b44284bdd855632621e0c70d078117de2ea85f697771a64aad48c98c96232245ec49b117921f60c8887c85f313fc17c4b8b8e325baa58bc587296d2aae12e938091e3192cb4748ef8a5e575a476c097171523a604b8c1491cf025c65148e3812e2c5a470c09719fd237e04b8cf891b7025c68248d7812e337246ac09719e5234e04b8cf491a300549a648cf8a4a56ca43dc65510f523262b795bc91830cccab848bd8ade576a45bd3152ad922d622c8537087122ce074877c91634f0c18c48af8a4a5082453c34b0ead227610593c6912f1bb49e9488b852a221637681e3258d220e06d936e87830dfc1e04653828a01bc0be41b18a4a06c2188c31306221bac329488186de077caf0837090fb0aec1bb482b89d64fa23fbc0310b0e4bca3d3c6710cee1c1236ec6fb0dda19fa35dc64d0b4d15ae6e48dd30c0a389a242c59b10550f86555934a87bf3a8c8bd81a91e6d080610081ff12ad0f760b6865b2ace50420bdc1751b6d00860108de30822457a010c40b081237c200fc0150c6618eca1f4015802a232200dc20518a2346200ac897004200542448485110900560bd88ed11ce007c00d801507be0f841ee86dd010601fc68f88e307de1fdc43e911c87bb0f741ef80651bed00863d38021002a225cb7f888b0d7615ac4538159028a220c44081e301ce227235dd6ff0902007c442848d0d7601c4101932f2dea1d6c45e8747054a041a2b5c56b002a08240629647043a22760bd83dd07be517447088df1b5d222e0bd88972dfe007c00d801500ca020c03f811528ba0444470871317ca4e4c453837906f6450c0c688da910722cc2d980751b0522060bd945f11c2547c3898be5114d21f61a488d490d70d2c69c483d8412450a3ced38303d621aa36ec3dd07be37da2bbd5ad1a7e10447cf4571a21e445c2088dd684cf37642048dde82c7102c20b91228157112c0e0401f912e007c36e831b02f615dc0108571059202ac32888d702c62384a2f95e88157007c0bd80ab28be099a242c3df07c212042418d1f11c50e76328928284cf222c47040ab815622bc19088b081570cdc19588c0803f5bdc36e831b02f615dc010801f02c60c9c13380ab07390f8ea1892b884cf006c00a807f07be0f8c133848518ee2352242c17b2b7e234a133c1632dea099c4688883090a0fbc640426782f615dc01080ab845a02aa0d7c2d10f39007e0d7801f0036005403f83dd07be36bc36e817b0aee008416482672dd20a8447047638fb652ca3a1c7cf272a21920d7c01f0dba05ec2bb8021059206bc45a4575882e3ff2133c6dd02f615dc01082c9110206beb74833311c102ae16488cc803f0c6c36e888b11c2007c19088c8803f006c2b88245004215dc165801f0aea) (ReplayFast.packedGroup 6 0xadc0068613089a0a1a309c0930c2626164ef8b328c27024c15b800d09864f420f7c5eb1a55037e30983cf03e616b437781e703de0a040e0809312e656ec1e880df15da282c20b8b4c81bf037c0fb81f303ce56ec140811704221ac4616854d0a9e00b457a8b1b16260f6c0938091175e1cdc38e8045009e261257ac0df043e07dc380829b01261ac461693cb16022bd46094b018d62069c17fc0fd05fd2bd604883d9005a084460d81270e3a1cdc5d74ae7a8f60f6c093933a92e72e446a54613879e325c15b800d098632121e7c6b105be024c5a08c9283e70f3c0f98c750c26316c16f86b08def023c109804712e5184e1e78093050a2d1c13f8bdb18e20f3c0f98c750102152c2a689e9187a53ac63185fd07b60adc0068a730fa217a49818c61088e31720f9c3cf13d230f430686fd03e6037c10f8317058e004c16282b7001a1bbc2c5821d0dee1b24309868708c91bde380854d0dfa153c37b857904c6539c2d346f78dee07bc9eb49e993d20b4c35849e9879e1ac416b89e918b6325c5f58c8493d31ac44f483cf05ae31d40fb81f303ce07bc3098c649553098c97b49e98d62024c04082d7024a085438081f713d20984add827f25ee4dac142926d17f6330c2b28b6d18722aac04783d500624b745e88cdb0516092c0278c4c93d31ac415b800d13d2130c04993d114170adc266800c93d3024c16b82af187217ac9e64973a7c227b247ec00f27f91d9e47e831d12010f3e38081f701261ac416e82d9079e037c5e48591192e09fc936841115562cca1e7c7670dfa0c6c377868103e6087c18b83ce8ecf0c6c37e81f3043e0c5c37781e70c261a1c5544613856e130c00643cf83ce2aa215bc5ad079e024c3b385230d62184c4b9943f2a1e27a426f8d2d1632312c1f582dd024a17fcb5c884902420adc1768af504ba53ca4f4c6fd0ece1bbc4b9868115cd25ce1e7861313d2037c1768973098e1d9c37e81f3043e0c5c04986b102ea15342a78a0b16122bfc30682c7003210244c24a0b879e184c4f48321064e25cc2a685010b16079c9b5945d151d27a64b984c701be184c049824d079e1ac40ba89e928162fc24f4c0df012602042a6854f0fa21dd41728229008a25d44c2c3ff161d25d604992ef181e17ac66c49738c26024c06f824d0d620f3c3b3854d0a9e2c644b98cad1952502c17687d10eea0b94a738cc892e70f3c3b38b190dfa07cc06f821f062e024c25d92ef19922e7c3b386ef0dfa1a1c35883cf0c26148c0f381ef0a96112421d81c316b2338c0d48a0b065e27a2309c7670c26317404984171602102462046138ece1bbc2a686fd0c261d9c475c1f703e6079c0f78c64879f26143b386ef0a9a1bf45a183cf16122c74309c4c729fd0f3e30980df01261d9c5a185ad0d620f3c0d4852303de079c05481c311d6317412686fd03e6087c18b802d177e1d343ba92ef1892327458a8c4491d715342a792ef098e25d44b983ef19910f3e3098093079e4bbc26388eb16b10f3e3b386b10b5a2d0c29186ef03ce07bc62e8b4d050a0f3c0e28c7b18160b640d583bb13c1184e3588b4301261d9c37786fd0d02184c62e8be71985184e62f861325de1bf43b386ef0d0233446848b6c98bf148c0f785ad03ce02a40e186ef0dee152c36595028c274bbc35885ad0ece148c37b86ef03ce07bc63a8c5f1a162d1c0e181a90d9631c435986129a171d9c9778c5f012611242068c609a13336c0498449081a3422668c6b117ce024a5a1cb4300621ac25a1c3e50ece148c377854d0dfa16b45a180df19a12d0e2d683e50ece148c377854d0dfa087c5a18cd18d02140426f4b438ece1bf40f983170d62024c2c083e70fb21d4c4c28bbf033a06a40d58c49168604940a78409059e2c04620d2ef18bd2d0e6208285168531262c587670dfa07cc18b87010a9a07bc2a5854f0c1a0b1c162801907fe169c2bc827728ce540a5dfc14b024604940938bbf247e3122654c52309ae543c6254b1585da0b924c2c6b10ece1bbc37e813f130a32a46688b150d01334609f89851952543c0f381f30ece00a404981f70a9a07bc2808c4b18ca0494167814f082e1d44656884f097634b42ff8c0c995350fc6688ca9098e342a4c2c1e700ca1d9c09f80930a4607bc37e854b091e50fc06f824f130a1414a2694552db25404a81545581261534280950508223322a26ccd11942131c67149858ece037c10f854b04c62612a1fc7670a461bbc2a686fd0d02140426c543d8fb61ff459a543180de02ca5c0d2910fa2048409285ff2986161c9488c830faa0cbca644af1970200c40158af097032e040148b08a7a703240424d178a9e12349e94b9586422a9a58cc1f703e6079c0f78b94940f00d40ac47678ece345c6028b188c2715342a78613140d2c6658c85230b5a137a68bcd170ecd509e180835096331d9c5d98767043e024c2c88d17284e12bc2088767043e16440408b33163615fc2fe943115da103458c843b165e2d3c58954318892103458c54278ece087c0498591082210245844d17843e037a506c5051419341e3eb940a98ab0f44b0344298852002424b4c178a9a152c62a94eb1a2d2ef6316855f10052d4e6838b2e93bf105c6614767977a1ac413089df0b5a2d4c60b80931a0e105c3b34d07882e32fa60bc5ad0a461374a8786b116662c2457f803105ae)) (q (ReplayFast.packedGroup 6 0x11cc36e4d058b8a079a67dc44b09b933de339867903cd2e26a6d8b8882df00740b74ce7827a23422d6c5ad037606d462a4ce38cea19f40f34cdba44e008266ccd551d1a102c7474cd187fe541c2789295023d33262608454998f33d46f180a6998744148c48663231932fe3319162997733ecb2f917d0812459a656ccf926a532a69148374994355fca988e01081238322bacd9b194215d46ce4ca18812102c6d14c9d927a59aa649cc931be232746f44c93992645b4207917c9927324c64ec40d0832379264bd1091baa10648804c4ba4ae1a02010c0211896454a649c41122cd2a567698a951d6132161e583cd03c64eca641c5a70d2931eea86950a98eb0b7c4854c7187ae0f648b24c6f82ea3d9a632d5792325318e38a86cc98c333fc08f4c5f80324a8262ec4ff27d1316e37986e90d01315e02b9227254931560b7811e989745b420b8de498930b042bc4c4589e20ffa620c013169930f6106811c98733a7c6ab84171d5130ce0978022985b1acc35c9060983f561484c4c1ba64652ea60bc50128822a024c6caa32bfa263213dc2bb04f6008a609c0a3023d303e0cb851c981707b40f281c297f751b428e94b90dea536a5fbc2770b952fc695d85189603014c580807e97d70d5493d4be383561ae44f24bdb805a1d4439e94c697a3066c08f4bc98ada09f25e1d25515012efe35c86b7240d2ede4a282ab15252e7e89d81a91d292e4601680910b72526a5c6d2691645154e28285530aaa2c8c9328490971301fc00c92de96db429c35990ac963741e47c4859b16352d66a5d8b490e6d2d4e2418ad48e9f00b43a780b2969b180c1634b47890627fa5a1c483152d2d062ff8b449667171421c45178a2e2142597d3a703f1207e1b6827c8e9b00b440f4151824e06a4016943d0e9a054258ec5fd1605068601681a0963742ac84e90871f12429c8568827842210a22b1d27b0db253aa214c5830b720f6428285fd104e158c3f587dd08512c660f386cb07660e9a58ac11d28c22c4e09e8de2961f0654584c19100452c0606495e495ff384420891ca95f3009c5e14af58baa0a9499a4af19bc60462576c34927d52b9607680e309192b8e9a0845294171264b02405d80ba016408f4a038bfa4e42500c02d03524a324f4d4ef2dca49fa4efc1b3023d261601a81f692eb028408f49738ca25672475c0db0ba63ae2463c20b031a0e540e048c5823e4a5c0fb486fa16a41c420b84091b7a598483f400d801a46623d3c00d25d11c9e006934a8e0b00343d34701801a280237ec00d19cd0f0e00683c28def003465d46ef801a34ca307c00d0c1d1ac6006969a8d5f0034b1b46ab801a3fca341c00d2d41184e0068df88c0700349dc45ad801a50d22c8c00d2889153e0068d6a826b003409a454d801a347a2a5c00d2775117600692a8856f003499b41f9801a34120fbc00d24e907be006927083cf0034382411f801a07e206fc2091f3d024e00681b324e902060069199080101f600480030161003606f80930a9e153404094e7081216043588031023e019403e82b7001a130c256940b19b6331c3e887d90faa17f409387fd0ea620ecb5c8c8327224a340f3862a823f037c1f2854f0a9a0204a738ae51991037e15b800d023e037c2268af51405037e08f80df15ea33da06fc0df023d020604081ef03ee1bbc2a686fd29fe23aa1e7c5ff05da530c93796b883ef07bc040807d0dde1bf40fb868315461c9c04941f783de020437786fd0d020adc00684c103de01f455180930cc626120f7c093079e0adc00684c3279d020604080931602180a0f3c1fd101d020608f8081012630cc15b800d088e2e32040c45d03de02040fb870104b60a6c03e86ef03ce0a0413f811718a91216093814e88bb0204380825b17920a2c0fb829b00fa29520f7c0930bd62fda0a7c3d9042202549b9408181024bdc08fcbf10125020630980930102105c5764081812607bc3ec8753029e30b404983d5023e0adc00684c3095a07bc3e8841701022ccc58d8b2f15f207ce2fe8a7283df105c9818b2e829f1ac4049811f056e003426181f3024e160401883d5010201f42a6854f02a2053c0fe819f082e2ccc5718b2f162617f498185b918de1f4441286af0d56084446381ef118907ce15b800d023e12b40498417163507be22e8590823f4bdc4ef8cac80fb01f460f807d03de024a06fc2b70982003203ec07d12ea01f415b800d0982024c5a985ad15e2164406f827f050a1ac44f4811f1612302c9e38b4d17c60f6c09386f6823f16440f381f701be0a1408b8d1707aa15f404080df04fe0a1450589e9082e2ccc57f8aed15f217f4a9e407d812612140fb81e701be0a1408e807d0822047a03ec0df050a07cc2a5854f04c200dc9b592f700fa159c00b886e890b25cc2bf848492e7282c4b94485890a27a460b82b7001a12b45c44b01856e00340fb81e70a9e54642464aff8a9a152c57f94eb1635121620485fd0d62049c04083d703e6037c35889e9056e0034223844b087a31145a68cbf194200b404885b9090a2edc12d830126b60a2493c827f17c52bd615b84470019282e15b800d099a0adc00681f3098632b4add89dfa79e024a309c093056e00342258602879f0adc00684c3099a32b206fc9e9056e00341e780df096e543c62b40df81260f3c0f980df2b7625ca06fc0df079e) (q (ReplayFast.packedGroup 6 0x5a1c83790b71e2a1fdc81947c18f824e82afec2732bf92b8e2b6856715c55a2e97d966ead0f09347bd8f7f1dc61fdc7c8436d84fa0ecc0f3836d29f95a0637986e90cfd597eb2f94b8acd7378c61e56618df61bd430c8c8897b7069c5ed565f8332208ab2cc5c908ad127e24f8bf0838307940e04937926e249250bc2a5142d591e14f82a9127124de14f82a9126d58de69f829aac4f1efc1c7561d9cea00b478350fda1fa442420490faac0b1bccb01c6f50b4d520ea148dfc93ab271414f89d4a9034bb415b4c6b805e31aa14cd48300aa52040738298abfb08ec2bc55f78caa4952af3d27f0b4a22daa65d059215a0b7c78854a98f2e4984a5452c7979602d47acc0911f9931361a38f58879f0b741e74b8185ae2e025b5c2d516d52bd62448af49417159c96344e5805e13922c9c03f0b251e2e30a94ca8d431a8450542f982ce0be215bc21f056d1d0e1088c4c875b0eb43c542a185421d0a968c3d925a1492e1c2924aabc30aa4b4555db804631260c88c48abaf538ca754ae38ae62b8aaeac453087214bc22c54d38c1a534a58ad543162956b6ad695b3ab660e241c589e2ab7f56f44d98a8f066e28e2aded5bd06660cc44c355bd933e0cf451455b999fe0c52adad2e9074d164e2c983f0ab672a3c1c689f8ab5b2844566838715494aa64e989b3159a27e456392a9159522f645e85008e5f0e6c93d872eab3b4454890840b1bb9562e13f961ca767267c4df89af27662702ac2c27506ed2e565ca957faafe267c18e89a6aaff0c9c1998a7e989331241ba557d826e047aab8c191223955be4b589c70666272a620cc41043927f600e819513f955b6884903904aa37520cdd4492cca020c280845d2aba56340cd449b89365572ab4d049082640eaab2c31d06662602662d55b198a2a3c1c08ab8998b33141c38a86aab727e466289eeaab328bc5238a29148a347451a554d86960e9a2bbc5771b19551616192e50589543e914950eaa7b29dc52d8a7514aa3474530553b9452291c1c689cc989309dc62483728a2f145c26e42c184ea0dcc1608cf4aa6333e427c551980f633d467c813509f9543e050827caa0b33e42758062a35b38648d6841723f9540632796c4a9ff21ec2bc54fd822a043408f4de99bd2079aa7dc2df20e553be222851ca9a7182c09e54cb86ca0b12a64c05d0481030605c80c10045531e28084b318ed530e34c81e6a2f31bd43684e0f881a383a6f6cded231210648bc54bd886e15e2a5ac21f047e0ade58282b6a9374d4ca4d52658f4e4992a4dd27f28c60ff2a3bc465219d51ae7e484171b3151960e381c9006a4a5aa2ac1970a3551360f480a719fd4dee00e80a318a94b361ba8191169a0dc258ac3b519fe008c08f813706312766af28b148233031c10492cd13b24dec08c94458c264cda4dac9b5215d466e4c38a39064e28ba62ac45d18a926d66dc841120f5226eada889b233610348dc433fa2d20cfc198833913690cfe19f8aa28caf195c2d3433f86860cfc4ce543f82be05fa888c3b3023d1fbe3f78419082e46c23f7d203082a1fba6ebd1111bae106420a91169baf375c2098ddea86b1a04263868687bb0f74280540b8146065c21c51d3a3a646c420492029c1b55f4a0591e508323832a05c40d081e38da93ec02924f931160068c45023d4ff68b08df3082e464a524d22707fa4d4ca31498392fe260c19a8988931728ac4c5833b14914f5e20b8dbca7a341746d58417209d4f3e82e8dab049e3df29e6c50120b14f2e03192969cef3a0c73a84091ced4f1e2bf89a0a77742a4209906a909b3c544268f08a7735a7412253b39a3a269a9d3cde329894e461018914a6e74dcc16882dd1e414dce7b082cf21cd4d4632a8314a5e3195418c4d9d86422aca52ec32f067629fa4cac6b11b3926364c68995067629724cad2f113294d2e2e58578a67728d43478a468cdb1c3c3364d7786ee1a7c6bb460f8d62183c26d533781c635e20fccc2503f14cd6a5e9492a6471a7c1bb52ef8de64bba98cc93d027947ce80f94b323e54c5e9a886810ca20912978c323131d4bbe2e58654a5d31a94aac52dd80f22292276c4ed0a014b560c8811f02660dda0b7c01702dd4aa60a29658a5474a649f4529588621df28bed17d16994a360f281f5022d49d698c928aa4e30d2c625526f8d624bd24b9c71912e549960068402a397017411e51998412070a8bec30d060a098a8b3c6f306ca0c628b2d2b3236d454e01f9626a26733041634d2d8d8234b288ec1130216047a83cc65503cd3fce3798365062937e61db829724da01647084d5b80b2090a62fc01718bd2b5e9d38ad694cf37e46ad841714cd3e7e00683fe9d7338b48dd841724313ac697e829a9d5f1c543414e11856e090a6fcceaf1d6610446ac4b95951e2e544d94c5f801e317a6f4d2a30cae15e26f2c99f065e29fa6edca83065e268a49fc019253d24ee49f88fb064e24ea276c4ed09b935868998d609b3b183c26e4d9ba6da1bb4a974d778d4615e26b5c3b70f4e4b526abd2f1292531be6378e2c9aab4c5c6b04535904614d422c4d4b9a4257140d48d33ab0217ac7694d2d8d8e079a695c53b08ad347e3d384009a2f345c7a48d8308163d4268bcd17082e10246bb4d179aea10447a146599bb644d4208911c8cab196432a85789a174aec2f0c1970a3d17762f085dd1a13) (ReplayFast.packedGroup 6 0xccc5654f1b85aa0b7c78d54f395462a3c1a0899ea7530cd44df535382aa06cc0068022a4bf289c519838314790c7e0ff890285330cf418f8298a373149456e519b83d207ac03150c78c6a18f42bc40cb819602f492a504584ee15e219ec33d05310c96192919a9bf7171c35349a5a44e26921e9c4d307a529f61688aa282f741140bd8f1094631414a5449a5a8820ff49a985a1062d266686389991c56104c6fd4999883210548dc4989a432497c7164981a75215e2317c655062518a631785550c51187e30f8824867b0cf44c4832313010cf619d8a30864b269419e899d064a266219ec33d065629f293bc52512c1168e9f4928b249e13d427b85a324ed523624596d0a41306dc1644bdb8822482218fd16906720c7a560c381071a2b023decbdb0f7a0e3aa45ca8706fe2a92874c125024e43a2870d0e121ae102487254498b5e29129aed35d0805506e7a793d3828a2d1a9b0d595070e2d1a641d691184a320a29ad5c70045114e29a8452a6bb4bb43d3419b83364122041d3d301054bee95d851ca5df17a48584c5f8bd23c5a5e8c6ff0de219fa58ad0932b8242a2555c3b5036e506a511c6fb25dd281e2b2936085332a8c14c8aa314460cbc4bf4991a4aa22fe37583cc8b230b24af886ee8a9b3c1483082d72049144e4c89640836f04ccabe419b8bd2412a041d2f701060ec40cd803525f64d7404294492cca53cc086811517a2153450381b7036a06341e886eb0e320d4458a845f07e249ecacc88be81074bdc289935d010a0454086819b006a5124b328083140e014c2c88aab2dea132ca4692fd29fa317c0da936b050e159c13e4aab9556144a28bc5dd29b5144e042819b006a144ca7980830a2e12cc280955d0df6536cab1419ba5ee066a4c8c2a713211fde90d85eb2439145e1a9953e8337522c0cd85170a260214a1187f72ac54a8637f86f10d011fde0cd85172cca4bf4a2480372541145e0cd80850fee19eca2495cd2dba145aae6c19b155702141a6966528924d7401b936b29e6598a3fbc19b15561c64b3283b12b9a522c36e87f6ab9b1c64a4596949557066c042935d069a5124b3295cd006e4dac555966399fe15a4b8055cd8bba317c01b8dfca8575becb6b432dad3a11ca0cdd5cd28564d740428115033600dcb82429986860cb20cdd5cd0a0250ac0428513006e53cca20956328924d74280803719f2599408a92fb076e0a64950827f04de1bec0cd956703915736b32944928564d74042811513e6573419f8669006e522c041929b0726136c26f966308b9573697d9112aa7f4bec19f9112a8574d7404292fb06a254fca24936b0ace50aa461c0911185550e1cf81c8aa7f0d4c1d8835126ba021408a810d25f650449b595bb0ad22e0626d84df026a14bc25547f78c1e54fa289d4490a265994503935d010a045401a80830fee550c5e88b810966132c26484c518b652349c4845d036a5596245845710460a1aaa1c513006a020c02b9665010a1fdc5e88b8109920cfcb374bd1940e19a40df96f297031fdcb7a87f7067e41123fbc5132cca281c9ae8085021a045401a808300a616445c083b108ba06d41e886eb0e321fdc1a84b818a265994503935d010a043408a80350106014c2c88353069a19443fbc5932a85144e97b851285330a64a8b4513a9164d7428996650fee13fc042848b29ce00dc9b5808329e615a40299701058e145ca11966f17025a1c8cd4a2daaca28b44d94517a6ba00dc041805329e64dac245966509fe045408686750cfa0d341d883d1073e315413f8bd12a2e14bcae68516ae03045408683b50ca22c5445294fca91f3c5485b82d720652296aa882c906d20a1a36cc6d924f5144ea4596650fee4d74042811509be136c342948f26d622942b4805700a61174b4685128fef522c3fb568ba47e1834888c1370266444416247f7a5ee4d7404281152e020d443fb80372e0a0cfcb455705876219a4a97929b07261bac0cd47f786a2136c53692b315465bfc01b8a3129e61fdc4c45701a6ba0214b80803726d6020c2b380572857122c1ee95a7285557b6af690b6ae030ed49ae8085022a043426f84db026a00dc9b580830ad2015c22e94110a27144c25549a988ae341421c431f863e26a2518d169064228c2b7fcf03209a0b5c81156e7a94e3c2a5e8c3b1078a0e4c5e856e589ca3f124d2c33706620c7c4d2535da5ee02149ae936b0ace5b9497d94492dce5752b7dc2a7053e293ab7bc7150d015b9601b96e501055bce1d88a0704165bcc9925327a64e038c45a56f5a6d6162c34254c38e2e530a358d5f10d6134162e08d049a1317042ef8d08913b0e7c44e56f3836a1c9ab78c0e918795bae16f90b6857f0afc18c56e7a86e558a0bec14502f95b9602b8ba8ad8b17042e28ce2ac3b5874018802f1c7d5ae673a90711f925a862dd8c1aab8317a4855488588f2221423b535dacca00dcb354f5188e64bf251dc20926b9101e2038f5093074bdc229433f867e260c51d8a9b8682570251dca9b147538463418e10a7774eec8494a15ad42246c1528a14ad430aa414f8928989b1c643288c4cad3b171c2e18cf6865b0cb44cc569b8a7e1352b4cc715189541e638a86ce9eb70ed483c4ec5a2f63b140d38f5a9ec75b9ca1b49d59da2069c7b149c593aa0a9c4e2568f8dd651f25c0d06f216e3c545c090328fef)))) (q (q (ReplayFast.packedGroup 6 0xb5c73741fb83f6070c4e94b4dae462d32b82cf1320620b5c85956f5836a05626b5cd6b05354c166a9824f1ca12b3e2a38549159d0f0e98283a6802b005492b83c2aa0b541482c56aba04640e41698f02aa0b3c44169902e980f0bb460353b7803a312413e4ed18dd65c1a621cdf104923e6a584c36f18862c22714d0a71c5203f476851cfae822a8a5bbc2bb16ed40060478091200138668e78e19082247f2049c1ed01253e961258fa4a71703449c54395872a4edaa61c5df2e0928962e48a24a90f0ec4a614a3b818a28ea668c05719a145f6375917ca4e3003ca8242c185820dd2663c07b198d3106a438c4086f71c64938409383be024a0e9c37b03a54a162449284a52f20ec31450cda19a283a1d6c3cd2d560f2a0c2c1850759450e0f481f12de9185e09d861711a1390674581ad03563902548c08f17962a4413541c7a52e071a0c5c18b22853b160ab815500450f7e1ef8ec49d173c9c88381a91d15252e4c682a512955d4ea268314997f32fc8af5751858e0b1409b932ca79748e491e93cb038d23464688d3f24d950a6a1482390df64952ba7c2a5129957d637595f4ae8b0adc18b4a37936228dc1c089d0ae7f056400e95b89e3b5d14b9f47a19e3a1e82ba6c2c718920b12ba5c70f0be55d2681c904d05aa408aba3c235062d5d16ba28f1905b24182ba2c2db05ba3c12ba1ca6b067623e2ba0c9e1068225b2b9fd039209a0b7c781573d836e0b0a54fd38f153d5cee0c580a6ae73116c7ea886921115cde1278ee2ae6b39cc782905320b6054482b4059a49e1b5402c55c988f649fcae45733a63a5cc6644877ca46335bc78a84111e112dde918802289d319140af8b7709d140b62fe85ff2059390e7768fcd1cbe3f440a88fd487bf390c1ef51dfa3be38bab97c22f1bf95cb6913847b2cf55496a92947aa2b737f412248ab9156456ab95c0131a8f32542b78d46ac0b58142bc5729837606d422e44078826101a1b2c30506ca079ab93d31d08f95c962448942ae470ecc1614197832e5992b90c2711e415c7eae18402a52b008c98e9294ae3b504c0b0820b19e53e7e6928f9eab83570473a5571876655c2b41d4ed09b9593eae98950ac930f1c38d5647a1ce52b2a4dc2a50c8e292a47dd64911f537162048dc49443591c51082a5124d51d6a68949a935b51d44d68413082a38e23d6c7ad2c9d439e98a90e6acaf5a0c07780f307fd576e43c93871e413d167a28f5d082e35eaab5c383071a0aa448747ab8f5642baaafce3104923ee2873d0e7244e1594ab5535383724d4a44bc295112e0a5a9c5c53d2a854d3691c923d00c546e6aaf84dca31b128c6734e43835606b472150efa9720294aed43f191fa0fc49a650cb9c0603f475b494f92ca253c4a14adb956a4e2c56d4f69835206b479e4f379e4646347b482d321dd128e43c84a31e4112a643c84a91e43234414a4ac19e423cdc8c082d7219527c65608a13070627c24f7c9ef0702595a866d1b915c1365e12582551b2d391e7238f129e473c8c16f82d721993c8e79182d51e755c6e4b2894f92ce252468e894e9c8f360407e8e4689ab137c26a950b82624c4247fd60711fe1b5a9d3d50d274e542ab8cc2ab151d5c5e37a936caba700ecae98161025a0dbab3dd3e9251652b24e4c37b1391572623c847701e25722873d315244e21e4b3d82949ec300fca5889049e433d8479082df21cd3d8616982d51ec15c5621692ecae271954b8152f38a7e4bcab88d47b004e548c5e55703a9da4c4409583189beb37d48ca841722c54bc6a6092f1069d339e14a81eb03e2339a15fd703057d5c3e2ee8296a74f05540ab93a6920b0a5c43c82950df61bd4468812f12095c2e2ee969b91a249b215fc879052a07c415f88d0ac8b49ec22f969b02c126c61c6970a935b380c20c91c6847b26b41bd83891361016693f823d2c8a016423f570da4824acc26b570b87062722b84c50109660fdc27e56fb9206121c4dc5467adf6079a98ec0ed2639064699e9467032248faa3ad47524095c1e37685a6ae0b0fd432b4a1b8baa174c50d5701abea13e2b7dc2b70bc95bd60538cf88c2b504c92486152885520667f8318a51f069c76b515da9020902238c2c30e020b140db84712be137be6f7915d082e463a6f4d28f271126763758de89337266c4d1837f13395bce0c7851a9bd31bcc37d8de8adbb0b14af887008f7b069c3de49ef94220e0c4f756d7922a121c4ff56d1954a278c1c28a86abeb1bcc37d86ff1bd1444688882c6944b02941b5827c86fb28944e3837d144d555616e91a3aaaa57d48d18411238d599695d85209bcf379c20b9172a1a703f4b494dd5a072375407e8e8a9e3b434c16e82d11e39434e7a082cf21a541162a590452cc935ce018802b1ae55a1e006811f010203b4011497580260b2204ec09d12e959962a589808ecf04bc37745718cc615fc93e42678ece24ea0b1c57102c6099ab31d4b9050d03d600c80f5036d59065178a290642261ab18d0fb2c53375420b9108815702ac0e2558fab1e454435b91489bf70dac6fd55cda0c2417c359905a922305ac488540f8e7a02ca4cac4ff132a503aae0ce83082e354aacccd4f05163542abecd9505163692488c0f12c511b5eb1886d7122154fea048822a17b0b5c85e544d83e25132a79c1e318ce070a9d4d4f32a7e4ea44d9553f8676) (q (ReplayFast.packedGroup 6 0x17ac76f8ecd08523b022aececf024e392a276c3ed01ee13b47d785590b1e156c2a88401008a15742e79075106220dc3fe873d00fa21dc24a8ef48abb15747d894bb16b21cdc2a98775051608927d8cf790b2e40727d7c0f70aae001c03e87370eea08a42a985eb1dd2049c7d745539dd6049c7d844ed89da40042ac855101621cfc41c85cf1f76165c90f43658236128c28084e12a6654341a784470c4651f41f684af04b60c6421d848b05d609fca8b858d07ca091c18d80f728660d541b280992c6616d472f91b90aa5397e7428e871d0239e472f8e7d1c6a1acc356c50524b9154e60d8fcd1eea3f547e88fd71fb6154c2cb86aca86709fca8b83790236120407b83a70b221aa436581230d2a163c2ab8e5d237238fc0148d52a373009c0168d6e9cbb1f3472e8e851d0e394473c88271cf939763908e3520ea3f347e88fdb0b721ab271ac5830afa42da390d0a31fb23c5c85c872121191f368578e81216259a47ea455793a603dc6b185570f9a357e01380291c9217ac72545579ac6155c3e6c41b0fca1f3471a8d651aba357c6b38d510afa497271ace350bd654e46c181a913f138d67128d851c26369471d87218bfa1d322abce351eb2393c1088047284a1de43bb88330aae17ac3908e69012a3b022abc5610aae173a727ce531c9e395472e821308513d667618e5b1cd6011c0a74e359c6a02c4a5d80b3012206a47794e358e6e1cfc3ba87db0ffa20e4a128da10bd63efc5d68f769b433ea459a8fb09ac713b46d08d63005a36026d0c027135113b62768e351ac638cc6d0963d1c6113b627689a9200202c24d4ced70bd63b62276c7370eea50947dc85eb1f75128e25183c709da083426f811701ca5434a998d250a7614bc91b8d1f08020e4c97644ed894608341e3834528ba3d6426e811701c65434a998d252b1a13b44d44f59841a045ca869533256212b45fdc20d1a4a085c1c98de32dba04f2501cb331a55128e50184db2a1a128c1a496812566567cac544a39406136c26f95332a1a096c1a797a52b3e0e9c10c821704fe459c2518bfb06ed280ea99950d04b646e41d3821904fe280c26e8f59286614042758dae9eb3137412d827f2a2e08641d38f59286713fc1a492b32b1650cc9748d7726461bd425586bb003a4ed27acc3a7069e1c6c04c84ed22ce2c62501c25b237209fca8b83a706aa046c07b8a0309fe0d2433e95352c3a10f4ae096b9199e0f9c3ec873f016252ec7ac5535874e0d54240976b09161abc3c591b32f565e0ca9597890bd654d497c8efaaf57585c4fb5783828a500abb5c3552ed5280e256825b237209fca8b83a706aa0864a9980f7069e5924280916707ba138427794d10f4e079c15e8579013216d4b0e97ab2f06333c1f395c10fa2306c3fe8eed14063f42bd6c59704515eae7e48c1b1ce95dae07b976aa373096c10c91b90cea19f45dd853b2d2230940fc8697132a00749b38d2aa3730e6ca99950d04b60d3c29d862323714f062dd93c0af135e247a557a987fe48dabd3c9512c752cce5dd8b330d95485690a92170bd6429a5fdc36501325a22311c6f3060a4d14ac544a7aa66543410b8287014a208c25384eb17f5129e31184fd094e008ab01d58b2c0635da0fccc250d7607e2952d24f2549355e6ab94b682a7287c0a957018ada5c02b32c7a70805518ea68946308092f260cc8bc92cc95e963639648af47096c1408294af4341b4bcfd1bf0bd647020d7c2ed035d5cdea05845690a33c54b9b8d6e903f028442885c7103d4d661ff935907f95e062d99448aee71ad4bb7c5bb0c4d5db62b6962ca9f725440104f57aede3d5cbb6514baf025dcca7d50c1a1823fac8a58b6b22915e760308022af37478c208921eaf33333c2be8583238d5e5e68b82d900415e56afa84fcaf271834ba857919c6e092c6ca555faabe36f2bc7cccf2f1e471c2c191c4af1f15f42bf91c8af1b2dac6e7578b9c760b7c6c257898bd63d22bbed77d1e955e1e85a8e3704923ef29eec6f127b906460c893010c7d5e1678a84171add5e0e6df8417216d5e06a9582df21715dfe2f591c6aefb0b7c8e446278b06189abbdc6392ce953a6a748daeaef34d845a14415882a373c2098dc2882b106420a90dcaeef378c0e557718dd61bcc9e186cd89a21b328dad28d2ee13d5e8da9303005e1f6439f94a10166069c7ab51b59e9246d467e91c6aeeb3b747b7976f0f795dce98187d90e7e528405981a71e1553eea7d8f06aee354347cf576fa3263dbc16f9222aedb392416f8edeaed7299c68b9769805a5da2bb3cca12346160cbb357698aea299cb508ca0aecf328453390750ae95d968a38f2d03523a6a60ad46d1829448655a89eb0a4a2ac26eed1471bba1044890448389062ab28e5c3b12a1a4ac48e54e73a0a6417c739905720c2416c82e85b90afa1ab2bb1ca1d148228bc0708a3eaec33464a99575fa02a486c5b590ea99bb160c66e5541aa82045ab02c37328965812baed0731f92409c5b59070aeb707c409e931c9ef73dec7c78f9116d63dd218fc1fd063d5d6682d90b3216240c45b58fd494332864152891eaeaf4e0c1d34f33a2c6432416b8f32aeab00f410e5741849e42daaafcd991b5636fc5b58da6a3873fe40478eb4a1b7470c86d91c116d63fd26c8d55f04aa092c6c85723803a1274a985707845a5022737ce3f1d0e) (ReplayFast.packedGroup 6 0x407c3028cec96373274379851d01ee299c650857516365bbc6359302963715d48d18ca114ce03dc86686b3196e5d9c2d78a9f804e37fa036c1310236045c072844708761324a2a814f242a43340368b1a829f045c0749533236a5c04b0a406daa06048cac985af00da053c7694a99a71e2a7c52b8a8301c22a62690c4c50992115a311c00b069e096c064811b091654cca868613043253b447e97032e265344a31944b0a02188cb3a8cdd92a258d2311c6f32b1614ec3114bfb8216044c0fb46138c26547c0718ec496fb288c18c4aff8d6e485a506caff23d9105620a8dc721ca105c86b49d5a36625dc50789f929ca28124dac9b528a227524dacf3b1d4a06a48c34795a9e20a2c3ca48c3889a1b4a413d6471b5d205e2f892ee8b3b16749644805900a10642068e08900b47842078e308f9b1f3420c8e0e8f9b479c2078e388f7b387c902841123a91ece18091108e4341dc20890a08ceb38945be8dd08bc343d4a4992108aa7136422384da8aa317c4a9b44ed8bd638c2005c0c9001506167d990a68017002c08d818509da111c12d93a72cea0f8408d843b0aa656b4106945d142215442d4c6b7185a42e22a8c551215d157685886b52165154e7be905d0b2e39cc257905889db0614021800b274e046ca99950d0aba0ee4106945d068a4f241e881171a4a1bac37480d301ca378c21d84470bc2154c27684d92e464acc7cf91df1e46278c69081ab2b8913b6257850126325b1c157954506aa16a486685af2eea1ae42768a108b5316a42a885eb1db2069c7b645538aa612bc09c4553894e154c2f2c5af219915760c2800b274e59d4ad6855c8b533b5c90f920d1ed633f4910455d8272046c21d84472cea4e9ca86825b095e146c25395030aa616bc86684ff0aba16a4b2b85eb2af116a68d981450ad5157677285970ab915ae9c7931a8abb3ce479f8f411dca209c79a4553a32a3aa48c9918322e63da43598a0c894f463c2f591908943180c6fd81e6830b0614b44800b0942083408b834528ba0ee40c293d102361404b0e848b2a66543407b82171bc6127498c84dd2a8a10f41aa95c122961ef4251d7851e0d128600581852cea4e9cad693d0830b046c245800b04b6128c106945d068a4ac41e886eb0dd2061426f8457094e14020c2c11b091659d4297843d030a136c959950d022e038cb16856d010248da0c2c11701c6034c9d395332a1a12b4ab396c7010215b40c282af2c59061607b84a1030a15447ab89e28aa316bc507418589da0e34551899f14fe061455044ed93822ad456f8ae1030b07f40c244a38236122c00584a309be137422b950d050e096c41184ed24a6536c10c8d3e89db208cb2f958d06924aca25ac3730de65a04a8444a3823610f400593a72cea56b4250c0f718724ff4bcc84a10bd6457a250cd731186379a1b2c1a71d69002ea86800b0a7a46620fcc091011e4012005d5332a1a096c12380f70946010c13f9517001608341a283c7191e072c1c98d2517f6378cb6e84b5095e127425081f91cfe40bc85390ad1e2242ac16b8cdc83f303940fc935d1a6507e60218de3024603949ae814f1abe00b46bf414f8b5215441b284ed011e0892005c25b094609fca8b950d0236091c0058349029e15742a984af0876397c08d950d0aa610ec245867d09fe12bc13f80f7237207e41fe86af0b1e1e2c72e86a9074e0d542b596a11c863bb47ed82d71f8515ae39090b083f346e413f95170b1a03dc257867503f2122c21d83a70f660d543c589b52462338c39088772be25a8439b82c71f9a3f443ed87fd02462cd22aec11b088e128a0a7c447029e154e26c968125665a44ac5414f8cba09fc2c68481095e13fc33e848b0876053c1fe83ff0d5e163c022878b0aa6357c2b585e51aca35746b38d512b3215f496845538aa626a42ae8e4f04221f347328e6d0852398a3e6d4f10ef617ac4028e891d9a205c760455d9ace15747ac4553a36603dc2a987cd1b1e06a47778ef51dfe3bcc10a84288f9b52ec39b926713da17ac77481a91f71154e3e694bb0e6e1dd43ed87fd29e23eec2a98da0829f19d432e827f03f20e9c1aa87b30f16338caf882c70246053c6af85e52b0217ac6b245e5805a36046b68d871afa32646c2414fa36603dc0a785e51ac65a847fd81a91de1358e8f181a91ea5053e6b18e612b02053c72c84111a9d053e027859b029e17ac7604d63a36603dc6b196a12366363c0d48d6d08223bea6c7d1b32f565e0c77c4d6387ae1f3460d8b590b7a013c7d447cda03606a477e47b3874e09fcb0145e59d7617ac75e45a9a3ba17ac8ed45578516013c3d945518b2a166c7da44ed9b3e104480a43659f6a10446c7422587ae0a2c02787428017096c251827f2a2e54cca86811b01ee0d3c24584470876188c18c800b09b2158c93d941106aa0e6c8b3871b0f4e2c642f280990b6a3f4c73f91b91835002ea8684a3069e046c22386230876122c175825b04fe0f941bc84812a66091c18d80f7095e51f428084e106ca1c6c354800b1cbe46e43e68e5d0e4215642a885cf20ea20dca948fcc80170fb40058faf09da156c6af802d1b0235b46c38d831b0a16a45a2400b87da002c2ac858f0ab6154420080450aae173c41887750ffa26a46b185972b5e08926b1ce531caa2c0c71e45579cb6165c76e400b81ee155c6b1800b0aba))) (q (ReplayFast.packedGroup 6 0x344b814ef1a5ee020c140828501a24c44b2782f92bce0082777d033216a3f5c5b590b69dcb03444a84ecfae920b3416d8dc09d7b327491b4ebb90f60b22752c12f1d1303449884b7da6220d3c0958b7c8d9f1b3c26289f296630bb459846cf81523a941118e89076e0ec414082850192489437886f90d9e0ecc61a8bfd18422f4c60186b706ae2afa532c35714c929361ab8a4c9d4b13244f94e89899627ca496c3b3076e0ec44968a5e9ce71aec2bc4e6dab1e443488386b32215399613882930df6085c92a40c3a9020c640619532973300bc5cc4e6383562cee0188b3a8edb0a1414090391f8a1db48254e61a04e3c1c16b90728c2b063430a836e9cbf595ca1b4e5d825a5bd272ac00b06a5394e2c3862c9c9f5834acf436586ca3d2a640cb0f0a95304e0978c81282514d60db8c130a6a4822726d1371d26440489c8f2919fa44c2609c1b70616304c0114e43961e4cb271ec6eb060a2d32431c39f0416055c76280bd038d094e9ea886284a355b412982511be118ae2fe862a933b267427a4e1fa5220b7494b87d49c1f513451183169c13401480185eb1f9937ee30a94ec9bcf03241434dd394460c4a3c6c78d10c9371e32896f69b8343dc87c85eb206d2f161308082812723f4028800f012606e422e4739811e1e1439c8833178a02d41c28b64944f0984005438b9b820e341c58a269b83271c1c489ca9b2f365ca8e4da1806200bc726401581a2150400a92bf074a132c0e44015802a1a2242bc09129464efc9d7453f8f420e8e78d88571e610a0ea20927f0ba100561d183a50a7e2a0438a8283074614fc1928a81002a0e946c78da10d361af4068966308ad36861d1853f1b422a0200ac6310c6e1c541d28dc901a248e414386bd04e6005229fc3a3074a14fcb3b863d278618e419f8e05019608d434a86d101a20e9429f93c32cee363c979923d02ae132c18a8b772c89032e065923d062d368638a83a5285d363e0688d8f25e5367e69f962a9b1f134c95f42cb804608cc16541878dd6061a0e0c1ed0381362e70082491f45361e1a7910f06a53606b2883e69afb412c73896e5207535ce62d86ca9adb269463b4d6397964efc5b24d5f9ba2370435a8dd29aa34c746a892549abb0cbc8904d57876a2f441a74d518df652ac23f4bff8ad215945ff4d33a56651b4a0f41f387b607ca676c2ab09121c42422d0471e0639c481d9023108a413266ec7d107cd333e06c85d5054a4a12388c20300e21c441a08c61ad2e4dba58dd5951e9e50ec5a38b430e1e2f524efc0830235199e3878a448c0b020c96240b98762277c30280b90cce0d1c4ef848101064ac458d80e909fe5d8a58dc0830395199e4ef8083017200fc1d8850106a2531c0b68af1256249fca68866702c12bc608580932239277e04180b92596318428084c91bee2c6c93f803f041a0ec41a894d1025e05846f189df15e1318604180b9007e08341d88719068e19ec26496951bee318400c88fd15e2005c9a94c61841a0ec41ff80e925b207dc0d986fc8ccf020c01f820d076205546f18605022d02e601f820d0762020c6308ccf11260f44375923706a202e459081f702c233fc3338318999f318401f839f076208340fb80e911fa020c10e8565080248da630c03f07d2087205cc15502ae08341d88de3022e024c05c8c6098d707bcb7a86fc94c70c4c306857884db16ec136417f866605fa2fbc2a314c617da241d5951e9e0c9c241404f8b36013c3ca45578b36155a621c6ed22f11dce3b9960697f7564c6db4bc983ce0c143804b41a812123232bc4eb0cad2cce0f5975a963713c42804a99a6165e1a4d4cc4304aa092c6c544b5aebe4862036d27f28e9002e005862301924e9a005c0c9023601b400586232cea0324a2f825b29da5434a9989a9098a111c25a97a69353122c036800b11fa4c4417c83ff02620324a76825b0c4659d4590945f135210ec26a96c5087251b4a7d49a9aa665434b3a8d21096a3372285c0470a15188e31180c9029d188e036800b2c5e122c59080c90c4614ec38a8b331a422b5a311c06d28be002cb17848b0192543447e83a704b6086498894ed04fe562c17c8d770dea5082309c6eb2d95181601d80c717f5163e4cf8205151d053ea99950d04125114a62406d8192188c08d8481041a045c07480e32a66543495883450016323c309803f22a60864988813100da4b8c14386eb0dd2597cb168d21179215b4b9180812b5248dc22391df23b2433409c8a990b5e0b54875406d8016188c064950d2a66184c1068117262208641a29153007e096c6478247078e09fc036814f2d12570426287ab0b1e51ac33a85af0c0919d69eb90708c0b181420b8cb71b7d18168138b4120e5163e85b8fd7216a32dc837414f848e002c0648623041a0d14647950d2a66184c08b825b007e086498883c704fe01b41c9813122a6163c0a792368b1f002c09881230192188c106811701d20394a99950d0772091c262850109c22c6cb0a8d1f0b1e4bb428180f70c0a26a433a979e953f17ac8df4675999e00bc1f387d10fb21ff439f849329764032302c0f70c0a16ac2f5957b153e105c6b395130ce92a7e7d18c6b1c01181667697990c0a34cc6a89075005e2a7a6a8cfe11fee355c8074d339cb235946358e6899db407471b8fbd18d7011c3ca46058d66471c76f921321ee) (q (ReplayFast.packedGroup 6 0x59ac3348393093a5c8c16284c9027923262408083178a120c06f8b432836288440780c928c219b4a2f943505f223249b086e90e2a4c44163958b1e4d28b60738dc88bf351f427d44838106098433680c90902579404180790906019451684fd080215b453285f901c65752532c083090619b406484812bca019403c8a2d09fa10042b693272b2a2d0c7a78b470e262f52516c4810dd6193ca9780df1635217e27c84f70b421002241c80f0106032424094610cda098442f945f090628b4a808685261e2d0c95984bf01be12dc5a3958b26c23a2a516c48109d6511a42fc08300f619b403280c90902037c24e966b1635203e04180c909025794336865b250519b6336808314422d0a336c0651e9e53d4336959510be285c407485f840a4dfc3ac87c72a71203ebbc866d942e3d3c5a381fd1e9e0194041945f29ea50ec9bf8645101e1d74206885f0cd928867a7833306765654a2f943a94330e94a324a178902037a4f8cdbb01fe425a4d8c52308a921a66c184131ae9143604894b310d21fc41aa873f0a1a55324c1d093215222ce20c8db688f7260c0b985df08ee0fd428085df0efa22cc23d81e328ba48924c1c5652eaa260a4cdd30f2c12172a0a5c02d175e069c004814a926f119ca83491d851259ea3b1c45b0ec522fe78c8f710bd63dca447c25d01051f1621e86d48edb475c5ed8e208c830fd4252423d847a266a30ad2211dbe06a47b845a9a19a3574a81455d83d6078c0e1452199f25e5225ac6f527124b021c2d66108fd085610a94ce86130f2ca9383cc857f52b49dc426dab9a16a42ae424584c24c920c3d3b3019729746ce409ba04a4184168903880030a1414080bd0432000404d84d3057e113426488a701a24c44ae994ed04da112449f86d31bda12d42d789f08137032c04d81311d11032e0de84c508964c4449f8998813703441428001050200ec05e83070196490444088a709960864988812d0136096c13088972d1204e408481871f6e22545b48da5082e40720c3c5eb1332123421f845b202a1f148f64109a1b243ac20b8dca813723f4920888109960eb4b538a07030e091418490590212411c8188f8b0136301a084d0cd021227bc9c74109aa062afc084833b1bb50c264a59141220a45147f490bf1f2e1ae45324307868a4c9459094ed0571032e1428281017a086400082bf1bf6032a15fcf6107590ae61a288bf2b71032e068828500020a0444080bd114e09b4065975912960ae4860826121b60afc16a90f1082e373215fd4d524410ae688382611bdd032e14280bd0002034445386d305022204136953d13de032c82f9025185a2fe2136c6d30572278c5438aa504da30b41c2905e85735d64136d64b1285032e152971a8137416c81883571fa9000605e800104b60864140803b01964894bd193151ec20afc43c8297013603440f584d1248218cc92992c116f9032e06580bd00020a04142826d069e0344bbd964e84db096c140828501a25c0cbb8964e819702f40008261050a36ac142905d0152105c20c925b25c1000614280cb05720344265905909a6134459082850502574ca76803b12a218e4bb895b915020c1c7e281092076411c3b68585106220dc93387d704da00041f34307860e40d215cc28501960c247529025050a41842ff903905a2417c2c182811f8e416426284c920b6413c61682b91ca50c267528281050a0c2444f95d286130a14b3a8ee4860f412c7ec82cd06ae2a8c5428a7a830f4aeca778520819748940688281262a02f410c828500764c440658187060e5dc4b3a86350996134c43c9723269e058a183c0cb030e0a04142964f1de2112464b4187817a4c44096813116420a0498a828904320a1401d9333120a21e414b84cb09a218d492992c12c9e43fc8c38fe31462440a065c0bd05024fac1428a812ef64c54b27848d02a502f69b28281050a5d542b480bd2492032c0de86150da6061c1a683251cda3074ba481091511061e447932481975d542b480bd2492159497b808326ca0a0414295d311fa090cb3a80cb27a226a40c38307112e285450c83090562357c867841721910c2650b891c860f020c1a683251de1061e0418a21112e28ac516834d1de1032eb3a95d30106593c44b80cb1442061a065c0cb030f557cbae84171ddd032e50a956b136102f6baa857b25ee020c9b28281050a0bac0658b8b060e225c05e94ed2ba659d40c38309142a24dc51089b10c42365a184d55f2eba3dec01583e70fa21dd4a3d8eee830f0a140658307017a5c0c379864105025d542b2818726ca59d4988813111fa225c18d8b8b25ee020c01d813f19fe0c2451093cf148d33fe262963a8613303c6f790cd271e551c3109414817b0a04142803b017a4d5467f86eb0dd20c64a218592860f034414280cb05022e2cbaa8565030e509c18483070ace4bdc367803b26222c8447e813124a24c5477a83d103c649b437a8ef29deb0a04367828501962e2cbaa8565030e509c184830711fa49443749315262204c4590856725ee00ec779cef3098a112c666889a9de74bdc60784392df1061e94d83cd075a53b437595e881974bdc9b28281050a00ec77980cb067e061c06894ed2e7d061e041818701a23bc6b27963081973bcc9b282850d0a1944b7b84c51de2032cb814ef3a6ca0a141a98ef32cea3bc2779c3530ca2) (ReplayFast.packedGroup 6 0x40c0249161007e4b6c9b295a50ac206f4a7690df06ae141c47e8b088a0f16fc26291ba837b158408192db2b4a4d940568ff90092458428390df113e0d5c2df81bd050d16fe8b091c10da61adc5444507820602b402485068ac3040c96d95a5015a01248b082d521be141e05e828688c30674b8840bd817a0314a7640ad820601248b091c505023ad405691a7014a09ac7008461007e4b6c2b495a520e2095407e850705aa437c5ff924918663e8c17580450b2e08a43bd94ed033a503a283c91b017250ac13788a106f911861358103050201248e2846122c20d947008eb520e2095407e8c7a88c346ec7a580ad234e17240528103050201248b082df05a65df4ad290df291219ec30684c30af2003c0098bb10962194c6a38b471886021c9b385a684d7040c04140ada3760a0475a8091178a040c1408eb5009245848e28ca104d63d2c96d85652b4a554c05681ad098a4702056ce011d6a41c407e82550ad215940138b5d015a1cdc3ba846105aa437c5ff92491f460bac6a04461938e246ca62950d25565852135ce0105023ad483880fd1d6a01248b081a7027e380408191c504aa31ec16f82d32efa569486f867b17624bcc4e74103809245848e2824704b609848388fa31c02011c2cb826b027e00a408184610512089c3bd91af194246ecb2b84eb236e0f6c09387430ac2469c04885071d69158621f8eb506ca503a230c4611ff2040c130826b04b63e8c1238049050204fc8b083651d6a380401491c50b2e011c1088ca1083246c405987370eea50941758561234e0f64048871d024a049c8b290de8ac302942e4843d08ce4d9c699965e88c30984700826b238a096c7d1907100924584132828b263e1de48d787850f2e469c21e91c1035638f421f8eb48207471412d8fa304c2380483880fd02063ad48d8828108c1141e7d18289044e1de43c2850705023fe2283c2891c8111867fc828b263e1de43c28e4084d73d2c13584cb23750efe064800084d73d2c1308e0120e201248b08b5d2392289c0008eb501fa09ac8dd84c523821b4c6af426b809259dc1308e0120e23d2c5ae8a2700023ad407e80492392458413590df05aa250a135c2611c022d7451380011d6a41c407e8049050e47248b0826b077e1adc29e91c0877f04bc4b4834b0692256c161826f12a509ae097819d00922d745138001050e09941308e0120e23ad407e978f2392471412d8fa30b2e08448b08cbd1972197c33091bb096646dc26283db0bfa47046f486b7281e258c3bd87710a0e14145b785d70b7e20ba024c27f00922f14700404980923e8c12d806513d23282024c2851d6a470c0248379063641c48e2824f0b2e011c10f802700ca3fe407e828b263e1ccc3ca877903fa1c4c1df85f1235e179c3c287cb0f8609a413587970ff21ec4650841103061a442b0932108c20d7487384670e860acc528404980920a1475a4e418f2e10fc8d34049809241c41308e0104b63e8c8e2827f1c7b009c07e80a91ff2470c98f9523015901268e282851d6a38f47a592db04fe020c8388ff92386380407e8027015a1cdc3ba87fd263e3e8c5ff90df237612cc8db82152926012427095e7234138f6041827f1c0238f486f8125050a3ad401691c51ff2470c83880fd015a1cdc3ba931f1f463904144927f194139068e290711ff21dd498f8fa324ce00b41358561264246bc5a480492736468271ec2851d6a09fc8388ff92386020c01691c51c0203f405687370eea4c7c7d192d3194138868e0916123921b4cbbe8e0b8d6e2792465d1b707b6049c4654c7b938e31ec48d4dfba5220b7cb1387d89bdf03f48554d8b81fa040c76447339f46362c023828b00ee1ccc933877504d61564a784ddb8b0a398a6ecc5b90122200c9df8bae9b9b37340d581a71db1373675581a92321372e2cb87429b3b17ac8d24d599ab206ac0d48ea89ab34a3c8c747bb805a00a40188d58871f1eec1c74bbd8d6a160c5de462d8c5a157c3134be98b0e04942ff8be89aeb392c79f88bf1eda1b4c0e48d5f8d6e5772434cf452a423d1420c88688c5b160c31693572605357601091a305be345a1b1c2c306c65b740998d2499ff4c44a76812b19650a462ea8290992f05141c382e8992b0d243c58ce2979f4d145e74429a5ee131c45f8f15095e3c3c2608f1304ba3b8c10885971e2e10a4785843b0bd23c32616c6950da1301e0098c9497f3005c938421587b60852049c6cf01252f6e1d992d496fb004cb91449f8ade127a3f7c58d0fdd153e367854e968f1bec71e4b1b8692020a1cbc3971c1506560ca9584957f2ec49784995932a137a50bc6fb22f922961d992cc8ca704dc45242c18d3e0b02299c3370ca5127e2b4849e819b063c2998481142e25749bc842d0dea073c9fd81e3019a4c7244ec53701a222723e6c217043209dc92382bd0caa1f32542c6392d2129ee4d2941094cb46aca8647cd84324a0c2bc83f9221d1ef63e687bc947b28f4891840f1bbd28f620684191bb128ae005834c94435e0482449d1a15e104c836438b871628f4515838713a123269198579046a0b1a407ce411d163a640d38f2a8cdb57d492b85008bf351b4a5c94548907039cb1b40df8cda12040328bc501be120c375864f2a5e2c6a241c08309022f1424180df101e01ec03c80c92bca51843368065119217e4200856f1636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec263858d0c7e134c056804b25ee0d2c40a8c05034603440e4827f10f2033435385c508aa123422d922500d10336b7980cd087647e20d1d2f70696012c4a8954d231502b697b834b0df21bd4025858d102a3014a6d80c9029e2544aa6806ba0be01ac79f40699d0a3f6484691b90a19012e05684cd07664bdc51382e1034602b4025827f00d2163440a84c10a7609a217fce8501fe4262170c53d0159068e05680690346133c46341a3815a130405684cd015a4bdc267804b04fe01a41d9858d102a289c76a8f671c5a462c855921d01fa069c63a40b5abea54c2056c04b04fe01a497b80b5034612f4a3680ad114e0e542648227242d09a68558ed51c5a462c07e86d6815b02d4264804b04fe02d40d180ad04de134c8c590ab243a2bfc3d64227abf643320d1c4d30da502d6056804b04de09fc034858d102a02d41cb8227034638b2113c27f098e1b4a0d1c1f9039242ac17f8ed4816b01a4025827f03f202b497b80b50346131c0d841f99b9a3cfc72581ad1ed906c60e48ed51bde24520d1c1b11b9a068a0d8cf171c9603f46ba41a383920ecc0d18eab20be464c8cb80fd1216246416b86212316434448b84110cfa13fc1b58369069645bc10792648347068c770940d2171068e16f8101121642c407e8ed882030b7c70540b580d2012c13f81c9015a163440a8df31b0a38cc6a680b51c4a12ec71d978b1c1502d62c6881500d2359c016804b04fe37cc71b8127016a4f1c71d40b58b1a20546de804b04fe37cc137835525ee02d41a588fe816b119431f8dd10bf60b4c1c787a9121502b61d992f70b1a205451384c71c5a301497b804b04fe01a41d98a2709a6131c07b80ad072e18e41a782eb24323b547db89b52a4902b61d992f7144e01a42c688150976134ca99950d009609fc02180ad114e072c2328b12815b163440a92f7009609fc03483b3144e134c26390ab2a1a51bc137806b2b5a3cfa035cdcd2365012e03483b306aa4bdc123858d102a301402195db050e0e4c1cc839b0096188c08d953309762afc33d84d3099a38b476a806b216a3c5c7ec8461214501ae013806b1eda3eec907901b243e011c1ed81270516023c6e5406b887607e457c87370eea01347b78efd263e3baa026c1a92365012e034828707360e641c98379180a010c2c695db06aa205418d804b027e12f4267806b1c6636946de957d1ace389402680950202384c21d8e1c80d701a4143804b07360e641c98379180a010c2c695db063601ac85a8e851fb23e3c0138213011e02b43bd947b05d63974609834f06ee13242699680815b12f485183db180a3e3c023872b02464c4204ac5bd25ae4984591406b86aa01ac7de8e5b1ef2009c1b2406b827e0d540358edd1cd64c7c1458779009a1e146c592d708763b0a035c13f01fa01342648170809b242449789291272216c3e387cb0f461da417082af25d206c4499404b80d20a1c1cc8c0500861634aed8355102a01ac0258d851dfa3c5c7758e4b05164c7c92c8268809701a4143839b07320e4c60280430b1a576c1aa92f7048e205418d8095165a2ca46d28dbd1b2a55f46b3859704d2023c01687870f061cf43bb82270096013405681011c3a111c05a819f835238ca056c909125e24e40d1819f174e216a04ac095202e01a414380951cd63f640568399202203f4260841928da406c80481a90876244c2829004815b12bc80b409580d230141aa80951d0a02b4230cc051f1e011c2cb808f042600a497b824707b6049c3a187250f0a4b5c846843b0832307a04ac029012a396c1b2c0fd0832306c7d685bd08763ea204ac28b263e1de43c2826925ae3b0c21d85f11d9101ae7b78e37216a3ef480e8edd0052011c07e82110516023c484892910fe09a40a193e080d3163440a8c0525ee010c14282812bb60344ae980691ede38dc8c990b51f7a407401480470422032422191f100d60f6404a8ac9068a22043c392b32b0e1caa034cc050b1a20540688281050a4bdc02180c9088601a445383451102064495980bf089a11240de858d0086257426c85011a220fd4488802304d72c3c127d387130106f680491eb183e47fc51891f4820700a40238597090901a6aed8355088601a46de8f171fb23e3c84680290426011c1ec809525ae1e1c3958127015b42ac25790a280d3110c1aa806900d7110cb0388ff265a07ac461844d0892310c3be88f9098e3d9c9e991f880d337cc7f88f9d22ea237498f4049a38a01248b08103015a06f4034806b28861ba451d824f007a41c4a44924d2efa5b52127c89f1ff23ad44638083069a3804175830108c23e8a034c06900d701ac0de8f4b020601248b082d32efa437c0a0d48900261cc2035c26b1c02040c8e2907104aa28a2034c103010606f47a580ad020601248b091c51c0201ac1b2806912da25ac169977d049e437ca449301180e3e8a034c1bd009245840358365015a470c2b08f4b1c0200a47fc8213020646ec283867b05be38844e384ad00d2232a035c5610cba06f47a58e01005202b4024916102063fe410991c5007a5d5483894890af6569412a977d115a271c4bf81ab028247048dd84ad236e18ac3f7806b109e10fc3958095234d15868dd8049037a3d2c8b0850705be54448e24507815a040c02491c92b4a4c0433d83530c7e130c1cb4357aeaa0a1a0dec0ad1ff2) (ReplayFast.packedGroup 6 0x105c98343b59b7a36ec1238d89076a36fca44803d260a00949b2885125ee36b42c093030fa21f643e992670e7e20cc20993cf04fe366427292f928b652ec5b285e903fe06a4347930901b24a22209c24725ee36b498187d90e7e1d4c3e887750fa6522401280130b02165c0d3873902962ebc05980050012022c59d82d31b4e48fc175822b08264e5c44643b58c360ed4428824725ee36b46de84611aa60a041428d992ee64f3a230c2471b1236ec6de92f71b5a0f542cb93030fa21f543e9883b106611845398d9904fe4f3c16f8bbc88c3091c6de92f71b5a4c0c3e887d510761f4c41984851b6a157c2ff88031b4e4f3c93d827f06aa4be46cc43b5848e36ec97b8dad076636f41da930526061f443ea883b090a36d42598460890b36ec2bf8d890b2e17f40f98d9904fe4f3c35a85b10c49118612383b7a5ee5a221dac281050a02f4aaf43b39b7e5d047c843b184ea008a1cac25b17fe0872134d247046609a21c7d3e905f25e721b7d2670eea3e921b5c57904fa1a7c9db43659e7a3cfc2f58f0482c301040b0432984de576a134c27704ea57da129c20318a24cba113c4ff0949088e137836f03d6094a0fac22f1e4107b61a588e525e9026e767809a83cb425c820909b17ce3c320e2cdbd216a42e485185711e2d07060348a2704c506c633188be834702442dc93f2820705d40d4814c81bb0f6404880dc815b10ec23f406980d2040c5e286ff0de250d405683b507622a041138c68820701a405681f503ca55041d883b7244902b60568c011852040c61a857f178a2bec37c87030de21bfc1d881a3050a09fc6178b3d17a6009c0d88c2116321acc0ce8d62836301a41da84c117a252520d1c103015a300437c83b30de20ec460181a32b9e25420d1c06903ca07b40d184c9098207120d1c3b11aad040e4f980ad29323002056cc2907660ed40568bfd293a02b45fe8cd516e60c6c08140ad80d202b4269831b186a4a843318a7c815b0c6c03486f10dfe2dcca1a80ad17ce30d2056c069098e27ca034c3b500d202b460083b11729040e0e08c34815b2f1403480ad16ba105c57d4069815a01a45e281b080d3040c03480a90d9e088c14083b5076e0ec4142892b2c0e09a40d18b7105b22f62134cb0518b20bb461f410380d202a43678223050202b414280c502060d92034c0ad00d209a413f8365076227cc1d9832919890d962f58c90865307b441e4269876e02b413483b507621dcc1134269978a02b40d8cb5d082e17ac5954069836202b41da83b104d22a042f592a11a5e2c141da83b707622fcc034828b05c329645258333131d09a60d880ad044f17ac63641c1a5422f9a0dec2ed149506c60568b5d178a06c420b8af683632f140568b050516165c5ae858107aa0ecc1da83b707624a34b03892d12560ac40d88aeb16562bf4a579278836302b420b8b5c82072c140d18b7117ae2f641698b30815b06c405686f90de2040c36693dc820702b41d98c8d076225445ae810317de34ec2c283b7076652e4674828116be02440ce8b98836302b408183b707662fbca5c8ce905022d7c6468b5d076206c45cd81a71a76215c3548950836303440e0410384ca02b408186cf050d040e13280ad160a0ecc1db8c29191a2e6c14581030152088c0d88c4e83472c1414583b3076e068c5bd8c3b03630b4c52641a3960a0ed41db83b107760ca452c82ed16f1040e14380ad96ba02b40178c29160a0ecc1d8827f1a762fbc2c289ed0f0e499c39e8831179652445b240ad850a2d7a034cb051742314a025c0690c6a01a402580ad050a0a046f340ad8c66134c2c68815180a010ca86953329a65ddc55f406b818a29948cc404b80d218cc056806b098e133402581a309a616346029331157d02b626380690c16183497b8c0500860ec41a584d3015a09fc1e38ce724de026485540ad80d6131c034860b0c12181c266804b0b1a20546028043050e02b428c851d181e0294a5c81e903d6018ca989656815b163440a92f70696133426384d300d607e4aa181b1044e38ca035c4c700d2182c304860d099a012c97b8c0500860a14140800119ce01ac45390ab01a2110c28c918b044e02b2066c0bf2a6102b67dd901b16d243ca035c4c70502000414280690c16012c97b82470b1a205460290ab01a225442218df31f3a464c8c28f3f1fe2040c8ba4069819a112403580cd0b1a131c056863f25ee0d2c2698069099a012c0d18c0b19ee322424641a392a20e9c8c5406b819a163426380ad0c7e012c97b8349293a0d2c2698069099a20546028483089254348cc958b12a201aa066c58d102a58bc2c684c7015a18fc03491f912ba32244f98cf6815b02b403484cd0b1a301402184bb0c72068c066887914164e5469f940904fe15e400c93c319490336b1c80cc834758e4945834e819b489485540ad899a01a4b1c858d102a3014064962f09a610ec25d84c70c720d3c17592191c5a3edc9058f671daa14248f78211008e2b9a034c04b0b1a205460286f30dea01a435f86950d2e169c05694db019258bc6f39533091612ec263827d09f25892056cc050b1a205403486bf099a131c26984bb21561a5c34a8699009602b40668281088606f423d895c819b0a1c22a953f297102b6224848d08760a1ca04827d0112007416492171c5a3edc90591ef21da14242854069899a)) (q (ReplayFast.packedGroup 6 0x206e015803115dd1fb6a8a96ba8fbb1e242128939089610f45b38b4b16a25aec3f687db0fba1f449488b3715d212e45aa478991b623842f588e8884b24e421288db0f12235440d88df0d66254c47384af11a5206e212893911b61e2446a84ad11a51e263c488e71036235c293844111bd206e2a484270fda1f745744789805e5af2212c939084a160c3c4802f2d7a0f9c3f387d5103a043c40d8cdf087a343240dc939084a1e24017858307ce1f5440e810f1036260421e8d1a9303267441ac43d1329206e017858307ce1f5440e810f0fce33942568ce08f131e2441a881b087612bc670481b906a1e2421289391302337c57488011036043c2238ce4930310ec41ac7891272109464f89810f12327c21280a91272271c657810f1032207438f8835175a2f844e7842d13d3126456749cf814a17242a2882326ce122c64d896113522ed44de933300e22c1a4e3c789138d2606653852713011e2649c84250a92109c3f6881d021e1e24657842101521514695852f15be2b4435a848b18f2258413f8c09262a51ca3c4c4470a92109c3f6881d021e1f745748d0d097a2e5c0168dd9190e152421387f10f1209fcb498c2317da0a943cb49c7887a327a4d4c5490a8e56224cacccb081234c24adc0910a921514b57895a884b265465e843b19de02444ca8cbd127215242a284250fda1f7440e8ae91a2a12f45d1895b088e34d24cacd291272161c4c28cd7132a34544ce87e719dd26762758467159d265649c8ae90fba1f5458b498f98322ba24c2c4091a79260621e8cae92ff17ac604496b996a258e2088b0692b71514b5949538a8a596c58b47e799a61f9ca5b49399a92350c2f58c368a532064294474580e2175c3a281789267023c0488e08925f508c14c492da6b64ac41a6400d801a0ffa494c31b2535246e3108145117d244e02b97269217059c68c44ed9c6613b46dc49099b3609fc33448dd80ea0cdc0be48cba786169c61648c781fa21da0cfcd85033e359a462c14506c901a60348a2a915b01a464a436380d20d8a44fc06926f521fe0348b808a6b01a429a485b80d2395242bc0692e510276034809c90a301a4513482f80d231aa412c06915e11fe6034899c801701a400547ef80d22f223d4c0692cc9053e034814e894301a4250432d80d20cb23d3c0692e791e5603494c88f0f01a47cf478580d2519a238c06908e11d9e03487668ef701a44ca477980d25a1a3bbc069241106de03481b68e8701a4b4e459180d2164239cc0691a091ac603486b08e6701a4708472b80d25462393c06929f91c960348c548e3b01a4622470580d234b2307c0690c1d1c0e034926e8e0301a450b45ad80d216b237fc06922391bf60348d1e8df301a467b46f180d2338a377c069165d0176034805c8daf01a466846cf80d22312366c069130902060348080801b01a400646af80d21e9a355c0690e4d1a7e03487048d2f01a4380469180d21bf2330c0690ddd197e03486ae8cb301a4355462d80d23492301c0690c0504d6034813488bb01a422e41f780d207da0f7c06903dd079e03481e6823f01a408f4625947a196207dc0fb09325972311c2cf1b8103d60348591003a03d2300c38106c917fe0f896428bcf01a404e827c8baf080c9cc45c58912248a2dfd751267916f621686d48b6f081469345b19a7e4db22bdc5611b820b7c78f8d71082e3c922b0c2d305aa22fa283c0110a0d143612d8219042e0ca2285c6370c6228b2284d3eb045a3994a6d4507803a5c82252d2271bed1216b9792de88c313fc32780fa882709fc12843b5868a34e21d9cb492719095600982bb2b71092615b8262845704941678b3a8443588c527414ba97210fc14340ff887a11fa05ec2eb25650016123808301fe088412480bd029603fc12a97911352364c054824726061f6439f80051b2e4d949a382a90165001698187d310661f5441d87d90e7e1f443ba802f048e2ef4147880305aa360c154829f0ab2373c96d80b10ad2001492482eb0455095607f82491b2602f40a58a9926061f4493389ed049709fc6d14249829602f407f8255049203f4125428f85be1ad4316424b805e3ef498187d90e7e52ec05994a11eee3e9c13f89a9035a17bc6c8843d1f5502f605e814b81fe091c0a5825504924bdc7d0414b81fe091c0a5824b25ee36320a5c24725ee37fa05ec0ff048e052c1da89a907660a3c6b28d8326ca2a646cb8281017a5e346d143b581fe0ed412582851a9d0ed61428d648767052c07f8247051e359401e8a992912365c14086b52ede368a147c0ff044317ac54c414b81fe091c9868255049200f41428f9b1f7a52241408d971eee1ad45b585bb1f2a02f43138ee881ff091c1da92f7260e104c07f8e83050a0a0401e90b5279e3f5ca4485bb07663bbc35a80bd0c4e214207fc413216a08849e783b508263e34023824725ee4c1c015858526061f443ec87d50fa61dd43a9873f107620cc39c814b10a200fc96d93650ad20ecc35a8bbd10060b542ac855f0b6e40cc3129249025e1c3c175822b08c203fc14744618e7e4ab4059414b8296069ca18422188263e341da824725ee4c1c85a93030fa620cc3ec873f0fa2499c2c280470422309c615802b07aa09fc7eb92a725f216eca2d8b6516920d54347828d04421c2c091926b104a18042fd82c92065104e1da824725ee) (q (ReplayFast.packedGroup 6 0x16241428c892582123422a43a583523c321afcc89085e3d6a1a0c42f0ca909ee6c385a704f615e2113c33f1441000e001882c83bb000c9fb41db8006219a07cc00301f1075e00193ee83a3000c0ee418d80061b9a074c6c50d7e079a031c18d002a4afcadd858b03a2363c1d280e9007e0004a5884bf050e14e405285c90a8210e49319367278648f491c94090b4e018c34a90ee83a34afc074818d00020f4a0c9c639257d063606892f2823b30ccadc41138e2a35ca087d34f1ad503ee20b8da681d3031c2a080e9298a0e9491c40e9810601e41048a18812f046c08e80e901bd021e76385eb1d91006e42f83fe8007000c043809701f6149a001c003082e006a085c26300fb4a8cb23401b80fa006a001c01b000601f6470807d087e2e7467580310fda34f2001c0030216043c58688e315e601f49cd881b16221fb4596410f8216043c44785eb1799042e00d810f0502042a087c01b11d230c403e843f16ea304401887ec8217042c2f58bf48217006c2a2828b0bd6236c21f94a919dd025e00d88d3089232aa043c01b196a1124470407d803600ec0008113021603140fb400380fa000c0c9407d821e006c04b8111031a000c03e8c9f084a021a03ec10f0036025c088818d081233acb5d87e90e4626a403e4097812e000c4b54193930a32f20c6c01b087e043e00188e708122382001c003021e006c22484bb11a9000e00d8003031a1124469418d800603ee263810e8007000c0878cab01f6132c5bf40fb8006239c00d96b10ffe1c8c0438cb50222258a043c9a9176a32d42089333160d000e00187d10e3e1ff4b5880fa800715142a3808709261244001855507cd03ee20489a9012e006c5ce88e1178e0444a6e409788161024592408788161024592840911c210243ff87231352006c088807da6662f1a00dc54500fa03ec504854915a2006c3c4842b010e119c0c681a917061f7c5ce4087812e021a0c6c7890a8a152403e8ad108ce20d43ee40978a8a03ec03e8a090856069c0d487dd07ca043c30d86df0db60634695809715be4d8c41f40978a8a01f42a48ad10f1210ac3ee802f012e1b9436d848b12c217cca3887ed14e24ffc63f418d8fba10ac08785810fce33842618ce480fb14bc03e4087803610ac3ee802f170e1fb45d1407d83a203dc07d878908561f7401783e50a92122c4ff818d08ae161421a807d15aa41d46478ac313d2152407d89ff0dbe51b40438abb0326455c153950d19ea28fa03ec54901f627fc567801b08561f7401783e5021e186c2a2854713d24c0ca3684d70fa21f6455d84ff0ffa1cfc569807d2976492c24981a9171d07463ee83e50f1212342168456831b006c2158ba3035234d207dc53d0f1203ec245801b0fba0f942a286db2662115c233842d11ae25840c6968d28222b7455885af084626f20c6c5450f1203ec245842d12c2235c00d81c906f2067421587dd005e043c30d80970dca1b8c36f81d70db607440c68abd09fe2b742d7866510aa21743d8884306be5d2c57a85bb152107462a2878901f6122c4b0801b0386082c4de8ac719da13fc56e40fb81f615142a48ad1031e2b3c00d87890fba0f94087861b0dc6074421e81c903860de44dc820b1586126426b84ff15a60d045ef40fb8a8a152456887dd07ca14dc22b401b80360f4c087401b903204fc3c4810f0c3615140e886db097e132c46b928b0036119c11384f509ee1bcc0f4851d15622b749ed89bc8037206408784bf0996235c94585490a8a2ab4568946d0d422aec40e87f92bea03ec3c4810f097e132c09f88d70a921514568928b155a4e6c97f848d00362b0c10683d1007e3974a02401b8a9226e4193801b0546536c537401b83b6006a46bd6cd2d9d207608785490c7618f454b8ad31a3a2b5240cc43d0f111f7e20487dd8856043c4ca84d30fba23b40878545099a12ec46f96b711a91f7621d810f09a61f742638b928fbb043c22384c719c2256c68d40fb8dd203ea293c97f197910ae59f8b670bd62d82212c7df0fd65aea087c4250f12043c2158527088e2d6a293c42508562d9c087878912725ab421d8b508857043c2248788821f1f74293810f005626043c489391032102c3ed87fd15d210fc40e8cef08560a045fa48198a4e043c01589390b0e3372293c7dd0f1210942938938821f1f743c484251272043c293cb4b197a32bcb56843f193d043e4af88d70fba043c2938001172d149e3ee8d350f1200c43f6898e821f257c49c810f0062254c59689390062254c46b8d3d006624e4018895308124eb466b410f92be235c3c48939138e00045c98ba3021e149c40c8b8f0fb61024b5d8b83133a2e1a4e3c0011739257e49c87dd084a2d9c5ad8527130200c45ab48d78fba235c4af89c7019210945b389390a4e2d5a4e3c789084a2d6c0888b1e92bf235c3ee8789084a01944af8b4b16fe044c085803b2a3e07da4afc95f00561e2449c89810fda254c4c7c43f19c9254e2c3895292bf2e8c694895f096634524afc9390056161c4c748d791ae1f744af8995997a30242f58cb492bf00a449c85870a8a0f9c3e887fd0816257c40e84171a79207649c858707ce1f5440e87890fda043c6868ce51996267468d48d78fba1e2446b80311302044459687ed087e2c424c0c9390b0e10945b38b5b12a7360408748d78f1210945a58111160d) (ReplayFast.packedGroup 6 0xf3c4478f84825341040608f0d035e162c01b821d18fa04a20d7c0c103ca3c32060d0970996426c25984c92122419c5e290410cc6223c7c281af2056419c0f28f0d025e410498893bb0966131484890950bfa1ecc91d884f0fae2c5c73d8001012603020f2c1e5010504a60948f8485930b2484d813f212a183482a81c90da60402306d095213639ec01687b3212e09fc84c857d1ac63f3a164c4c3098e1162094c31b043e098c1309041212e09747c2902b05923e14820902b05da0b3c84984c720ce12c484881291a0e1e6a164c3cf21350796130904103ca098482087c52125079612e8261212a07943ce9095027e18343ee82d920aa0a1413f8e7b074a42647e7802d293e0d5416482c502661eba3eed095027e18e43ee828504fe39ec1d290991f9e139483384c721251f7684a813f2ce641545f1909883cb04fc0f2846500c603d4b53905505b206ac8e747c5827e09843e284c303c91f16261879da12e424c3ce90670b02197484d82dd0f8a425425690910c56341c42747c59c3e1ece35990988f3b12bc26084c72122425484d85fd05ba3034424884f0ffa1d445818a012106110c73d42cd859a1e7488482cf28ed1e7616982d908ca430a166c23f06ca0b342328f248f1346ac088883c8edf0b6c16c88be8b7b19a43ab8c85129506ee2de848c836b06d40dd811e874b0e9473d472f8e2a2eea391d69f2d45006e237801a8dff205c85746e7867e371c19246e58cfa5922207c411081e3d72371c597169d1b7e104932882cb0594bb046dba2fe1acc8bd46a1a66a04a2252c1eb29e5104e89b91350bd641021c3c23f08260adc22384c70976112421d8e97005a1a84263912b047e12ec252802d03521b6c09383868db7410c2f5913c8d433a74897913f2292049c35044138c3610ec22482b70db6111c20984af22891b6e22382b7089208fc20986db095e450236dc6db095e44aa36dc6b30b0649cc41b873d0db606a401694a68db712bc74b4413847e104c74a913f22762e7c5c89128882708fc093841322923a7489786d1805a1a860d48386882708fc20984a5a28e17ac82344138b0617f435984131d2249cc5458b0288271acc2c18127005a06a46b18cfd082650f487f827f1fc9104e39b94a7207e17ac89642b7a2a2453c2f5904c8487049c59a423f9e5a3cbc2f58f02828319cc07486310c6e34fa02cc24700b225ccb748b8b0726050202cc4a5048e001402c823f04860e8438c82b707265c52121c4a5000a091c927823f0bbe1c641e881e308fa0adc2b28059087a10b4620935b0f3a4bb431c86d2847f091c00284a500b21c649f18083048608fc007801911fa178c98a8f63082610ec21e842d164e1dea209c3cd06f2104a252c247094a00140418665244e4bdcaa44665868e224c142892c8cab0a5c13f9590894b091c38c865325ee091c04184a50009194ea97848c8bff0c6c10b825d178517ce85c8663216917c61ee92368aab47fc35a92008a931af436181e68a8f020c6dd45458be217bc76e45418f8a12320a7c0c7029d05aea99816b121514e607b89330161149e33d923687f716841fd8b7d0045124e028847e8923282cafb4423a48a3b6c16e8e46880b03d45d842ff9b160bfa0a8c2dd02a10e1ea1e8737294d0df648a927712cd0da684f80fd1d950d7e01a941d10ae05621a0c4fd08de17fa187c37d061e272c1c08a32861f0e1c4e4427b8b1609ea181c727021a0454914877684f703d4306830303be078413d869b05921dbc00e848327560c3c37f828684f709ec187c8152c5d09ee07a830f068209ec29d86d084f7183407a93c90e2a48d4241834f05761b0c37686eb0606077c0f087270dfe078c0318369076209ec1af82770af20fec280436981ea4f2438a821706a50d7ea76834f057648d430683b104f609dc2bc83fb136a27521a0c30f0606077c0f087270dfe03d4306845f24f60b24162876f0246007400c83050906367c13e94b903ce15b436184570096131c1a096b508050d0607b835e861f0c0c0ef81e10dfe03d414343038c1a03d4187968b0eee0c0c34d811f06d20d04064950c868332a4041430f81920394187860d01ea4f24143881506821a6c13b8579080a1c5433d86af246d10161a78353042e491a1a0c0f5050e0c3c3068341297234aa187c60d061e0d0624180e70f650c3e1a0806302c203d49e480f70c1a0a0497b8815042e012ca998653022e046c3168639099a131c25d80e51bc610ec1a7928b02460c3c2b6840506bf26d4ad491d91ac21db40598737287a17ac8f6434181ea379a187c01d057609f207ac6c90d7e2a141a0835f01d20c3418783050922108c30695510d8a1afc29380f507360b2400c87a9291a2aa439380df08490d7e249835e8a4f108c1cd845f0e5d124e211860d0d52162c1428d3f0926026407b861d04fe39fc85590a91fa63c4401696688927108c9b292f70e5d1246211928b073649ea215ca850a01108e14284c706821b2422b84230ca219ecb6c44238d8a0d0430685010cb633c431e80e90e724ce21afc58b01ea0a14364845908ae1b1435f860d06820d7c24643418736527207ac60d07360b1421180e901ea162413f8341144510968fb91f90bd6424a07ac60d07360b1421180e9061a162436286bf1eb6018c50580f50742083a211c60d07360b2400e86c92dda)))) (q (q (ReplayFast.packedGroup 6 0x223c7e08c5b0432001490e84ff0e4a0e9c08986c72d321ea42da855723d11c969148bdb0e490b0604182611126316c8a890b9243a09fc8cb8c63107a1dccb2a92070f12043408a895124520b048888372907b0a0413f821904c200dc44783df119a09a494980a1107a2542449c08304c245444478037243a224c60b4491a7d609c424848938432454485c8fc10a0251042de827f20420a2c4c690e7095122463428a448a27144c4e28145285521d6192868890cf06d447e485d90ba1a22215d345098e10ac433935e88571bcc277842a90cf018c42e9345098e132c433863d0c6a058c0418111145a59bc8d9823f2eca21d488a81a91d1921d620485eb2249219e37587b290bb1bac3d993a890af3b4c2c688491d3620546b28e83098e130425784c91dbe3b5c7668e4900523b742c186b313423aa413f8e690d5a3b0421d85451d8d212676984c7095e3b7c26084c91d9a215c76b8e490bfa3a0c76e88750a8a212476387fd08762c0c760485785ba13247244395872a003cb9548559b0603f472447a19bca2a8a1d1c3a30f4120fe92b8686906b389c074482d86762912412d39b14cd2076941808290370f140fb46db8db64602196c6bb06592066b0380c0818f031c000481785be3c023ffc5610a991fee35987bc8fdb119c22b4103909e1d4408147e98d665a92117c023045e4b7a3f3d06f1e0e41cc7bf83cf204d05461c08150849b0b4412647df8d462fda3eec38d115d1f1600794288f6f009c86940978902025a0fac00f03e90e8e3b783a28e5f18e43974255803a0952358c6b10af11e0629d8e4e8a6b14d4888477da68a320a183c03f060d08962cd82248d4308348e5418b83162c822f6c09f113d00ee01d8824849710b4ae441cf89120df2067c48112ba10b406783e9089d033e21681cf11de5ccc1f580cf08a106063be86f526f9048652281810b5e04820c0c7c5004a0214a248e2a8243020c01286a102421edc12580831b760c6c3ee8e31050a4bdc3c08d651c6e37fc14484e5196e23dc49281a90bda06023eec3510106130c2628e391b060b5c3c08dcf05160c046c946a18d421f164c3802500e2248a3dbc0831b760a7c3c046a180ea01cc012890282430094a8887231b7600943db8a1506a20bac3e28df10a02123471b84e1262a5024180828125ee373c6b28dff0d424c0c71187d10fb21f5425884b302421d4c41d8e3917d2360a3e2c0251b76285414487808f6f0094b928e1a8f030a1413f92f71aca38dc6d187811bfd1ece012952e8f3b00041b2440f881e3d320b8c17121551e6e246895d01811cb695188cc8dff53a4a2b4665923e0aac5194657a7d248da2f8c7b90ff5179ea56923681f3057407c45958916208a2a8cdc51b9d153e27f93808a63154437f44a7894e006448944a7a52a1b7c49f40ad815a12321efc65124a90f46280868886c742f488d41cb804a508a061c6390a76044a05cc1ef0a9e33d408b40ab82761372040c0250cd101b667c8023263a0fdc298847e804b08340648bc10a5a072ca8692b101ca038c2ca806d07a2224c3748351004a001412083012ed900960648bc1094e14b4a8692b10396038c2ca806d11260d4410683d10dd24bdca99808106e60c04064852d039603945e084a72a1a4ac40718595041a01b41e886eb11260d440618c8f2a664bdc05c80ab01020af49ec8b77043615e476883ff09c2009423283550dda03dc1dc83630cae137421e83df2a760d921efc9cd07be54ec61c43df834e37d46f593fd024e17f424a88070e7e4f442f5951a86c746f454a96892c760c140d38dfb11290c166bf8f47082e3d92040c2870bce052c2b68457010217c2036c52d2a1a4ac40e580e30b2a4bdca99820d07260f1c0368363060a16441a38013043a15940408ebc80db0f1c1c9852d039603949588c8f00da0d1c332800507260e7c4c3837907be28a2302d359246d01b697b852d06a201b4302915d2b4e48da302d4d12ae91656647834b10a21194a6092f50c121ac41e3962c8a5b4b7404144a7a73e18121efcc8f139a28d499d8a2f03fa0eac0c1815102ba4fc43db80d303a10d8e1b180e70f4d068624080c9012d05460c1941880735a1424f84c90072054426384c1095e0f7c246895d03410f7e224815282a3032424f84af09821324263803901be068421d81510a5906861b291811d460f7c8bf910122ee45ec359858305ba06820a8c49f098213241b284c7095e129c4d883870b2a17ac8ca91831d5205448b94595a32e4614755815122e9127e09c905888f311e4684847c8073127c0a980390876122c0f2807e893f054c22d86fb0dda11b42348c7107d2112464484470bf6127cb05888f2d0a50d4396879b0bca4644753916b22e23e642be85950b72109c10893b08f3748f4ae888a3062e13243b8ca810d111cb62fd8c7123263aa48b9916d1f3616e421382110b361cb43b88583232a183626391888a5b3c74b9a449381be25721d2ca232ea50b26b0486ba849b04843ba82ed049a14b400397ac83cb015c24940ada63a02b20d1c1cf112104a6013857d0345030684980c1095e04a20d7c58b2ea9030606081af2136131caab41af8182555c0608db309923c3401484c1212a424484b857f035e26841429054835f425478683a5059104a6aab80c1978a41040608f0d212e06bc81581292136) (q (ReplayFast.packedGroup 6 0x46ac393807900f6043408a93bd0d7a11cc164869126550b261a4823505911af621b8083235601e408881151af1150e319863b0106517c189807900f6044408681150a860d2437b86512c124c3c67a85a9074e48a40ca95c70e4e14d49de85a7297916a608882868a87020c130808328be0c4c088810d022a4c3c39295fe8a13223c35d43138c720c4a0a5c6bd0d361afc0a5845686272f1408a810d0222020c03d80790c6a18f42848dc90a76122c647888f062609fc2a18a81155618bc6e9843719e9150e245808300f214ec31a863d021a372408a811100f6142444783130d8a1afc37e827f00c61b341c3823f0a860264074842b2225150e7389047035235f2189cc8f021a045403186cd02220a1c9e1965f0626115c54083868a1310143bb81b707620a1a0c2c48b010601e408681150802150c38e41338b12205404184d3070e04340998509003e242454041338b121ea4041807b022201e4223811509a64ca446f84bb087651541c384c70266223c13f8e0f131a16a40c248df810601ec21d807902220434334803912a20a1c1d8922927b2571c1b547a98f52020c2638a0704ba5a1416441338106517c03d811100f20454994843b021a0e9c91495c70e4e008c09988150106517c1d39229261e562a3d4c08300f6122ca7384c700f210041fd8111088e0454269932908760434ae38a0728be16861d387a88a87122ca7385a103d2150c26384bb09f1150e2d0848b29ce07a4041811100ae01ec2a1856d2e6d150e25b854291b73db42f58f6a8ac348bcba78a5e839f3ccc2b08dc105be3c7a067c0cf039d222e44582968f1f030470b88f8863b0c744f0896d064e277218ec78f12e20c744b7478f86660c844f342918392055c9e541b583a21e3c148405f836a017c76248af9762530445748d78e72115a46ac9ef2da1234e74981a72201210631f89510c120dca333ca450cce286c42048c5807e07da0c3c1870f4122d6a1c89412dae5bec0a2833b047d22be3178a80914711fc44fc1f12f2a140244dc48b0871224e26386888da3049c36848858192123241fc33f07a120f69f3879a903b10bc22b4819889254ca078d0e700a903b6078855d01da3b123d4c95100711e4e91993228c8f191c551432b933e0cac53f4783871a231218fc31f27211d4e040820d080a27622a8c719107d05363a9814c88171544205841721c516d6b9288188b33545c5a04477a56649eca2095d688a7205458d85651709103604c9726880f1e6c376823901e258fa156c443089211da11cc47d087e11fa0eec15d03b9070e10481eb01c6039476281c2810f381c07e80868127003c00b823924a90156049943707ba01546fb409387ba37dc01980559752474402a83dd2c0e37dc94994472e861dcc3288037111e4952019c09300aa00cc1ee8df715c6114c94988b504de254413f8cba837b00dc4478f20812716d41ee8df7127e07d494f405587ba37dc04280930b32511c02a81bd10da1e4a0dec0930b32511c02a81bd0ead024e2cc929b01261bac1ee8df728020ab42038ba90b32511c02a8df7111e06f41e585bd03c22072203c599288e015416e8783059e467c65d90e10b161012049c599288e015495783cd0f2606f202ac31b07ba37dc01b888f12ba513c002888525365c94a0085c5085e0ab410c82dd059e57dc49f919f247e48aa019c3dd1bee4a4c0198599288e024c5d4807f00aa0a144c885bc812737dc1ee803300fe015449f8093055a0a141408cbb17523c843c19606812737dc1ee809328390ab6b338407081906f65d48df707ba00dc03f9293127e02145e29447111e09fc8e981f52c0e0e4c15682c30bd6438480381bd1f551e4e6fb83dd11365004b33878319762f14142944708b20b74261919e8f0737dc16c8bc5288d1036b338f43081a3d22321c2a314950f760648df70a5a0f74a1195e5111e1ebc5ca94468b6b020c6fb43dd91365794a23845907ba559c37593428b332f146fb4529824e1414a1e85288aaf1224481435f83061a3c00142ed927e0d7a170d6c328f9023e1608037111e020c130929b1a72023c04083cb114e32141e6807f2526077c37586e913220a34280955d25660dcc1708556811f020c1308219111e0ee4160828504fe023c17692fd18b6508c1bd85cb0bd610bc3cd42ed85820ee4447808304c20a1413f808f07264a6c10c85eb04c2223c01b904d0aae083404b80c1021a1b3445f82ed06225104707927b0a0210ec26d42ed8f4e0bb22abd04d00fe4a4c49f88fd055a22fc16182ed9b820b3c3d042ad9d760c42047c005216e3efc76f901f051627b404785bb0f06155c3c991e7055a015c07b929e85c3253c152953c851b42b42f5921a83b716ec2c283d504224c0c27292f90fa21f4c0d492671066516c2e7828d03b60bd42cc86431565079603f81e509190b060418261111e001485c8fc1006e224c97e8b890582508c453929b0e32313403f893f050a09fc1c993110d2e015c7709021117e37048f4808f005a049411242c19126020c130888f244600dc16082e107be51043d7929301765134af2843b277a472420491e885c342e44478fc105824084145808304c245443b99655240e043408a8111050e16d41cc87a71b820bb417045b58582408485c808304c2224c8a887732caa481c0888ee1011e0a1c08a810d00f2) (ReplayFast.packedGroup 6 0x4a6c0fb8387047e028c05083632dfe223c047929105ae1f4486190c51fba0dbc7c941dbab8a3c42027c04f0316028c050899f137e4ea42d7914f20921884a0189c12b6e4db2027c04f0316122c032820515360f440c281db0b6e1d643e39539014604440e341db94fe2acc3898bd50b5e27ac3b580631569071e1bc8286809f062c245804f030a06f69d483d0830b2694041807928224a640b688bd0605013e4d9818b15020f443448083014601ec1238111030a450c2788167087659bc5658aa70b5e21c40de804f1fd906165408083031601e403d8111021a045439386cf14ca572c11f4135a89a4a0a05cc0a301060444086811524522f6c66340a3814602e40e38083022a043409a8cf5030a10ec08895c7088e02842d0827f0da5071e223808300f201ec0888115097a4ca20c2c115004a061205cc0b90146111c0ed8379010601ec03c8111022a071c050810d0d9a13620edc0a304fe00e20c5c0830142214205cc0830142214405184470222020c03c807b0876348436f83e9022a043424580b90142223c0c5877d25fa0a6c35d827f11bd062e051843b022234841c38115021a020c03d848b0172140463b8a81030b09fc1e5413384da0f844f240b998ae1b5a051c27f030a04540868111010601ec03c80a1014610f405c95c701125e3c07b808104c204cc0c58789095a5b7c4a8836521fa076c112884f04f200c41f387d90e7e02c475084091d5109e616e8cbf0c564562112c73d0fae4a4474f9155005a52820edc0a1022203dc1608ead27ca458a099c0b90106028408882610d0a09740408115021a01ec03c80a3087a571c13c801d0266086424581710c5e164429d871a830b045405c809d0266122c050808300f6043436b94e709e64a2c13f80812bd605c6540834f0d1102e609980830432122c03c807b021a045401181b701721bcc37486f50b8e0d9c9d5881f06da09746408cad2c0902e608a810d010601ec03c8023026a04cc24581710dd602e436b953129cd02e608a808302e21bac086872b00f601e40118135036e02e409980a10432122c2408261111e09fc1d195b91da2020462481852cde55fc4fb41858102020c03d8115022201e4658848b014212044cf96df12a227dc0c290fc82e30454086808300f601e401181b7026605c40f385c32c56543c13f837282e3020c03c848b0dfa1ecc08a810d022201ec05080a3004604d405c817104ee5b7c29e83a704ba25441308aab172a43f20c2c3270c8505c6050848b022a0434041807b00f208640998023017206dc09a81710a4219b443f41718ae657c430981710c3104ce04180a10432122c03c807b021a04541398271145a008c05c81b7026a4b9430981330c321bec0b8c66d0c1d04ce3d980a10106043437986f50536447c5d9868115020f42051c48b08ae028c411869d0a2a17e410c8a2c8143223c05040a38916115c0528823004604d460740a1814602841898133010601e403d811125ea182c3048c0f2aca0434041807b04fe0a5403c831301424bd430580a30c12303c2c5860704c21194a60862f140e04cc1238111022a03dc0b884e1030a132c36f8149077254bc38382250a4202240ed84b7219a540c2f285090a22013c7f68ffd201e3f8419d87988a233e849f28e58809f03dc027828b131a448a284d1e51ffe013c7de44b78626028c0998111096e47048f18409243d12de07b82e70bd63b5a173d3e5153d076e2c5808304c202841898465298218bc05181330c36044417381db21610b9e08880a3062604cc07b808300f2028450392f50c1601ec3048c0f0dbe089423285e51cee41bc9b485e083b7411c7898e8120da3e2c0ed8fd4844b24dc22b418589ea13e449b914282e3140441789fa81470c4c05094c1140e04cc30d8083048e044408684d1096e130c051848b087a541c44782610b16119413f87f90c5e0a541e886b1131a1c1c0b882252b8a43a40c24225a0d63c4473f8f8903b63f4a0c2c8952b8a17ac72b803123b640547da8933044905261d392292b15028e0418313014202042618a070266122ca838261111e162c45791128143020c086801f02220c4c09980a10986115c245807b00f219dc338873908e60614a2f84cb0dbe12c444786bb0dea303c411828706f2028c8d9808328be028433d8111062604cc2618457091601ec03c86770ce21ce4a05872709fe11cc0c286bb09621bd4607926302de233415780891046056c21084cb0dbe274c30d824700ca0524a81856b028a0b9ca0b81788293236c0a4931b151e142428887e30d1914261518a528293050c0a497a10a12478480c82251f7114262f588f281470c4c041945f0142132c088807900f6130c36f848b0266115c25886f5181e208c14383a706aa498c04481852c3a03dc4268e7710de56acb5081a91f923f5c2d58b988143020c03d80a3014218ec319934108e601e408883d32656122ca83945f062604cc13b83a712a222aa050cbc52c12028424594e70a110286041945f01460be467a80a1014a0c4c03c807b022209fc1d883d3151a254424f40a38106517c2a182f90c9e33d434880a30e4e05b413086bf972a1a222f0c0b317321cdc2c287fd0bc11af673a8eb30bd63ad2348c083062604cc03d8111228613e425b84568a87020c03c8111021a04542a191ab0d22029c6bc46918106))) (q (ReplayFast.packedGroup 6 0x508c1319227095e131c62d81c52a1a46640c38c6503f20eec3b789e0830f0c6c131950d233209fc1d3958b26da172c0b7831d046621f4464416fab02067cbcd81a92aed02be97b80af0096224a057c447089210ec02780f7001637848978e9d004e1a242648091229208fc0d480af0e6e1f6c3fe84af048644fa0b3d237261e197a0adc01902ce217a0a4d5fd29b504ce24684671a4104465df855481bf134c34240b780f21324212408f807e30ca03cd1af018101ae2c6881501be223c03c804316021ebc04180b725fa2e2462d84c1099204440898133050a023c94d806b0732129c49f85b5058625749b98148811f163406f8043022213242608079016e205497e8c5b111e2c043d78083022604cc1428cc91712061c1bd945f011e0e4c2178433127e05bc161879b0292056c9b9837d271e0a9452b41878222037c2c684c100f202dc40a888f00862c043d7865d095e061c5ca9242830f2e540c3904b208e413464c8fc48267223c0218b890b1a205401c96730eae0a1c4a880c9114a5b0c47f840680f3044403c8287036e163406f84c9098201e4b3980390266223c05b80431186043403c80390266037c26484c12ce602dc46181b7037a1dbc060842904da14c40d58be30be6284a0dec58d01be132426096730072223c2578111016e205402181bd0886230c736818712a20ca43d6904b208e3f1481f8e350d5906f60888286836f01e40888de680f301e409980df111e13042c684c9022202dc40a80431602140417096c3127e510425486eb0df64d1454085b5169a5c9cb7f895d14d651e43d640798b1a037c0218285199204cc44784c1099212bc088881501ee277caf2850100f21384a208a81047e0524249842f29865b242bc92950bf6048c0c38495100e1cfc0db802d016652ec0d48fea836f15147384187a27a44fc2f590428293163440a84128267037c447858d099212bc40a804302660324af294610cd259ac5e08501027a0e4ca2095448267163440a80df008604cc1428149199105be067972502de0b740c2d047228e17ac8a4416f8992236c214415ba3fe17ac8fe414981be4a4c021858d102a223c088888b095e1404b6194410a4210bc3cd894b248504ce1e68b010dd60b8206fc58d102a1a2405b8685084a04cc06480df2de24ea2099c043010610942c688150d1202dc34281112d864a7c49f81f5127e020c09a8133215a486c2f582c0826b00041768286826704cc90c85ef215104ce3318be7287210347884115a16e0b7478a41118b1a205405b81110d0a09fc08a8a6d15463c7426786d304da2b8208ac173022309fc01c8281016e163440a84c909825744b3a80b9022219a4921876f07762a3a088c58d102a02dc140827f09921304ae896750172010c66485c9160212bc041888f00725b0cbca810d114e1402086c951065223fa05ccf1d026502de05c80b70976131c2c6881500862c040de84f709f22174b6140b9816e31f4263858d102a010c58087af0b1a205435f40b7898e163440a8d3909a612ec9b58c7d016e0e4c0868285008602e4b6194230ea504362328d0f293902e62c6881526d631f426383110172517ca2e81e308f2257421240b98b1a205463e84d326d602dc1c98d39098e061c34440b7a53634e42638669114e0f2c1e696c3140e53040f186eb0dda298c23e88b5018216f434440a396665cc2050d6ff05ba0b44780404f8106028442880a1009e1a14086811501721324bc7808300f613fc03c86cf0d9a3b140b782eb0222028cb9d93bd08421e241bc8c5b25fa022425984c5271206740ad80b724da517c32e82470902019407b8399111e233415787770bf6122c09a8149030a2e64ab981b71a021acc425883316ca17ac73441b79d7e102476f41858d7a02cc39b873b0eea20ec0c28d012efd06167d182e5234105260a482e7173247020a4ced70bd655ca09ac13502fe2b0c5628e7707de2e648314135932626f44dc89af257217c423140b9816e013c050808300f201ec0888115026a111c9948113087602e209ac08300f201ec995804f016e030c050868509fe316c041945f021a04540a481b719ea02e42f6843d09ba04d493d40b9822a0434041945f0142316c0a481b70146044405c8cc70f4e07a41ce4149810602840a483a2816f267c02780a125fa020c05b96f70c9a086437740b78106013ca2f80b70e262a3a05bc083009e517c05b818501460444112872714ca57fa112c04f016e061405180a10d0a020ca2f811100ca056caff878906f22a3c5ca939283172a0c1938a92830b043405180a118b61a14041811509fe1c9205bc04f016e04d60418115021a1bdc67a80a118b64bf4051922906ee02e439382bd061610dc0b693bd043239ca05bc04f016e0de4041945f0142316c97e86830b1e1c1c08a810d1d5e028c93683a7111e233415787772b062a3c5438a5515420a8c1f140b7814616a2027c0a3010601ec088810d022a0194245818b009e22a43d9929b0e0e1bac0fb8279030a04d455180b714ba2a8a0c2c279009e04540c583cb072604340c287a7019608920c2c10d022a020c027807b03164a6c0fb87b30dd622a424580a3022204d609a8185087610f428082192c1d09e608a818b009e0f2c1c988a90916267c4df89b9276627044d785af0ba6061441489ba844b043408a808300f6) (q (ReplayFast.packedGroup 6 0x1e12057c04f019202040128567015e045c39c871b0cf219f400592b4822f010c22b40af8192010c22b80c90ae6045c351804f2a1a512c9ec861d0102009439c871b0b82010c2458433015e1a7c26b970d14f653aa057c4df015e137208bc0c9009e02040128117050e070c1d341178192010cb2c40bbab9626ca040c08102ca02ec33d8043009e045c91b81492c6616743a180c908ae1b2414341498102059405d8043022e1be4064814a822f059405d86310c6e0204012850b0b6234fc0a4834c817700940408353069e059413d804f0176045caf740bb804a02040b2834f04f6010c027865b0a0248dc2458a48810302040b3853b08562172040c0bb01ce02040128167067e0594021804f0c6a18f441a8e272c6e0d5c0a4924f02c503a618795b0817702040b3801502ca02ec074854902d6059431e8081004a059c19f81650c36010c027848125b608fc24580c9101e1a24bc084b1229a3a6c88b913d1bbe199c03a84e28177059c040801502ca02ec0b5c025067e144c11f84cb0d1102ee0b38081004a0cfc05d8043009e2214695859d1b5d059e31c81648103059431c8167009e059402182630b16085c0b480812736489c23683f51a26079c3618457218e0a042e5408182d6514c040416b809e05aa040c04f09f6020433741698a02195a0b3c6eb02ca010c027848b02d219c4327816682d3122c027804304c6489c29d842b246d0596027816f004a05a419f831b02ca045c03180430a7659d40cf934509ba0e6cb00416582de018c0128165150105be35480250086013c031816f091603240b2853b2cea34ac1e88c2507364c4caa28185033e08fcb6f959f108a1264275882319b256749b6804c833f013c06495330a764d140218d2b02ca00fc0ac8781193a4e6c13141858086013c07b97812f1e377c74d914d004e41d413f8fec82df013c012885b02d3018c0b2c72f0e2a010c24580c90a76280c612801d16421dea08bc16902c902ee021804f08da058a040c0bb2a65009604080c9004a0e4c0b7952f0dd6083402781172a66072c0218163246e140464e85d11bc6085c497416f9152083402795332a1a18b40b781cb244e2694131955882df0014123820d009e009404087b30dd60a14a99950d25621a8418a87950aca15bc1c989750439053eb448c5d1b5d02be27f94ea814f2b9405340958c565b0424b4043889205bc21d8d21033e05bc25780430892122c027814f012a0204a1193f1072654342808de31ada551498c4095809e112422381c3015e05bc26380950da6071c1368a10812b053c0278449088e070c057819f02de131c257858d0876122c13f92f704c6489c0de83a706aa02545ca93a9196608b41198ff310fa4bf42e588c8812b410c0c28e71207e02547e241c78892111c05783e0829f013c40c40af809e1124a99819f02de122c97b8263244e02bc32994232d1d02be223816f033e013c2249533098e122c0e392f704c6489c0de814f015e17ac2578b95275208b432e91b3202618542e686b309da3dac93e920c838f10ec224844702de12bc0cf80af0bd608fcbb28857225a451c294913c833f067c97b41c38386547a0ded345022651f20cfc16f009e131c005416f815e11240b788570bd639fa0b7c04f08761124057816f180a4bdc0e084d303b612ec0cf95332b2e111c1a4848b01ee00b40de923f00320ffc8ec95a90eda17ac0db91ec837b013c21d8449015e05bc60292f70382134c0ed802d0976067ca999597088e543428b814f06922b5c1f580250916120407b813d21d206f44da849f0e9e5414b1089f4837b378c07b954d04fe0d54ae389330a725a84011873720163f7c0228214836f16e444c94a0833f05bc0128353009e1124223816f036e067c1f480250016186c269950d2a66053c0de825b038e09ec55f41c786f222c442041bd809e10ec224816f004a111ca8681fb0a3606dc945831b03d2071c0de41e9937626cc4df864517bd076e7b285eb1e21071e0ed8145154616bc9ce8aa0837b2824b3e8a0e836f00941a7419f804a013c25d885a82df05bc3444187838e54e20b7c18702de111c224848b009e098c913814f033e508c342831d09a6352c0db419f82de2a040c3804f0916098c913816f033e1124a8680af088e03dc10680811152196413f8a07051a2fecad48d6123b2160c35980270bd641d480a419f809e1124958818702de2a04073801f0d09061e0b7892f064905be0b7865109162694b6c92f71c0a0b2434284d32c12508c21d8043265611cc3ef8951074e127a0b7c48b14f6111c224843b009e4ea4106865311525434a9981170dd61ba407180e5062a147ca75804308ca04742a940af8916013c057831b02de061c0cf8a81134a26220dbc263244e56a20cfc18702de02bc18d84490916013c1068653256254cc08b86eb01ca067c27d89a506360afc1318298833f1124027950d2a6608340c387871311061e0b78ba5015e0c6c224848b009e14042578d6d2a662a0432986eb28fa489c131833c82df013c0b780af06361a142698c6f261e111c224843b2a1a147c8cc921715ae540a0b7c1870b1a05ba0c3c0af0636111c263811282df02bc18d816f098e4bf20b7c4c9015e0c6c22384490876122c0279423030e1124223804f2a1a46645d280af0636122cab7816f134a0c920c3c4c90636) (ReplayFast.packedGroup 6 0x2a0208bc025002219445ca80110ca2013c05d81c10432192c516800b295a010c0b140bb8432004437d86f30dd60204021804f0c0e1c0c0268a2d0ca21a7c2f38262817300940408951074e013c42d833f02d502c632d8168809b19cc97a4011809a14f4008404d802210f405d80250102013405c80e70162045cb0b80bb010202c4012804d0172039c08b90130e1a46cca0180110a46230208bc043009e09bc8738d1681770044021804d017214bc05d848b004a274c0408481158e56b45618a8f13f22b343ee92a90e161d943b088cf0eb21fcc408861b0a1e123c26d84ff11ba2b1451c88d902ca29a2073c3a712a20d9205dc025136502e60588025017202ec1538bab130d02e605c8025017502e6012808101ce02c4151814b0172122c0b38043009e48dc91381c104c609fc30d831b022d059e02780432c75052eb0f8220822f0a8c01289d30192061c3e387a32366295464b940281cf02e402780c92a66039c10c8dc92b86595c02192368173045c05c80110102009402784c30916059c0b2814b244e595c873800509fe09fc1c5885b067e5e0488441658192020401280110986013ca99804300160594ab392fd270a0e9ca7d4167804a004424584c3022e02e4058804f0a26052c0b2d2270381052e021804f01ee468c650828f27ca008413f8932822f02c424580110986013c012814b0a26032402181170381052e064804f0102009402181172a2e09fc13789511871045e9138a668173032402186bd016202e40218d9d234d02e600880430172045c26191c8822f02e402780431c02012488c817505ba267a05cc0c90162004426180430bd6471c021804f0f7603dc2dc8081004a376405c827f22bd02e614383a706aa306c7fb40b1809a00440648081004a010c07b961d0172045c05890651cea41c42dc84ad098641a48398cfd209e0e9c13f835518363f22058c0c9009e03dc05880c90086013c07b841721165704a7c90b4822f010c02784a28173010c06480f7210e39fc85594f920d502c66a98dbd29f236c2057c1451e210136008803f02b213145be88fd009e010c24597a88023032402184570192013c0e180af009e0324a8695330102009400885650ad2013410c80b1050e0e9c08b814b25fa316c9b6837729da059444d8d3301720c5a0b2c01727ea27f20a5c04f019202bc0088565009a08640588287022e009404083a7043601a4245814b002e10040b2830104825c5c0ca41659642141c0b2414b804a013c0348081050e0e9c2b2950d2a6610e49748c1502762ffc01195f908c20ff208bc04f004a216c021833f01020a1c1d38565107e122c9408439002e10040b140b18022013410c85690aca013c0649533004a010c2ca80b110b620fc24c84dd28da13f41a088fd29724e6c952846707e102c613f859501020094021804f01621bd435294b912a2052a058c27f0b2a013402780c92a1a54cc04080250086147405893a312a249ec08b814ba9b605269cd8020822f0094027829325fa0c6403440b18b2a013c064950d0a3a09fc052801104360864057953301020094021827d2c5a4acc92381172bf216740584117a9da02e693f816481630c5c00286f1022d01362c58011815e013c0648081004a052400880a50b2a013405880b902ce34cc192814b074e25440b5d0392ada03a20a5c04f2a1a0204012814a82cf02bc02780c92a664d4418b94ed047616940b240b9810215bc31f8595014a013c01280430cf619e41a680b9000a09fc08bc38b2c7502e62cf823b256e09f2058c56f010218fc057804f01925434a998025145a022405c404d8022165405281490ade02bc02780c92a1a54cc0408025016228b402680b984fa34cc0a540b1802216540528149015e013c0408025008602c4034885b01720c0411d85a504fa1a940cc8117246d02e602780250292004405285950162216c034856f015e0324a9984832e060c6451292b50de258cc0b240b18ade02bc02780c92a1a020401280b11a6602e4241827d02971a94ac581988173010c01283250102013c2cf935b270a0e9c4a89630816302bc02780c92a6602040129351062e53b411d827d06c202e4a1589c50a26203c3b78364802305242b7804f019254cc0408025050e16c41d380110d4a4ba4699861d091602c4026814b134a05960128043009e345c2898dae82970874007861d015e013c012804310b64ad437896330dfe144c68b40b1891605242b780c9050e009404083a700224ba4a368d33009e54cc021863f09621184302808986925d1a026c00b2e8d00460a480c9015e226c008821d009a013c0058b21003a00940408287074e15bca9980430112137425584ff09d61c6c1248ff31502058a044c04309a9013606480af11362c84044802501020a1c1d38355029215bc2d88043009e03dc31f814b09625a2454a804d2f124f94a95404d809e010c54a802501ee1eec058873f0fb2013490b88532d423fd20a5c0250102032414383a7009e54cc02184d72dc619ec0a58ff32e89052e0128081050e0e9c1aa8043009e03dc0a58263295a345cbb48824829700940408287074e0d540218325047e144c9614149815e0324027950d010200942bc81490c164bec2ca83c3050d052605780c90af2013ca868081004a010c9298595050e0e9c6bb93ed2d05045e37286f108d2))))) (q (q (q (ReplayFast.packedGroup 6 0x41740028083124e03f46f8402f8072457c0338035232a2c5c3e988330fb21cfc39a87d10eea001c0049109232600bc645824704c241746f88af901fa011c439808d011602cc03b8559034a07741144035800e0d9400491090072132cadd963a800f001c8ca80092212464c033803922be4c0c3ec873f2b7600d46f84007a326019c01c915f0152148c09f84571ab213947f785c9014a072430d80070d661b4c295850313ca4d9c6ae403980ce02a48c98153023200e46f88447231e04440e48f690c1a465436986b302362462088d05d02a610ec8b98447231e019c01c8df1004e464c07e814a80cf054c754843f00cd03de033843f02a5019e0a980670892457a033c28102321e747f7905d001244248c9803110a61f4c41987d124ce16148b9815301ee1e5c8ca828b16723e6a01ac8c720b900268c4806722be464c2c2803506ca044475481651ab204cc59d8009173104ce0b2919300ce457c01a83650222356475482dd232a059c271813282cf00d41b282dd232a162c8c9811100ce059422b915f1d5235642728fef0b92161411590cf063604640ba8df1006e223c49f807b247d05968c981111d52054c21e917300ce457c01a83650062214c3e887db084e116c08c848c829b1fc4012411182a6112c8c7919300ce457c01a83650062214c3e887db087e45cc0548111232a0a047f782fd026712c48c14067806a0d9401c8df102ea00a40a98119232611247548447087657448c78d5922e6221c44488f50b72019c08b91830976465436986b312f5045e048812727be2c8a01ac31b006a045c8c98df102320004754802702a6417413180fd0266463c0a59173087605220a5c11900023aa42dc94a1036e1cfc8c18839097e21cc8ca41338232000475481530266111c8af41339be2054c1f2843d22e61edc22d8cda822f00d418d811704a2417208bd365006a0c6c08b84c900420c6c9b281170232054c0008132826b2be482e4035806a0464a00403582a600d40dc81b308ba533201ac31b010600d401c8119111e091482e9189098a48e409a84570432172403d84cb0ee63ac4540400782960d9401c915f25221f443ba87d90b0e00c416e8167231e059408881a92326053459d87290d66001c2ad8e1f111e0d0c19782291f35059e0b2816902ce0d920b4c4c52311059e8c9803922be4a443e887db0222046421e8c4722e5059650f905c82972f14884411b81fa417208cc04320b9045e66188908223002c754800106ca161c94887d3106603de225843f231e45cca6b919281d30b7c8a740e5870e01aa071c1110db503162c484048177096c1ca40b98a6e0314a1680bb086a038c9c486e90de602e425a845907d20fac29085012b06131c2bc92f70b4e096c62540e3831e14dc05d843501c6082408c81890d55038e29b80bb086a031405c9227096a51b407194b9094a0a6a071c537113a031405d84350172489c25a84590992157414e92250f35031629b84af08b102ee29b96f3095e114205cc537085a5bcc0c08451097a1572058d4090f35000e06c818d00061e44179886481370ea4b0d8417233902066a280b7081e35ea03dd2932bed01e6244894880d3006417c84028087002c064811b0a5a490c00580c92bca046c296888f00d60f74b6d80431729013e0358054809b17fc1e84043841a0684008403b842e08641168490804b002c62340118192002c08d800b002201ac03c4011804a0f94005808300f603245808011187a5bc43d981cb2cd6038c375803b2c2a15b4aea403b993a1092008c0250106098400580c100f62c0444780110f5e2e5400592428023002c041888f04c201ec58080c907ca03dc01d80432db62a047499135005e16041f387d90e7e52ec0598fe704fe116426280108087002c02a403b8106002c03d8b0100aa223c04182612db61dc2012c0c9001d0046469823e801f046c005c0110df61bcc0408025001602c4021804d001e02e405d9385032a00fc0ac92db025a04acab885672b1658b2007c04d0162002c00886fb0de61bac0408025009e19440348325001e0014a5a9385074e2544ab6400f809a009402780110ca201a40058325008602c437d80811452003c9c283a701d2026a007c00f0436159c0088651008602c43798081004a03145908159025a04acac5803b2c5903160058025064a013c0268069008602c411f85132dfd003e0268025009e0044328806900160c9402180b10df61bcc3758081043a5d5496d800f2a1a1cccac580050a7e28a2026c00b00221bec37986eb010200943038703009a194434f88748087002c00886fb0dd6020402187030b1619446204043816253b400580110df61bac0128043009e02ec3288069064a1a5c11f93850a26584205dc0b10016004437d802506a60cfc05c823f270a144c11340b18412013c062950d2a3e039499b400b80221bcc3758043009e02ec00581c10492045c10480c52a3e2284a8680e50cb24c5c058411782ce013c00880bb0016070402181170296059488b903b0bd644620b3c04f00221bcc37580bb001609240e082190c220c343808a2d1981059602780110de61bac05d800b0492086437d8081004a05941bc8951208a0dc4140950c82cb004405d804f0382002c08b814b02ca0a14b14416580221bcc0408025009e5434ac596288297009402780430162) (ReplayFast.packedGroup 6 0xe8c97b827f00aa4c54005423b85860b1400c94a484734bf462d8719079a25cc115c27f1bf108a6b7080b2844f0aac0594225a5ee09fc00385eb22c20004110c417011906c60d8823e823b00fc6fe801d0239087662f80c08437310c4654215a936067a078d4032366404c722891b2c3102c698a800b01e1003e00780b0841f003c13340cf801e033a106c00f0ac10436007810c8413003c3c74201801e0c7a0fdc00f107907e600782ec83d3003c2ab41e7801e1e6a03cc00f00f107960078664815b003c05641dd801e0d6a0edc00f0e45072e00785408377003c0dd41c7801e0df20e1c00f168107060078c1c837b003c3b941b9801e252a0dbc00f127d06ce0078474834b003cb9241a1801e5d0a0cfc00f11f50666007971a832b003c4be418f801e17120c5c00f11fd0626007893a830f003ca004185801e2eda0c0c00f040105be007895882d7003cb3f4169801e5b520b3c00f0bb10596007892a829b003caef414b801e24c20a4c00f244904d6007895c8267003c99f411b801e083a08cc00f1289045e00789428223003c49040f7801e2532072c00f1269032600789648167003c4914097801e240a042c00f12d101fe007894680f7003c4874077801e243202bc00f122d014e007891480a3003c480404f801e255a026c00f123101160078966806f2554007c0c9001d00b6ad18a428013001c12b808c8003011400491d10002134c07284bb098e013c21d8447005a162c03d803700fe015c49f9293111e1e6c0568d510dda1bd4b048c890a322a0431a90a7255e1792022c0010b16013c03d800923a200dc03f805700a624fc949888f1dee12c43cd80450a02044431986bb2da60792022c06d085e5e52016c00100f6002401b807f00ae00b477b84c30012021403d8037127e000403f8057005a3bdc265906f23a242bc02290af20de00dc73b90b50b0a41242c58f1526d208ac27290331fae48fc1348730808b41241df828501ee3c5485a82d90b0a398c09384b1214100b601b800900fe015c03d907d07ae223c7c6821123a24124000804f008a1124223843b09a612ec42490b5215e422c78a90a1005a16e408b400180a200dc004807f00ae01ec026907d111e3e342cd90b7012e01143cd850108b613841f9871f0fa201dc000906e80ef014404b804f001200dc03f8057127e163408c80ac80034a4458b8f1500023a0a028c037001201fc02b807b009a42dc02791d100a224fc32e92fd023603fcad5906f0b0e1e6c11c8e77216a52dc3ea87d3107620cc6518d00809b013c03d800923a200dc03f8057127e4a4c447804d210201dc1ef92fd18b6046c35d80ff2b56002403d803700fe015c831857f23a240f4331888f1f020144042879b047239dc83f94b7196e1f443ea8fcb049a20ec8148d01043209fc2fd974c80ef01ec01b800900fe015c026908123a240f404b804f00a6021449f80b301fe41ec3cd80ad03ca418c217907f00ee2134b8482190cd902ce01b800900fe015c8e8807b009a40f4840809700a6223c37d831701662a0208cc07b001200dc03f805700a61e6c56c850081671bb437d8037001201fc02b91d100f640f402780530ca65c245f38f08809b025c027807b0012474401b807f00ae014c026879b0166046437d86ed08d251f41e682852b41046602680b300124744204804f00f600dc03f805100ae014c49f80ad023102ce00491d100f61e6c027803700fe015c042893f1026046c38c886d01fe0794988842d0ef50136027807b0012474401b807f00ae24fc949888f009a0f7c97e80ff0166046e97e80ac8167316c204805100ae014c81d90732b5602cc827907905b61adc0c589a281670a1443380b32566137207fc04f001200dc03f805100ae03fc246404d881201ec00491d1006e01fc028805700a6013408cd03b20e6198c5518be705b62134433904e812f013c03d800923a200dc03f8057127e3bdc342858d012e0136027800923a202142c6807b006e01fc02b8053127e4a4c3cd80ad0df62b640264097888e1a143cd80ad0dda322461292af11de025a088c5db0bbe3d42027c009006e01fc02b804e80f700dc004807f00ae013c004888f168200248e88037010a4a4c4478111043201ec1ef960902321544246842f03c904663b9868880f700240428099111e00dc03f893f23a2044410c8057091a02b40f29113085e01ec4a541118012021410c8009091a00dc03f8057010a223c088811903ca10bc33685a70af21824305869f2cd904666448633013104460888009010a0464409809882330024246803700fe015c042888f03ca10bc336837b0b4e140424d857882230024912406b889201aa059c7e71cee57b42048f811e1242041e79028812f42a42f290a68123015c004941c811b37cc6d5808b8bd6001a03bc6630d66387a005c00b0919019e19883351489010e20590dd21aa10446e1403993f22a3c56180db278900d685a90b70d6642ba017c4df09ba20ac6d74011a9be5282007c00f0013032400880430a5a00bcab4800b0a5a00bc02a888f0016579400880092db62e52017c00b00d500261068096800f00248848bc5000e463c8c9806702a637c421e91730122053439f8134800f00248848067007202a40a98523000e0d940178b630292115a017d19300ce00d48ca86b30a461b4c08c8f9b005e)) (q (ReplayFast.packedGroup 6 0x95e21781e68147110c22484bb0146079a092d039047e408c81d81251bb5094e1fc81e684a3225c12d83ac8497071424085e9245a5bac07e41f7823607da0eec46b03b907160e280011b7907160e2824b20e21324855424b882e42d20e2d0b5038a000433a41c5838a012c85c90b5000236f478b8c051f1e42ac023857f005212bc26090a321620f6c09389a120be0a1413f8e8504962d647ec424d883203020e2d0ab0002412c12684af098e0712126c0010cea42d2125c2ff1d0a092c21d908d088e42c403292f704c6012c85c824d0ffa42ac2578d2121462c7478b424d804e1cdca5381a92156132478b424b80ca19d2124c5272345044631c8bce820f4534208912480a3044403a805081af035c0834245888a3f320fed0e70125074e83284171b610736239846482ff09fcada417d810605320afc001029b3784089cda90bd6377a07fc27f011903e62f5903881a716bc3878039108e218437040398e961d7c2eb81d9265d003656b806313a600344d980c306365dec1bc81e92a721f2442187c30f620aac38980ff022618e438a865d177626f427f853b13761b2c1cd868b135e074c8ab92b9134e0ad41a48b1b130e01cc2d985f51c722d14718400d801a2b5a019c15f03f90036006807100c60534bbd8379022603fc01c8333077a05f2006c1492ef6034c02c807100c605fc08d81f1026a002c0a280f9172a073401f80b702b239741f282f9001a00ca0e6c23f04c235ea0bfd3ff2ef503e6107805881a7018c15589f8807326cc038811300c603fc24480f901a628e4adf8533278a00e43ad80d90efe29a4a04821f0b660962069c9b3091203e4031811b01fe044c0a2807101860c6c9e280d301b229a400788c504be35ba07cc0ff02260514bbd837907362ae407c80590692030a07ccaa7172a03e2089c06301fe5dec1bc89f900a625dc03882ab12ee05fc0af84ff140903fe07f80592ef60de41d08117151e28a403984ff133e56fca1f8a9c81ff18e407f811310d60c6c4cf834909fe073207fc24510d65dec38a86c10e0a1bc4327812101fe4fa40e584c100a903fe37881210d06391426080ff04fe209a122c6392b6d090e6df82df1add090600584588473018c66241cd822e2a3c55781cc83e35c6408b40f581ea5e4a00dc1f10035022632680888457005c3e241f5803207d20b7c05902dd08461608e3a813302640494129842204a20fec2030e8907361558252803b00741b5405b83fa073200dc05b0035089e0f88340820306ac08042218016112421d855d08fd08764d6886905be53820e7c57b039e0884003420f869200ea0dac3af05ea0bdc0da41eb9c8a404c310961883cb0b7443441a38912013a08fc11b023d06560009236831310b4a2a416b8f0646ca0b4c5e32c25050600b801d119101fe0c4820f06660c8403f41218002098a08ec00128ad043e327866e81fb552c10e8f1481df03bc14080b3010603bc049826f048a28a451b80fd29da043c4c38059148a0cec11f81451399043e02c812081fb001c04685eb01fa3aaa07bc6d9034503be97b80eb8162024e049829f0329024e50e82a901c90166049956300b20652049c09304fe0a1408e810f02d61b7493681eb03c603ac0778d788127089c087809302d204740b586dd01ee0a1c1ab8297018e2ffc79b40f7844e043c03181c1028203dc1124141823a043c0b59681120d04760498227021e018c0e0816b25ee06bcadd858b246e047407b814104fe439a0a0c225050d03de0b483830712079415480f6823b09bc1cc8356821f089c0b592f70126043c11581412b7648dc08e90e6828319cc47881410c6e34fc14388150df215241388273246e1a649da422b82d608e4b4086dd04821c54757822a848305ac36e96810472089c04983a704fe4e0c14b81eb0176562a11cc10f050e09bc113816b2d020922087c1af021e05ac97b809309be136c140803d2e165c3c98a849d08a64d3c11c410faa16020c9b2816b25ee48dc11386dd0482043c6668715023a0a5a120c16b0dba5a0497b9237044e502498a924f04de3abc122423988964732113c093068e1c64041816b25ee48dc927865502d61772087c67f2d021b74327810e82d705ac02c8d2301064bdc27f80b12cae09fc02a81bb03965dec016809a82d7024c33d92f7010605a427f80b12cae09bc13f82252346357416a8593008504761378244812708e411386330c7634fc34f80930e32343c12040938472089c319863b1a7e1a7c041816b02d2090c19b8325066619440498111023a5d546aa80fd2b25090e11c82270c6618ec69f869f0d110906b0486871bf209cc92b423b88761b540054239844e4c3c11c9409098e13fc005965700a908e698782270472131c62e800b00a908e611c82270c124c54139826f0d4e092c98a827304de089c30482390d4e4c3c62e81ba847318e4113c23925fa316c11d8005052e09bc113822504fe318c92f423b847208ec97e8651012604740b4868525ee020c62e80b104fe357211dd2fd047609041218c6724d9090e11c823b04820c9403181c10d0a09fc2628e6c8483316c97e823b007e090411c824304fe0926631824592a20892121d26d1ab6159496d4241920e09bc47e969b161e04bc1bb423ba5fa316c11d826f270607ac6ad83770aca15bca4282c68477493c11c81690476) (q (ReplayFast.packedGroup 6 0x28c13f80bb015636b47e4906f1efe011c10980af0e6e20c45d687ab03ce116c21e81c5258e074c0a180dc815f165c3ba81f328f602f483440abab820f5494887d10fb21cfc0558dbb1f1a3f5c0238bcb02862d22055d2910fa20f540e2841728d63624109976f0b76165c30f40a380d6128c16b948f01f63982035c27d216e22fc0008dbf007a3a1c856824d0093111c21d84af2166423c36890a4807b00bc142803d003214eca4486d280574c540f3401984320124142802f2ef6018c140803d077e59d429d86351886006403584430892028c26381e7055a12ec05580c12e5a03d4b9994c3034a098c1a282bb279a07a4057955a80330064142803d005e012429d96750c6a02fc011802b278608640e2977b05020efc0718e050b7e0b0c06640e38a764f0c62196750c6a096c07180ab04ae431a071c2530b4d00ae10c8d390e2e096c6168253043500661428281005e1aa402481c5077e00ac071853b188659d401e81230032390c0878d3925ce1c5c1a281df03c21a5c09e84b12a0a41ac6ed90a6821f00bc142803d0502006472186a9009207141df802b0472038e7e3904f0b7609ea066ca812d560492024c285005e0a04b3a853b0b1618d46218049019a1fd405584c708f604d4aa740cd805e0a1429d8c43050202fcb3a8049019a0a5c1df8443021e000429d8999188615b414b977b00c6038ca61850081c74f0c6218439290e038a087c53b2cea18d42c580630d2a15e4b26842f01c746cc000813529c221a40d591ac819b00f4a4486350b160974066844300aa16942bc842f244d033631a87f50156131c2d282e2809300bc142853b188600f4b3a94890c6a162cbbd806305020efc224843f0156012411b823504b608c472180f52d4e083472291b3150205941c090ba809314ec621829700920522055c6952695012629d8c43052e59d4a44858b2ef634e438b8345072e098461686970092002ca618501060a2fec07182d321d6105c44a402f850200f414283bf035e0864066802f017e03440878119026e062c08e88a707960f3422581df0dd20dd4090818b04ba02aca5681b902c504de10c825103ea04344a88023046209aa08ec119021e034405f802f019a06bc10c8281007a0a141df818b114e0f2c1e681df0dd20dd409b812103160474055c87b057218fc05582ca826f062c1e686e9013211142e5811d10f6264411a8578823b06e49214119821e00bc06681af050a001c090825d0bd64ff2087c02f019a06bc1428261021e012604680070bd60122087c285007a0a040d78219005e034412d810d04a2229c1a280e313de06bc1a28285114e0984066821905020efc4408191256633ec10e40e39546085408b4049882e0122018ce4503b6404a017c0cd005e112c08e402f838a03341408285077e00bc1b28fc7209e416c2dd803110a609e43e8826d0fb6054c21f905305fa415c2589058805f034405f81c5019a06bc10c8281007a0a141df802f087e030408c960f021e1374136802b01c604ec9598023046611dc1a295ac8233229cad6410f838a274435c802b17c60b4c16c819b177248aa017c44f005e043c26b811925ea4c0446a41198cf600040a78262821f12c430595d9114e2544a71810f0ac612ac00c8b08821f5aa4087802307ee079a017c1c509ba137c136802b01c6158c27f802e81c70714bac825917c500be26f84dd0002002c49e850100464c740178bf8819b0a0414283bf00d603340e280e3098e112425784c101a2110c060826d023206940678243083242ba08ccfc720a6418482b905b0b061ab2071c0cd08920304071852301a2033a071c0cd089a429a066c06b035e0864140803d050a0efc07184bb098e033498a81350016046431988d110f259c411888b705c50466128821908ca088c8c6825b045a385c540823d2201033603580e3098e12ec0d7803d050a0464453809925ea281c30380cd08861124b3c82e282330efc12240e3889a04dc0d78285077e1124068816b1c8a069445380e3033e2a8c08c8ccf14ad05ae0b5824b1382093c4ed804d199e284a127c14501f9092e07181e90f0606ca0b5c8a7202605aca0142459c8a404ca01878301a246ca0edc38304190616b258116826f0a1414081af04a24c5410c803d077e04dc8c6825b0746113422481851686038a09bc1af050207d4142825100d6086401e8449017e034401190e7026e324c08689510462093a0d7d2f7035e0a0407541af835e076c12283bf050a3c7405d800504960304225826d148d09f60008d36848b4bdc122425f82f629b434289c2848b06bc12f81c505020efc12288bf0d6a00ae77685bb1e0e09e40158267800235ba122c1af03b6097c0e28281050a099c1228fdb20e6161401888530fa21f4c93387db1066034422584450182423ca5984871a06014a13cc58504f109161428281035e076c12f8267038a1ad41228fc90b76112c222880301824194418876316a509160e281af03b6097c35a82850502099c31385bb0b720912133c1c504ce157c2dd8fc91fb63f54018872884cf0efc26e826d038a099c839827b8b0a00c413cd29d10a5099e0e285830c4e41b40d585cf10721efc5f5839084bf0a140038285000202349e884490499076e0d78285077e076c12cc54d0ffe205c6e041db835e0a14140800103b6557a092c125208d) (ReplayFast.packedGroup 6 0x28e419c8353029a28e40398050834b198c003419f8cba5e0207cc00701f2442a0cdc9c100e2106c3f0880915b506460b191a305a2010a0c6c7ed0015062616e8622830b07944d6417b822a058a0bcc3a30005057e68b8163059e010a067c523019d04964cd8472822f000c8b4882c822b555468b40db826a02da069c125240d019634d964c802709540098158803f09bc0ac4013842e0ec2001c0650636045406d80d3152e019408b899f0026000c55187a11042333c52a400380ca0c6c69c8aa50e16057c4f180db022e5174453871903c60e4c543868f030605ec53f800302ba295498a826527421ed43ac880b003e153c0388a9d2cae397c32484e7039608ec406817882f7045c41096e9189a29540c282af043e17543c694688027267c032831b145245a4349899f00ca28a48b4816b154a0cac3288719022e057c4f180db01a62a5c18d81a5150e2354347818302f6036452a85e3262a08acb74866124f61284009852f031105ee0c8888c82bf24a403240db822e080c4cf40d3822e036c2e9845b00ca0c6c0af8a8703364a6c4f18d39154a2354385817b14fe2084069417b8d1e060c1d5817b05ee0bc40e895e282f71a3c1d5818d02f61ee417794688337045c22d8a290552079a0c8c1d70e81057e22d93a501a706140f3406581a6019404140d382be019451485b3022e0aa46dd406580ca034c08b818503e220841a58a7f0c8e267a069c15f00ca069408b80d3151e1c4c441936f152e036452a818b84b65022069c065034a045c1a5899f01a62a8a08ac115133d0196032814d02bf045c038899e80cb01940af4115822e01c408a8b9502bd0456547818b03e2064408a8a548323045c0d28a8f03e21c44551800d00e2080c2ea87cf05421d1c10f87c90f5e4dc40f095ad19e6522a0c5c117145256f4037817c82f707fc1af416b87425dea0acc03d050d017601f85e301e650240f7805d1bf9000e2ea80d9054a0ebc0da800282af562c58783a6829f29544c9832114b5051e55180cb137d050eb0c803b150104de0dc868882530e6c1c981ea824f0a240dc41259ebe47d49018e1d0ae244da08ece0d0f7a1acc4024119885a002a08ad70703cd040e031810f15c2348c566810306662a92087c4890089040e031804500c6040c3898d231599040e03880631a462b34080c20518c103fe0a394f68183515c0e2898301820404071cdbb0afa00f46a984c1099212bc60284c71b72038c6b791b91b6a36fc0d48049134203fa080d457130603ee26380948183515c4c180c1083200d626084c7002300d400840f598e63d52063c4890191027e0b98b14802f0efc07d809f26ca12fc01f80170996134c47e815909a204ac07a80c7140e0d2c08d86cf07fe11bc22c40f5ab8659c497a40c7802e00fc47e81590256027c26580692e3e4bd204fc09f09a2134c07a409f802e23f42688639097e162c01f801709960ffc945809f0d2a58e41a7409f96420fea00bc0c707a603ec9b2858b02ae2c9c25f84d109a6031c26581010cf219cc31983490e7215e400b8ec507f2090200bc017014a027c14385ad0c820902080c4d109a6018c97a94c12b064d9c00b850710c6167438d870281f72f1426984cb246d03d69a483d281bb071406e8e811cf203d42638e87163a20043f5940708b6079a07ace7f01bb037401481c501f61b4408084c701e904060d4908f0b061acc4d08d6320a609fc7e640fb81ba049c1ed81c52112429c26390b30bfa42bc04a8129180a3e2a07ac6d1210d03760008db91aa61b446d840a99b9259ea024c001237202a4008857f038a358c6cc8eed01ba106406080492159037601381c501ba09fc07a8fd51f1641d45b28597106238a40f984af06d103d601381a90bd2358c0608fd308763f3425786d11fa1037609f81c503920f8436989e50bd202fc060905b0876414ca6586d1095e415a008c03d038a38d485b8e831b76009c06e8f15002242bc0d48d631fae09fc0e486d30202001a008cdbb007a3a0c008844713e1004601e8e83004e071471a84410022422a06ec4c92151025606e80f50182000404a84191b7d025600080f501820374459800101ea030406e81c51c6a132425784c10832057c6b78db51b72198c16e81270c56025442785050ea236c450084431aa503d606e8001038a38d407a80fb0992112425781031d0e354c73e85711c7d040e00084c9088e043c21d81c50092198c08140498992012445f4103a3721acc0818f0b1e1e16e42fe8b2324d248ea081c6b305ba1fa431481031b69043e8598db91e2615c484f40fb8d0a29b400084491cfe42b40e28447019a429c5b684bd04be05ec7888063035225e207ac447208e1a242648449087612bc11f8e71207e1b4482140e39b7e1acc6dc40dda09242a40e28e35000236ec85b84c9098212bc78a8115215e428401487e91342215c1428006819b429c359909d0bfa00046db8419018210ec0669087247616e45c640cd8b061a24853909d087630142fe90870dc63e2205fc1c506f201ac2c186b505be38fc78a80a30002090c05f91b90832030406685cf106e10ec39e96e6819b16e421d8f0a817f01ac1f0824305be3c5420c80c1088e028a05ed2f7014502be5909311023610e423581ee8157119c00540a380d60004251945705ba0b7cb0893d1038a5e3c142961d2b82)))) (q (q (ReplayFast.packedGroup 6 0x76e107806481e30a2407841d984760192007c00f00c9075e144820c83ab0a2410441d38b3201920e8c2890f25072e2428064838f143403241c3838601920e0c50700c90076144801c837b0a2446441bb851246ca0dcc289037906d630b80648367339c03241afa31a01920d0c289034106ae873806483470a24809419f895201920c8c90500c9063e144847083171774032418395da01920bed2eb00c905be505806482cf0a24a5f4165acae01920aad40900c90546144816481330a2404c414b8512052a0a7c28928050526144814882870a24b0c4133a62a019208fc29b00c9043e14a8064820b0a5c0324101851248ca07fc23100c903b6139806481cb09c403240dba4da0192033c22d00c900e60338038819f0de41d381fb28da019406789d30bca17dcb2940c7818e188408740d9812e4b3c4db40d7a46e06344cc40d580425a2203ac07500190346bb281a908223a3a053c43b02aa002c053804101da017a059d1fb083238ba03cc07903d1013e6b08989084e2832020c04107ca02b402780da8113433466781c680f758ec8de86b51d71016e0cf816e80a3117c923924080670014006402da74a0192006c0890106014400689870066024c9d2813300b25e04049818f1c0e002c98a8265005a0fb420e8a47139a1f0451a402d831e06ec016807a8067261c041803302ce047a019c987016601c4044808300a200344e6803306360d1c001953b145e02340ae839300b64cec51a87550f620542019c987016601c40be8089139a014438c8083001a000ca9d9641028a02341c98033001e00acb748d6f05261d9a019c98701122734001814500e205f4b20818f00ca0a0c06c803314810226059808300a2261c04480592f0201c47158021271502260288d230106261c038811e80a30034044805900a20702044c18f0072261c3898089016601c40804089930e060c01c400d930e022401c800d148a33b4059400d801a02ca044c0630006261c4e681450a7634e41d083972dfa28d400b860080f7386c0e58e3080ef5e5c0b14073808a015c03b8d1d00f501960688a690112019467980d114d202241c98073143a01944728a7701aa0d1452d8003114e29d44c992bd13ad01960688a69011201940688a690416275c0398a1d01120e4c4538a75132603541a28a5b00064af453b40d581a229a404489930726000c0ac827525365a9c1e583cd13ae29dc0ef86e90f060dcc01f88fd18650346068899314ea33b407240d181ca12240a180e50556053c45d88b913260354530839901a2574400180210712416206ac071033a0aac103868f06fe0f043e387cb0f861d643a487b10bae041406b81d503b203541ae800306660acc07f817683070ccc0014143830629841dc81430006587c0728bdd14de275c155820726e21f2c3b4814f26ea29c43ee89928307275c07282ab040e0ee40a180032c3e4dc43e187b1029e1c4c0398a1d0d1e05440c18a5b0ca20d240eb81d917ca264a0a7c3b914ee050e00680e48113264c0448a770112050c5308073143a29d41da83a114b6018c00181590562275c132959b070251641ac414380e628744358a7681131aa40398a1d0112082c94d945d029d022610089d70112050a0a7c073143a0d14a9e414394ea1aa40398a1d2a7a0d140a1408994c201cc50e834b28ba000c0ef81e1028a04ac0a78cb301120abc93d93f90a461494538821925f5050e001812d828a0cec0954073848e039450e80730b66024c2a3412b8d12008411f411faf0236ea08cc2892971045e84e80dd1e2103ce0058455104605641c98148815f025ca81842281432ccc1c24085814201aa03cc145036501760f4832100f1013e056972680874d3447e4021877e13242628459031a013c010800309960004021403b8006000402e833906460cec04b8085131626ac01d82a5132d02160018d390dce03cc0d0405d80ba34e40a186e680bb000c04289c3054a0c8408b8a7900762ada027c0af009e131426483bf08ae1164010929b02aa018c265803f001601742188469202608bc0e040af809e008494d81a280bb00049cd8ca123461acc04d4043a9da0642010c04f098a13241df845708b212cc01f802102aa010c02e80af06a60d449f186ed290502be12d84852812141c25a405d8016062c02c4043877e13242628459031a024c021834b0291010e049825b098a0efc0008043073e082c1484043a98e0d3a010c04f098a13241df845708b200fc25994ed26222c8447e812d0256008404981dd04b6086408f86cf06960f141e4809902b217e4a5c85c926ce152cb024021a62204b4a7684c509920efc22b84590006132c000800b031a046402e842f2346010c05783c505aa00820d1c005024208a20c9d1270822453a027c3bf00021314264804f1b5d060676f8d69082e3ada03ac07300ea025a0b3c075026701c4059411d89021304263811c81e70c6c540822d04c501be051800280a3020c01c8167067e0d4c0a6800328fe1f1c42c81330c42067c335404f831a116201cc08300a2013c0068acd00720674ad98a3903021c2c4758ac32bc229a42f180f300e65d5c046403980a227e40c98acd0e16013c4d982031472068c47595e1158629a4adf85b3010601bc02c814d00721f94423841d083e17d41f683e5286e072c71886b30491014656580030106) (q (ReplayFast.packedGroup 6 0x649cd821900c2085c2d28197004a05e400793e909de57cc02296a7006e019c0cc8069009e432a034c00f033201a411f82df1ba901a63b781a5028d00de00c80030002098c037817b27360094913845b00d200dc017823f05be43ea034c01900060004131806f004a013c02cc02f047e0b7c07c404f9bea1dbc0a68417229d01160ac800f1a561c6c2504025800205ec9cd922708b609fc0d58025006e00bc88b85eb2a5900de0c08e0323921edc8d44025800205ec0d58025005e0534ab08417225a1edc8a6402f801e00ec31082a501910096bc781811b420f9c3e887db23e6105c70a8025042100560aa92ff023d003e00a800f00b2000497b8daf2d12317433d81e8802b003c02c80150042020c1db40158006003c02c80bc802711bc0fb400f802600dc00b802f06961b740078195002a56a41718195008305240ec4015836e0102007c013006e005c01786dd007e0d2c18d865d0122005426784bd0222006412d800f029205540b2815b0395003e25e84cf007e0304007801b03ee01140ac826d04ca040c06c4045899e00fc13f8e5d014d005600980370122005c017834b04325a24a588019008a5dec03d81a3002901160178013006e0244b44834b00fd00de017801300060d2c1a48069000200dc17195a90032085c12d8ad70876111c0228673097613d4027827f065a57440c581bb029e1e0c0d1404fa3b2358417184812b52074c0a8814b01c2399c773804f250e21da022c2e323be5a0436e8553256601140ab8f22808b111c1104037800201a4017801300060d2c1a480190432085c12d8ad7008a12ec02584cd011a00dcae8810d01150236060843b022d0116017806900262b5c12d821704320064000800306960d24022808d2ba2043409c408d80260d2c1a48003005e01a4000801904b601fc022cad7038a03040358553088e4accb828e6f04b21acc13f8049033a06a40bf8267008a540a034c02f032a00bc009800306960d2400096890032086410b825b011a18e401b963b2ba2043201bc6390c360c6c1bc827f0356053c0a881a302ba01a401b839903ae1a3c15882fb0f3d00de0d1814f06f2274c0dd817f028a0ba43d287a30ed21d743e387dd02ee51fc038803680d319e491f878b0d5e01a2046d68909b64acc0e7807f84fe05240d5402f80260d2c1a49497004200bc01e80010432085c12d84c100fe1df4043808d2ba205240e18152811b096c13f81eb0aba05240874087895e130401e8021038a030491880e308760374390407f80260d2c27f816502920fb4017801306960d24a4b803d000213fc25784c107ca00840e281e7006a0304071845b08ce11b420c807f2ef6574413683e10336013203fc00306920d2ca4b81c51c6a0084035865d04fe22b4b828e6f205a1acc5a28c731f9900be009802100060d241a594970146000400c825b005e345c6508d5d14ce09fc2ba80b1029e0a2c0a2805d89ca15da017c01304b60004010800306920d2ca4b802f038606ac13f821c805f0084009800306920d2ca4b81490145004e009802f027e04aa017c0130d12004c0f4800100ba00bc62e81d90c490176009823f03d200040a68019005e130426380fb18ba030c6ee92fd020e18940c986b301a20884152804c805f07a4000801318ba058a009c01328ba229c0f1802f04fe036c4099609098e02c2017c2190026229c13f80010726000c0f4802f2d7e059c02e807f0aa248dc171843b133501fe10b800128ba07840ef80030042057c26384af10264dcc09e80ac805f229c142871902d65ba44b986511a1e08d40e684c70986235a00ac15502b20394076800b2ba9004e00a8003042e5dec017800102b207a400981db01fe03b4072807f00ba0234239838f010e0252046c1e9071e01de03b8021246d004e00a977b005e07a404e808d0026034c06f95d0811b00040f481b92d7e0742009c015042e0864bbd815903d219441198cff022a004c000895101ce023400381750822053c8284115a7d21cb462e826924e9027600a8003042e5dec017800103d2047432882350466027408a963b246e5a24343872d16ee00c204ec11b013904760dc96bf1b5d02760018217000205640f48cff00ee4fa40b6809d071d0056000827f050a00540c1807f091206ac058802b010f0764043401584fe00040f48141073200540c480d30d0a12ec08e891d037256a208ec685046a49d409293e908760b8a069c53d0002008407d84c7095e31740d192fd023a088470c87fb01a506260a08399050a09fc000800303d206c411a811524ea195a08ac021002a00040f48c5d00aa057c08a853d001620740e64141850a09fc00081e90312030c1d381410372591c0e8c0fb2b51050610b82190002194467f82350466095458780231aee4ddc0a0800b026a10dc66481d48313046c10b8219050a09fc00081e9036206241d386391b8d06c60dc88268313194412a82350466008c5878d7703a20c2c29a877915ca0152022c071008902160cc80850312051c0d8885480131dbc00441ef854a0662039c145054a01ca0f5c3a70292071a0a9c10d02a5055e000958b2336055a0f4c121006501961128158803f007c03240b181620192079c28901e504de144813682530a24094402b80560192018c2890061024e144809282830a240a041e5851244ca0eec28903d5) (ReplayFast.packedGroup 6 0x9fc0178217043200d412d81af0132009201ac01f0432003c011827f003a00640158217005e0004171843b018a0e9409b81d88057008c007801f018a09fc01784bb003a006400081ab0216026448e8025074200aa017c023003e12ec266801d003200040464023803a006400080230a76035a011c023003a000400f8035246e2664017963b00063ae400c8a9504b6086400789fb2bb210f400d80150a7a002c22d8047071a069ca6c80f4808f0a940294035805e007400f80190002098c4cc923727d257cc9cd8d2b001e576438183090e3500be00e801f04320064000800f04fe101401192370356026408580d70d920096b248702804700740009688803b007c00c84c7006a00bc0ac802504b6007c263821704320064000800f0986140400584571222530c0aa85c9014a00740114045800203042638044805f007c01284b104b6131c10b821900320004007827f080a130c0d9804708b200bc65085751a2e299c04d828b03520172023c01f098e000400c80c1008b36bc017c4c3098e0632012c01f098e000c00c800104c6009403b802f006b130c22c402f898e4e6c2618456804b007c0008263098e000c10c800f04fe101403e815e803f007c017817300060094b3a80192ba200d412d802f003e085c10c8553027204341a292b31e6d00de12d82170432071c0e0816f02ca49ec05a4035800600940ac801f000205e401a85530d121dbc6f64035842e086493d8269256500be012801f2996000a012c01f004a027a015cd8f0a7606ec72b8fb303523b9a014c0b324350096014825b004a09fc00181d302920d141c9802a8053009413f801f042e0004007826300520b8c03093e9244e591c0d5865b16fa026494a402980520004131801f004a09fc001821704320064007843b0aa600d41d2802f07420e4c0428688806b085c10c800f256606d493d813b046602643ef81bc805f003c1d281708053009400f802784fe00040078263246e46f49f49647035604a493a40258002000c00f802504b6006403780c1088e0714035827f1e2239fc5b690a703520122012c0950145007e001821704320064000800f003e096c01380c1004a08740ac84c1095e3324ae8967502a60d142808029038e0554aa28135158100a62e4800f01320464a3688232986244400e9294804b000400f80270182096c10b82190006003c13f8025068a00a40d5819f0a0100a61c9839f0742003c01780fc804b000400f80270182003c012827f0002007c01380c104b6000c00c80290982332401a8d8f184a04140dd824f029d00d6060831b001e0e9c2ae80b9069e043c04c814303ba068c0a787bd0e120fb4274814b09de534437287390c061a9c3f74029801e116402a8869135a06ac16b809903ba105436386c10fdd009e00f825b0006085c10c80190002003c0138159005200d41a28501001659d4a61891102aa07bc13b801d076100d600c8003003e096c0138029001e5744b3a80f1038500a605f836501461304257843b01ba415a013c01f001e009c0148393004b00940e34029804e007c12d800300520d14015402f80e60a9404b402b8742003c0058199054a0552014c027003e096c005814902a9009e13f8003004e0d541c9839b0732028c26084af0876003c00580cf2e71009e001827f003e096c10b8219000201bc26080350876009c1d08345078e0e7c1e2800f001600ac280818f29862444b828d0b0bc9009e005845b0006071413f806f08764f04000801f01c6130471a806b04b6085c00c808708de00a41d386a90b9e20c441b87750fb61cf40178e6f2e0a009c9638b0b03523c2a017c00b08de00040e280e3087600d425784c104fe096c00c800f069e046c175877728f617ec7288ee31eea3e0c7c3874d1f1500a600080e3095e1304007819d2e7614040368123005238fc78986b3009100a606e80291cfa42147c38fd107b2011c1d9402587360e64078401f842e086400c8001001e098c01284c101f612bc0178cc9006e05640bc85c9008a007c134946d013203ccb5f889f08f9011600c8025000600bc664803702b259d40bc84c1039203ec257800104c604640338d33015e011411f80791c990116001800f019500de017802501f60004001827f009a01141cc839b072600da026c27f005e000c000804d035604cc31287bd026a0b74040404d803200940178cc901f6000413182170432003c280804d2c8e049c312404d846a4c4c217843129fd01160d586250f7a0b7407e402f804a12bc07d84c10002098c10b82190032003c21d802f02b205e407b8045003e09dc134809901e65afc4514045804a130421d8003005e05e407b96750032072407d800104c6003c057804500ce06640348edb00e2179471c4045800200640e480032cea02bc02c8044806f003c078402f84fe009421d84af01f613040008263042e0864017807d0142002a017c27f0002000c00c800f01ee00dc94d83a1001604cc0578045005e08fc0a6814500e2013431080c8808b003c45f82b7028a0cec1528056806f000c13f800f006e018c005813303ba068415b403784fe000c007800b0266050c0dd812d029d00960018001004a06146eb40258002098c001801900de05ec03093e9244e20ac2d284ef044e13c4012815902f200dc3e6801f0202079201bc0030002098c037817b1056))) (q (ReplayFast.packedGroup 5 0x456c09882190049004600880630016008400986d3002a061c0ca844705c50056008800b0042024400c84cf0029004e00580110042007c0ca80130742000402082e2803f004c00883a100fd00564cc80ab1a55004e0058021002607e4ad440138022079c1d08063001600fc0fc80130181004600a81590432002c010803f001e00442698017097e5304090802b0329004600a800302b20064000800b0042007c12d8029097a133c0088139004e010c01784cf007e04bc0b0808f0762218c01881c0804f0064001800b004200a400a84bd099e004409c8027005f1fdc16a90ed0bd643aa013c00b0042006400f8029097a133c00880270fed00460008011038900a600f8003000200540058021032a5a24b1d91bd05aa0424013c0150016008401f800f006e0774183971c803f00540018159043200040058021027e048400d8023097a04e4012801f23bd0096010803f123a03b40154023ac7646f400fc2db0255006e04a9688802b002c0108015003e006c0008219246e133c8ec84d323be52c4007868913121acc01d401f8006007c00d800b007e086413f819100020054010800f0242477c0ee8129068a07ba00fc00b002e048200dc00b0002005401095a8802b002c010801f002a006c10c94b104fe009c0d584bd1239006e00f800b0042003c00080190006008c06b83e5003602dc06380288037002c0078021003e0054000801904fe06ac01180d7097a048401f843b0036009440d81dd0fed0096b9d805e8047003c090827f0356000400f80150016008401f81bf0972133c4cc91bd0036206c0ee401f8016008400b8121097e247400ec27f035500560058021038a000400c8015003a12f4008c011215a033473f401d81aa002a00ac0010016008426796888017000400c801f003a008c266802f004a574400a82e3087600d431a8c4303b2002c023847f2d4e078c0f6403580460074000801505c610ec00c8003004a007c26691d92ba212ec10c800f140e2fc401a825b0bca0b3201ac219004600740178001002a0b8c21d801f097613340078a0717e2006401281391ac247640d695d10242012c35c897b0112076200ac01900460094ae8802f003e12ec266801d042e086401a86350092115400d80a9002901260ac85c9014a02d40b28119072e011a00ac01f0046006401295d1005e12ec266801d0029011e4da81ba806b00740178173003e008c10c8217003a12ec0128159001e530401580192ba200bc2668015803600544da8046805724749f480e501690096011801f0976007410b82190002003c062802b05c610ec012863500163224599847e804b008c007801f018a) (q (ReplayFast.packedGroup 3 0xe408940118016003cbc0400180164bdc004803d00020114b444009801600440ac800125ee002401f8021246e5a2404980e5002600142d181312f39004e005800c8013002c00492f70002004400181cf017600ca008c00b00024bdc13f8011004248dc0fe9688802309fc00592f7000603ac051400980160004004813f0042006c049800325ee008c00e81948013000c000800b25ee028c0bd8093035609fc0e780112d4e4a6c077807500120532008c00b25ee028c0498001001e05ec0d5827f0072016c03280e9047d002e00580210022134c0ca801302b2002c0088017024200fc9f4922700c21694028929902d2) (ReplayFast.packedGroup 1 0x11001600040498003001200340418075000a4d9497b8d83001e00b40be8dcf05a6001c13f80ea801f000c008800f0016020c03a8e3706a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37805 : (runProg 6 (evenMask 217) (s37805,get4 s37805 0) p37805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h56 h76 h82 h86 h88 h90 h100 h102 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,Z7464,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z5171,Z7829,(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),(R Z6354 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2927 49),(R Z6846 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z190 u100 100),(R Z3996 u90 90),(R Z7538 u88 88),(R Z190 u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5519 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2030,Z6508,Z2030,Z2030⟩,⟨(R Z3119 u116 116),(R Z6955 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z369,(R Z4740 u76 76),Z7636,Z369⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6644 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7082 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4924 u76 76),Z7717,(R Z591 u44 44)⟩,⟨Z1506,Z6132,Z1506,Z1506⟩,⟨(R u49 Z2544 49),Z6744,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R Z7311 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7488 u118 118),(R u65 Z32 65)⟩,⟨Z924,Z5221,(R Z7850 u116 116),Z924⟩,⟨Z1871,(R Z6386 u88 88),Z1871,Z1871⟩,⟨Z2978,(R Z6869 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R (R Z7554 u88 88) u116 116),(R u65 Z237 65)⟩,⟨Z1190,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1190,Z1190⟩,⟨(R u106 Z2116 106),Z6540,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3164 127),Z6983,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4773,Z7656,(R Z405 u88 88)⟩,⟨Z1397,Z6016,Z1397,Z1397⟩,⟨Z2347,(R (R Z6678 u44 44) u116 116),Z2347,Z2347⟩,⟨Z3319,Z7100,Z3319,Z3319⟩⟩,⟨⟨Z678,(R (R Z4977 u76 76) u90 90),(R Z7739 u118 118),Z678⟩,⟨(R u86 Z1541 86),(R Z6162 u118 118),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2634 113),Z6789,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3564,(R Z7359 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R Z7505 u88 88),(R u65 Z70 65)⟩,⟨(R Z966 u81 81),(R (R Z5299 u48 48) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1955 102),Z6408,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3018,Z6889,Z3018,Z3018⟩⟩,⟨⟨Z284,(R Z4372 u90 90),Z7574,Z284⟩,⟨Z1280,Z5707,Z1280,Z1280⟩,⟨(R u106 Z2173 106),Z6566,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3213,(R Z7013 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z460,(R Z4818 u90 90),(R Z7678 u44 44),Z460⟩,⟨Z1413,(R Z6048 u88 88),Z1413,Z1413⟩,⟨(R u102 Z2394 102),(R Z6706 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3392,Z7127,Z3392,Z3392⟩⟩,⟨⟨Z718,(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z7764 u118 118),Z718⟩,⟨Z1630,(R Z6276 u44 44),Z1630,Z1630⟩,⟨(R u113 Z2738 113),Z6807,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z7397 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R Z7521 u88 88),(R u65 Z130 65)⟩,⟨(R u82 Z1010 82),(R (R Z5450 u48 48) u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1998,Z6468,Z1998,Z1998⟩,⟨Z3082,Z6937,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4540 u48 48) u112 112),Z7598,(R u15 Z320 15)⟩,⟨(R Z1309 u18 18),(R (R Z5871 u48 48) u112 112),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2189,(R Z6611 u44 44),Z2189,Z2189⟩,⟨(R u63 Z3241 63),(R Z7036 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4894 u48 48) u112 112),(R Z7695 u118 118),(R u15 Z525 15)⟩,⟨Z1478,(R Z6091 u116 116),Z1478,Z1478⟩,⟨(R u49 Z2519 49),(R Z6726 u44 44),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3451,Z7157,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z5104 u90 90),(R Z7791 u116 116),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6311,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6827 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3652,(R Z7420 u116 116),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7472 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R (R Z5183 u48 48) u112 112),(R (R Z7834 u44 44) u116 116),(R u79 Z786 79)⟩,⟨(R u36 Z1821 36),(R Z6363 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2943 113),Z6852,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4051 u76 76),(R Z7542 u88 88),Z194⟩,⟨Z1129,(R Z5531 u90 90),Z1129,Z1129⟩,⟨(R u56 (R u36 Z2049 36) 56),Z6520,(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨(R Z3123 u116 116),(R Z6968 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z379,Z4753,(R Z7640 u116 116),Z379⟩,⟨Z1376,Z5992,Z1376,Z1376⟩,⟨Z2303,Z6652,Z2303,Z2303⟩,⟨(R u63 Z3265 63),(R Z7086 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4935 u76 76),(R (R Z7724 u44 44) u116 116),(R u79 Z645 79)⟩,⟨Z1513,Z6140,Z1513,Z1513⟩,⟨(R u113 Z2575 113),(R Z6765 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R (R Z7315 u44 44) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R Z7492 u88 88),(R u1 Z37 1)⟩,⟨Z941,(R (R (R Z5231 u48 48) u90 90) u112 112),Z941,Z941⟩,⟨(R Z1896 u38 38),(R (R Z6390 u88 88) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2988 u42 42),(R Z6874 u44 44),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z247,Z4184,(R (R (R Z7558 u44 44) u88 88) u116 116),Z247⟩,⟨(R u56 Z1201 56),Z5606,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2125,Z6548,Z2125,Z2125⟩,⟨Z3177,(R Z6989 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4799 u90 90),Z7661,(R u1 Z426 1)⟩,⟨Z1401,(R Z6021 u118 118),Z1401,Z1401⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z6683 u44 44) u118 118),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3324,Z7111,Z3324,Z3324⟩⟩,⟨⟨Z689,(R Z4989 u76 76),Z7747,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2655 36),(R Z6794 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3574,(R Z7375 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R (R Z7509 u88 88) u116 116),(R u1 Z92 1)⟩,⟨Z976,Z5312,Z976,Z976⟩,⟨(R u102 Z1963 102),Z6428,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z3037 63),(R Z6898 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R (R Z4408 u48 48) u90 90) u112 112),Z7578,(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5746,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2177 106),(R Z6584 u44 44),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3222,(R Z7020 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z476,(R (R Z4834 u48 48) u112 112),(R Z7683 u118 118),Z476⟩,⟨Z1429,Z6062,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6711 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,(R Z7134 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z722,Z5061,(R Z7768 u118 118),Z722⟩,⟨Z1651,(R Z6284 u116 116),Z1651,Z1651⟩,⟨(R u113 Z2745 113),Z6812,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7401 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z149,Z3874,(R Z7525 u88 88),Z149⟩,⟨(R Z1044 u22 22),(R (R Z5460 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2006,(R Z6482 u116 116),Z2006,Z2006⟩,⟨(R Z3094 u44 44),(R Z6943 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4696 u48 48) u112 112),(R Z7618 u44 44),(R u79 Z335 79)⟩,⟨(R Z1314 u18 18),(R Z5943 u116 116),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2214 u44 44),(R Z6618 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7065 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4903,(R Z7700 u44 44),(R u79 Z555 79)⟩,⟨Z1490,(R Z6096 u118 118),Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6730,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7166 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z747 79),Z5122,(R Z7796 u118 118),(R u79 Z747 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6326,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u56 Z2871 56),Z6832,(R u56 Z2871 56),(R u56 Z2871 56)⟩,⟨Z3663,(R Z7429 u44 44),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7477 u118 118),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5189 u48 48) u112 112),(R (R Z7840 u116 116) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1828 36),(R Z6371 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2953 113),(R Z6858 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4076 u76 76),(R Z7546 u88 88),(R u1 Z201 1)⟩,⟨Z1154,(R Z5540 u90 90),Z1154,Z1154⟩,⟨(R Z2104 u42 42),(R Z6526 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3139 63),Z6974,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z392,Z4757,Z7645,Z392⟩,⟨Z1388,Z5999,Z1388,Z1388⟩,⟨Z2319,(R Z6663 u116 116),Z2319,Z2319⟩,⟨(R u63 Z3271 63),(R (R Z7090 u44 44) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4955 u76 76),(R Z7728 u118 118),(R u79 Z656 79)⟩,⟨(R Z1525 u22 22),Z6148,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2595 49),Z6775,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3543,(R Z7319 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R Z7497 u88 88),(R u1 Z44 1)⟩,⟨Z950,Z5245,Z950,Z950⟩,⟨(R u102 Z1901 102),(R (R Z6395 u88 88) u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2992,(R Z6878 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4204,(R (R Z7562 u88 88) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1236,(R (R Z5643 u48 48) u112 112),Z1236,Z1236⟩,⟨(R u106 Z2165 106),Z6556,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3189,(R Z6996 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z441 65),Z4807,Z7667,(R u65 Z441 65)⟩,⟨Z1405,Z6026,Z1405,Z1405⟩,⟨(R u106 Z2380 106),(R Z6691 u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3328,Z7117,Z3328,Z3328⟩⟩,⟨⟨Z694,(R Z5001 u76 76),(R Z7752 u118 118),Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6248,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u56 Z2665 56),(R Z6798 u88 88),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3589,(R Z7386 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R Z7513 u88 88),(R u65 Z115 65)⟩,⟨Z987,(R Z5423 u90 90),Z987,Z987⟩,⟨(R u102 Z1972 102),(R Z6440 u116 116),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z3051 127),(R Z6918 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4440,(R Z7586 u118 118),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1292,(R (R Z5828 u48 48) u112 112),Z1292,Z1292⟩,⟨(R u106 Z2181 106),(R Z6591 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3227 u118 118),(R Z7027 u44 44),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z484 u42 42),Z4848,(R Z7687 u118 118),(R Z484 u42 42)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6071,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),Z6716,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7142 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),Z5072,(R Z7779 u116 116),(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),Z6292,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2806,(R Z6816 u118 118),Z2806,Z2806⟩,⟨Z3632,(R Z7405 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3880,(R (R Z7529 u88 88) u118 118),(R u36 Z159 36)⟩,⟨(R u86 Z1052 86),(R (R Z5499 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2013,(R Z6488 u118 118),Z2013,Z2013⟩,⟨Z3100,(R Z6947 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4720 u48 48) u112 112),(R Z7627 u116 116),(R u79 Z344 79)⟩,⟨Z1345,Z5960,Z1345,Z1345⟩,⟨Z2224,(R Z6624 u118 118),Z2224,Z2224⟩,⟨(R u127 Z3252 127),Z7073,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z567,(R Z4910 u76 76),Z7708,Z567⟩,⟨Z1495,Z6110,Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6735,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,(R Z7171 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z5136,(R (R Z7815 u116 116) u118 118),(R u79 Z751 79)⟩,⟨Z1783,(R Z6340 u116 116),Z1783,Z1783⟩,⟨(R u56 Z2878 56),(R Z6836 u116 116),(R u56 Z2878 56),(R u56 Z2878 56)⟩,⟨Z3670,(R Z7442 u118 118),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R Z7483 u116 116),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5210,(R (R (R Z7846 u44 44) u116 116) u118 118),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u36 Z1837 36),(R Z6378 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2961,Z6865,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),(R Z4116 u76 76),(R (R Z7550 u88 88) u118 118),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R Z5565 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2110 106),Z6534,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3153 127),Z6978,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z401,Z4767,(R Z7650 u118 118),Z401⟩,⟨Z1393,Z6004,Z1393,Z1393⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨(R u127 Z3297 127),(R Z7094 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4966 u76 76) u90 90),Z7734,(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),Z6156,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2609 49),(R Z6779 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3555,Z7349,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R Z7501 u88 88),(R u65 Z65 65)⟩,⟨Z960,(R (R Z5264 u48 48) u112 112),Z960,Z960⟩,⟨Z1923,(R Z6400 u88 88),Z1923,Z1923⟩,⟨(R u106 Z3003 106),(R Z6882 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z275,(R (R Z4353 u48 48) u112 112),(R (R Z7566 u88 88) u118 118),Z275⟩,⟨Z1260,(R (R Z5659 u48 48) u112 112),Z1260,Z1260⟩,⟨(R u106 Z2169 106),(R Z6561 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3197,(R Z7004 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),Z4812,Z7672,(R u65 Z450 65)⟩,⟨Z1409,Z6040,Z1409,Z1409⟩,⟨Z2384,Z6700,Z2384,Z2384⟩,⟨Z3375,Z7122,Z3375,Z3375⟩⟩,⟨⟨Z708,(R (R (R Z5032 u48 48) u76 76) u112 112),(R (R Z7760 u44 44) u116 116),Z708⟩,⟨Z1606,Z6260,Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z6802 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z7392 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R (R Z7517 u44 44) u88 88),(R u65 Z126 65)⟩,⟨Z995,Z5432,Z995,Z995⟩,⟨(R (R u102 Z1976 102) u118 118),Z6450,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z3062 127),(R Z6929 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4468,(R Z7592 u44 44),(R u15 Z308 15)⟩,⟨Z1300,(R (R Z5858 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u106 Z2185 106),(R Z6596 u118 118),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3234 63),(R Z7032 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4857,Z7691,(R (R Z506 u76 76) u90 90)⟩,⟨Z1468,(R Z6084 u44 44),Z1468,Z1468⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7153 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),Z5100,(R Z7787 u44 44),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6302,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),Z6820,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R Z7409 u88 88) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z173,Z3885,(R (R Z7534 u44 44) u88 88),Z173⟩,⟨(R u86 Z1059 86),Z5508,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2025,Z6495,Z2025,Z2025⟩,⟨Z3110,(R Z6951 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z356,(R Z4736 u76 76),(R Z7632 u118 118),Z356⟩,⟨Z1356,Z5972,Z1356,Z1356⟩,⟨Z2238,Z6639,Z2238,Z2238⟩,⟨(R u127 Z3256 127),Z7078,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4919 u76 76),(R Z7713 u44 44),(R Z587 u44 44)⟩,⟨Z1500,Z6118,Z1500,Z1500⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6740,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3501,(R Z7305 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5144 u48 48) u112 112),(R (R Z7825 u44 44) u118 118),(R u79 Z757 79)⟩,⟨Z1810,Z6346,Z1810,Z1810⟩,⟨(R u56 Z2885 56),Z6841,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3686,(R Z7451 u118 118),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R Z7465 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),Z5178,(R (R Z7830 u116 116) u118 118),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),(R Z6358 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2930 49),Z6847,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4000,(R Z7539 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),(R Z5520 u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u56 (R u36 Z2036 36) 56),Z6510,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨Z3120,(R (R Z6956 u88 88) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z372,(R (R (R Z4747 u48 48) u76 76) u112 112),Z7637,Z372⟩,⟨Z1370,Z5986,Z1370,Z1370⟩,⟨Z2295,(R Z6646 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3261 127),(R Z7083 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4926 u76 76),(R Z7720 u116 116),(R u15 Z621 15)⟩,⟨Z1507,Z6135,Z1507,Z1507⟩,⟨(R u49 Z2546 49),(R Z6745 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,(R Z7312 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3763,(R Z7489 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z935,(R Z5222 u90 90),(R (R Z7852 u116 116) u118 118),Z935⟩,⟨(R Z1892 u38 38),(R Z6387 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2980,(R Z6871 u116 116),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z238 65),Z4169,(R (R Z7555 u88 88) u118 118),(R u65 Z238 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u106 Z2119 106),Z6543,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3165 127),Z6985,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z406,(R (R Z4780 u48 48) u112 112),(R Z7657 u116 116),Z406⟩,⟨Z1398,(R Z6018 u116 116),Z1398,Z1398⟩,⟨Z2348,(R (R Z6679 u44 44) u116 116),Z2348,Z2348⟩,⟨Z3320,(R Z7102 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z682,(R (R Z4978 u76 76) u90 90),Z7740,Z682⟩,⟨Z1542,(R Z6163 u118 118),Z1542,Z1542⟩,⟨(R u113 Z2635 113),(R Z6790 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,(R Z7360 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3829,(R Z7506 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z967 u81 81),(R (R Z5303 u48 48) u112 112),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1957 102),Z6410,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3019 63),Z6894,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4376 u90 90),(R Z7575 u116 116),(R u86 Z285 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5728 u48 48) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u106 Z2174 106),Z6568,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3215,(R Z7014 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z465,(R (R (R Z4822 u48 48) u90 90) u112 112),(R (R Z7679 u44 44) u116 116),Z465⟩,⟨Z1414,Z6052,Z1414,Z1414⟩,⟨Z2401,(R Z6707 u116 116),Z2401,Z2401⟩,⟨Z3393,Z7128,Z3393,Z3393⟩⟩,⟨⟨Z719,(R Z5056 u76 76),Z7765,Z719⟩,⟨Z1631,Z6280,Z1631,Z1631⟩,⟨(R u113 Z2739 113),Z6808,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z7398 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R Z7522 u88 88),Z139⟩,⟨(R (R Z1021 u88 88) u116 116),Z5452,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2001,Z6472,Z2001,Z2001⟩,⟨Z3086,Z6938,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4636 u48 48) u112 112),(R Z7602 u116 116),(R u79 Z328 79)⟩,⟨(R Z1310 u18 18),Z5874,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2203,(R Z6612 u44 44),Z2203,Z2203⟩,⟨(R u63 Z3242 63),(R Z7054 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4897,Z7696,(R u15 Z531 15)⟩,⟨Z1479,(R Z6092 u116 116),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6727,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7163 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5111 u48 48) u90 90) u112 112),(R Z7792 u118 118),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6312,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),Z6829,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3658,Z7423,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z7474 u44 44),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),Z5185,(R (R Z7835 u44 44) u118 118),(R u79 Z787 79)⟩,⟨(R u36 Z1822 36),(R Z6364 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2946 113),(R Z6853 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4064 u76 76),(R (R Z7543 u88 88) u116 116),(R u1 Z195 1)⟩,⟨Z1130,(R Z5534 u90 90),Z1130,Z1130⟩,⟨(R u102 Z2060 102),(R Z6521 u116 116),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3124,Z6971,Z3124,Z3124⟩⟩,⟨⟨Z383,(R Z4754 u90 90),(R Z7641 u118 118),Z383⟩,⟨Z1381,Z5994,Z1381,Z1381⟩,⟨Z2304,(R Z6656 u44 44),Z2304,Z2304⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7087 u88 88),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4936 u76 76),(R (R Z7725 u44 44) u118 118),(R u79 Z646 79)⟩,⟨Z1516,Z6143,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6768,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3536,(R Z7316 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7494 u88 88),(R u1 Z39 1)⟩,⟨Z943,(R Z5234 u90 90),Z943,Z943⟩,⟨Z1897,(R (R Z6391 u88 88) u116 116),Z1897,Z1897⟩,⟨(R Z2989 u42 42),(R (R Z6875 u44 44) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z258,Z4188,(R (R (R Z7559 u44 44) u88 88) u118 118),Z258⟩,⟨(R u56 Z1202 56),Z5627,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2135,(R Z6551 u44 44),Z2135,Z2135⟩,⟨Z3182,(R Z6990 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),Z4800,(R Z7662 u44 44),(R u65 Z434 65)⟩,⟨Z1402,(R Z6022 u118 118),Z1402,Z1402⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6684 u44 44) u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3325,Z7114,Z3325,Z3325⟩⟩,⟨⟨Z690,(R Z4990 u76 76),(R Z7749 u44 44),Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6236,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u56 (R u36 Z2659 36) 56),(R Z6795 u88 88),(R u56 (R u36 Z2659 36) 56),(R u56 (R u36 Z2659 36) 56)⟩,⟨Z3575,(R Z7380 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3845,(R (R Z7510 u88 88) u118 118),(R u1 Z100 1)⟩,⟨Z977,(R Z5418 u90 90),Z977,Z977⟩,⟨(R u102 Z1965 102),(R Z6432 u44 44),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z3045 127),(R Z6899 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4419 u90 90),Z7581,(R u86 Z290 86)⟩,⟨(R Z1287 u81 81),(R (R Z5748 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2178 106),Z6587,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3224 u118 118),Z7023,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z481 u42 42),Z4836,Z7684,(R Z481 u42 42)⟩,⟨Z1438,Z6063,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6712 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R Z7135 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z723,Z5062,(R Z7771 u44 44),Z723⟩,⟨(R Z1653 u88 88),(R Z6286 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2750 u118 118),(R Z6813 u44 44),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3618,(R Z7402 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3875,(R (R Z7526 u44 44) u88 88),(R u36 Z150 36)⟩,⟨(R Z1046 u22 22),Z5462,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2007,(R Z6484 u116 116),Z2007,Z2007⟩,⟨(R Z3095 u44 44),(R Z6944 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4701,(R (R Z7624 u44 44) u116 116),(R u79 Z340 79)⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨Z2217,(R Z6619 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3249 127),(R Z7066 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4904 u76 76),Z7701,(R u79 Z556 79)⟩,⟨Z1491,Z6098,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6732,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,(R Z7167 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5123 u48 48) u112 112),(R Z7801 u118 118),(R u79 Z748 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6332 u44 44),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u56 Z2872 56),Z6833,(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3665,Z7430,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7479 u44 44),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5192,(R Z7841 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1830 36),(R Z6372 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2955 113),(R Z6861 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4092 u76 76),(R (R Z7547 u44 44) u88 88),(R u1 Z206 1)⟩,⟨Z1168,(R Z5541 u90 90),Z1168,Z1168⟩,⟨(R Z2105 u42 42),(R Z6528 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3140 63),Z6975,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z394,Z4763,(R Z7647 u44 44),Z394⟩,⟨Z1389,Z6000,Z1389,Z1389⟩,⟨Z2328,(R Z6664 u116 116),Z2328,Z2328⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7091 u88 88),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R Z7730 u116 116) u118 118),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),(R Z6151 u44 44),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2596 49),(R Z6776 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3546,Z7320,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R (R Z7498 u88 88) u116 116),(R u65 Z62 65)⟩,⟨Z951,Z5247,Z951,Z951⟩,⟨(R u102 Z1905 102),(R (R Z6396 u88 88) u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u106 Z2994 106),(R Z6879 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4240 u48 48) u112 112),(R Z7563 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1241,(R (R Z5648 u48 48) u112 112),Z1241,Z1241⟩,⟨(R u106 Z2166 106),(R Z6558 u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3194,(R Z6998 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),Z4808,(R Z7668 u44 44),(R u65 Z446 65)⟩,⟨Z1406,Z6028,Z1406,Z1406⟩,⟨(R u106 Z2381 106),(R Z6692 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3351,Z7118,Z3351,Z3351⟩⟩,⟨⟨Z702,(R (R (R Z5008 u48 48) u76 76) u112 112),Z7753,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6252,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u56 (R u36 Z2666 36) 56),(R Z6799 u88 88),(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,⟨Z3591,(R Z7388 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R Z7514 u88 88),(R u65 Z116 65)⟩,⟨Z988,(R Z5426 u90 90),Z988,Z988⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6442 u118 118),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z3056 127),Z6924,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,Z4448,Z7587,Z300⟩,⟨Z1294,(R (R Z5833 u48 48) u112 112),Z1294,Z1294⟩,⟨(R u106 Z2182 106),(R Z6592 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3228 u118 118),(R (R Z7028 u44 44) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R Z485 u42 42),Z4853,Z7688,(R Z485 u42 42)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6076,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6717 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,(R Z7143 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z731 15),(R Z5088 u90 90),(R Z7780 u118 118),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R Z6294 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6817,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3635,(R (R Z7406 u44 44) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,(R Z7530 u88 88),(R u36 Z160 36)⟩,⟨(R u86 Z1053 86),Z5502,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2015,Z6490,Z2015,Z2015⟩,⟨Z3101,(R Z6948 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z346 79),Z4732,(R Z7628 u118 118),(R u79 Z346 79)⟩,⟨Z1349,Z5967,Z1349,Z1349⟩,⟨Z2230,Z6631,Z2230,Z2230⟩,⟨(R u127 Z3253 127),Z7074,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,(R Z4913 u76 76),(R Z7709 u116 116),Z576⟩,⟨Z1496,(R Z6114 u88 88),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6737,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z7172 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z753 79),Z5137,(R Z7816 u116 116),(R u79 Z753 79)⟩,⟨Z1791,(R Z6342 u118 118),Z1791,Z1791⟩,⟨(R u56 Z2880 56),(R Z6837 u118 118),(R u56 Z2880 56),(R u56 Z2880 56)⟩,⟨Z3680,Z7444,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R Z7484 u118 118),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5214,(R (R Z7847 u44 44) u116 116),(R u86 (R u82 Z909 82) 86)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z6380 u88 88),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2965,(R Z6866 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),(R Z4120 u76 76),(R Z7551 u88 88),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R Z5572 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2112 106),Z6535,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3154 127),(R Z6979 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4770 u90 90),Z7651,(R Z402 u88 88)⟩,⟨Z1394,Z6008,Z1394,Z1394⟩,⟨Z2343,(R Z6675 u44 44),Z2343,Z2343⟩,⟨(R (R Z3316 u112 112) u120 120),Z7095,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z669,(R (R Z4967 u76 76) u90 90),(R Z7736 u44 44),Z669⟩,⟨(R u86 Z1535 86),(R Z6158 u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2610 49),Z6783,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3560,(R Z7350 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z7502 u88 88),(R u65 Z66 65)⟩,⟨Z961,Z5266,Z961,Z961⟩,⟨(R u102 Z1951 102),Z6402,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u106 Z3005 106),(R Z6883 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4355 u48 48) u112 112),Z7567,(R u86 Z276 86)⟩,⟨Z1273,(R (R Z5683 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u106 Z2170 106),(R Z6562 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3200,(R Z7006 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z452 65),(R Z4813 u90 90),Z7674,(R u65 Z452 65)⟩,⟨Z1410,Z6042,Z1410,Z1410⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6702 u116 116) u118 118),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3376,(R Z7123 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z709,(R (R (R Z5043 u48 48) u76 76) u112 112),(R (R Z7761 u44 44) u118 118),Z709⟩,⟨Z1617,Z6264,Z1617,Z1617⟩,⟨(R u49 Z2707 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,(R Z7393 u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R Z7518 u88 88),(R u65 Z127 65)⟩,⟨(R u82 Z998 82),(R (R Z5439 u48 48) u112 112),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1977,Z6452,Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z6930 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4500 u48 48) u112 112),Z7593,(R u15 Z309 15)⟩,⟨Z1301,(R (R Z5859 u48 48) u112 112),Z1301,Z1301⟩,⟨(R u106 Z2186 106),Z6600,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3235 63),Z7033,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,Z4858,(R Z7692 u44 44),Z512⟩,⟨Z1469,Z6087,Z1469,Z1469⟩,⟨(R u49 Z2515 49),Z6722,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3436,Z7154,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z737 15),Z5101,(R (R Z7788 u44 44) u116 116),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6304,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2846 127),Z6822,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R Z7410 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z179,Z3886,(R Z7535 u88 88),Z179⟩,⟨Z1069,(R Z5509 u90 90),Z1069,Z1069⟩,⟨Z2027,Z6496,Z2027,Z2027⟩,⟨Z3113,(R Z6952 u88 88),Z3113,Z3113⟩⟩,⟨⟨Z359,(R (R Z4737 u76 76) u90 90),Z7633,Z359⟩,⟨Z1362,(R Z5974 u88 88),Z1362,Z1362⟩,⟨Z2240,Z6640,Z2240,Z2240⟩,⟨(R u127 Z3257 127),(R Z7079 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4920 u76 76),Z7714,(R Z588 u44 44)⟩,⟨Z1501,Z6122,Z1501,Z1501⟩,⟨Z2541,Z6741,Z2541,Z2541⟩,⟨Z3505,(R Z7307 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z758,Z5147,(R Z7826 u44 44),Z758⟩,⟨Z1811,Z6348,Z1811,Z1811⟩,⟨Z2912,(R Z6843 u44 44),Z2912,Z2912⟩,⟨Z3688,Z7457,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7466 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z5179 u48 48) u112 112),(R Z7831 u116 116),(R u15 Z764 15)⟩,⟨Z1817,(R Z6360 u88 88),Z1817,Z1817⟩,⟨(R u49 Z2932 49),Z6849,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4036 u48 48) u112 112),(R Z7540 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5521 u90 90),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u36 Z2037 36),(R Z6516 u44 44),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3121 u116 116),(R (R Z6957 u88 88) u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z376,(R Z4749 u76 76),(R Z7638 u44 44),Z376⟩,⟨Z1371,Z5990,Z1371,Z1371⟩,⟨Z2300,(R Z6647 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R Z7084 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4932 u76 76),(R Z7721 u118 118),(R u15 Z622 15)⟩,⟨Z1510,Z6136,Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z6746 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,(R Z7313 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7490 u88 88),Z35⟩,⟨Z938,(R Z5223 u90 90),Z938,Z938⟩,⟨(R Z1893 u38 38),(R Z6388 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2986 u42 42),(R Z6872 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4173 u48 48) u112 112),(R Z7556 u88 88),(R u65 Z239 65)⟩,⟨(R u56 Z1192 56),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2121,Z6544,Z2121,Z2121⟩,⟨(R u127 Z3166 127),(R Z6987 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4782,(R Z7658 u118 118),(R u1 Z414 1)⟩,⟨Z1399,(R Z6019 u116 116),Z1399,Z1399⟩,⟨Z2358,(R (R Z6680 u44 44) u116 116),Z2358,Z2358⟩,⟨Z3321,(R Z7104 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z686,(R Z4980 u76 76),(R Z7745 u116 116),Z686⟩,⟨(R u86 Z1546 86),(R Z6164 u118 118),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2636 113),(R Z6791 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3569,(R Z7367 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7507 u44 44) u88 88),Z88⟩,⟨(R Z969 u81 81),(R (R Z5308 u48 48) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1959 102),Z6412,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3024 63),(R Z6896 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4389 u90 90),(R Z7576 u118 118),(R u86 Z287 86)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5739 u48 48) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u106 Z2175 106),Z6576,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3216,Z7018,Z3216,Z3216⟩⟩,⟨⟨Z471,(R Z4825 u90 90),(R (R Z7680 u44 44) u118 118),Z471⟩,⟨Z1425,Z6054,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6708 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,Z7130,Z3394,Z3394⟩⟩,⟨⟨Z720,Z5058,(R (R Z7766 u116 116) u118 118),Z720⟩,⟨Z1644,(R Z6282 u116 116),Z1644,Z1644⟩,⟨(R u113 Z2743 113),Z6809,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7399 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R Z7523 u88 88),Z141⟩,⟨Z1023,Z5453,Z1023,Z1023⟩,⟨Z2002,(R Z6474 u44 44),Z2002,Z2002⟩,⟨(R Z3092 u44 44),Z6940,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z4648,(R Z7615 u116 116),(R u79 Z331 79)⟩,⟨Z1311,(R Z5934 u44 44),Z1311,Z1311⟩,⟨Z2204,Z6615,Z2204,Z2204⟩,⟨(R u63 Z3244 63),Z7057,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4899 u48 48) u112 112),Z7697,(R u79 Z550 79)⟩,⟨Z1480,(R Z6094 u118 118),Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R Z6728 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R (R Z7164 u44 44) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),(R Z5114 u90 90),(R (R Z7794 u116 116) u118 118),(R u79 Z745 79)⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨(R Z2855 u120 120),Z6830,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3660,Z7426,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7475,(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z5186,(R Z7837 u116 116),(R u79 Z792 79)⟩,⟨(R u36 Z1824 36),(R Z6366 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2947 113),(R Z6854 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4068 u76 76) u90 90),(R (R Z7544 u88 88) u118 118),(R u1 Z199 1)⟩,⟨Z1142,(R Z5536 u90 90),Z1142,Z1142⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6522 u116 116),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z386,Z4755,Z7642,Z386⟩,⟨Z1382,Z5995,Z1382,Z1382⟩,⟨Z2313,Z6659,Z2313,Z2313⟩,⟨(R u63 Z3268 63),(R Z7088 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4952 u76 76) u90 90),(R Z7726 u44 44),(R u79 Z647 79)⟩,⟨Z1519,Z6144,Z1519,Z1519⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6769,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3538,(R (R Z7317 u88 88) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R Z7495 u88 88),(R u1 Z40 1)⟩,⟨Z948,Z5236,Z948,Z948⟩,⟨(R u102 Z1899 102),(R (R Z6392 u88 88) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2990 u42 42),(R (R Z6876 u44 44) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4199 u90 90),(R (R Z7560 u44 44) u88 88),(R Z268 u22 22)⟩,⟨(R Z1203 u22 22),(R (R Z5628 u48 48) u112 112),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u106 Z2163 106),(R Z6552 u44 44),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3183,Z6991,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z437 65),Z4801,(R Z7664 u116 116),(R u65 Z437 65)⟩,⟨Z1403,(R Z6023 u118 118),Z1403,Z1403⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R Z6688 u44 44),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3326,(R Z7115 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z691,(R Z4991 u76 76),Z7750,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2661 36),(R Z6796 u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3578,(R Z7381 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R Z7511 u88 88),(R u1 Z102 1)⟩,⟨Z979,(R Z5419 u90 90),Z979,Z979⟩,⟨(R u102 Z1968 102),Z6436,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3049 127),Z6900,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4420 u90 90),(R Z7583 u44 44),(R u102 Z291 102)⟩,⟨Z1289,(R (R Z5749 u48 48) u112 112),Z1289,Z1289⟩,⟨(R u106 Z2179 106),Z6588,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3225 u118 118),(R Z7024 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z482 u42 42),Z4838,(R (R Z7685 u116 116) u118 118),(R Z482 u42 42)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6064,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6713,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,Z7138,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5069 u48 48) u112 112),(R Z7777 u44 44),(R u15 Z727 15)⟩,⟨(R Z1654 u88 88),(R Z6287 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2764 56),Z6814,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3619,(R Z7403 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3878,(R Z7527 u88 88),(R u36 Z156 36)⟩,⟨(R Z1048 u22 22),Z5463,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2009,(R Z6486 u118 118),Z2009,Z2009⟩,⟨(R Z3096 u44 44),Z6945,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4708,(R (R Z7625 u44 44) u118 118),(R u79 Z341 79)⟩,⟨Z1343,Z5956,Z1343,Z1343⟩,⟨Z2218,(R Z6620 u116 116),Z2218,Z2218⟩,⟨(R u127 Z3250 127),(R Z7068 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4907 u76 76) u90 90),(R Z7702 u116 116),(R u79 Z557 79)⟩,⟨Z1493,Z6100,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6733,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7168 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z749 79),Z5127,(R (R Z7809 u44 44) u116 116),(R u79 Z749 79)⟩,⟨Z1765,Z6335,Z1765,Z1765⟩,⟨(R u56 Z2874 56),(R Z6834 u44 44),(R u56 Z2874 56),(R u56 Z2874 56)⟩,⟨Z3666,(R Z7431 u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R (R Z7480 u44 44) u116 116),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5208 u90 90),(R (R Z7843 u44 44) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1831 36),(R Z6375 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2956 113),Z6862,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4100 u76 76),(R Z7548 u88 88),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R Z5561 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2107 u42 42),Z6530,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3151 127),Z6976,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z397,(R (R Z4764 u48 48) u112 112),Z7648,Z397⟩,⟨Z1390,Z6002,Z1390,Z1390⟩,⟨Z2338,(R Z6667 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4964 u76 76),(R Z7731 u116 116),(R u79 Z658 79)⟩,⟨Z1529,(R Z6152 u44 44),Z1529,Z1529⟩,⟨(R u49 Z2597 49),(R Z6777 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,(R Z7329 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3814,(R (R Z7499 u88 88) u118 118),(R u65 Z63 65)⟩,⟨Z952,(R (R Z5254 u48 48) u112 112),Z952,Z952⟩,⟨(R u102 Z1906 102),(R Z6398 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u106 Z2997 106),Z6880,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4316 u90 90),(R (R (R Z7564 u88 88) u116 116) u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨Z1242,(R (R Z5649 u48 48) u112 112),Z1242,Z1242⟩,⟨(R u106 Z2167 106),(R Z6559 u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3195,(R Z6999 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4809 u48 48) u112 112),(R Z7670 u116 116),(R u65 Z447 65)⟩,⟨Z1407,Z6030,Z1407,Z1407⟩,⟨(R u102 Z2382 102),(R Z6695 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3359,Z7120,Z3359,Z3359⟩⟩,⟨⟨Z703,(R Z5010 u76 76),(R Z7756 u116 116),Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6255,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6800 u88 88),Z2700,Z2700⟩,⟨Z3593,(R (R Z7389 u44 44) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R Z7515 u88 88),(R u65 Z117 65)⟩,⟨Z989,(R (R (R Z5427 u48 48) u90 90) u112 112),Z989,Z989⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6444 u118 118),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z3057 127),Z6926,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4456 u48 48) u112 112),Z7588,(R u15 Z302 15)⟩,⟨Z1295,(R (R Z5834 u48 48) u112 112),Z1295,Z1295⟩,⟨(R u106 Z2183 106),(R Z6594 u118 118),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3229 u118 118),(R (R Z7029 u44 44) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u106 Z492 106),Z4854,Z7689,(R u106 Z492 106)⟩,⟨Z1447,Z6079,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6719,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,(R Z7147 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z732 15),Z5091,Z7781,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6296 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6818,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3637,(R Z7407 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3882,(R Z7532 u88 88),(R u36 Z161 36)⟩,⟨(R u86 Z1057 86),(R (R Z5504 u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,Z6492,Z2016,Z2016⟩,⟨Z3107,(R Z6949 u88 88),Z3107,Z3107⟩⟩,⟨⟨Z349,(R Z4733 u76 76),(R (R Z7630 u116 116) u118 118),Z349⟩,⟨Z1350,Z5968,Z1350,Z1350⟩,⟨Z2236,(R Z6635 u44 44),Z2236,Z2236⟩,⟨(R u127 Z3254 127),Z7076,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R Z4915 u76 76),(R Z7710 u118 118),Z579⟩,⟨Z1497,(R Z6115 u88 88),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6738,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7293 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z754 79),Z5140,(R Z7821 u118 118),(R u79 Z754 79)⟩,⟨Z1808,(R Z6343 u118 118),Z1808,Z1808⟩,⟨(R u56 Z2882 56),Z6838,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3683,Z7449,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,(R (R Z7486 u116 116) u118 118),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5218 u48 48) u112 112),(R (R Z7848 u44 44) u118 118),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z6382 u44 44) u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2969,(R Z6867 u118 118),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z232 65),Z4140,(R (R Z7552 u44 44) u88 88),(R u65 Z232 65)⟩,⟨Z1181,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1181,Z1181⟩,⟨(R u106 Z2113 106),Z6536,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3162 127),(R Z6980 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4771,Z7653,(R Z403 u88 88)⟩,⟨Z1395,(R Z6012 u44 44),Z1395,Z1395⟩,⟨Z2344,(R Z6676 u44 44),Z2344,Z2344⟩,⟨Z3317,Z7096,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z4968 u76 76) u90 90),Z7737,Z671⟩,⟨Z1536,(R Z6159 u116 116),Z1536,Z1536⟩,⟨(R u113 Z2632 113),Z6784,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,(R Z7351 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3826,(R Z7503 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z964 u81 81),Z5267,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1952 102),Z6404,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u106 Z3008 106),Z6885,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4356 u48 48) u112 112),Z7568,(R u86 Z281 86)⟩,⟨Z1274,(R (R Z5698 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u106 Z2171 106),(R Z6563 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3209,(R Z7007 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z455,(R Z4814 u90 90),(R Z7675 u116 116),Z455⟩,⟨Z1411,(R Z6046 u88 88),Z1411,Z1411⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6703 u116 116) u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3378,(R Z7125 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z715,(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z7762 u44 44),Z715⟩,⟨Z1627,Z6268,Z1627,Z1627⟩,⟨(R u49 Z2719 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3603,(R (R Z7395 u116 116) u118 118),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R (R Z7519 u88 88) u116 116),(R u65 Z128 65)⟩,⟨(R u82 Z999 82),Z5441,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1989,Z6456,Z1989,Z1989⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z315 15),Z4508,(R Z7594 u116 116),(R u15 Z315 15)⟩,⟨Z1304,(R (R Z5864 u48 48) u112 112),Z1304,Z1304⟩,⟨(R u106 Z2187 106),Z6603,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3237 63),(R (R Z7034 u116 116) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4879 u48 48) u112 112),Z7693,(R u15 Z518 15)⟩,⟨Z1470,Z6088,Z1470,Z1470⟩,⟨(R u49 Z2516 49),Z6723,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,(R Z7155 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),(R Z5102 u90 90),(R (R Z7789 u44 44) u118 118),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6306,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2847 127),Z6825,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,Z7411,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3922,(R (R Z7536 u88 88) u116 116),(R Z188 u76 76)⟩,⟨(R Z1075 u81 81),(R Z5510 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2028,Z6500,Z2028,Z2028⟩,⟨Z3116,(R Z6953 u88 88),Z3116,Z3116⟩⟩,⟨⟨Z365,(R Z4738 u76 76),Z7634,Z365⟩,⟨Z1364,Z5978,Z1364,Z1364⟩,⟨Z2241,(R Z6642 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R Z7080 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4922 u76 76),(R Z7715 u116 116),(R Z589 u44 44)⟩,⟨Z1503,Z6126,Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6742,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R Z7309 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),Z5167,(R Z7827 u116 116),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),(R Z6350 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2920 49),Z6844,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3697,(R Z7458 u116 116),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R Z7471 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z5182,(R Z7832 u118 118),(R u15 Z766 15)⟩,⟨(R u36 Z1819 36),(R Z6362 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2940 113),(R Z6851 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4049 u76 76),(R (R Z7541 u44 44) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R Z5528 u48 48) u90 90) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u56 Z2040 56),Z6519,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z3122 u116 116),(R Z6958 u88 88),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z378,(R Z4750 u76 76),Z7639,Z378⟩,⟨Z1375,Z5991,Z1375,Z1375⟩,⟨Z2301,(R Z6648 u118 118),Z2301,Z2301⟩,⟨Z3264,(R Z7085 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4933 u48 48) u76 76) u112 112),(R Z7723 u44 44),(R u15 Z634 15)⟩,⟨Z1512,Z6139,Z1512,Z1512⟩,⟨(R u49 Z2549 49),Z6747,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7314 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R Z7491 u88 88),(R u1 Z36 1)⟩,⟨Z940,(R Z5224 u90 90),Z940,Z940⟩,⟨(R Z1894 u38 38),(R (R Z6389 u88 88) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2987,Z6873,Z2987,Z2987⟩⟩,⟨⟨Z244,(R (R Z4176 u48 48) u112 112),(R (R Z7557 u44 44) u88 88),Z244⟩,⟨(R u56 Z1200 56),(R (R Z5604 u48 48) u112 112),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2122,Z6547,Z2122,Z2122⟩,⟨Z3175,Z6988,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),Z4783,Z7659,(R u1 Z415 1)⟩,⟨Z1400,(R Z6020 u116 116),Z1400,Z1400⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R Z6682 u44 44) u118 118),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3323,Z7107,Z3323,Z3323⟩⟩,⟨⟨Z688,(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z7746 u118 118),Z688⟩,⟨(R Z1549 u90 90),Z6166,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2645 u116 116),(R Z6793 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3572,(R Z7374 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R Z7508 u88 88),(R u1 Z91 1)⟩,⟨Z970,(R (R Z5309 u48 48) u112 112),Z970,Z970⟩,⟨(R u102 Z1961 102),Z6416,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z3025 63),Z6897,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4397 u90 90),Z7577,(R u102 Z288 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5743 u48 48) u112 112),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u106 Z2176 106),Z6580,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3219,(R Z7019 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z473,Z4827,(R Z7682 u116 116),Z473⟩,⟨Z1427,Z6056,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6710 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,(R Z7132 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z721,(R Z5059 u90 90),(R Z7767 u116 116),Z721⟩,⟨Z1645,(R Z6283 u116 116),Z1645,Z1645⟩,⟨(R u113 Z2744 113),Z6811,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,(R Z7400 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3873,(R Z7524 u88 88),(R u36 Z148 36)⟩,⟨Z1037,Z5458,Z1037,Z1037⟩,⟨Z2004,(R Z6476 u44 44),Z2004,Z2004⟩,⟨Z3093,(R Z6941 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4680 u48 48) u112 112),Z7617,(R u79 Z334 79)⟩,⟨(R Z1313 u18 18),(R Z5942 u116 116),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2212 u44 44),Z6616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7063 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4900 u48 48) u112 112),Z7698,(R u79 Z551 79)⟩,⟨Z1482,(R Z6095 u118 118),Z1482,Z1482⟩,⟨(R u113 Z2526 113),(R Z6729 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,(R (R Z7165 u44 44) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z746 79),Z5116,(R Z7795 u116 116),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6324,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u56 Z2866 56),Z6831,(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3661,Z7427,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z7476 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5188 u48 48) u112 112),(R Z7838 u118 118),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1825 36),(R Z6368 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2952 113),Z6855,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4072 u76 76),(R Z7545 u88 88),(R u1 Z200 1)⟩,⟨Z1153,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1153,Z1153⟩,⟨Z2083,(R Z6524 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z6973,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,Z4756,Z7643,Z390⟩,⟨Z1383,Z5996,Z1383,Z1383⟩,⟨Z2318,Z6660,Z2318,Z2318⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7089 u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4953 u76 76),(R Z7727 u116 116),(R u79 Z648 79)⟩,⟨(R Z1521 u22 22),Z6147,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2594,(R Z6774 u44 44),Z2594,Z2594⟩,⟨Z3542,(R (R Z7318 u88 88) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R (R Z7496 u44 44) u88 88),(R u1 Z42 1)⟩,⟨Z949,(R (R Z5243 u48 48) u112 112),Z949,Z949⟩,⟨(R u102 Z1900 102),(R (R Z6394 u88 88) u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2991 u42 42),(R Z6877 u44 44),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4200 u90 90),(R (R Z7561 u88 88) u116 116),(R Z269 u38 38)⟩,⟨Z1235,(R (R Z5639 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2164 106),Z6555,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3188,Z6992,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z440 65),Z4802,(R Z7665 u118 118),(R u65 Z440 65)⟩,⟨Z1404,(R Z6024 u118 118),Z1404,Z1404⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6690 u116 116),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3327,(R Z7116 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z692,(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z7751 u116 116),Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z6797 u88 88),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,⟨Z3579,(R Z7385 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R Z7512 u88 88),(R u1 Z104 1)⟩,⟨Z980,(R Z5420 u90 90),Z980,Z980⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6438 u116 116),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z3050 127),Z6917,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4424,(R Z7585 u116 116),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1291,(R (R Z5824 u48 48) u112 112),Z1291,Z1291⟩,⟨(R u106 Z2180 106),(R Z6590 u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3226,(R Z7025 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4845 u48 48) u112 112),(R Z7686 u116 116),(R Z483 u42 42)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6068,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6715,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7140 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),Z5071,Z7778,(R u15 Z728 15)⟩,⟨Z1655,(R Z6288 u118 118),Z1655,Z1655⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6815 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3620,(R Z7404 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3879,(R (R Z7528 u88 88) u116 116),Z158⟩,⟨(R u86 Z1051 86),(R (R Z5484 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2010,(R Z6487 u118 118),Z2010,Z2010⟩,⟨(R Z3097 u44 44),(R Z6946 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4716 u48 48) u112 112),(R Z7626 u44 44),(R u79 Z343 79)⟩,⟨Z1344,Z5959,Z1344,Z1344⟩,⟨Z2223,(R Z6623 u118 118),Z2223,Z2223⟩,⟨(R u127 Z3251 127),Z7069,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4908 u76 76),(R Z7703 u118 118),(R Z562 u76 76)⟩,⟨Z1494,Z6108,Z1494,Z1494⟩,⟨(R u113 Z2531 113),(R Z6734 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R (R Z7170 u116 116) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5134 u48 48) u112 112),(R (R Z7810 u44 44) u118 118),(R u79 Z750 79)⟩,⟨(R u36 Z1770 36),(R Z6338 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u56 Z2875 56),Z6835,(R u56 Z2875 56),(R u56 Z2875 56)⟩,⟨Z3668,(R Z7441 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R (R Z7481 u44 44) u118 118),(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5209,(R (R Z7844 u44 44) u118 118),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u36 Z1834 36),(R Z6376 u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2958 113),(R Z6864 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R (R Z7549 u88 88) u116 116),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5562 u48 48) u90 90) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2108 u42 42),Z6532,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3152 127),(R Z6977 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4766,(R Z7649 u116 116),(R Z400 u88 88)⟩,⟨Z1392,Z6003,Z1392,Z1392⟩,⟨Z2340,(R Z6668 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3294 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4965 u76 76),(R Z7732 u118 118),(R u79 Z659 79)⟩,⟨Z1530,Z6155,Z1530,Z1530⟩,⟨(R u49 Z2598 49),Z6778,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R Z7338 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3816,(R Z7500 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z953,Z5257,Z953,Z953⟩,⟨(R u102 Z1907 102),(R Z6399 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z3002,(R (R Z6881 u116 116) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4320,(R (R Z7565 u88 88) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1259,Z5652,Z1259,Z1259⟩,⟨(R u106 Z2168 106),(R Z6560 u116 116),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3196,Z7000,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),Z4811,(R Z7671 u118 118),(R u65 Z449 65)⟩,⟨Z1408,Z6031,Z1408,Z1408⟩,⟨(R u102 Z2383 102),(R Z6696 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3372,Z7121,Z3372,Z3372⟩⟩,⟨⟨Z704,(R Z5011 u76 76),(R Z7757 u118 118),Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6256,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3595,(R (R Z7390 u44 44) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R Z7516 u88 88),(R u65 Z118 65)⟩,⟨Z990,(R Z5430 u90 90),Z990,Z990⟩,⟨(R (R u102 Z1975 102) u118 118),Z6448,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z3061 127),(R Z6927 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4464,Z7590,(R u15 Z305 15)⟩,⟨Z1298,(R (R Z5853 u48 48) u112 112),Z1298,Z1298⟩,⟨(R u106 Z2184 106),(R Z6595 u118 118),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3233 63),(R Z7031 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4855 u48 48) u112 112),Z7690,(R u106 Z503 106)⟩,⟨Z1452,(R Z6083 u44 44),Z1452,Z1452⟩,⟨(R u49 Z2512 49),Z6720,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3433,(R Z7149 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5098 u48 48) u112 112),(R Z7782 u44 44),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6298,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2821 63),Z6819,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3639,(R (R Z7408 u88 88) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z162,Z3883,(R Z7533 u88 88),Z162⟩,⟨(R u86 Z1058 86),(R (R Z5505 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2024,Z6494,Z2024,Z2024⟩,⟨Z3109,(R Z6950 u88 88),Z3109,Z3109⟩⟩,⟨⟨Z353,(R Z4734 u76 76),(R Z7631 u116 116),Z353⟩,⟨Z1351,Z5970,Z1351,Z1351⟩,⟨Z2237,(R Z6636 u44 44),Z2237,Z2237⟩,⟨(R u127 Z3255 127),(R Z7077 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z586,(R (R (R Z4917 u48 48) u76 76) u112 112),Z7712,Z586⟩,⟨Z1499,(R Z6116 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6739,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7304 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z755 79),Z5142,(R (R Z7824 u44 44) u116 116),(R u79 Z755 79)⟩,⟨Z1809,(R Z6344 u118 118),Z1809,Z1809⟩,⟨(R u56 Z2884 56),Z6839,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3684,(R Z7450 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3747,(R Z7487 u116 116),(R u65 Z30 65)⟩,⟨Z917,Z5220,(R (R Z7849 u116 116) u118 118),Z917⟩,⟨(R (R u36 Z1844 36) u44 44),(R (R Z6384 u44 44) u88 88),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2972,Z6868,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z233 65),Z4144,(R Z7553 u88 88),(R u65 Z233 65)⟩,⟨(R u56 Z1189 56),(R Z5576 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 Z2115 106),Z6539,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3163 127),Z6982,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4772,(R Z7655 u44 44),(R Z404 u88 88)⟩,⟨Z1396,Z6015,Z1396,Z1396⟩,⟨Z2345,(R (R Z6677 u44 44) u116 116),Z2345,Z2345⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R Z7738 u116 116),Z676⟩,⟨(R u86 Z1540 86),(R Z6160 u116 116),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2633 113),(R Z6788 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3563,Z7353,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3827,(R Z7504 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z965 u81 81),(R (R Z5288 u48 48) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1954 102),Z6406,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z3013 u90 90),(R Z6887 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4364,(R Z7573 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1277,(R (R Z5704 u48 48) u112 112),Z1277,Z1277⟩,⟨(R u106 Z2172 106),(R Z6564 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3210,Z7008,Z3210,Z3210⟩⟩,⟨⟨Z459,(R Z4815 u90 90),(R Z7676 u118 118),Z459⟩,⟨Z1412,(R Z6047 u88 88),Z1412,Z1412⟩,⟨(R u106 Z2393 106),(R (R Z6704 u116 116) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3380,(R Z7126 u118 118),Z3380,Z3380⟩⟩,⟨⟨Z716,(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z7763 u116 116),Z716⟩,⟨Z1629,Z6272,Z1629,Z1629⟩,⟨Z2724,(R Z6805 u88 88),Z2724,Z2724⟩,⟨Z3604,(R Z7396 u116 116),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R (R Z7520 u88 88) u118 118),(R u65 Z129 65)⟩,⟨Z1004,Z5443,Z1004,Z1004⟩,⟨Z1990,Z6460,Z1990,Z1990⟩,⟨Z3073,(R Z6932 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z318 15),Z4512,(R Z7595 u118 118),(R u15 Z318 15)⟩,⟨Z1307,(R (R Z5865 u48 48) u112 112),Z1307,Z1307⟩,⟨(R u106 Z2188 106),Z6607,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3239 63),(R Z7035 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4890 u48 48) u112 112),(R Z7694 u116 116),(R u15 Z519 15)⟩,⟨Z1471,(R Z6090 u116 116),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6725,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3439,(R Z7156 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z742 79),(R Z5103 u90 90),(R Z7790 u44 44),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),(R Z6826 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,(R Z7418 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3991,(R (R Z7537 u88 88) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2029,Z6503,Z2029,Z2029⟩,⟨(R Z3118 u116 116),(R (R Z6954 u44 44) u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z366,(R Z4739 u76 76),Z7635,Z366⟩,⟨Z1366,Z5980,Z1366,Z1366⟩,⟨(R u106 Z2271 106),(R Z6643 u116 116),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3259 127),Z7081,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4923 u76 76) u90 90),(R Z7716 u118 118),(R Z590 u44 44)⟩,⟨Z1504,Z6131,Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R Z6743 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3512,(R Z7310 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5168 u48 48) u112 112),(R Z7828 u118 118),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),(R Z6352 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2921 49),(R Z6845 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3699,(R Z7459 u118 118),Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37805 ok37805)
