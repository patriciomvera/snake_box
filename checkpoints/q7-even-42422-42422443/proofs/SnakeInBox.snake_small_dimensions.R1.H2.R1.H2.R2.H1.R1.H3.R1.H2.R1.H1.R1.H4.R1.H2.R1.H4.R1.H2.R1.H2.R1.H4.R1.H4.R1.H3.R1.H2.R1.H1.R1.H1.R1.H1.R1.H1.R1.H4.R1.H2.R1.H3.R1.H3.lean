import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s29231 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 129755526299716) (lf 90117)) (node (lf 56627600613383) (lf 963883575726948368) (lf 56627600613383) (lf 56627600613383)) (node (lf 13490495625) (lf 963883577471844430) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 909804095509135372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109962438189188) (lf 3416479) (lf 109962438189188) (lf 109962438189188)) (node (lf 16040419495) (lf 119854284357656) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 9932890132) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130743) (lf 7674647256766074994708) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 13086851124) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 92366493548584) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 891820484734795844) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 936857579513495588) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730843) (lf 85765396856848) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107757) (lf 1008923970718318644) (lf 8389107757) (lf 8389107757)) (node (lf 123709890896033) (lf 801715503818375176) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522841) (lf 114361155321906) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3359063) (lf 129755928952906) (lf 1597587)) (node (lf 2751782921) (lf 136347495825424) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 1008923971792142422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 7305739392490930634764) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 10939170832) (lf 13624500363) (lf 13624500363)) (node (lf 925713) (lf 9297933718055750565916) (lf 925713) (lf 925713)) (node (lf 53331750363153) (lf 115455096930340) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018101) (lf 7674755343157132083220) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159251) (lf 981894683016511560) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 7896026213243641315372) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 13556768842) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 1062970465587003428) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 1008898681950502928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 900822185156345914) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 7453250292487068925960) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 9002893914660080746552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 1116987273641295896) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 9127583752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846332147) (lf 8707745985290935238668) (lf 16846332147) (lf 16846332147))) (node (node (lf 94567463469188) (lf 138549404860432) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864371) (lf 8043681221830785957916) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512453668770955282) (lf 882798991828877354) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 936842186350477348) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 113262784806990) (lf 3959660571) (lf 3959660571)) (node (lf 16644513960) (lf 927836088755142700) (lf 16644513960) (lf 16644513960)) (node (lf 68725987057693) (lf 14764728412) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 7674692304856976687146) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 100059182432272) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 8043744296414825070664) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023655) (lf 8117396129536604045320) (lf 2023655) (lf 2023655)) (node (lf 3359031) (lf 134152767569976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 1008916274136809496) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644899552838074382) (lf 14966423564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250566708) (lf 801722100888141844) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5435957261) (lf 900827139132686376) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 9298122869240100470812) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443400341) (lf 1062972119552196658) (lf 16443400341) (lf 16443400341)) (node (lf 139105067180253) (lf 12348489764) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025429) (lf 138549404860528) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486450858) (lf 927843783054671924) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232520860) (lf 9002641686692668473352) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178761) (lf 8707691962986127622194) (lf 3178761) (lf 3178761))) (node (node (lf 15033704604) (lf 102259682131984) (lf 15033704604) (lf 15033704604)) (node (lf 8486466154191170060422) (lf 1008923970718318668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16644636840) (lf 7674755336560062316552) (lf 16644636840) (lf 16644636840)) (node (lf 3547567) (lf 115461338054716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 9003074065242245660740) (lf 1106053)) (node (lf 11342766215) (lf 1117005965339246608) (lf 11342766215) (lf 11342766215)) (node (lf 50033081294923) (lf 981897975981359182) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 1062926485121433612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 15973302438) (lf 1135043453861691416) (lf 15973302438) (lf 15973302438)) (node (lf 62127843434569) (lf 1099000914557960212) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 7453313349478921994260) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029701) (lf 7516618787) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107986675685277862) (lf 981877085260431400) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553853078) (lf 945863680263340100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056887) (lf 13556596772) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 981870486713761808) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 123152819290164) (lf 103916399599773) (lf 103916399599773)) (node (lf 9445746397716005126304) (lf 891787497707962376) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440925) (lf 129754318340146) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 115462680232016) (lf 1409359877)) (node (lf 31338833158153) (lf 85767007469592) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921925) (lf 1008926170815397978) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 8117396131735627300876) (lf 1958119) (lf 1958119))) (node (node (lf 24740957921293) (lf 102265520603152) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 85767007666204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 120952655151140) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284664) (lf 8707800032884510294036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 1135017070347386952) (lf 14429905047) (lf 14429905047)) (node (lf 8120639541) (lf 837764096207568940) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1062972121162809418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 101166210285606) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 94561490010128) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1116994970222952506) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6789203534629336137736) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 7674755362948341383224) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 113254932578328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59929625468997) (lf 1004384090159480844) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880243) (lf 111060070252556) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 13086851096) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 963856087936237596) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1004418177033715754) (lf 14430134419) (lf 14430134419)) (node (lf 70926889558125) (lf 846774590507466788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361555) (lf 117660831318102) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 8265123224305089069100) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861148) (lf 16375513183) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050849) (lf 7674737340853250474026) (lf 17249050849) (lf 17249050849))) (node (node (lf 999887088542466190) (lf 113254932578320) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98530627489893313900199942) (lf 981894677446475848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 7305757404690416893960) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 7453367414664683094076) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3342709) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124849165) (lf 119852807847960) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 122605478903828) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980582645) (lf 891794094777729044) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 900827139401121836) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 1004418177973239864) (lf 16443285653) (lf 16443285653)) (node (lf 141304224719069) (lf 882808885621522468) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 94560952975376) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 1135009369000722484) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 6567707497755597504520) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 9002857882564526833714) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 981894675969933328) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 1008926169741606988) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 7748569334452799012872) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 108864805060676) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 9002947965552190685254) (lf 1597573)) (node (lf 12282290311) (lf 1117010363385823248) (lf 12282290311) (lf 12282290311)) (node (lf 99739700883462732043010058) (lf 9150593980134220103758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824868412175078228012) (lf 93467883945996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 368681) (lf 8043537106642709839900) (lf 368681) (lf 368681)) (node (lf 62127843434513) (lf 101161445556260) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515448) (lf 7674692292762348781588) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312403) (lf 1008913531129298998) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 1134999473396514856) (lf 1515577) (lf 1515577)) (node (lf 67626206978123) (lf 1062957271447494724) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 13959299108) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 774711497837576208) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916332482716) (lf 8265042165009354391606) (lf 103916332482716) (lf 103916332482716)) (node (lf 942181) (lf 990866690986508296) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 103366441533496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 134154378182736) (lf 2483134469)) (node (lf 12416524425) (lf 819747494782369816) (lf 12416524425) (lf 12416524425)) (node (lf 51132458688581) (lf 1117015860944175200) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242064) (lf 7453331359479384997900) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 81000834017446539126980612) (lf 113260637044752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133602945163411) (lf 8264961085922410414108) (lf 133602945163411) (lf 133602945163411)) (node (lf 15034097870) (lf 1004400584578973734) (lf 15034097870) (lf 15034097870)) (node (lf 8255135803) (lf 882796790993436708) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 123156241842252) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639529) (lf 8265042159511796252716) (lf 8120639529) (lf 8120639529)) (node (lf 53332555817037) (lf 14966980688) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058960071049438) (lf 9002893904764476096550) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 778263) (lf 94563100622864) (lf 778263) (lf 778263)) (node (lf 11953940561512800755778) (lf 927851479636213832) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693637) (lf 97865662087176) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 9002920936257845018680) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 136347495333912) (lf 3020251149) (lf 3020251149)) (node (lf 100344237589254090412032012) (lf 1004400582834143244) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224480056519836713138) (lf 8117504218126684389388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 10939662360) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1116978477548535836) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 1004406082942500914) (lf 133605361377491) (lf 133605361377491)) (node (lf 68726792364093) (lf 936846584397053988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 1117012567442522202) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 1116987273641852972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123709890977949) (lf 6567671468958578475016) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 129753781469226) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 7516618768) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 1117002666804641864) (lf 118211393167559) (lf 118211393167559)) (node (lf 16711999689) (lf 7453367386077380771848) (lf 16711999689) (lf 16711999689)) (node (lf 3506491) (lf 7674737350748855124028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884139) (lf 138546787221528) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717199) (lf 1004400583371014164) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147495) (lf 1062930883167944724) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 11437233557518980268054) (lf 900812289283096616) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 134154513055892) (lf 882808887433527356) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304224522429) (lf 1098981670956531748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280084) (lf 5100470288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 109958679560244) (lf 8389107771) (lf 8389107771)) (node (lf 1827031) (lf 7305577260705321746440) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 8707746006181656166450) (lf 3490065) (lf 3490065))) (node (node (lf 88253503491431971867082756) (lf 1135017065582231568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477224663142154248) (lf 123152819290188) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15906726059) (lf 129751499767816) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 8707773037675025088580) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 114362765934666) (lf 1597575)) (node (lf 2751782949) (lf 1135026961187029008) (lf 2751782949) (lf 2751782949)) (node (lf 129207314800843) (lf 8265123247394833252438) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906717868) (lf 97865930522636) (lf 15906717868) (lf 15906717868))) (node (node (lf 11476787339) (lf 107213658325008) (lf 11476787339) (lf 11476787339)) (node (lf 925741) (lf 7379472334386467536924) (lf 925741) (lf 925741)) (node (lf 62128917192781) (lf 122608834625572) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693423836756607032) (lf 107762072190996) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 3691192343) (lf 107214866579514) (lf 3691192343) (lf 3691192343)) (node (lf 3825655849) (lf 981879282806980652) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357895706) (lf 14966898758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 14093533220) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 92364077334544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 499769) (lf 1135007169977614390) (lf 499769) (lf 499769)) (node (lf 106994141370981130044981282) (lf 7674593206973476683784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 7674728341350577111096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 129757136912476) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 94561490010136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 1004384089891045384) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896947) (lf 7453367388276404027404) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293049483) (lf 123156241842192) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089973376418857106) (lf 9297996768450533867548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 63228026216531) (lf 1004418176765280294) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980598971) (lf 828755793682972708) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 963883580894396494) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416630952) (lf 1008900880974053420) (lf 12416630952) (lf 12416630952)) (node (lf 51133398229021) (lf 990907373118521426) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056893) (lf 7453313361573549899818) (lf 1056893) (lf 1056893))) (node (node (lf 1319055) (lf 1008900880973791248) (lf 1319055) (lf 1319055)) (node (lf 11953940561512599404548) (lf 109958679593032) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 8707800052675719594040) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 100063074762776) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523139655) (lf 1004413776973873164) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389300) (lf 134149814779916) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973581) (lf 1008895937198424092) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 8265069172313467502620) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482323) (lf 1004417078058942514) (lf 16443482323) (lf 16443482323)) (node (lf 114852675792886373586534460) (lf 882806686598234148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 1117015863829921888) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 100063074762804) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 7453115184498247565320) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 7305739413381651562546) (lf 3293443) (lf 3293443))) (node (node (lf 270353) (lf 100060658843664) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 1008919572671742028) (lf 127008023109831) (lf 127008023109831)) (node (lf 16644882632) (lf 9002893888271801679880) (lf 16644882632) (lf 16644882632)) (node (lf 3408193) (lf 8707773033276978577468) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 92368171745412) (lf 92368171745412)) (node (lf 129754989961386) (lf 113257214492696) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092566125265038) (lf 909808494965243924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986667575) (lf 6789203541226405904404) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 94565516730412) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 837761897184313384) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 936852082962071612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104127525053) (lf 13153894436) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186389) (lf 136347495104528) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074925) (lf 138546787221556) (lf 4094074925) (lf 4094074925)) (node (lf 12987084341976450695200) (lf 8707529810309797806088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 111062620389426) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414894044026257412) (lf 123151745384464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027399367) (lf 138546787516492) (lf 14027399367) (lf 14027399367)) (node (lf 16846250155) (lf 7674512144379207122956) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 8707800059272789360708) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 134153572876356) (lf 155653)) (node (lf 10847144904496058220550) (lf 981897974504865808) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399305) (lf 9150548944137946316878) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930661) (lf 936825693676011532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 16040419471) (lf 1117012562409111576) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 14966489108) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880279) (lf 97866467393556) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 113262784528436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 8265069178910537269288) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 909834883244310596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9335178535360133824700) (lf 13288128548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521223348365) (lf 900805692213133328) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107741) (lf 117655261069364) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942032) (lf 828737101985251336) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244315) (lf 9002947954557074407474) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 134153975529546) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 138546787516432) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 9150593984532266614870) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 7453313345080875483148) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 4496719888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155862324903952) (lf 819740897712701468) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 62127843385361) (lf 122609640030244) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303956283577) (lf 111060607123476) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1008916278633300040) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 8264961094718503436332) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 14966931530) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 1099008059235991588) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 92366493253648) (lf 270359) (lf 270359)) (node (lf 614467) (lf 900822187572265018) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 7674611221371986198536) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 7674737348549831868472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 100059182432280) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625501773) (lf 14966390792) (lf 59929625501773) (lf 59929625501773)) (node (lf 16443662547) (lf 9002893890470824935436) (lf 16443662547) (lf 16443662547))) (node (node (lf 94568470126730) (lf 138551552344080) (lf 94568470126730) (lf 94568470126730)) (node (lf 33538661834789) (lf 8265042150715703230492) (lf 33538661834789) (lf 33538661834789)) (node (lf 102158438020456222074355730) (lf 1004413778987139114) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846119099) (lf 11408850980) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 1008923975214694486) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 8043744281021662281772) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 14967079004) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056881) (lf 103365502009386) (lf 1056881) (lf 1056881))) (node (node (lf 1237135) (lf 102258474123280) (lf 1237135) (lf 1237135)) (node (lf 56630687899719) (lf 8265105225299742343240) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892551) (lf 8707691939896383438856) (lf 1892551) (lf 1892551)) (node (lf 3408183) (lf 8707854095871248138296) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 4094009357) (lf 109958679560216) (lf 4094009357) (lf 4094009357)) (node (lf 114912858300615) (lf 1062972117002059788) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028083) (lf 828743699055018004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957257) (lf 107213658619944) (lf 5435957257) (lf 5435957257)) (node (lf 93089501971846011145191444) (lf 8265123215508996046876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443482309) (lf 1099000916571226162) (lf 16443482309) (lf 16443482309)) (node (lf 139105067180221) (lf 990893079265738788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450842) (lf 981886979388424244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 666607514057605128) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 9002839868166017318962) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 109956263641104) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 117655261069388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 111059801817096) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 120958896275516) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7674755370644922777670) (lf 1138821)) (node (lf 15503532199) (lf 981902372551442448) (lf 15503532199) (lf 15503532199)) (node (lf 58829979639883) (lf 9150566958536455831630) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722466349) (lf 1098955282677268492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 15973302414) (lf 756690502795198492) (lf 15973302414) (lf 15973302414)) (node (lf 44535523123217) (lf 93464864047140) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577650871) (lf 7674674278363839266836) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 13087146036) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675685277846) (lf 1008898683024703528) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798001593970114710) (lf 13154115652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 990902974870536228) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 1008892084880637968) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 136347495825460) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564843680) (lf 909801896485879816) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490077) (lf 134152364916786) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 8707809073069113884752) (lf 2483101701)) (node (lf 3825541129) (lf 981870486713761816) (lf 3825541129) (lf 3825541129)) (node (lf 51132727140427) (lf 9150593986731289870426) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958095) (lf 8707691942095406694412) (lf 1958095) (lf 1958095))) (node (node (lf 42333143965709) (lf 109964249595920) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 1008892084880834588) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123159329751240) (lf 129757338239012) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389615731) (lf 9002947938064399990804) (lf 8389615731) (lf 8389615731))) (node (node (lf 963870385950048390) (lf 117658683621452) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339638497305) (lf 9297996777246626889772) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029609626) (lf 1099000918181838922) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 7674692302657953431590) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 819749693805658128) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1135009369000869946) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 7231925392399170682888) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 111063023042616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 117653515960344) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 76972189581324) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315731) (lf 8117477196528920117260) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 119859854393368) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 981870486714155036) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309248211) (lf 14966669354) (lf 16309248211) (lf 16309248211)) (node (lf 68727329366109) (lf 882803388063301668) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1008926174237950042) (lf 10537361547) (lf 10537361547)) (node (lf 11584825526706189451290) (lf 981879284283686956) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12839492372788972978204) (lf 16376389748) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17249018081) (lf 108863060230186) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830105) (lf 117653515960336) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 7453331357280361742344) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7674728343549600366652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723173) (lf 123151745384472) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858267791) (lf 747678908379611156) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110105330) (lf 909808493555646484) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3422724115) (lf 107213927055404) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155184259268) (lf 12348809272) (lf 134155184259268) (lf 134155184259268)) (node (lf 141304224719037) (lf 936852081955274788) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 3489857552) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124085) (lf 109956263641140) (lf 4094124085) (lf 4094124085)) (node (lf 778319) (lf 6789068426640514777096) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 7453367409167124955186) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 1008916274136809488) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 119854284357708) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 114358336749576) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 7674755369545411149892) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 115462009143366) (lf 1138823)) (node (lf 15503646887) (lf 1135024762163740688) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 9298167932724164952142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104127639725) (lf 8707628891700623392780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 3020234769) (lf 756690506821730332) (lf 3020234769) (lf 3020234769)) (node (lf 53331750395977) (lf 103360468844580) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872528070710259515448) (lf 103364025614356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312389) (lf 100066497790006) (lf 10537312389) (lf 10537312389)) (node (lf 3825655861) (lf 819749693805723692) (lf 3825655861) (lf 3825655861)) (node (lf 51133398212635) (lf 1099000917779185732) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007711) (lf 990906273405468708) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730837) (lf 92362466721808) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198956) (lf 900819988549009462) (lf 138551150198956) (lf 138551150198956)) (node (lf 876647) (lf 1062924286098178056) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 9002857885863061717048) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 8707854109065387671632) (lf 4630618117)) (node (lf 101166412513416) (lf 963862685005709336) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928551710789) (lf 1135030259722092640) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 7674692288364302270476) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136398098442) (lf 117658683621392) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837769598262853778) (lf 837755297698627612) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123159329751240) (lf 882796792805621798) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980599027) (lf 936839987327189028) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 123158389325900) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 900814490990870572) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 990906273606893648) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 108862791794726) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551960966120767406094) (lf 927836086473162768) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 11953832472922519257092) (lf 963880277192048712) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693605) (lf 8707664918298619166728) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 7748569360841078079544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 138546787024920) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114947084) (lf 1004406080392364044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 1171591) (lf 13087146008) (lf 1171591) (lf 1171591)) (node (lf 64325524332597) (lf 1134992876326453276) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605092909203) (lf 1004410480989077554) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658419772) (lf 11945787428) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 1135001672419770412) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 6789032397843495747592) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 134151828045866) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 136347495333904) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 1135017065582559304) (lf 127007486189767) (lf 127007486189767)) (node (lf 16711999657) (lf 7674728314962298044424) (lf 16711999657) (lf 16711999657)) (node (lf 3522875) (lf 108864268189756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014209028) (lf 3449251) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125901) (lf 963883575726948376) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 828743701672427540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 1098959680723779604) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695334) (lf 92366493351976) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1098999269451923604) (lf 1004411581171810364) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104664527069) (lf 891820483057057828) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280076) (lf 119852807421968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 119852807847988) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 7453151213295266594824) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 108863597101106) (lf 3178773) (lf 3178773))) (node (node (lf 88255274414894044227608610) (lf 113254932774928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455614661) (lf 1117015860944044108) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 134149546344456) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 9002920942854914785348) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 8117504252211544850506) (lf 1204363)) (node (lf 31338833174565) (lf 123152819290128) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 981902374027870294) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554371817644) (lf 8707664920497642422284) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13624270987) (lf 94568939094032) (lf 13624270987) (lf 13624270987)) (node (lf 335889) (lf 774704902915325980) (lf 335889) (lf 335889)) (node (lf 53331750395921) (lf 111057050353700) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130805) (lf 8707745989688981749780) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838675991) (lf 102265521045562) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 1008900880973856812) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 936859779543466058) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899614) (lf 14764703780) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 8117414157133615939732) (lf 927833887449874448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1441222253529727008) (lf 8265069186607118663734) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 134155183489116) (lf 9463472261)) (node (lf 12550774955) (lf 819749693805658136) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710733) (lf 882780300131205128) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332403) (lf 7674728317161321299980) (lf 8255332403) (lf 8255332403))) (node (node (lf 95118293049477) (lf 123158389325840) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538930286643) (lf 900805692481929244) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470512453668972421186) (lf 11140849702) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 846770192460890148) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 1269787) (lf 1269787)) (node (lf 16644513974) (lf 94565516804140) (lf 16644513974) (lf 16644513974)) (node (lf 68725718605853) (lf 1062964968028889170) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 7674674290458467172394) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 94565516541968) (lf 1826977) (lf 1826977)) (node (lf 13490495621) (lf 1117002666804346952) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 7453313342881852227592) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 9002947957855609290808) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 1116992771199516696) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1004417075508805644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936103172250681396) (lf 8707854071681992327180) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1140973577) (lf 89620667564060) (lf 1140973577) (lf 1140973577)) (node (lf 33538661720085) (lf 8043744272225569259548) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832787605) (lf 1004418177570586674) (lf 14832787605) (lf 14832787605)) (node (lf 139105067245805) (lf 891813885987192868) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 1117015865977405536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 1116992771199516724) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 7674476113383164837896) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 7453313365971596410930) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 100063074762768) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489772093634) (lf 113257214492748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16644882600) (lf 7453376393276635529224) (lf 16644882600) (lf 16644882600)) (node (lf 3440961) (lf 114361826410556) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 129753983303820) (lf 981902372551442456) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092016033906830) (lf 1004413777510744084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 6936777493816350752788) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 107213927350316) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 900812291967615016) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248573974) (lf 1004418178241675324) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513900345131228) (lf 990899676335603748) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 138546786795536) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074909) (lf 1008919572671742004) (lf 4094074909) (lf 4094074909)) (node (lf 106390194929471084095471648) (lf 9002677715489687502856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375385) (lf 8707773027779420438578) (lf 3375385) (lf 3375385))) (node (node (lf 1368103) (lf 7516815376) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1135043453861691468) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 765688905285795852) (lf 15772246187) (lf 15772246187)) (node (lf 3375433) (lf 9002947964452679057476) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 8707854102468317904964) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1008919572671741968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 9298122896727891165262) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722662989) (lf 9395535884) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 123152819290136) (lf 16040386703) (lf 16040386703)) (node (lf 44535523155985) (lf 990873288258060308) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 9002812830075578630164) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 119859854393396) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 927833889731887144) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 936856481008582724) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872510601273245884) (lf 1098987168514752548) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638229) (lf 85767007469584) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810925) (lf 1008926169741606964) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714698912) (lf 846751500763168776) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375389) (lf 115460666966066) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3473751) (lf 8707854105766852788298) (lf 1089541)) (node (lf 3825541157) (lf 1135043453861691408) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173196812426) (lf 9298167937122211463254) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1958123) (lf 7674674273965792755724) (lf 1958123) (lf 1958123))) (node (node (lf 1155085) (lf 13086654480) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 837755296490618908) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 778276) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114361) (lf 114359142055956) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159239) (lf 1008916280780783688) (lf 12282159239) (lf 12282159239)) (node (lf 3825639465) (lf 819749697698054188) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675210) (lf 990902975072010314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 97867675353126) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 1116985074618007568) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1008908577555447866) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 93467615510536) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 108863999754296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 109955995041816) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 990866691188293640) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662515) (lf 7674737324360576057356) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907278172292) (lf 13086654488) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538661834773) (lf 900805694897848348) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 936842187357421610) (lf 14698602707) (lf 14698602707)) (node (lf 2072701) (lf 1062942977795899428) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 8265105209906579554348) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861196) (lf 15838576735) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056865) (lf 7674728333653995716650) (lf 1056865) (lf 1056865))) (node (node (lf 1826967) (lf 109955995041808) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 963880278936961096) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892519) (lf 9002839845076273135624) (lf 1892519) (lf 1892519)) (node (lf 3424567) (lf 9003074058645175894072) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 113254932774936) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967755) (lf 1099000914021089292) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712114419) (lf 846758097832935444) (lf 16712114419) (lf 16712114419))) (node (node (lf 82209907356971112272592904) (lf 107213658914856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93091568025198314593337380) (lf 9298140883638609985564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832672917) (lf 846777891391242296) (lf 14832672917) (lf 14832672917)) (node (lf 139105067049149) (lf 1062950674377408548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129505521685) (lf 85763786211344) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486385306) (lf 1008908577555300404) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 794719) (lf 6124985639985762959368) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 7674692309255023198258) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 927851479636181008) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1117010363385823308) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 8117477194329896861704) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 129754989428796) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 111063962566726) (lf 1204357)) (node (lf 100616656707719) (lf 1008923970718318608) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081278475) (lf 9298140911126400680014) (lf 50033081278475) (lf 50033081278475)) (node (lf 68726792233005) (lf 6789167508031340363788) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 15973269646) (lf 7379454319987958022172) (lf 15973269646) (lf 15973269646)) (node (lf 62128917192783) (lf 122606955348004) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150697582724241866934) (lf 101165002326036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836929063844724740) (lf 138551552344116) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107986675685179542) (lf 9150593959243499175976) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 14966882372) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 1062960569982205988) (lf 1056863) (lf 1056863))) (node (node (lf 121508719763613) (lf 85769423388688) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021021) (lf 138546787516468) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 936823494652755976) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 7231970454783723536440) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 120960238452816) (lf 4630585349)) (node (lf 12416524455) (lf 1008892084880637976) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162635) (lf 9298167939321234718810) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211053) (lf 9002839847275296391180) (lf 7584211053) (lf 7584211053))) (node (node (lf 42334217707533) (lf 10939367440) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619585683) (lf 85769423585308) (lf 102816619585683) (lf 102816619585683)) (node (lf 123159329751240) (lf 134155384815652) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389615707) (lf 129752305074196) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 117660831105100) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 900814488574951468) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 945870277333106768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 103365233573926) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 837764092583575568) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 8265069188806141919290) (lf 1728707) (lf 1728707)) (node (lf 1089999768120737954) (lf 7453286321284087955464) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3162411) (lf 8117477220718175928376) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 3020251173) (lf 123151745187864) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 122604942032908) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 8707773006888699510796) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 123156241842200) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 1008892084881031196) (lf 64324987412501) (lf 64324987412501)) (node (lf 14698569875) (lf 990885382885965866) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366077) (lf 891810587452260388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1008926176385433690) (lf 12550643867) (lf 12550643867)) (node (lf 11585104750433446281258) (lf 1008900882047959084) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101305051) (lf 1062970465587028060) (lf 15101305051) (lf 15101305051)) (node (lf 141304157634784) (lf 114360618450986) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 2214830097) (lf 119852807651344) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 1008916275210747976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 7674692286165279014920) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 107764756545596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 7516815384) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 765693306889125908) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 936830091722522644) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 927848737165393964) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 774711502401011752) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960373522580) (lf 14966784056) (lf 120960373522580) (lf 120960373522580)) (node (lf 141304224653533) (lf 12616957988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 100059182202896) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 927851479636181044) (lf 4094124077) (lf 4094124077)) (node (lf 1843423) (lf 6936642379230459625480) (lf 1843423) (lf 1843423)) (node (lf 3326221) (lf 107764085456946) (lf 3326221) (lf 3326221))) (node (node (lf 1400995) (lf 109958679560208) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1117012562409111628) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 8117504215927661133832) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 111063828348996) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 129755660517446) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1008926169741606928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233316286277107722) (lf 1117005965339525198) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16913375466) (lf 7231925394598193938444) (lf 16913375466) (lf 16913375466))) (node (node (lf 11476770955) (lf 107213926793251) (lf 11476770955) (lf 11476770955)) (node (lf 7583670313) (lf 9297915703657241051164) (lf 7583670313) (lf 7583670313)) (node (lf 62127843418185) (lf 107758515421220) (lf 62127843418185) (lf 62127843418185)) (node (lf 1693419988264583224) (lf 9002857866071852417044) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85771907383428) (lf 107214598438966) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 94563100688428) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626072694859) (lf 1004418178912763974) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 1062963868517138468) (lf 974959) (lf 974959))) (node (node (lf 121508719730829) (lf 837761893560287248) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551150198940) (lf 1008906378532192310) (lf 138551150198940) (lf 138551150198940)) (node (lf 942183) (lf 1098953083654012936) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 7305793459875714990136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 9003002014245277368400) (lf 2483200005)) (node (lf 1400875) (lf 92366493253656) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 630578720997998600) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 103363488743436) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017453136196747268) (lf 119857706909712) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089973376620322978) (lf 8264979100320919928860) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15034097864) (lf 1004413778718703654) (lf 15034097864) (lf 15034097864)) (node (lf 16980599019) (lf 11140382756) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 10939662412) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 927836086473424940) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 14093639762) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 114360350015526) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 963864884028997648) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 981894675969966152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9002812823478508863496) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 114361557975096) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 900819985864507416) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114897932) (lf 891789698409218060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867061) (lf 120955675049996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 900827138327379996) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 7896134290838605381660) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929206034056095482002) (lf 1004411580500721714) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 1098976173398310948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 123156241973344) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 900819985864507444) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853149) (lf 6936606350433440595976) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 6936804531906789441586) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 138546787024912) (lf 270361) (lf 270361)) (node (lf 113812943986823) (lf 963883575726948428) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503794345) (lf 107761266884616) (lf 15503794345) (lf 15503794345)) (node (lf 3350935) (lf 7674755365147364638780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 981897974504865816) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 891794096455729172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 94565516541987) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 1134999473396023336) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134155184144532) (lf 909830485197799484) (lf 134155184144532) (lf 134155184144532)) (node (lf 139104664527037) (lf 909834881834975268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736230924) (lf 123151744958480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 123151745384500) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 8117459203021131530290) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 117653516156944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1135030259721961548) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 9003001974662858768392) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 114362363281476) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 8707800062571324244042) (lf 1335435)) (node (lf 22542605918217) (lf 1117015860944044048) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768011) (lf 9150566962934502342742) (lf 129207314768011) (lf 129207314768011)) (node (lf 16913375404) (lf 6936804511016068513804) (lf 16913375404) (lf 16913375404))) (node (node (lf 11476885643) (lf 107213926793232) (lf 11476885643) (lf 11476885643)) (node (lf 925737) (lf 8264916049926136627228) (lf 925737) (lf 925737)) (node (lf 62127843418129) (lf 122609103093796) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905775554745) (lf 108861583835156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659591) (lf 109964249628744) (lf 5838659591) (lf 5838659591)) (node (lf 8120639543) (lf 94565516607532) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 945866978798223434) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 15838576676) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 963862685005709328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 8117315064743311228936) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 8117450199120411656248) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 1008900880973791256) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 909801897895477256) (lf 51132727140421) (lf 51132727140421)) (node (lf 7718199347) (lf 107761535320076) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 10939662352) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 7600959364060951412764) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470404365078690807826) (lf 14966636582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 882798990016725028) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 1008919579315667022) (lf 1946378259) (lf 1946378259)) (node (lf 136351858475176) (lf 1135001672419475500) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057741) (lf 1062972121699680338) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034785) (lf 101166478721066) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 1116987273641295888) (lf 1269911) (lf 1269911)) (node (lf 109964384813188) (lf 8265069196502723313736) (lf 109964384813188) (lf 109964384813188)) (node (lf 6912794663) (lf 7674674271766769500168) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 120958627840056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 4094009381) (lf 102259682131992) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465358) (lf 1004418175020449804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 9003074034455920082956) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140957193) (lf 107212853608476) (lf 1140957193) (lf 1140957193)) (node (lf 64325524299813) (lf 8265105201110486532124) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443400389) (lf 11946156082) (lf 16443400389) (lf 16443400389)) (node (lf 139105067245789) (lf 909828284765110308) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 900822184887795764) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 76974940848136) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326211) (lf 7674674294856513683506) (lf 3326211) (lf 3326211))) (node (node (lf 794657) (lf 1116992771199516688) (lf 794657) (lf 794657)) (node (lf 7896134315035445444742) (lf 1135020364117164108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15436677288) (lf 108860778528776) (lf 15436677288) (lf 15436677288)) (node (lf 3506497) (lf 8117504244514963456060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812293645844612) (lf 3375485) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129754989961356) (lf 1008923970718318616) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712209) (lf 936830092729516052) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7231925398996240449556) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 107214597963828) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 927833887450169384) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 14966816828) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 1062957271447273508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 756690501989793808) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 113257214492724) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976450596896) (lf 747672307484622856) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3424537) (lf 9002920932959310135346) (lf 3424537) (lf 3424537))) (node (node (lf 30239321546759) (lf 136347495530512) (lf 30239321546759) (lf 30239321546759)) (node (lf 14027399365) (lf 8043744299713359953998) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 828739301008506892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424585) (lf 115461874925636) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 9003002007648207601732) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 113257214492688) (lf 12282306727) (lf 12282306727)) (node (lf 1663051) (lf 8265123242996786741326) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 990868890009763852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 11409866894) (lf 136347495825432) (lf 11409866894) (lf 11409866894)) (node (lf 53331750412361) (lf 1062930883168428052) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 6936804515414115024916) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 123158389325876) (lf 29139004497941) (lf 29139004497941)) (node (lf 828762948696850582) (lf 963862686750916648) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1108007568553951382) (lf 1004417079266902084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 936859778536783908) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 963856087935844368) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810909) (lf 119854284357684) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 882780298319003656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 120958225186866) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3539287) (lf 9003074068540780544074) (lf 872488965)) (node (lf 2751766537) (lf 756690501989793816) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478159274122) (lf 1117010363386036310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 101164465455116) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932939) (lf 100066497314832) (lf 42333143932939) (lf 42333143932939)) (node (lf 32439284441139) (lf 900805692213329948) (lf 32439284441139) (lf 32439284441139)) (node (lf 101553901283135817486237712) (lf 1826852) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018041) (lf 8117504222524730900500) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642887) (lf 109964249923656) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 9150404810258172526636) (lf 3825639449) (lf 3825639449)) (node (lf 8191345281055680184474) (lf 1062960569982378058) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 7674674288259443916838) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1134999473395925008) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 102262098198586) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8707628889501600137224) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 9002902921859335503928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15772115115) (lf 5100699672) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162573) (lf 666609717040283660) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 7674755338759085572108) (lf 16577880275) (lf 16577880275))) (node (node (lf 94568470126724) (lf 10939367448) (lf 94568470126724) (lf 94568470126724)) (node (lf 64325524299827) (lf 927827290380402716) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309215443) (lf 945849386612178986) (lf 16309215443) (lf 16309215443)) (node (lf 68727732019261) (lf 828760191729549348) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85232590957988797898440714) (lf 117658683834454) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 963864885774172204) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839366271999406604316) (lf 15839518828) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17249050873) (lf 107763548586026) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826959) (lf 5100699664) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 8265123239698251857992) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 7231970428395444469768) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 7305793462074738245692) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 117653516156952) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 81370236092436) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549875) (lf 882786895388770324) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 900814494413422636) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1008892085954936860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482261) (lf 882806688410271800) (lf 16443482261) (lf 16443482261)) (node (lf 141304224719085) (lf 1098979471933243428) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 92361661284368) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126002723126591642) (lf 102262098051124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778331) (lf 6272559592575707807752) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 103366038880306) (lf 3195149) (lf 3195149))) (node (node (lf 352291) (lf 963880277192015888) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 1135024762163740748) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 8707773004689676255240) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 134153036005436) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 114362497499206) (lf 1335429)) (node (lf 127005875314855) (lf 117655261069328) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918146) (lf 1008919573745631310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016382146554406048989228) (lf 7674611223571009454092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 130853293572238) (lf 7895963154052764991516) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412305) (lf 122607492284452) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 8707691946493453205524) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 900827140072210486) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 1116985074618597416) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398278219) (lf 990899676537126980) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 1098989367538040868) (lf 1007735) (lf 1007735))) (node (node (lf 103914386137229) (lf 1134992876326060048) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 900819986133090358) (lf 139100905906333) (lf 139100905906333)) (node (lf 876645) (lf 9127100424) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 7674692312553558081592) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 129756331606096) (lf 1409392645)) (node (lf 11342766217) (lf 92362466721816) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921869) (lf 1117012562409291866) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194641) (lf 7231970430594467725324) (lf 7584194641) (lf 7584194641))) (node (node (lf 42334217805837) (lf 13086851088) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213631667) (lf 1134992876326256668) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027440328) (lf 1004396186532397094) (lf 14027440328) (lf 14027440328)) (node (lf 8389615675) (lf 134150351650836) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 119859854393420) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825541145) (lf 7600959372857044434988) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 13959422032) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 107763280150566) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 900814488306286608) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 7674647250169005228040) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 8707773031077955321912) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 4094009387) (lf 7516618776) (lf 4094009387) (lf 4094009387)) (node (lf 59929625468941) (lf 1004396184787566604) (lf 59929625468941) (lf 59929625468941)) (node (lf 16309182643) (lf 114358605185036) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171595) (lf 123158389325848) (lf 1171595) (lf 1171595)) (node (lf 33538930286629) (lf 85769423781916) (lf 33538930286629) (lf 33538930286629)) (node (lf 16309182611) (lf 1062972119015325738) (lf 16309182611) (lf 16309182611)) (node (lf 68727329235005) (lf 909824986230177828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 119857707090010) (lf 14698127515) (lf 14698127515)) (node (lf 11585104750433446281242) (lf 9298167914032467279916) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103322218715) (lf 630578717038575624) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 8707800044979138199594) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 123151745187856) (lf 270365) (lf 270365)) (node (lf 98531217821735768159698950) (lf 9298167929425630068808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 103363220307976) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 8707746011679214305340) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460059277) (lf 136347495530520) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 801722103908155412) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 9932406804) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 981891932693938220) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 819747494782468136) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184259220) (lf 1062950674377728056) (lf 134155184259220) (lf 134155184259220)) (node (lf 141304224653501) (lf 1062952873400696868) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 109955994812432) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 1008916274136809524) (lf 4094124061) (lf 4094124061)) (node (lf 1827035) (lf 7231790284410349322248) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 8117450195821876772914) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 1117002666804314128) (lf 1466531) (lf 1466531)) (node (lf 12101424440460528091144) (lf 1135026961187029068) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726091) (lf 8707800026287440527368) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 8117477227315245695044) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 134153707094086) (lf 1335431)) (node (lf 1384489) (lf 119854284357648) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 1135020364117442638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817644) (lf 7674647252368028483596) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13624254603) (lf 89620666875920) (lf 13624254603) (lf 13624254603)) (node (lf 368657) (lf 774704901304713244) (lf 368657) (lf 368657)) (node (lf 44535388905489) (lf 122608700391460) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693423836756623416) (lf 7674728321559367811092) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 927836086473228332) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 13288333382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 1098992666072973348) (lf 974943) (lf 974943))) (node (node (lf 6936696433977169445004) (lf 900812289282998288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551150084252) (lf 100063074943030) (lf 138551150084252) (lf 138551150084252)) (node (lf 942187) (lf 7231871349203642138632) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 7453367412465659838520) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 9003074071839315427408) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 1116985074618007576) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59929625469003) (lf 666607518017028104) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 8707709956493916209164) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136398098436) (lf 119859854393360) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1089971177395601554) (lf 837755300114546716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728595) (lf 945847187588923430) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 990883183660941348) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 138551552344140) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136901614297257) (lf 981879282807177260) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605901) (lf 14966997074) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067553) (lf 7231952432688632627242) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 981879282806915088) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 1008916274136842312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 6936804508817045258248) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 8117504242315940200504) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 100060658843672) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1004411577950584844) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 129751768203276) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1695887) (lf 107212853313564) (lf 1695887) (lf 1695887)) (node (lf 64325255864357) (lf 8043708243428550230044) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832787653) (lf 1004413779524010034) (lf 14832787653) (lf 14832787653)) (node (lf 114852675792889672121417788) (lf 846777889042399268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 123158389456992) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 100060658843700) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 7231754255613330292744) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 7231952437086679138354) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 900819985864507408) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 981897974504865868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16711753897) (lf 8117450172732132589576) (lf 16711753897) (lf 16711753897)) (node (lf 3375425) (lf 111063291478076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 103365704237196) (lf 1008919572671741976) (lf 103365704237196) (lf 103365704237196)) (node (lf 8781650092566125297806) (lf 1004411578487455764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798647) (lf 91269397528596) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 94568939651116) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 819747498674798632) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1761367) (lf 1004413780195098684) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 936856480001851428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 7516389392) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 7516815412) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 8117233999950018412552) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293461) (lf 9002902918560800620594) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414891845003001860) (lf 119852807847952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 136347495825484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 9003074032256896827400) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 8117504248913009967172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597579) (lf 3342675) (lf 120959835799626) (lf 1597579)) (node (lf 3825541159) (lf 1135030259721961488) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 9298140915524447191126) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 7231952416195958210572) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3489947664) (lf 13624369291) (lf 13624369291)) (node (lf 7583637521) (lf 774704905331245084) (lf 7583637521) (lf 7583637521)) (node (lf 62128917192777) (lf 114355585286180) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130745) (lf 9002902902068126203924) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 927851487487967304) (lf 5838921751) (lf 5838921751)) (node (lf 31339772715033) (lf 1135001672419278892) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733373595) (lf 1004418179181199434) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 16375513124) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 981877083783626768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 8265123229802647207990) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9002758780282980319240) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 8707746009480191049784) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 94565516541976) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 945830694914506760) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 8117450174931155845132) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771370446980) (lf 13087146000) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638579221) (lf 7896107269240841109532) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512451469747699730) (lf 1004400584847409194) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 909820588183601188) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 113260637323342) (lf 1946378251) (lf 1946378251)) (node (lf 136351858475176) (lf 8265069181109560524844) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555702301) (lf 1099000918718709842) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056889) (lf 8117396148228301717546) (lf 1056889) (lf 1056889))) (node (node (lf 1269903) (lf 1135001672419213328) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 927851481917931592) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 101164197019656) (lf 1958119) (lf 1958119)) (node (lf 3424565) (lf 129754720993336) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 109956263641112) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929432590) (lf 9396019212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798452) (lf 747678904554389524) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361882121) (lf 107213658423336) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299797) (lf 963856089681149980) (lf 64325524299797) (lf 64325524299797)) (node (lf 14161584277) (lf 14966734898) (lf 14161584277) (lf 14161584277)) (node (lf 139105067245757) (lf 936849882931986468) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944730714125) (lf 136352529055856) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 102259682132020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980353181) (lf 8117197971152999383048) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 101167015591986) (lf 3350935) (lf 3350935))) (node (node (lf 15100813469) (lf 900822184887795728) (lf 15100813469) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 981902372551442508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136354878521512) (lf 8707754990291166740488) (lf 136354878521512) (lf 136354878521512)) (node (lf 3522881) (lf 9002947960054632546364) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109962438189190) (lf 3391869) (lf 109962438189190) (lf 109962438189190)) (node (lf 11476983951) (lf 1008926169741606936) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 945837291984273428) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130775) (lf 7305712375291212873748) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 109964249595956) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1008898681950797864) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 990895278490615868) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 1098986069003108388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 774704900767711248) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 981902372551442484) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 765686706262540296) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490073) (lf 7748569357542543196210) (lf 3490073) (lf 3490073))) (node (node (lf 56628540153895) (lf 138546787221520) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 8265105228598277226574) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 882782497342259212) (lf 1941613) (lf 1941613)) (node (lf 3162443) (lf 120959433146436) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p29231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc23944798ae611e210ac1eb042909260f68248856707bc15942b783de0ada26ac3ad09a90f861d483e08a1715c428545098ae21422283c5710a0d0ad60f782b4857307bc15c43e387520f8a1efc3a907bd0f6e1d483da87bb0ea41ee44238756108a212c3ab0849140e2b885028a0b15c428245878ada161a296c56f0a5914a62b785288a4f15bc293452b8ade14aa2c2c56d0b09160e2b685828b1315b42c451478752451a88ec1ed2239421e2b89086834307bc0d0516580862012838c1eb20e1458e0999161908a1df6439877ca2bf08542e4828a8f231e440d9515d8a5e13aa8adc037076d45662ed91578b3a19aa3e2c8730f89455611d835ea2a719741db91518fd6219a8a7c0eb226545363bb8866a297055c83951498e620a140e4514780c6173c1f1514581a6033c01143b7873e0eda8a1c5650e8a15e28a0c5590b0d438624c90e0a27f074442681710f1b1f843c6457d8aca15f289ec5c50bbd44ee422887190e621c289cc5c50bb544de02b803d00f144d638f87250df544ce1cf8037021a440c1db5131875a0e9c278512f829602e40cb512d8ae21a1c1eb8508a2570eac2fd85aca253015c03c47b58faa1ed2893c011003201e2892c01500f1448e02b82148b9b17342e48730a24308ec1b042a983d20aa25d4cad106de2ea288fc6b906c944762fd80a10491446e2ae84b4a2331ccc32a86d4a22f0a2455dc6290c4a16b21d9c39f076508e60f38087047102a64f18abb01522cb288ad115222e38fc2198e5aa22f445488b84311c81445e21b91159c9a392c2248e38a2271114220842f1fdd2d6e07080e31aa5294652d8a5106360ccc5ad4a5194b6294418e8a42a2232fac5fc853317e1443e21c8435200944360199108a217079c0478238a21316c41dc47eb907e1faa883c0ed006a0b8484487ad02191dde41f8776903716dc0f1881b102a216c43c879f10c607dc882c3350cb9440e3f687798faa1de282ec5cf20b944062e290dca1ff1ce41cd470581721c1402d80228ea316cc2f381e7010e1d4485050fd8fe21e6287dd0dd0e8e1cc287cc3a90ae615c41f150f78d3e1a9c3984b4f847a08fc21247b990f21ee2304cb4f0c12182c5fa4b4f9672181c5a750f5a1ea16dc2d99008a1eb3bf42d78efe9d63089c1108eb0a1e716b43318614a1e3040426a50ef8ec61f92876c02d076943ae1d4805d01ae0f8a874cff5089240b2873cff5089a393a872c0970841438e0a7814b08414386252848d13e5437e421878791021e1a86ec6b50d6616b2063c535166d030e061800b018d436e04b8422a0bb07ac82e50d1a1b63fe48688feaa1b7436c21a84331ca5436e80e844d1c8d43662fb8423083e007435d85aca1af374c6f784331bc1435635285daa1a7050c28c50d1887610cc71d44778ae6035c23b50cf812e1092866c6bb099614a2865d0cb1ff2112c72950cb8892113c71d50c99ca240cc2268ff6a18f17bc30c50c58fba21264258848a18701048358022a1831ac40a2834ea17f15b42ad8586a17b01141de50bb8cd21bfa0d0c64f02020ada0cfc19f036a068285cc2cd01d6043a1e6c5bd00a20f3285bc21d216b07d4859c0710f361d8e43d8762a163010408a50af81ea42b602090ab831e04523bdc821111a1dea854c6cb089e1842853c027088e037c05850a58df21872851c08f046d42860f1803104da07e284fc1e305ba09540fc509d8bce096c307509b817a05dc0c181c8a1330ed430890978fce215e4358856a12b062405e50938d9a197a848c68b02520c2a3ffc7ff10f21f8a847c0dd1b7d4236009800b00f5422e076810ea11316dc17081f8a10f1a2c0948506a10b043c3d6c79f0eeb216c3ba47518f321d443d68236a1071ffc43c8764a1031a6c3508730a0ff010c1de507d823619cc83dc1370d2e41e63bf884b10e941de0dc81b7051a1cac1865075823219d417b86970f82223443650738d6e14a2040c095017901fe040800900fd162e2b6858aa0db0eac83650718b8a08b417e805f042941be8358114a0db17ec0508422a0d703cc07881c888ef18ac23b503f8ae618ac23d470582ee060c05c81c901e240fa381c7030e3a1c1281fc1eb017e008c0bb8183207d41560f790548f5715cc23b475f8ebe1eaa834c7a90fef20fc3fb506790f21ffa3f7c7510fdd202643088088fe321e43d647578eae206a3a9c7530fe141963ad87b28f4f21ec3d34805874e0ff41de475b8eb620123d7c7a710f61eba3d2c8790f491ec643587b08edf21843b750638246049c0115061824a0484011505f8d6e053c294505d80c6085282dc0f5056d416611e828a94b70ca4189832714b5384e130825f049a384a82bcf1d04ce381282ac0f50c8a0ada829c1b7037a0672828d0511f3a10d47d650518872112c7cb4fc9889a3f22825c1b9037e06720fac1e303e93d8e7b190512095410e821905305760b3c76850539eca0af47755051a0a23bc415e8f689ec73d8c16982bb059e3b52828c2c105ae3b22826c50f125d412e8258f639ec60b1c16e8ec69ec73b9c1618f62a0973b5c7aa82cb1f2541168259045209a413e5db84a513c5413624f848917b1412e8258bf113f612845dc504ba08e41265e6849b13d9411e249849708fe2812822c4950932120c5de50439eba3b7c1618f8ea0831c8c02d903f80be072281ec1dd0735) (ReplayFast.packedGroup 6 0x312917c1d5245d48c60ef855b0b0948be1be8739064e0e6a916c14d06c9470603591c0a2a318ac06b84788caf454432b51fd823e47f2915c18520d548a69038f62a44f1f343ec51bf871a46fa912c4810936124c4f24a1da44a2874510849913f94896912849b094a2fda912cc31093a2fca8f6d1ed02e547160a691c490e718ac88380d7051a21cc104820b07c211ea3c4c11f0cf206cc3e382f48f07034c108828c81b7131428340d98282073406d816f01b203743c1877d025d036e3c487850efa1d7406d812ea427484c0a982b2a44712bc8ffc62b23fd4886143921f83860c3a90ec06b026d484e0d092130569486e2fc8248a433041c0e58170a42f1ab436b5215a3da05c2909c64d0a51484601e807aa41f0484183520d829204440cc520b854e4302904c2a7069d1c6e08f871aa40f03d415952058252142286cc57921b21b5238dc5690cf20a9c17a87c90e3543b639b90eca40745141465201875a0eac29351ff81ae0a328fec67905e947ee23b911d220d47e600a8114a3ef1e2c0b851f58e3a1c8429591f3837e1eaa8f8c71f0e4247928f7c78d02e547b63c587d0a3d7010405e51e983f608d414451e7837e14aa8f1c20705120a1c39591e2a3cb081c14691e383860c328f0c4c5210d477e11d910781ae441a8eec0b10eda1fb28edc03d21a6008a8ecd0d300f1475e86c8578a3ab1e1c0b9482b9056210a8e9c78b0fb947468c883b6a39f06e42c551cd8e4e274a8e5c8410af94726324868ca38f217c31851698e9245a28e2c23b223d46760a0919ca38705240a58022a33b0ddc8ce51c1823204da8dfc14d223d46f60a48111033546ee38f87250e0146e63418730a36f192439851b58e420a328d1c14d234546ce3608364a363081c14451af8476274c8d6c1bf223d46ae3b788470aed46a613980c2a34f150439b857aa34b08ec38e872106ca06fc4e951a38476274c8d0c72706c9467e0a0919d8d5e0d428cdc1dd0e8a15f28ccc6d7232f216c3ec48539022214a8b6c0c9035645b28b0c57d22c204da8cac287051a18941245193828205cc3c388430aed46463d187eca31f1ac42048518a31b08fc2fe518b8736443409b4b8ba0c20c32444c8891715462623e8582a30f1b0c2965185898a14b233bc6770551460e02080be93a708ec14548898542274a3c6c78d111146061368e0ea2ff05143588350a2fb051428c517b87a616b2876d0ed0af545e60ef858aa2ef053c29551758c4211728b9c5cf07c145c63568518a2df0564361852aa2db0d4411a828aa2d71f74424857ca2d315748845167a18a15ea8afc17321be15ea8a9c6b70a55450631083c108bd443e3a787e2a21b1dfc3ee510983be161a1f8c3c107e1441e315828aa2031d5c3f450ed8dae436642d88428f2b1ed43ca50d380a601540e450cb8b86176a864c1b310a542ee0098078a17316d48a950b787a21422435c6ad10d542a60678286a1471f4c426509f8202193c15c46d990b61b62382c0410e09426e020909aa1330e7c84c509583d6457a40dc2d71035422601590b6a0eb16bc8544b4f864641d2449d0cb219122462b69140911f10ec887488d889a4432445c1eb220122060f1910690ff0e7c884475184da1d4243dc39f21d921e62f490a290e70eac5a7486b8ace434a432c035211121862db909e909700ec84a483f87564362418c03721711f863a390ba83e3078c0f8423783ce08da20bc3a3082d15ee2b2857a840b0794102420383ca080a209c3a3082507de0f181f683e7078c0f941f983c607e2155c1e905550ed61cf83b487630e7c1d843b9873e0ee225fc3a5097d0f261d083c887970e841e543cf87420f3a25dc3a50975130e1d284c2897b0e9425e45198ace146222ec56b08b91e3e3f0878e8fbf1f843ef47d38fc21f4a3e4c7e10f911e063f087808367212c0d9478b90961e2a405c84b1015204642588108fab212c418477190961dc23bfc84b0efd001e3ea80068f471f543d1476d8faa1db23acc83f0eb120ee41f883a8ed720fc3b5481d907e207242fc86110bd203e430880e8f7f21cc3df482390e6208a3fec8730ff9216e440887e9057220441547cd91021f323dec8810f79213e446884e8ebb22343ae4829911a20a2410c88d10412036446880c8f9722343e547c1911a1f0242ac85b10c920e642d8838828f21ac0a3483790d620da400c86b10011ede43587b68ed321ac3b4481390f6204a3cbc8790f2d1d3e43c874e902b21e440a471b91261c6a429c8910e352146447871a909f222c38d459990a216623cbc84f0b311e5642a85988f27214c2cc41b38f2a06ca3c7c79703651e0e3c981b28ebb1e3c0d941478f06051a003c75d000d1d663ac80068eab1d54003474f8e9e001a28bc5670a2d13e62b484f889f715a427d445b8ad6116a230c56b08c1117e2b5845e88230e8c208441587461052207c3a3081d13061d284c08af315942bc45778aca15da8a5c56f2295450e0ee9142a0e715bc839512383d6448a895c1ed2255442e2f4910aa1c70eac87150e587564392878c64f21e1433e1d590cea14316cc85050bf83be42fa86dc3ab21b50f361d083cca17b0e9c85e507f874e41fa866c56f2199417e2ab905e88f715cc23d43bd874e0ef2292c56f0a49109e1d5842688430eac210441f8756107a82dc1ef20b511d62b9847488e7)) (q (ReplayFast.packedGroup 6 0x20543cb874f097e13dc1e38d7083d342840fc8d7904ae17c46b340a7a6164c142db80a7059a07a431a802504be219444087990f421e7c3dc88150eee215415484bf2116197c32e832302c61ccc83e40a7814e4c2c2db82e10c6a0eec434865d17431a3c1e1c59b0bb1029e985803f014e0f0c3d193088ea3022421c92d08787078c0f38d930be235fa053c03f014e078c6c740a78b5e178c31a83a50786029c3cb43c38ea200942d790930b4600fc0068799019a35fc6c092fd1b0903361368864814f1d4401285af2126177c2cd8635077600fc00483a520ce205426084bf09ee0f8406680a70e9e0f1c6c48ddb023b09b421d85af10ca4a7c9558dea814f02246c58dad1b9636846ed82e1210a0d4c1e180a7174103362b3906721821ac40a287d10faa03343a780891b16146417081692109033608e83c71b12376c170908525ee058c06681b28ea3178c12d8c3904b6021c0f380250b5e168c2f18635077600fc00680090f3221943a88d809873021c40ec7f1046d177e2d185e30c6a0eec01f8045004a003400485ef0bf635a42ef8d631b2635fc07685af04b6079c0438751903a4c822efc009001a0094022803f0776177c2fd85ef187203b46bc87511acd35a601f8045261630e407780ed1ad130e62db8009001a0094022803f0776177c31a85ef0bf630e40f185e3074a1e643cb88150b3612fc27b83e11b4e1d446d24da79b4e377c04383c70e9d30e685081f904ae369a40ec59b0bc60e943d987b1103a1d642cc84bf09ee0f1c61c45df8bbe35f66be82cb059a358a6becd6905c236022efc5fb0bde168c2cd8635074a0ae415b83430bbe358c6c98d7f01da0b640f3808725f6360c3d982f9103a1d646be84bf00a213dc61cc3e11b11177e2fd85f70be617bc2cd82e10b6e0b5c61c8d791ace35ac13692fb0fe21e640fa82170bbd4c8611c83430571177e87b85de8b2f165c260529f8112179494f530f8b860f7a134c269261d4c7e98f810ea10b4214850531f898220543b94d7187c235c298ec2dd04d207e298dc03f008a35d298cc2df02ce422a98bc6b70a494c562f882710c354c4e2f88618a623167410a530f85b6059c84281f8a61b17bc211530b807e363a984c25f10c94c1e2fd8424a60b00fc6f94085810a06ca981c38f04f94aae95592f6a603022421d80b0a5ff053c29652fd86a60ae297bc0890bca4bda849c2df2126059c433877721154bee2f3825b04714be617c8214a5ef10ec20952f585f20ada979c44d076948ee345923aa5e3004c21152ef807207e2976c0310056355a975c01b01894ba688083b8a5cf08640fa47a78f4e1e6a972c3770cbd4b8e39f839b009a1a4a970c01b01814b7e077863d0981022e21985e50c2101363ef8876800f0794045804d000d4b761fc85d8a5b71e9410152d980260302951c03b2545425e006801b017d183e1dc90970c1d4b5e37c861aa12718d484952d583f608ca969c26d03e941d62f39074a5a3143c20a52cf8eca419c20952cd83ee46441da52cb832202fa964c02d076e43bc03847958bd21e5488552c7814e1d3a962c59b0c294b0e2d18614a0f341e409952878bde436a577d28715dd4b062d1866a8c0318043cb52bfa3a207da95ec19504f14aee04380b0a57317a420952b78b36108a95ac50f15954ace3ab87f4a56316dc16581f6a55f0d3c88552ad863a25b2955c457095d4aa640e87a0a54f1d643d05225a44a411c5de848513d54a962f790cea54701ec950c013017d4a7e3cc87a10f3a419c3b58857082602c4248860ea53b146c867529b80b20f8294cc08f0bd2105232cc79f10aa196294bc5ef0c29453601f83bc964f07c43b480b08f770c6c59343218c6e03ac19082a90f761ee43bb8863220b44140864321863e0c84086914d0cb94a5632282b496d30dbc5b447698ed21e72949c5d706752a965528371155d4a4601a810d0f5a07da947c5c307c12d5631e80ef097d29165aa831b14894a360fc865d251721543cf5289807e10041de528786320c6c517528586fa43fa941c6af109d4a061b8811f0cf20a9c18982f521fe49fe3e087d6a4fb46440fa44d38b3a0f7c269527b83da07ac14444d389a6142a8dbc64d236d49e633a82a7062e0bca93bc6af0dad49d67458fbb05c23b7a82cc023228a4162939c03503e149c605581cd02e549be3338abaa4db0a2c146823f041616b2935c58724d31c7c284526784fa49962f88614a4c706f4296524d8ce6046c27d470b81962094410880f1082117c385924ca4c305643618528a4bf1d1c33486a8a1b31cdc86c525d8e961aa292dc55b24b31d2c884413f814e04fc0b9525782824956357834ea4a70e2c88f52518a621024240901aa49f1d2c257858aa0831c84820828ca49b076c250857c89f3046c33984f8a4971f143e752498b720eda8f6c14106ee47b2923c53317d947b68f6919e90bf2114423887110be1a5c38a8630a48b418c28450c3812a07b4861523d8cea0c8c3484609a47a18245a652438646046433a82f6a483099c1308dfca47f38ac12f8ee4a47b1824619860d17e1415e82b826104be395a91dc1290a15409633986929643046408d8b209fdf44544478fef089a409207fc0ff01f6072291cd0211cae10d48004ae58a7a14fc2988ae4a46f13142815235898a13c28b0c73d03ae4582919c0090026) (ReplayFast.packedGroup 6 0xa844de539d8ab612c29cdc18f25d604529ccc195018526fe15089bea72f081c18653018ed64c0205bc2a1136102ce33a8696800302dc00080b2a72b0fec02c930ea727123c5a05391880601fa4c8c2a1053a264242ed13b0af918c639d86308fa71f4c34b46318cea18c434b887110b9471e8e38846a71f0ccc527538d8caa2fda9c5cb0f066628d29c4c37d16a53e4e32a83291f252cae1be836b165538c64448327148138be71884331c5d4e1e9c38ef5087637fa9c3c44d0866380271bc4351c6d4e1604a80c0a70700ec060538188ca436a9bfc05907bd4df607593348e0b07ac382508580624212190c2d90641416693d9058a4db2aec93647898ad21e2284cc5b1213109a6018826883d310cc0f4470b89161c2a8e0c1d323814d862df93609b4f16e46d3533f8a6a4cfa969c03125a503360f180cca63300bc98c48838066220a045c5b1011541060699040a3470e248d1518f828a463a8a0c48922814dee2dc937aa5db00e4976525786ee495a8e2c38b2389469e0e891a691231d24448488d873e223243cc1e710f121960f18864a07b1d1481e505f8ade417a9bdc03907694de612e824d1e8148163459204a6ef16fc2e08730a6df15549b753758cea0bd29b9c389098308ec2605371812a0244145536f898a4db60a78528a6d7077c2c253698b3e17629b3d36707da0fac7f453679bba0f9c6ea5365837a06dc0cc44d3802a048c26953638be6109a9b0c5eb0b594d7e118807ea6bb171c1ef535b80ba0722823d04726b627e42458bd8a6b7128424389f2a6b34d64250849f092627ea9acd359143612544fc53598946125c5f853578196123c22d5355a6aa038c0708d5ca6ab37ac06e8e4ea6a74d4c74182c31cdd4d4e16d82c51da53a7e74f82c905c23e0a74fceab05963a0273fce7f05960b2474f4e7f9cfe0b847bb5351a36e0ae29a7c1d5026525960e781d903aa25929a6c4310a1e424c2a5883710314d2e2b2856918454d266c78db10586373a555c36b06de2aaa9a3c2a705cd4d162fd80a10aae109281acea71e260b8481a46238c4616b26d3c0391b4d4d0e04a8248a6831c8439386faa67f050c0e88172a67b0a6415089b8a6771cf48125339885a11645ed533789ae350a99ac63705514cce17082cd191d4cc62b8856f0a7e14d45ef532f8ada15c42b78ac915b614c456e532d84e60302995d0e51a454ca632184d4a64f17c41455325895634c2991c56d0ae612c2990c6450cd5313e12c8c4ea637440c087530b904221b22cbc50f0b2e1d4287ec1e310ca43f443c53098476494a982c48316051eb687e910a821b1eb408644ad8ada15cc25652fd831e47aa97dd28b03ed043601a810ca57f00e495f52ef864e4b96099910da21a0e6a96fc01b022942260249088999f09b412b8ccea5a31cbc0e3828aa55f03d408a47b184160a322ccc1e70bd216643d88878a557116408e529f86e64b92568c5f10491144e568853517e5144628985112191467e12f8ca6a2e715c42b98cbd228e3462434c5710ade21a2878c2cb19bd424e28792dea0eb19146efc0f50571376e37a931490a316e4977483382ba0452416c56f0ae643923e9c87110a11e3e2b6856f0de6158208ec0510b7a0f2a003c6370ef216d41cf82cd106203ac32f865d0396050c08e82ab055214ec28b8377023220b441987c50fa61e3c9218007233d372e08d81d70e6e458c2bc4dad96ea2aa429a8b7287ff0ffc8a64da7877246449774da184b641d26c5c56f0ae602842fd84269b03191415c4d798ada15bc6b9c6c50ac129e6240848d14d92996532849914f135c68cb86d29adb0d4c1c94d698ae215bc3ac4d678a6a29a261cc03924fa0ee2441c44b077122062b8856f17be14cc5f3487d8ada15c42b9887d141a27d42408a0090fb15c42b9887d091e126c5ea487d8ada15c42b98bff090a2f82434c0f709a9218e2b8856f01ce03b40758c5d18a2193c26a479598ba31443acc3ad21e118ee17081f68c1f15bc2b985df8bde107a27bc05907b91306361815906c908e613a80c283d317942d8860e823b18ec35782aa814f018c8b9404f807e363c05393050c6a00940f185b703d24c6c170826904720a9408e804f04ae21943cc87a10f3e1fc440a877710aa1304845865f0cba057c0b487330d5a1b5c443887d0faa1f2c9578518823b0b8431a83bb007e009400590a10f322054260850d084a0b84850879920ce078c08e8de2809f00940f493050b6e4c6c13482e103c618d41d284f710ca22043cc87a10f3e20543bb8855098212fc845865f0cba159c08d816302be05a439986ad0ce61b5c441888710461f5427d851901121d6402781b289ef08e401281e9260a16dc98d8269014e00fc005824b1b4a09241a98dce847307a498285b726360b840538635007e002c11c824b04da095c6d88da504920d0c15587b910c6197c362861b1be108e601285b705c2078c31a803f10ca22043cc87a10f3e1ee440a877710aa12fc845865f0cba058c3998db105520c8c83e420180a2080a0fcc5c525f107a6022803f03d1029e01f8045014e07a60768d74814f4c142ef85a30bc618d41dd803f008a00940068009074a029c6b18d7303c616dc04481f90f3207a46be82dd05ae0ae415b8d6d1ad60d0c1a982f91ace359412b823903ea1e543d982010eb107e62cd85e3074a))) (q (q (ReplayFast.packedGroup 6 0x18a4312889d090e26443958781273e0ccc15087210e560cec8a190bf098e25fc283837b036e3e4444883968f03081c09490870c9e0c3a243c991267a121c51e94250e8618a431288f10c562cfc1f2872b20222d141ed811b07821e0403393ad16460c6c41253ad840e0cdc1848b1b0c8a0c9c76d8f0505ba3e9a3c0c11b03aa18ac59f914116460c6c33c93ab104e1f243ef878123fa0e6c9a782c51635450610383370465404631586290e565172426c11903ae0c549d64487a75218ac150933d07ca4ffc0ee8e7f0e5618a44c884b30c4a227442087cb101a518c80893e9109a1f7c9f8831b090e450c1b482a10e4e1c84942837b137e506c4bf5011a7e20f94103833728ca0c248f183db136a0a9432282af046a0f048a09011135a450c7d181ab05a60d2aa32c207066e4fe2a31d33d284b18a41f285d8a5cb041c1bd92e4a67b509499e5461898e141aa2fc2a113695096a1293a8913b0a8444e545d898e516e2838503024e0f7aa12cf012849506e331941aa8b30eb41d485029e0326442eb8f00a8af18a42ec54258c56515ca1247bb86661eeaa12d39f27d20c8c0eb8741273e4fc49f4848d284a39faa2bc991040e1caca2b93f9273e384ca2c54578622515ca2cc1d70e8218ac9cf93f1091a0a84a2489b4a8af264410386250c521caca2ac129061e421ca29c1ef075a193c2d648f3840e41da478c8f111e616b2a28c03b00f9513e16f8f1ea89b18a42ed5425a84a2112a25c2cd1da55126a14884510e2510aa23c3e300c20c3a9d2d3a50fc5511623f8b3a9ce30ff420184f103423652735ce671cd610cc7384699854a194234ac6990e121a5244ec89d113616b2a21c6730d2d51062638502a87f189430c543d8b5a50ee2639086a81b07741bd940ca8730c9c44453cd8a5a06f42854f519ea24f32a1bc78d02e13f562048fd4a86b1abc1a6543387020ccc87f51d7a3ae49da9d8c33327613ae632a8eb8a8631f1417a4f51849a09847a8542f8e6648bc1be86550db1384e19983291471099e7098266a85b0c9c1bc93b0a2cf1d140ea853d22ce48baa15c55722ed04de0358136a8531cf42be4a9981562a628d5d1ab01c9509e094830ea84b21c4059542389623a7a89fd13f0af5507e252941ea8434e4c4dd541f891a26ca74fce9f1e2e39b41668ed09b2b35ec6ca4eb98da61c3c3494e0d9d7237f41268e0c9d73097c1288eb88f531ea4100476f8ede0392a0ec1b50a51502e14b89768ef70464782426384ba098c70241378236502c3bd8136a837157c37f54198ab213d2a0bc48d03ae471aa0ad1690c392cd624484951669209608c83c10cf213ec4128827101e1e048a081a5026d502e08d940aa82704649ba541186f24e9aa06c53f2819503e3a2940da2ce40f2a05c3c10ce613ea73fc7410af939a673f8e68a813153c295540780720ee2a02cb93063a2f428e3c741238e15f2886c1d5020e0dec8868134a80703f40e446d98db21f62a00d00f07d23fd29ffd3ff0912127c3158b3ea7ff2cc4246862b165d4ff62de83cea7f710cc43f47a784021e9c0fb53f982520c329fbc7a303e94fd601c81f6a5b74b6c3cc53f3802a01ea9f8c2a113654fbe4e8848b16f94f9601c93e4840316f410053ed836e162a9f5cf991b7a0fa47d153e9854226aa9e5c0fd27954f9e0e7838321fd4f9693e937aa7c700c49ef92baa7c300c400093df8ed207d26dac14323de485a6becdf120020fa480a412f820e04ba6bdcd7d1af60b246da53dd8e42161a9edd1c70af5068e01a81f4827311f42c541358272068c09a53d9835205c270dc2cb1c352646148899115da0a6c4dd5147a28e43ac14353d796fa27442478b88a3170a648c593c8a55b1cfc78249dd93ba4ab4191832d138127764ee8889062a25e29d7c333161d462e14b831313b5120658284811615099e13393ae9e0b07548c54e699e0a39a41668ecca78f0a649e340bd812602f29eac09701814f4e14b8a20a7a33bf470484351e190a4614c8290a79f363c78883ed1df143be0ac8366890312045804073a1de01ca921c05f248549fe93f8d8ea79b3c741298ec2a75f3b141288e08a74703046fdc0cf275d099e13382531bf536566be8d94a32b1cfc0ea91948ff70a5c3aaca07143612044fd435983aa0426084839a828f36343fd8ef68213013434b40e98e4e1c849d1408d837e0d6414340698caa1ccc065856b03a61a4c43a886d0efe20440d99283109e04cc09b845d01d202343568107021201a40a38754a7970d5415c53c9852e27429e3c29713d94f160eb867502321cf49e24291852e0a444d153c58afa21143be87c510e24dd409982cd0d254f0e39986550d254f060708e04a77f481419e516b8016004c03e448783aa121c8b553bd80ae015418753bb86a60c3a9dcce0301ba36329dbc73d276b075c2be53b3840e0cea9cdcf1705823b4293fc2211d6902f60be80bc8fef01049cd47af8f5e080a3d4c7a90fee0f32921c2fd04293c0615089ae9043363c77c83e91e051fee1f48f0087e30f041f884fb10421fea8cad24324fe0e6a51dc31d147500a60148d8686b30d6404e9194a76307548b553af812a0a1a9d6c10722c7458c2be53ab878213ea9d4c2a112d14e9e0ee916aa74b1fc443c5143854226a2862d143218a40f28b5c74522d640f29d1c5590df54e8631584b0a73f) (ReplayFast.packedGroup 6 0x379a783cf1508663c1a859c21d216552d631b865ea5d7003497554b38c6a197aa58caf906de2a4aa57cdbf1dc2087479454ad9262124c24f8934926324c424a89549d6737ac788821d1e693666a568eb31b323632759c22304523acaa56cf271dbe08746de4d9984363662859c049216552ae737812d1dc142ce01590b303ed01ce43d802d00e542e601b90b8964f021c12b8b26a88b00d46b751938b6e4f8a5a0c5b121e92cd61338068965f2cd4a228b40948307448c94a3b965e120c59647bb8f7628ec52054a98e56171ca2d8064a7cb16e49f254a78cea0bca9f1c25727c552961d483a70809528e11d814d07120d92a50c23b071609e228bc6ad028614ec28b549f8e4e0544a018366a86f50dc36b549d875a00441d38021022a13b299dc0f70ca1428e8d390a323391b661be86d9162d217621a8fa88e7b1cf442e933aa9373a3477082c91ebd52669ba81a983520d3a88ac5530df53fbe152834a8ff7076c3fd488fa22a3fbc447844f08963fc2026c655009a48ba3fdc0ab0ff51b662a186d8809b013434a5497809a4f0aa4ace2501ba36f2a49c1ed04ed08160288204826b01ac09a5491896e421a93bc60724ed523e0db8586a91b156437f51778aa245daa45c03b017d05c61c3817082eb041c0ba4c0f890a303a812c6550e6607641949285009a4092a44c2db1d55521e2ac8700a85317ac30a516183b650a2423ce871eaa0b2476b476f8e7a15f48b08847035e1dbaa06c7452819512639e9448a90b425c858548387a24812a40c54f0df537166e283e91f4151fea3f8327065225e2a3fc889066625aaa3ed1d3284951ee33a831d02114ff602893fca8f300ec03d5477a8ee0df41c18980a8ef263c1bd89d4a8eb06d42c45473839e0dec08454719b1e0fac781546f9fea40bc2199018a8db03dc275546ba13e41d42765469801e007405f420d9bd608347da52a180124a82a33d09705714f36393872b2799518e15383f0a8bf1be42c451d78a82475aa01c72f01f2500aa19c7430735509639f839aa8433e0c1618f16a8373bac7b282cb1fbd504621a8fcc85e3046417854018b8e0f8a9ffc60721d94fc632282b682131cfc0844eb98e4e1cac2678eb8a7d3012c85ac02b21690d6639f8358a7b300ac85981f0a7a7012c0248f32a6cf400c1658f6c9d434d9ca008dea841b04b475240658b8e0f6a00bc01700260024106906100c93a5e7508ea908663a5a922d45924892ae61b5837b06fa2ae29d6c03903d14eae0ea81cf03ba28b2478c11b11e144663229118a6f307b413d533d8e7e1d0c5e8417586f62c5c8e98174a5cb150c29d8be89f270df47c94ab7956e2ab41b78b66956f0dec1b58ab6a4df17cc2114093812602440e4524b80ba0f7a920c2a723f948fe27c84b724c1488627684f50c8619aa90ac3ad074e13aa8afc0f702294466a2984f0a0234de4775824f1d813f660df83669d73199c3284c31a4960d2a0b8c6ad0a76050c0b8498d8a7a14cc5b947fb8a7e457a304c0690c124464a054609a23201a430487fb0f0201a47ec8fcf20211e0614b8a1a8c1b51644a446098c121e0488c80690e424f4c14b8a2303aa50cc3ee878b070242fc061898d13f6150c05781730c1a050c72d854d142d182688c87fb00d230c4619873307020ccc0ea839b0fb61f6442d860910e21ccc75c8b88a02350fc8085079a0f21a5a8e5d241247d44ee2aa926e8ff701a488c93d3223201a4a05806927920cb43fd5119853201a2059c32301651fee03493c90aea18ac3fd94109fb30a6414b88bc9f9f0a6414b88be9e0307b40f581ef244139a62df85dc9643005c1ef4b199d3e36541f58e68962f073c1bd839a91f707ac11948f983b6123c2be48f5844e366a3c6cb1708122c620b8c1710f1a446244ec5532199214e29e8b3a890f1cdc0838486904b1c9c39582af104a0c3a421c53f167502ce0eb942922761cf40594827837a41ca412c1bd06cd1e1e25b84f8890f150424347818bd6185a385c1eb03de0c22311d13b0d2913ee84f9086890f072c2bc884510861df43c393d902650fc692b8377028248521e0c6270c4501a62438991147e26ec47b88fb157618ac5a086290e560f045a6806916a21994413925d168e0cdc2eb811b164a2ccc33c848b00d60fc2034c3c1169a26ec3158b41019623dc47d8abb0c4a13ec5a3811b0ce6186459d9011090a01a45a9413783a604da27dc62b168215ac390861f0e561e042638507164a140c0db8675077e161c2c588910a9a11f45a98b4b08be1ccc3568852878326ec0e988f711f62aec3158b410c52187ca108825104e2d1c08d83c10bae2cca1e0c0cb07821c2c22f84fb101a1c248e548278e56175ca2e48258c5650844dd81d316a220945a3811b28522114438877d163a384c9d8813305be4cea412c62b168250844dd80cb0c3e074c5a894291082203422f83bf11ee23ec55d872b288101a63158b4111f223d430f8b1d1c2601a23e4c7db0f7e0b9a243c825090e264431286290c561cac9f8889d0cca3c048a1925d07ca0c4419b945d27524fa459083db28be19e41e093ab1e06405c41382cb0f9247f271bcfd91c6e3f3a062c011003e0312937c4cb26d9404693780e8904b20949d44a3d9f7e3e6c2268e26904b121c39082a10e864e7c1998825136a046c85f897f228623c60ea92e4904b)) (q (ReplayFast.packedGroup 6 0xa9c5bd51998ad615942a98c13127624f435d856917fe4dbc56c81050a5e47845cd84c5034e41b428f91990846168c931800d16f60adc1b394631759498e2b58565127a24ec2b48bff20c6141c33f8b7b0caa30428ccc5650ad624ec49e86bb0ad22ffc9b78bb580164b7a1fbc56b0aca24f449d856917fe24c42c583f7098a13c401e83fb08390fde2b58565127a24ec2b48bff07ee00fc20ec4c5285648dc28287250d0e06f483185ad083a14b2498c56b0aca24c45de8bb519df2f3c8a68d1707d631025dac5c30aca15ac4988bbd07be4dfc5da4bcd93d62f3424e8bb6981b0f0423984790832070c76585ac926324c42c584c52a952f3e68583e71a2d24c6498954a976b00241de8b919a160fb462049318b1611f460489310e561c9c23692630a0d24c623e8c0907b20ea42c5893103861eac5c8851d0d76003c1de84ea972311f460489310a02158c39881c30f560f641d490870aca30349ac8a6117222edc2ec8bcd21f61a9c5e7929706362ed2606c5652959302ea958d0a926311f460483d90752162c2b285070e4a1a0c23787ab083216b4491847d1812141c2c5841907521594498954288df06fc237852c9813141428181c30e5611e256bd1990735162e2c58a758ad2159c50582a11835280e3a495028b17285c23e95350b1615ac1e885671405162e2b5856714ea162c38f87210a12070c23c8a0394060a846044a75a46215ac2b381ad034e06dc0dc850929ea1c7c39585832a0611e42978c0d17ae302c53a8ad714060e0c199947d24e12ed63038cee942f159c50b9551176a12744f455518ace125425189f6942f159c5e48beb092e285aa9ac5650ace55242b285670ad6301c23e953522a1553e23984750e5655360e1850aa3cf11cc23a872723cd47ce29285270e4e47ca8c3c159230d41e63a49078a8eb340c21e8d24a79b10a42158d0ea0f3153ca3a94088d7f4f3423946bb8d761afc2d641b186661c5c0d381b10e1a41e2036c06d066a41ea959c04b2a5e4acc1e451018b6a4402aa5c5690aca2f845e18495184155265e38c2997d2125461455478f464b4a83dc717034e06c4386907aaa8b1cac236850aa95b52b449155438b821a0c2d655418086025c05f553f81aa008a601c56b0ad215946018bff2a7b1d2c2c1553b8bde16b2954d2a92a5d54e601984110ffe0ed2a9bc56b0ace023c2f48416aa6b15ac2b385690aca30641e88c06aa67166c30c55318aa24daa208c56b0ace10422a2c5670aca1512880c3b7220254be2b385690c6a12eaa96c097004515163658544aa5710fc6a255298122025c3d5440f8ad6159c2f2840e882302242085527806e0ecc8809522aa4b05a42a355238ace15a407684bc906b10448338834aa43012c1e442a98c7a0aa2973c5b925cd547e23183f324355476252849116f5503e0ee940eaa37198c1e053078d021cc217bc66d0e560bdc0fd828ca5c30284983521b80c6486a73ec00d25c10076007801d0181399e73382e1059639f254cc0ad1531486e2e783de9d971a1c284435b86b6486a733ce67059a3b2aa8cd1b705694a362db928caa2f034c10a5515a0da543c211464b84de030a323c64b0c8e1cc2a89c27527315446986906d2a1f033c145550d8b8a0852a85c6410c7e1cc289ec22d2279489e088811322890d36913834c99db33b40e455098cfa19ec2d655078c2616b2a82c4b523f5540e2ac8582aa0319fc85bc3d1216e070c23c521d83a64872a7fc5d121b953f63a386faa9f712a4a7cc3d122a153de7af8fc105963b82a7ac67f0a111c6e189871aa9e74b342a5510d864e4432a78c74b0952160aa77c5cb0e6153b69bb85d89f4f539c2f04dc59b8a3e9a032c0a7051a18ac03254eb8e96161a9f7d27b0046451402b828c934b26941508b0e851f07ac1474b6da7de2db44e2848913912db6251849116d94fbe9f78b70a65313d499484eca9d3450c58e54dba9b611caa73c23329cb17142ec54e38b3a1762a70cea129bf170c2ec53c7a78e26bc1508b32a9bb288414b8b509643168459053c985324f22473c8e711d2008a925c59d2495536e1f0805d0f5553662fb841e83531f6c3eb87c50f9606a417a54d78abe1c0aa6ac74b0b154a462dc80ed2521534e2e183fb0bb953462cd85ed21ee176a953c1e3043a012495381f0a99f089c9695465835611725a0c5ff168151863419460a8131adca0454418d025192a09c323282550ae341944089a71a0c26952d38b664b4a89dc6bb22754fe635b942aa7031a2c9fc50d18be64e02288c5670a2139368688e4d087e111c2168e38a997532ca66d4cd087e111c70f54cd9c4a11347cc54cb9f723e7c2208e2aa99310b47cb54c79ffe395421a901ea98b10d47cd4f4f889610f47124e538a262fb203ec00d002a01f2701ce031e9e394c12b8f14a9872e9c1b78ace9fe317cc20f4e4d9c9a10bc2208ff09c9b39042148e4ca9833fd4a5fc44b1c9d52f67279019086a3fd2a5dc7270e56142c982c1bd0a514b3641b87e69c8f10c47234afd8b7200e4966448189022bf424c93049e9f380c7a753db86de2e928c0c74127b5380e70182592301380e701825b1d812bf657f848d15f952e6223842d1c914ae604792b8a96f4644428514ba2964c328e8c8510b7200e48e853d9844e4f62899c0ed2265435e428919126f5379e86b8429087e) (ReplayFast.packedGroup 6 0x24f41dd841c863f04e42b5856508fa1014033856917fe48145cd8a77063e148c33f907b1821148e2b585650ad22ffc2b39237180d0c7e191831f1605133609c8522883704e42b585670aca301c2aa841b0ad6159409c893d127615a45ff8567180e133483f804326de10741eb86ba899b0f4c20d84e90ad6159409c8bd90ace301c49e893b0ad22ffc9b29225225a1aec9b7441b87a604e42b585670aca301c498814f127a24ec2b48bff08362f6449583f70b361334829912d2449133637a861488370f4c09c856b0ace15946038931029e15ac2b28139127a24ec2b38c0717b224ac9e683f70b36436ca3a43f78d760fc429541b1a3de1b5209cc13907ee11f420d81b108e315949ac8bcc87ef15a450081b1836204e43a4856907ee11c42668be317ce15341e986530e26069c386856908fa4dac5338ac906660e0c348c62f1ae25092266c1b102721d2438e83d308fa15348fa8585083206d430a852909ba24aa238c3f702721d2c2b48c2717ca1274508446f8a9a16121fbc13908fa13340d8c1390ace15a42b2847d036230641fb841b178d0fde0d885670aca30a20d8c3d3036204e43a483f70d1e19aa1fbc13908de11c41fb446f827211bc39085670aca11f461595012a9111c62b3874b28722a0a1fbc13907ee11be2b385690aca30643a58c1c87ef0fdc09c83d30ace159461586a319d50fde09c856708fa1d2c617841b0d322f2a0d8c13908de1d243a583f7036211c2313c6d5232e5092238c5690ace307460f83d30ca61c5c3868a7b130e1a4443b87df245e2dfa0d8c13908de1d2c1e986430b3a1c8438f847d03620f442ec446f8aca0fdc2b3847d02721c7c39083d30c8615a460c847103610fde1e9864302721c741fb92610a524db40da81bd08dd148629481b50b0911be23e858507a6199c2b4856528c230945f08add1702150c1c3839519fd0fde09c83d30b4615942a684e709c615541fb8acd14d62dd40838c8087ef0f4c3748615181506c6aa6847882730f4c23e8a170272190c0d8954f07a20f4c2b1866528ae542a0d8c3d30272190c50b856308fa542c2368c08827311f450b81b108de04e42b1856507ee131460483d1295911be1d683ab07521afa1fbc3c107ee303435d85ad08321eac2378730836306c450b813907a6159c2b1856508fa25344a584d918120f441ec83c10b5a1484392867f29d9148628381c30f5617dc39841b1942e04e42b38565036211c450b83d308fa14843218c088a4311f42b381390aca06c44a6894b142e0f0423c81c30a420f4c6048ecb09ba0fc44958be88a4304e42b285670362252c4a68a1707a611f4290954f08e6190c1e045218aca06c409c8567142e11c61e895488363285c23e81b1098a47ca0d8ca17027206c40df84710a421c9426285288363106450b813907a6159423e862703621c9c320847907a252b41d585ac836311f450b81b107a211e426294ba8363158c1e98a17119a11f43138419075616b400783bd036123363218529037a5514a8541b1942e0f4c2b184c50a5206f4aa2950b0e6219fc2768105142e11f43138419075604e42b285ad12b206c44664a758d7616b420c852a942f04e42b48a018aca2f84610849d141904e68c481390a9a29d24c3c5670ad20ccc53d49318c82190c9b64175864e05d21eac5c3253504e61ea81b9027111be39284fd08dd14860e1856308fa1cc429083a907b20f442b294ad0d751486285852108e524ae49589309287268424e8b0a9263343c21f8d4c925710f42218d108c4f189c1ec84788d3312545f643d58c560f5423e847907a2285a1f8c3ab2a750f561e9856308fa18ac3d58479075610641ec950b0b5a44ac14743d388fa162c1ea83f108fa162c1ea83d3099b1c7c2664523979e4e545c844cd8a9a036c0db858488371c8438f90b687ef16742d083d918190f4e2b5856907a63004500849d17a90f4e1fb83d50b1615a423e854d140648542c1936b0b0a47d40da81b908324a5c8668479083624ac4fa8be30b5a128c1e98bb2883715a420d8497093a2f144a3917a883715a45098a0f130e181c2a18d4c87ef0f542c5847d0e420fc62a6858287ab479c1fb89310b1635242b4856508fa133429183a907a20f541e989430d7613ac278846f0a5e154c2aa8105184a2f8456e86990832106c23685ad07e21944a84919918450fc62b28569128629f408287130ac606b40d3870d054a03d41f88023175e01041578b81173a19541c38315269650dc87b94cc8d3315a42b28943034e461c3d58baf0e560f0434c83f08a4711f48a883f6899b479c1fb89310b16158c2b4856508fa0eb49598405098a250c26684cb078211cc23c841b0a46146c0dc91db09e94ace1d683f71262162c2b4856508fa0f441e98943099616b420c8476a3cf0fdc498858b0ad2159423e83a72566479c1e883d51286133426583bb00460f0420d80d10f55479e1d385690aca13144a184cd09960eec26b83c123ce11e420d953ea56724c41f28d490ad615a420083f5188234d49598d16a33319545c043f79262162c2b585690aca2ffc49d893d07ee0eec1fa841c82a7054c01143f787ee24c42c58d4908fa10142e1919896072c0c2eb8c10a33315942b5893b127a1aec2b48bff034e478426284eb09e24dbc5cd852f0aa6041456c8c132332461c5d683f124c7)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4a5b4d38727a1285e1c18a169573285c55c8b68a3133eec78b82cf1fbd0d36357834c9eff3dfc5804ed59daa0b743184ed59daa39cc1638e609dab0b1416f8ed4a30b47fc9ae828c984f08ec613510d8e7244328bdc6ed0dc21cc2876d1850ac1439e2a081d121d942de2e5867f2535424678484351c0942165328b10a0f717ac2f68730979b2f34a6084451c793e162dc8c1293371274241899a9eff0a844cc4f778d165152605cf771815259e14e89669817302c4e84f7d9d5e39bc1658e829eef0a7415089929eeb0b5c1678fe69ed34f047884f558536288a792cabb264e16b2767d08728a6261a675cceb14693b368188ea520323c4487e8f4c9d0b3bb412f8e349cf706449b54e5b93764e4c5a64e419c823bf42148f0c9c8310fc2168ef49a9f47fc9378d4e9b6b0a7414d89fa9ae310cc7d44d618c5650026a7d06d051133be3a59178981b08fc13c4a5994b20c6c6064ceb853625da4b3c967054228d2617c4c91853048c5bf4c27872a09f2611c6630b59304e01c8c12983b2e2424d89d0982749f41db4c118e3e141a606c313149d302e14d8af2934b269414e829b14413026a6e8299273d301e8ff906c980b1324278433d8cfe1a2c19e4c038e4e0a2252ccb59064e2962600c24b01812ffe220803307692f5628d84f0979f02240584a998b462a625d7c1c305190f5e1d483d728792eb65d78bac979b10f4a5f4bcb8c860fc25d9c27d012a09e25d7c429086a393a5d6d019088239225cecad101320a3214acafd26f60a54a5b4b9b8b724afa5c8c6f3252d2e06379861496ff19fc2834b038c42505a56ac68b284d2a9612186c106cd2a6611f9116950f2a644d7451d8bee14742124a8388c6486a53ed2e1220e108204dc09b08ce1082308c51d29b1180610a805b05150e862268f6d089e0e8474184e51f0d16be23183bd0012002c95b83de87430e842d78ad5150d16be308800b07790e867698a7d1506135c1d086110016111c0f182e1019a1e643cf881510aa18040768635154a16bc1e384be8c0320147bf45af8b5e18d430094b294fb2a0c2718f8a8c23113c5818a871f0a29f4308804b089e3e1c76984e3154a3e2a308cf730c22113c21d8b9114fa2dfc5c04b918b362e441f983bd00120f7c2318f7897233dd42718f769703166c1f983bd1d9e00245bdc46307bd29f62238a7d1f0118463088a8309ae3e12308c44f0c223e1a53ec3ff1b61184653e861095ab0fcc7b94611888e3e0427183bd009e2b5421d8b7b16fe3df43088f7696ff10ec55280491e4a3de4a8f8f7296f73b3c3088ecc95ab012c56a8f8a9607135c7c34ad59da62a9607683a5005e078c17080cd210a4b1c3cc4a87888e3e02541c44f1f0d29f622383fd1f0129ee16582dd05c239ea318c63105920b6c7b446319d2a0b0c7424323864618c253cc14106ee05ca539c53b1b69299e1188fb494cb0a7415089a6942f2ae45524a11811205b421c80b492f3092c1c9482f854e3d52407c571237114664bc82a1150d069620486b1028a463c28c882f034a203c22e4a0182820d2a4c3c1290d1642441878959840e0d02441c5b7263920ae2dc888284d303b413482db0b224c7a2bdc57b150a29ac2418a768af729e453245198af620ac28c494b8e1e0d3a3fdc49b0ff50dd639a9276862f0dd418b48c98e4e1cbc390937721a9231e46488c7004524f622284431c810aa607782a8927317bc212492b8ba616b242ec85d1c3e38942148e2290bb21747cc842f1f2d2176220885c8b2710fc2c948cd8b4e4de243dc7df0c2921de8738447087e38f2437c32f150d207640e94b9203210ec727481da05e395c21790208fbf166c2ed45a78b4e18523d7c5a50c290a3e0f6828e8e2f1a0418546bf81ba02c234cc02f02ce02d2348d3010f41184623184228b270ebc4498441087a396a2c5c1d503b225d2291c5e70c2114862b8857307ea055a266d1dd10f511c62db92fb296511be02180be846f11bc2c7858d0f5e08da237c1f508361e642c9881c88374b6c0fa43f7946a2a4c0838af2862f0c5c15386750d5e0fdc43693c287ef1f043e5949887a719fc281431f8cca16b20d6c6290e61069e6a88d610596353a0abc5c307b504e60ab83d308fa04e42c581a70b0a06d426e81ac834f055c2a6858a8273162c23e81572a62133409c856b0ad20fdc237831f036e069c56a912d1579069e262847d02ae106c09c83d30ca61c4c2b581a70e1a15a46028a730706153460183330d2230021fbc47d02ae0f4c1fb86410c86153429043f788fa055c09c856b0ad20c7c1fb84c512710fde23e85690ad604e40ab831f075a11bc0da854d098a0fdc4958bd488371d242a78582863f11bc0da854d035b14a438e858282af04e41e9856b0ad215945ff841b15b20c7c23883d70ad6159c2b28c070ad22ffc32981ad034e1c342629087173629dc0ab86670cca51845bd8c13182206f40838387247a433443a852f23ed055e2b2856b127624f42d6856917fe159c60384c5210e2e6c35d86530e261c340ab8c11247a21b443787c110b6504c152852302b2498c5d64523927a24ec35d852d0a5244ac297855306ce304c5d683770da9055e26285630cfe036c0de90810be614b20a9c15702a5107601d952c863f15ac2b28139063e33bc5de431f82720c7c2b585650ace301c2b48bff1276) (ReplayFast.packedGroup 6 0x79c04785e9040a1ecc885834305723b4c1a28eed082a15e607783b30fc6419c40a874f08260f145aa4415874e3be40108011076300cc01b8e05215639ba102c3ab1e1217a404783ad1e320e9c77c85a50fd61d6c20a850f1e360ec4084c5b5021105ce1d68f1907563c241d38ef900de007c2d28011086210cc21a8f1b1e3a38149c1827504e602fc0b98eed1d860574737803701da081488587b30eee1fac08783b705be04260848f1e840b0eac78483a71df210cc78e84351c0a01bc00f938304e63b0c13a8eed0b5200841a1834505723b4a0b9c01f00224b2a084c5b117023c72062c433040901be0849369074e031477c8605021216a4010806f1f361a9419b90030d2e0adc2db8f6d0596242c14c857880df0e9c0628ef900de0e9c0628dd51d320b5409688c480df03141d383991f9a01bc71e8021002242aa037c3a7018a37540158605042e05cc1d48fe900960eac7f6825f01ba022405887670ed61d8c3d0806f064e07c2302c3a7018a375430282271df11816471817387520e9c0b98ea1021247742574579842e0ea41d380c51baa3fa4025822d10423cbc0fbc02b0b7a106a0b9c0c5074e0ea47f483ab1fda04248ee891f08b23fd40b98921124e12ac53d89290f5e181c800417382120e9c06283ab1fda102430640c583ee042448e81f70212008400c801f002203144738299124d03160fb81090af22354062836f0c0a245a062c0c5003e0e9c00883ab02e518162bc80c5003e004405f91ee8af318140fb810907564fe48b48921124a1d140ee85310af22104414865d231e18368ee891e8c0b07dc0848929049603143d6821705d60df447f42eb9f0a3bb20b9cfd7017e1832062c1f702120da43028945122e0bac46980a51156235406281cf028614e41c5817312521e1439c8a73105210cc43548d385d604240fb8605122e1eb410b83a7075622fca6388d311d20e2c3d78f8516d1234e2d2824b25ae415a302c1f70212181448e48af87560eb4784850f1e3118160fb81090c0a23541d383ab115622fca6388af212122fe218844b1c9122be2dc81f70212181446a83430f5a085c609855f12f122ae1d383ad031e06542764605803e00441d5815d11560bac05f8604915705743d6821703ee042400f8011115602fc14b80dd1f0a38123d6c1f70212238414e89268f4f089c6e7465da38a245a302cde3086a3572175c10903ee2472102c44d1c9107de17583a9074e169441086050cba05840fb83e91b3608143d2879925ce092c13086191af907de32e8161074e0ea441085b90c0a0eac80687a703ee08cc7d287ad11bd1e9e084936883ef0e9c1d488210cba0eb480981610c0a04242d480210b3e1a9480b863503ee0b2c7b982b7066e177232ec1090b3e197411685dc8cbb0e9c1d488210b72181417583ab0f4e0fa4113900d1f4a19743d6c2d505ae0af41678e9d202e3dcc7e9907506a60d0c3d68f4a8f4f0e9c1d488210b7218141d58de31b7e08943d382d505ae0af41678d751be636c46e7907506a60d0c6d287ad849a1eb40fa47a7874e0ea4410822505d6197646f820711f90bae1d483a70032167c1748821117e0bac10a822d115e36fa175c3a9074e16a41748021056e208445f8db10b721814084859f05d61e9c165865d1be522fe1d683a907d2404c2d482e900420adc7b9863d005a04242cf8227117e0bac0fb82cb202e197635285d883ef16e41d4810903ee4da43cf868f0d4a215432e48bf87520fa417480190b3e08541168fa5115f0c4c18d88c48cbb197480b47a7875237740b087a71b350bae1d488af07d23dcc7d282eb1e6522be6d88dbf05d6366a44cc7f1221521b627886f709d91a5e1d683a71ffa0eac7f688ff0b52008448782b71eda0b2c16482a720063a644a2850f09ce3ffa302c02d0072363a0b0d27f043223d2084c10902c20a7445f4161853604260848697054205843d7886d0c0e230a0b0c10907ca0ea41d3869705320a840b0886d0c0a22647f48dd5009642d477c489987520eac2198de3201a012c964486d82120f941d483a705320a846f890152002012c01680710ec61e6c78e875d8b7207d20b0c10907ca0ea41d388990d2e0a6415085a5075618640b08fe91fda37540258ef9005601c43b087f10f4a21e41008f471e5e09cc138822d0c1a0e647cd416182120a843ae83a902121a5c1f283ab1e12363c781843100963c6c37981611e3d1d7608483e505323e1234bc2a1115d19b6297853d0a62258c8fa89508c1b504471a41099132175ca528109117d0bde02581618b6a4b22084d27d12ae12a44a080cb12be0764084833311a5042639f84a90c1a1a5c084887510da1dfc3e082f711a625241b489410ad6046c9a7875d020a058409d88dd03be4e740cd42f787520eb491d94590a0a245408b81c305ed183633686730c1949f62ba91dd09612396392871d0d51226647282a1113108162de8204a4ef18848c04a7b8a9e47d2318ca7b0c6147de0dc91f69b530b246d452638e560a224a2c3ab075a245c8c3892092230ea41d681190236244491d8944a47b16a41d383ad0cd613aa912c533125d4856219901aa3ef092414551f587560eb498b51f3815629e28f7c23b04ed069629881a4a3cf085c89351dd8c560ea41d580d708f546e60de81b7033546660a79200a07f035c81f519785ba)) (q (ReplayFast.packedGroup 6 0xdb606d88b485df07bc0f581ed1eca3d041778f2a834b22a445881ed06d21f3c1b8949304f2230494388ad27f2069445a411f868e20cc15083430e8a0a3c0f68349023e0da41b8836f06da258446d949304f249ec94389350c3e4fe40d2894e823f032c0ed81eb03da49ec143872b0c3e1c9c0df81c31e02244c08f831b11a1047e3a2903d281e1f74297881108be11741df84070a1214ac4a3894f0cf2047c2884833854207bc0f581ed24f60a1c3938fd912350d26147893e868f00744aa82a111710bbe1a3834905da0bbc86447b3803a0a3c41987b3117120ce00e828f094a124449d48299da23b7c15f8e6c8f9f22a41b788968f671234458436d91ee0db448d45a78d5e14dc204917c851f035c315828e803b07b40f5828724f606e4390801d28d2161c2ac85a70f650076390910903da15742d3801d0f67099c4668068803b07b495e801c8f5f09e413b85ff014a29ca3d6c499281d1e4e35b86fe8f0b252c17a477f83be156c0cc47778c5649ba3b7c5c5045e448a190c0370b6a0c823b3c01129fd1d6ea21930b24991d460c8809723051b56252849913611a66274888e8d2f0df456946939c663f740b48e908cdb229c45088c111524a04459426982ce09a232ecdb51efd18364b38cea8c0b0044332926c80233f3c00845a98b6a0eda2d2c9d3037e45522cfc26f06b515e639386fe8a2b1a04186431d8cea0c7434944c3a0a238a225cc7250dfd10560eb9162866b0f9425a432b86560cd4444440d90221f54241840928ca45c21d8c33327cd0eb6a1887ce875707441d4c48d24ed0e9e1c1921923a648ba1cec6ad0e721b52175c24d04be384210fc0390b7210c4974909282e71a94335414d844a087c75a41318806177205ac5b927e9022e340830880df0f9c22c8bff0ffe4bda00fc14d06bd00662b485670985004600f83e500de0064008807a804316e461c401f80de16a4010801f074e0eac05a808b07520ec40b982eb02623ffc80f843320724e0c13a82731fc60b3c1618fbd1f0e449c15c82b7066e46fc91e413185d64664052806f00ce0e9c1d681310a7a14c44a988b70936076c27586690cda232c196876e8263466409888bb116e45a429b88c282630bac8cc8131073a257429b894c826301bc03383a7075a45a427584ed0ca619a4082895b119e24440e98131065a1dfc43a869485d7466448282eb0a6e14c44869169120d0bae1d391d11ffd05ce1d880a50752022c03780670a5e05cc45282eb081a156c483440d8936076c8d542eb81964774481417387620ea40c8808b016a0e9c1d582eb05b60f3474c8ea308663ab4379817285d70ec41d4819500de0e9c7e691e705d50ec61d383ab011603141d485a50c2a0e9c1d5855f02110ea601083a700220eb41d883a888172eb4a5e8fed085e38f21e6c2dd05b63aba1d8c08b003e0e9c00883ad076213b405f85a5074e0eac5c080c4876b285c55c40c5a47203147f6843b1c790426a6388bf1fda10e471e408b816a022c08488d7120201bc0108019003e0e9c00883b1118e449c083821727ca3a621d8c021002204521d4c11509e10426475838f021224cc1cec39d074e0eb42ad84ea873b16a492d866a821323ac1c7893707122464357836903ba042432990d90a5e14cc8cc892e821324041b483a7075a0424188915d218908167cd82bd1ed904262d48021074e0eac08482d7057a3e2c811900305724dec1a183530fc622647a941098b5200841d383ab02163e6c15c937b06860d4c3f187f10211042e7af82cb1f8104267d5910b1e79022e05a8109074e3f349bd87ed0f4621443f388570ef21f8c3f793e5042e00e41d683a91fa6008400c801f0b3e0044102808b1fce0b5c43282cb1f223d9c97c84eb0abe3cb4463852f0ab624dc1e68dcb1265022e2d4808b126e19ac92d8933021646649128fe28217194c0ae83ad1fc20eac7eb852f09ce1554749892f01da042c28a81d721b108161d38fcd10a2008400c801f0022235c1028fe7293a139c7498107118d022e1d68fe107563f5c1d38fcd0d8a022c7f286f31fc647d482642058042004443281151d250426084890106f6235a0b9c2db059e4d4c8988e8d023b1a949904109816a01bc1d383ab02e604740848fec82e701bc1d383ad02123ff208ec0b502e624040f185a900420e741d383a907560eb416782dd05860b6c1028e9926a63a3474e85b926f60ae415b87e30fd6461c91d82f90fde24bc4968e77097216f408e840b0f25081629785a90042006400f801107520eb4463855f09ce156c49b8f8b12660adc6e5923b125905ce8cc904d00de0e9c7ff8109a3ce4f9205ac17311d605cc1d8840d1dda0eb478c83ab1e120e9c77c80210b4a00441028e05011202d43b2876d20ce1fb41da858f0ea2042478d40b58d3202d44198e6e840b05cc1028ec30762103477683ab1e120e9c77c85a904e63c742f290990d8a1b3478f866b0d4a0e64770440d874e3be40108011006600dc7028e6f022a05dc0c892011e3622bc49743b1874e3be4010801107620814761817307523c0c1d68f1907563c241d38ef9003e16941ce841504de225412491dd230e0d4c47688ef1da610342058578882b0eac7848e0501120e9c77c817307661fb43b680b11ed22474201806e840b05cc1d48f03075a3c641d58f09074e3be42d48021073a) (ReplayFast.packedGroup 6 0x1ca44348bf50fc215b449b816516ea35a43968ba510d22fd4297872f0e52071c39189478cd21bec138828a90d30dac2b6856f17d20514358857117c21cbc2b18a6b0236075491787dd0fae06cc3e5916c8e5b059439481c106c60e2c1c48952838b24dc0e2856d0e5a0c441858b9506262dd2415c6530cd225745f6454b9ace28a2291c4e11a46143c69b4385838e07140dd81c119d9087e9238bfa82cb059408289370ada257c10f89370ade14d44a8421f82ca041449b856d0ade087c8888523128e1d144ad8927126e220408d8573070a2f74246942c870b075c1c292ee8a4715b414c8b38843f1b144a78165126e14bc2b7857312c2087c2708669194e343469b80390b720ee43f488390a96143c691860f1b16107c6a385231995087e297893702ca253c4b081110d8a1ca4391856f0ae61bec37f85df127e063c1c6894b10d20ae410f8ca3191e325c9a68c9c843f20ac1658d3f1a26087c695482b98a2336c66b8cd31056143ca79496182221ca439184e90df61bfc6a58ca7127e0e344a582b921e1257e59c8bf116ea15b453581d50ae22f8408d874306f24bba20ac11b0829253e49b895e82cb24dc29781bb038205940cc894f12bf2a6c14c8ace92bb075c196873c929f14bc0e081bb02ca06642b7893712ba14d4641894f12912576641852f038206ec0b28199126e15b45668949020e29aa4a9c9370ada15bc4a68bf517d214ec566494d92ae2b4c2998aca82cb320c49b8165129a254a4adca710a6629a24abc5350a822fba493c9370ada15bc4938b78929b35a46a38ca7129a337c4aac2c9194d254e4a9856f0ae64caa4a9cd37126e15bc287895197d60a6459b494f820e29a24a6c2611629252649b856d0ade36b24a3cb370a662cf20b2c56f126e15c40b2894b12921d644a349499292322463482cb18e1252e5bb8299162925269998ce3059232b24a3c52f02ca13ba4a2c48d159e14d45f5493f8b4618620b2c61d0bfe15bc29785710376070437a86190336166c2d185f125d648cc26a90f90a5e06ec0e0819b0ade15cc8728937127e059463b8cf31a2a05ac95a41658a5e06ec0e0819b128211640b24941926e15b42b7857317ae2f6429a8ac682cb320c29781bb0382066c0b289370ada15bc5f48acd0a1e05ac67d41659a6e24dc2b785730a1e2fac5658bd70c4205948e3493f838214bc0dd819b126e31ec67b8cc302d6093c54d4937927e24dc691493f8ada15cc2158439086224fc2558d0720fe316a49fc4311a1a0ff449f49378c1e24da49fc42b1a6124ee00492d8926f15bc2b990e51a8e113c6304935a6624cba026c32d009924ce0ea947a925f002c85d492d8076476236cc3290caa181c36c492b8e72150c05581749253299c6f544bf81da12fa341c68302461412493c98d16ea14dc5c2492585c239e2490c67f0d51247e08d92ee851f050c147491d839a150c8f9406180c24d6a48dc5d10b5924664718198922f3bc41668ec881ab035401149158ece1f82489c4992819244605d80b91181209e26280db0aa6209a487c095265911b62f785c307ea0ef4004800b07be0f84212846d11d61aec39885d90e8e4a5a486c261087e4f92348c25f01ba00ac34894ce8d07140c9028683056d148e12c85b30fce215c29186c5258107a60f48f08881b14dc310840c92171cd43039216920f15342c381b701b524161c7819e920717140f588ba8263171411781308b8f171ca7749018b7a01441e79069040123fe1949497250900460088f2491fb004461148f78022541a47ac011240523c60088a9891df0044495431f80220c7a20ec011083923b60088a748d77004435d48eb8022550a0a9c01102a523a600893ee91cf004491348e38022470a470c0112a11237e0088b8a91bb0044a8d40178022005a1e0c0110781236e008936091af004482c48d5802249b2469c011218523460088aba919f00448ed48cd8022445a382c0110e09222e008888a9197004487d48c7802243ca462c01121b9230e00890609183004483140238022008a2d6c0110b591e163ed87d70f8a1f2c3c248bfa0da29f47f8950e917b351c6988d0d1a46098431793ac9177004484085f9063d22e6140827b16691dd616c88550eea441245bc39f17fe00cc88748b5a0e60e5239bc1d10e6d01be2d8806e91670e2c8d748b186d23b522c9c47d0b2522be21a9538915b1adc88a48ab80724b9a336c73f0cd9144633d851091531a0c288475d80721d72441c0311105162e0ee858a8b3f02542cf45af87e616ba453c13918f9229609c8d04914304e4699489b8272331244cc139193d225e09c8d1a912b04e4696486b827234ba419c011003a4512003c567000d1b6639c86d88f9f074489f47378e6e475a3d9c59d22311e261d78de68cf300c4593466d866623c20bac1d502e90d6619983588b570ca4a394487870e121a288c59d28b90db619992ac86930c6c8ca4347a20e451a177c32d278905ce2d58172851f14ec90c422380564a9a0d2c13919f1047e1118eb4803b047c147801d0961047e1a3811f0f660d2424788bc823f0d1c08f828f03de07ac0f6927b050e1cac30f8727117a03240df81c31e020d9c3a081a50532226a0d2c1dd1152229c2b281a505de144446088a10cda0c4ca07853306d914460ee838f1142225c18982a70282503c3c485351166))) (q (q (ReplayFast.packedGroup 6 0x1bc0f185b5052600dc1db87e910aa1fb43bc87e30f72067409980b10c6e23e407588310556197c0e591ec816302140f185b5052600dc1db87e910aa1f8c83387ef0ae6023c9ca8223033a096c6c5850f0bca02c432f85951a3211642098005079502c6042806f03c60a4c0ce81331a861b3449b838502ba06544318532810b078c2da8293006e0edc3f488550fda1de43f1881504ce023c033819d01da18d484594b322661dd425f90b903961b2483e406f83c616d41498037076e1fb43d180cd01620a54042815f0d92058c037415f83c616d41498037076e1fa442a819d038a197a037c573011e4e5411181e3191a362c287806f193102160f281e30b6a0a4c01b83b70fd221543f687790fc61ee41338223033a158c31b88f901d64cd441882ed0556197c0e581fd02be467445b80850fa1058e0f185b5052600dc1db87ed0ef21f8c40a87e904ce023c033819d01da18d48459133097e42e43ba816320f90a5605881e30b6a0a4c01b83b70fc61ee43298573011e4e54111819d04aa346403782950ede0ba49be850f1b16096e4278cc88163078c2da8293006e0edc3f388570fda1db41338087213a096c14f80b0885b078c1118441087e183c4168c62878f04cc6a18d4b09b234da1d2c22303c610a421f856f0ae632ac2ef8c9c852b32d46c58cae84cf099c653429383c6088c04785710ae60a4a133c22303c6023c2b8857304ce0a4e1f283e709ee3462133c19d1736078a111c08f0446100c698425583c604141d784b709e1088e2b685732649078e6869289011d037e14a8293094d023e25693230e5a3434698854b1886329c015819d0ade15cc04781e318c2037c1118d231b16183c21082671a8e020c05887692141088e06f808f033a04cc6a1857309c627cc6a584590b6e42cc8b941e3895a4c8c3968d0d03c6148468c41e3895a4c8c3968d0d105a348c6538c431a62023c2b9845901c627ca047c02b03c606740998d4310fa138c99b8d4b1a6e16dc1d2863512923184021882d1a4613942168c831a8e03b4a89890f19fa332c2f4808f10c209543cc82230f2e1d3c1e39172929315bc2b98447085e351c2ef8d228e5b34c42a58c43194e06741d785b9080a0efc8b9821d21662bf406f872d18c112b6256856d0ae64114698472d8ade15cc214932a8a970f942a584ad0e5a34624a2d0cb080924de67d8d6919a123e62da88f8910335cca59484f9ad232fa1c2c1331af2350a0cec93719be252464180f5128a04cc6a181931296310c6538385128242c42728d0d110207e468c8cbd109e08740ce494b928a24dc0998d431292337c64180f503261c8a4a4c9491a960b84653426d84da11349f2419d833a3e124a4c9450266350c37b8385126e047466f4945994e25140998d4309ce33f416d8c82928b352c4a28cfc928f015c0fc494585ba329a0fcc22d03f120ae3528340870b20ac1c2493792aa24dc6414941801247e249bc1331a86139c65382cb1a9524d6189896c923f091c1b2482b9056247a493c03d255d20ae415813309ce350a48fcd4b05ae329a47cc2cd229d165e83388150b2d22062b8857307c7170c1f1486984fa09ec1218394909f310c1f48d0c9057329c16a8c828e5b310c1f58d308e531d6468a4723807a045238dc5c50bb9152e2b8857302ad14ce01b810f22060eca291c0312519133606f84cc8a2716dc16594b4838b18d431b81c51945143e2b8856f19ae1d6468f421f8ae215bc67087591a7902d6a039191016907166b48c8e8383263c4c48533131506ee66b8cd908b233520ced19f18c105960ea891e826715bc49b81c50a1e152c0b281330e52087c391852f0e021cbc0e381bb03820674139828a8a1f14bc49b81c5043e04cc39487230dfe194c380856f0ae6177c2b681bb03821f8428785230336250449a8949128a2574289450f8ae215bc2b98bdf17ae2dcc5f5848d105504ce10f81c5126e14bc0dd81c10ade15cc4a68881124e066c082895b03ae046c39681330efa1f6c422922f0a1e466a10fc1c5126e15bc2b9836903ba1d1438d8bd7043e0e6c3ee884911f227da10fc165043e0e3c396c9270ade24dc0e2832712b51c6e0b2821f071e24dc2b7856d2222059410f8389071e24dc0e2853317561ac42b98bdd0e8a249c440852f0c421c6c5cc872f038e06ec0e0828b0f0609bc0cc920d0226235a10fc21f02ca14bc3978729038e1c8c4a38952843f0da449b856d0ade087c72981c51292250449b856f065225149d3421f86d207140b289370ade15cc1c78881124e087c0ee8673065223fc9d3850f97ba123c4ff41c5909e143c2b6893716ea1cb45d2836b038a15bc5f4852f037607042b9819d19f64394434484f8a1e15b449b872d174a2dd40b292d10ada0e3c5fa836b0ade2fa40a286b1046a0d443e58a6b0fae48ba287c9370ada1cb45d28b7502ca14bc3978729038e1c8c4a98acd039e143c427894717e5213e1b585710ada2f8433983290e7e509442787d68a1f15b449b8b750e5a2e941b581c50ade2fa429787290e4615cc67d87010a1e177c67b48698a1e33da396c1650e520704a51823b24a6254a0e2c56d126e35a43968ba516ea15c45f081c506d621a45f986730e7e213c3eb839b03aa29aa427c56d0ade2fa4358857317b2158c427862117e121a66b489370ada1cb45d28b750a5e) (ReplayFast.packedGroup 6 0x220644089551b920f9c6e3495587d60fb47e3490d921a373a4a9c0af015a260a4a8c1b92369186e15582a90c3525266f889491f7d253e8368e4c929b41b4062494b8532502a4a4c12d1d5924de10f8303055616b2486c12d1d25240e79f8f3708623ce2471c7470df9098e10a88e3118602d2127c01511d1015e117805680e7093c0398262905f4c4c3f2d43f051101ce039801d049620bc45e8265a20e12ba12ec1bf0372066a129c18b02fe02d2039c25d1dda094c0398263803a092c49f86190be22332129c25d0fc901ce039824f84ba1f9477640738496098c0618073003a1874a1f893f13224dc410580c10082093c13f8010849f441c14584b1037e06e42ae819a80e7098c1258073008603049b886090393175c4c840738496098c061882f12060974039824f04ca3c547628d931dfa038c0e48429087a3c3479085fb0aaa433a0e4c29913f501ce1258263018620bc12e8eeb1dde01cc21f8ee880e709744818d850496098c4178eef04a63aec13f81c91cca3bac07183e51dd216c40398ed7045a0a42417c8630496098ca1f9371202203041258263287e0a2c0dc81bf220e4a1c12e9371109e20bc48180411dda093c75f8d7f0852038c061861d13f643840cd855d13f1240e13189031bf62432496c7311cd9245e88384b0921b00ec600490384c623e601d822f2251234e02c921b230922f62f888bc8fdb256419d425d84c209743f68fe4839302540e4818300be07f2467c12b0169232e1a489da917b22ec30b405780ae514245dc2810b8a21fa2f4c5e91fbd22de8a8848091033f446e683e91f9521fe2ec887d91c206723f6c7ed10c717c4125861890c31b9c1334857909e50fc9b8484f80860302418c2670b5920be774824f1d7920b6006810e8fdb09743f6481580764e12409c2d91de11fb61268f428fcf54cc2ec4093812603023f2c2651e39098e1318e848f2b03d401141b182861ab40d8472f9b020ad4090872e8f1f231437d4775a05e0984788410d821a49ca3b9c1530a51149635d85248ed30b5416c8f1e8e6f03e4095473185aa0b6478b472f8a2a0c34396c5c10bb11ca6034828c8c7716dc01a863a84bf097c39446cd84be1b32394c6cd0b1e1ca2366c0e100624f7c366472981c2022496786cc8e0b03e405a46cd80622f3a364c67f28b5197e18f808e8c8f3b8410c8f288c6f433421346319e2240c41658f808c1f39a414645e985c23a422cbc2e11fcd043e10f82b681db03b40b4802f0b2e1dcc08745e59efa0b842e6c2c91f15171e2e382d5057a3a022e3ce8b05923d720aac2c905aa3d7a0a8c15502a2008a2cac3ed044e2432039c12d045601ca2b9c5850b0606dc9344571893e466a2b7c33723c515b631889171cc9158e18a882e8a9723ac9224533848a05548d0828a8a430d4c84f450f80be016c05a44cd805a110426644f78b6a456a25fc5d7261d027604e80b4825f073c193812e895b0b848e844a7884610842fb852888db222c30a442d816a238c0af4061a956363a003c00700c1104e00391d8878f001c49643b3800e240a1d2c0070b8d0e16003846c8643001c45d42ed800e5462155c00720f50aa6003917a835b001c0d64295800e4d42149c00729d9024e003809284d7001c3234267800e542a12dc00729a1095600393068447001c9bb421f800e46da0ffc007245507f600388d281ff001c07f41e7800e233a0f2c00721a5078e00391488393001c84d41c7800e17320e2c0070e0906ee00390f6833b001c4654163800e42020afc00720dd04ce003906a81bf001c39840b5800e0722058cde51ba2112c6ac408f91c21aa2042c00702ee41ba040c00700c20f7a037cae51299001e65381e30446001c220819d1b4e467c003c06f0446078c0478573272a001c1f38d18800f078c653819d23a2092c003872f038e0a2c04781331a86064401d8080800f001c641406f989a088c0f1808f033a15bc2b985b900de318c2ef8c59272a10a462b80b51b4e501c1f384590fca204c06f406f83c600e42dc81331a86001c62484db18ba088c0ce856d0ade10fc43f8da70fd209ac42a8c5309ce064c4408c64800f078c0ce80071b16183c416842d194e369c6678c4f18c5001e0038d4b00de03b40f18293006e088c0ce81331a86021421f84291a521e3c1d2815d26364922042cd2303c601bc01b829307661f8c3dc87ef0ae6023c9ca822308fa0ebc0ce81c71a324aac65e81eb0ede171417482a919be191400888bd194d01be1e380078446078c042806f087e10a421680070a1d0216329825480df01bc0f185b5052600dc1db87e320ce1fbc2b9808f272a099c10b8223033a15bc0428007043e33542ef850f02c64aac12d8cb103da17c42e285ad0c6642e43479138800f078c2da8293006e0edc3f488550fda1de43f187b904ce023c033819d0ada15c42b7863711f203ac1908831055642e432f929f03961ccc003907d0e6e3062042c7ef0ae6023c9ca82670526088c2b8856f054a1d6410f8d150bbe143c9558cb900ae07e46748225194501be0f185b5052600dc1db87e320ce15cc04793950ae215bc03780850162079c2f3815f02c620b43ca4163844611f42b8856f0a1e4ae40dd84590e51057e0f185b5052600dc1db87e910aa1f8c3dc8267073e067431b88f901d64cd485c865f0f2e1ccc0ff8b4e8163)) (q (ReplayFast.packedGroup 6 0x27e45ec849117e1313e59d86d51671313639587270ca20f02624c59d0bb5310e4688c39925e2f5c4744c23a4ca09da60cd5330bb9304e12d861898033fd486b8f1097e70f0423c4bef91a20a3257fcb011332129457f4bed8d12237a5ebc00d22492f3e27a84f10a9a13522e7c5cf068d2f368e89090977721e48329298976f2edc5dd8efb087237fa5ddc431086a381a5dbce011dea112c78549579dba37f421a8ed8929706dc0cb425f885e097a366c42f0d9913361f684cc8c0b00743024011803a0042485c07327b110ae23e842a91eb0de44a5446d8bda11b246ac53f12ad233629b890a863b1cfc18e48aba4f623d23d9c5a30f65217e00e88d48e77007446642a380e60a8a1abc64d06ad14ce067853287ab01cc455435b87f60f5203ac07700ea0d6a2ccc73b10bd0cae19593ae84d300d413443a38746166212dc5eb04b501a60398068878f062c0bf83c6975b3ed4713842f1f552d96138910690ef21dc8008e57088240ba214c429087e35c2214cfaf08523ee255acab516c9110e8008ff508863ffa5d2c4f109ea155426a40bd817a49d20b8c1cb02e12e761138dea973737b41138f128e170c2c38588c28e9f1d3c3f183b6919f10ac80d8e51086a3fda215c42b119d2e566de82271dbd2ad655a843d08863e7a5c7c27b06a609f25c5cedf1f0a3e62399cfb1085e38b2313c7330c4d237e38588de90db0e2c84f886c970b0a9c0a08784956b3ee47cc84491f6d11163f28ab5088a387a537c26b0a0d09361268a6e94ab3b847c28f9a948b2914189832714a92dce2198fac96cb3f0c7ce843f1f6d2ad63f28f9c95572ad4555837b16c92ad65558ab49197232c1b04b69839e2b5a269c2b309a60ad25b1c43901612b5e39c8ad696c34d4c7498eed05923d9a5a0cbcd1caa40b42208ffe94d713b407f9328919f233c8898a6a963f384c7184abba5aa2d3a557c3332871203e40780de95434fe45a4496392c62c7a54bd403056508767958eeb043a3732548c6db01bd0d5e1ab82b4813f027c21046378c6e16b23c4c7891ba929d65a08d9d04323642323c357052905360a6864694bb36fc1138ee0946f0e0c9d3496387062a5a380c7270e01252e1be837b154124ce7ed8dcf07d63f4a496c3eb1de5086e114821b1b35233e7fb91131c7d232e157833890eb0de41c08aae8a6314c429f8a9090c72d8c5af8b6524a22d8242bc8c3004602d407e830e88571114215843d1c7120560f288ce8fef0c9419888888993048c26447e59e9e3edc2208e288eeb046c1b64133826603fc2784731a8e23c4212ccedf04b23cea304c4231c990d6e00e8022853338bc21d8fc8852328bc1948a3684a32a9c29f8b6e849b29c452e831714ad01ce0398290817b24b439882d71d5501ce12580bd00e608bc14c87e480e7092c12885d70c1201cc4a5829905160a24067822d040e462c70692fd0499094614c80bd0496094411687e484a3092c14c9107278e08cc90d9107017a092c128885712c10a6643180bc849b3cf4126806084c3070c838828c817b092c4c88299017a1a9419b93c920ae01cc12587f70bca0d6c7a840bda0ae252c12580730532175c05e85d3003a098497e93710e42167e312865e8533415c12580730c124dc497e8299102a1dd4116828d23fe0a240dc81c301a601cc2cf824b10ea232c1fc906d1cfa030c9cc917722121c7c28491652651232e039824b2732161243ac24b261e4f1c55d916514e91dd6130894a85330a6482b435b86a60ad42d1934285331dd412586091196302414c894b126601cc125801d045a0a2414681c316d20e440ca8393019e4bf41ad82310622213c27a86530dd61a544b18875080a212423e93b696d3091c1a98b558d120c3a3bac8cb045a47fc25990450ee9205611788149197415c12586091196205411948cb83f6081c46544c9899214125a0c22704423ada59ec0b511860ce259bc6c10d7a246a59ac22321a928a65b58a29176d2c9e2da85b916823c8a4b3c3670d7a259a57ec2670cd5129e1a981a1094e17f2572c26704d613c2569c12d25212526218902084c301841308948958f0a041194abb904209846be4ab98e561c843544a9b8d7a1b044774a99a682067253dc5c31d9529d63ba947104c240541f58df094e71af41b3484b9df20f9c78140bd807602f4846884b28f103b67458fb31c4a3ea40768fb694d710a472546178556185a425c84b03c9299e36190ee94bf4b0430b4171820e05c2514cb8f14be0bbc5dd4a178c3a3d424afc6e512bd276e34480de80b70a24145805b12f1093e009824e93833b9c76382cd1cc526c685f84b0931b47fc258496381be1a2c4b146a39dca1a8c747498b8e8e09524c4c27f061d25e60e3821485ff0bfc06f468383421a0a127c009049d203e40786870b5917967be85e528963c7a4b6c96b063627021a4c9fd12e20d244ec44c78ca203fc263812a92cf1b042d64963874a43aa4b0c4af1d41232e4a5824b119630224afc6f101bd25761d283de8d131a2434285ac902b20541444781a1c21e022fbc5f701bd1e0624d875485330a643c045898e961622351c2c91ec11a7634e86a301bd256e5ce828885d717c42d6425185d638141288ec292b343844e748cb80e60da414b8299119507fe0ff818502f2233a499c07306d20a5c14c893313b5255637186ef01bd) (ReplayFast.packedGroup 6 0x3a0416f8f82858f0b141638eaa8eab2f643c087549a571cec2ce83469a5323dc46286509a47157c4824d1f93c627ac4e2940d1305346e9608b550675065e0df81b9032d341e9318d069a3306f41aa830e9a2b4c840d084f09a270a2439d82870e561c9c41980f526753436419828a9a0f1cec14381c3191f323c4194d05938a0a845b84cdb98fa3a8210ec21d19b533f682a81a109d92816068847a919f193c2754755919e281424187549867287c24e8c3281ab1b3c23840d181a2035267dd28b0cb533e67c28ff499ef4d648278bb899e717a46ef818699db0f0425745798e4215e2675d28b0a2512e638f84b896eb452c2ef47f7938a12945b746579f0a2dd42d4c5a90b6a195a0c3c7f7283505ee0c3817b016933a65b889c5093a2daa671c5c105512dd65ba8e0a99c3088c2ed4cdf803a231437f4cdb9f963e147754c1d91860c3a445c88b18c5149e0a7852698031c742c34bf38cce1b6c1d288f696eb10d4787425b84b618523fbc7f728410b0e5ba82c3058e465a161cf8b05863c7a5bacfe71ece0b2c7764b1ba97a3002449cb1316e917a644985e896272fcc60e489391263c5c16f8e6c94734f6c56646bb91122c6c58980b3147114b635d852c99b326e40558a9c92a736dc06e8e1c925b0054947409d918a1bf2040c007016a020406880228133026404e43e787ce24b46c343e787ce0fb46c440a992a602a249ac93512d90f6e1ed83dd0b364bc2543d08f1c4d254e4a98a868e5301cc39449bd9b7e26f47cd4cd580e62c7a667cdd501ba38f24dec3e91f49110e4b489bd137202cc4d5443d888610f421f90389997332c667844b089a3f0a667ce2b089238a25b9ccd5199e11245b94cd7822205dc003802299ab3e7c7e184311f5d334e33385ac99a302ec05c88de999f3e7421b8f9699973e7c7ce844f1c3d3326045821a998b145410d4a6f94f616b44758a6e9987038c485436394e609bc1b1422b844a08ac6c64a318222235a10dc21b14612bbe8178e4f089e40b2214c4291f3e53247cc44fd9f364f94770441f898a13f420f4a3194622bba4cbc99705422bea65fcf851f190c961928f5c98d331a46214aff8b8611ea190c1ed0641250e4a18afe9933297464c822b14b92d6e5ad9494997b088c2d6411f823e52ba65cc689061932d6219901e8c0317143004cb1801a0ef2330c91b0beb17d42fc81628cb719842c8865a995f0b747c74a43859e3a4a518c32714610cbe15e82d71f150c967dd82cb1dbd0c66034819c84370c9419783191485047e10d811e995b14ec50a4c99844a363a63ec5c30bb9047e08f8d8e98d33dd477682d31e3d310e7708f9105ba3f02614c70505711f9615b81a11851111622287e51f31303e395921e97e7127424c89ce97af0f042394bab86d60df45d54b69a4c2326249ec38316d1224e16e94888bd317a47754593a13e1202215c8930b2610aa467c49d181d10ae49e9005088e38fa1e3c42b119e0f1c63e4a6b855618524a5d3671df124be80482cb1ee122c672e8e1b1c11054e0a9809e8d2f401c1658f6e8adb2adc55584992301108e2118aa907062de22a5c77d025d1206458856c88470dec34b44138dce1b6c4ed43c78896391a0bfc1bd129501f60c68181016901e62408079007639a403e4079803a05fc240803b18d201e20bfc3c702fe120401d8665188505fe240803b00f2014c5eb83c7125e4e441fd84010fbe31242a58bf302fe19ac950818b08464fe4994417f890200ec03c80530802104c950817f029e29aa1e3c48100760f1c03c8c69090200ec03c840109ea062c95043c7890200ec03c8413078e05dc95043c7890200ec200807909ea0f1c9504caba6a63e4477682d51d25329e0c4817d016931a6950803b02ee060c2094a31862628c2261d051098631a42188e2289034e442404c27984e09ea20fc5f3083d328e9f8870581fa1c1264cd36d072912069448480928f251c7884c5b8c1a0c9c60544818902534c62d865c890312044978c992619327e55c944c993b007448d4bd597aa13d264cd4d322a117de33486148be717cc2fb4bd9891e2f62647c2b1061d20fe937883e991b4b0430a4c7d9c7610e47f5448fa1c227ec2478bda987330e424e8483139130e64e8848516f9250e4a1849b0932268a4acd3d72a3a25623fbc2c705ba3b42148c7f7155e0a424bcc25512f1106e11d839480a30144018841a928f4f947fa4481a51201fc240865d1c9a3234a6a85d1037200442d18a030c2912064a3848100fe323c2e8801d105e30e447888c6987301fc64784810ba22f5c64c803d0e4601e463e8ab918713266417801d181623c448d87b30bc9325e989873a890312044a3ce4d0cb9120603f876f191e174400e865d181612043508c77118d120623b91370bca251c42e84810179323e32e8c8d934a18346058341065a2172644cb8f0571320e29084f098fb1a7c35286a706724ef463b861528a631ee2af84ea98ef1a041554b7596ee271c2528b7498e3393c80c8439205931a68288e1e98cb15ec30a4561a46a1582631c7470dfd31860dc847a98bb3f7472881671d4d316e4c8827b22a2253a62cc747011d20fe41f80de98af1d2c2584c538eb213c2628d107223a40fa437c0b504fe1452198d38b066221ba2bdc59b0bb912062bd832f090123a68a8906c80fb45ac03e88e897b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c41fe83f5045a4a240f183bb14060cec3448d07002e09cc69181e0802f341c11e88c3191e005a2b9ca0709ae15ca503c5030a0a1c7c9f64a058e922314a464693a6b22e920b5c16b0d2508765328f551621078e00e80b109ca011410e81e306820ce434086a7077a29ac1c78914919700741f9846d940a12c20f1c0b1043a011427288cb100a1a9c34f953d03c20ce408a92af01e203cc187846d03c5232e1a0821d816201141de85d70baa08b400e8a0711961bbc1c788f7043a04549578eb8940f232c02284df09ca00742bc8a07131528e61508bf6944704440e24a0781ea22aa4c5c4b91a5125462c189510b0902c605888c9846201e244ec01d25864a5c5eb875491030d541ca48738e760a1c0df8a7290af48440c2817903c9203e00693f288ff125423f8497140d1dde01893f68cb347fc32c46ff9866126424d8a2288f3034423c46e38dc627442508b888dc7128c24f89ce80eb01dc03a8697847a35ca32ccd470eed10b6094842c8b53172c8e4459999f23c422b8d2a504ed07ce32c81f2843b184c371821c883b007484b841c8a231b9c5f943359eda0fa47b9425b9bbe2b52058c0b1066a096c1f282710f023a8219fc22d0e350cd612d827101620f94132425b84b62a5c19f425b8162096c2888a03066914461f28cda867f02c412d83e529c10cd611680b10c26096c00e83e5062247fc19a88ef1d4214440324335a3fe4d6430983e50bfe1764a2b85c30b8222cc144828d05525454440827320960f1ca618ba9147216642b8425b81620f9412d871b2445096e19a85a9067e16a405883e504b5195e275841309a916a619a80b107ca16a2032c06501a6035c1ee45a9803a184c3a484af23fe18ac06b820b10be231443086ff101e153c4394335866a02c219fc74b131502c60588b6282f737641658daa816305ec8b48857132e184c42b80b1003a1a94464833e816302c413a817b003a1d246168767291915b63a486b7044502c60bd8857003a1d2430986c5049630b434786a5123618cc66b82710df20ce42c394f1036a06e414382f90cae5064209889d022a177c012865d0b5202c42b646578e921be42c381b50c661b14a0c8413113a04542ef80250cba302c5db86570d2e33cc1658d3699e7385421c8f6a99af30b40bd8749003a1d9c352948c985b0d0442bc17b1406215c116922290af175400e88f70bae08b40bd87490c260cec34488570de61914a47830e90af00746164017802e215a616c7490baa23145fa82710df20a1c0dc858697eb1d24a464bd98306335a5b1ca9716370d0411688ca94f729eca7a85d88f5b2fd429c8c2c84b70f0c30a417b8f5a05ec12d4a978d4e262e34f8a6a9197007430f47ad803a08b40bd861f91e218520b5c16b02da37e22e7c4db0ca102c62d480b116c610c46ab45a9844e2eda2b6cdf50b52375a268c6db0dce0a4a209d46d09e90b1e35286a70ba6337a10ec9db067505ee0bd91c5043905ee10e817b132e08b42099457058e09cc14442c7882608b41c78277180e0b1a209c38f0d4a1a9c2e9855f19bd0b1e2ec85c1096a0b1c1e38d3e858f1b8437681ac83c741c40f1417b843a0e3c00e817b06821d9c3528c630abe0872158c4b107f240fa0bdc21d02f602ec05c8613003a175447b8d790bae08b4202801d06761a24461830f213e0ac4322802300ba094c275417b8c26087400e85d511ee35e42eb822d080a0e3c13b8c07003a092c8ff875506761a247bb8d6921d63584092830f0c8a15e40bd85e91635087610e86b9058e104c2f08e690375104e10e82c708260074309891b09a20e2c8f744d18d720e2c13988ca88270d04163c21d071608b411d91ad050d087620989970826184c1a086a50ba208741398275122e101495090972162302c88385cf0eaa0b1c0fc8f770565087620983410f5a101400e861312361d9c35285ff043a09c437c865d220e173c1e38b7509a2177a10ec4050496318c13b852f152e262c30f93ab0cba18ac140856d0eaa087254bd05d181647fc3aa8bd88f5b12c400e841306821d9c3d6862b13151eb619c8413803a184c1888a97096a2e9468f83370d121eb4a2b85d912aa104c2ce8cf29a3f2a5c5d284b5003a184c1888d1f04ea425c3d682b3030e35c636d86e70446334a68fca97174a12d418893551a3d2f662f49207030d1eb65ec87ac952f2a5c1389293003a175447b943b122e0d1c2024cf7a20e1d5254bca970baa00743098cd319ee35d46b8848099ef4a4c00e85d5152e184c6698cf7128200742ea88f72876184c344822d055226346b084049af308b44c64d75845a1bcc4c685e923fe1d5254bc5d7049617fc18893ab112622246ae8ab71556166473f428585da0a1454b452d837a14b2267c73b099e35ce4198286858f0b1c7488fdf059a3d9267bc4eb213e0b0a5d2ccf72092127424c89ea826704cc5d24d71a13e13ca6b4d0eb0519359e4b294249abb3bb48e88fcc9ab3441c6a5c28b095e06e4a6a4d47a0da42a24cbc99705360a744f64d43a20e4b8481f433f88260cfa69fc9e305422ee269ec1ed04160a0443e4d379fe610e47214d3385422e22518c113146134c6150896a9a5f2ddc15089c69a5b0a845c94d2b81722dae05d80228f5b2dac5b88b6f04a21eb25eccb5d06de2a9a2e7c5cf1a551e06883921b0e76492c14342c7858e) (ReplayFast.packedGroup 6 0x16e92e874b0d02016a158d2970561240e1698c0a91e3184c43e48d58ba2197a465c1db075122ee7de8e2708963e6a1f3c2d31bbe3d8a0a3c3e7028d1eb691482d2883b4a8420e46bd91aa1eb21b1c6bd06c51e4e38e879290c70de45954795803a23c2253c1ef0f290bae0f682ea86ab0d5425344c78386131a397c6450e5d098e0f58262909707ac45d41b18a7606c2042c1b5010920ce4258f108f271c9c323406380c608ca36ac5d50b591b3e4df8b528af3396c2a7d41f1372124459f44d582260444011416b82d631720cdc19b0292053c26a40b7816e2cea27fca9f054225fa24dc539153910b6034895a85f701a414441978936313a060c9b905422d32059c0b3132203040598812818302cc060819705f624fc1168c9685f724fc30e8f631bbe416c493931305f6447c38f81bd272d0beea1f86192a66007449b82fb04650d163a4854f0f25065e0598187858e204a060c0b30c3a065c3678183008239f4448893f121e46fc6ef93d5032215e400e80c11196281c3aa8187102503060cb86cf008202cc48793d5127e187441981830082224444991bf1bbe030404893f9032215e449d801d0daa10b4275833b14a234bc481809309fe11ec25888631eba0d147c746d5a7f239f436a4833832e1b3c02080b3127e187448793d5237e377c7b18183008239f4060809127f224ec00e833b085a1b5626a8c7a8d9f065c05986cf0902204a367ce7d127e187436782b8893720cc36a849b137520ce4dc849d1699204e03994e8832f02cc0cb881300e60b0ca744813927e18746ef86cfa62646fa2aec2072701065e0cb833b032e02cc30e819f0aba0b4c44980b300e61aea0cbc6cf068202cc0cb8729840e1ca2367c0b3132202cc98991e28bd320cc468828a838b1e0c108872b11bd02ce0f18905016617a40e28813184605dc0ef85870e42410451841c5838a1ec44828893131628846118273220e12c47dd8f8f0d9e3eda4c5c0b30bd22414409c191184507162f48905258602cc7b18ddf01ea416c11d8277245a07143928cd08bd3241496192c501661ec440981df131609cc05d855b27ba17a24c5c1970021204e169889317ba09cc61147b1803a2fca16fcb7906e22d7a169c2df0f620b4c4098e6485a70b4c1688e72920b078c48280b3238a007460a8c0b02ce481c60b82730322010468981c5041603dc4c54c1781664714482801d182a302c0b3920717e6092c1f28c1709ca137c8258ba91315305e77091d11f353056482801d016647147b192291bbe059c6244905816630542ae8579120a09cc05d85e8982b00740598bf318d2224c5ee82731a452fce148816714a12aae555918905a60b5c7754bef87f211ea5dbd13918921cea555d189195e3b7a059c0b303c631a460545a59dae47447c6430d997e3b5a059c01d03c602cc0b3c30d23c647c4392872b0be2276a059c5a503c2078c0598f6302ce2a8c88380d704762892551c4b10eaa02f20b3d48523de48a2059c5a51126222452881e3176e2f74139823b1d1a3e447138ba51556059c0598aa297bb092c13b9107250e12c47d48e8b1dbe3cec87e8fba976f294410b81e3290a09dc11d920718461b147e08e271ebe3b840188ceb25611ec616a82cf05ae3a522d2c5a50f6221ea54bc309060e28e638f948e8b4b16940f187b10c2a17c48f145a58f6229440f192c3003a185446d85f104ee425c15b85a5076a3e42502ca3913f91ec654b8a050f612ea62ce885e85bf3f047c882df1d1928160f18c428f63302c00e8891140a06e431487b0974b34c45274a9783c6184c00e8a5105221a24186d1e3040e08f4119830d00ee230a107c20f0619289638282b2858f0b1c1e6944f1cdd1eb697287ac931f356c0278de892f7263c4bd866d1449222e445849d090a305a445cbf909222f722cbd0bd1a45028e0a580a285f70bec15542c79d26165c77641e383c6005c163827111162a5c3fbd1072852352a371c6e30fee2dc254bc88b058e09c40f182651405078e4458693096a02c41de800b058e09c40f1824b220e4c34766488b802e222c54b4a219442275253dc9ff05422fe2510c2a11719222e163801701621be444583fd2a79222e163827119ee222a48dc4770ea9222e05880170c262d8c16386f903c613bc2e894530bae2882163c0b1058e18542f8942914f6078c13b80430bd34dc4145825d017d0b1e53d8017003a184c3a38cdf0b3a0b1c48d953d1116488a163ca7b03c602c400b86130e8e2d8c66f8ba50d2617a41638c0a974b167464e4b8988e61d525b1c3fd096929ee05880171712185453d874b18ee0ce45b185d720fd2d8e5c48c2294f702c45c486150be229ec00b81e316c609da5c4c5590162005c53d81e317122d8e5b1907e971302c400b801d0c262384370874714f6078c5c483bd09ae1a4c13b800d0bd2302c111833704760acc6944b898162005c53d81e316c70fd42eb8c0b22a21d542f44a7b8162459453d84b504ee15649324a7b87fa02c2539c615258a4b0c478951700212996157873a94433a7c6054a09930214fc4e74a0781a20f043d546cd8b6e1b3200bc3410162078c00b83bd001600342ec85c10b8616741e1861528ae08b400e82a909de2fbc6a78261037e454c53d84d48c3f187c24e84851829187e51084831411005e116801d0c3e175400e88f70c26)) (q (ReplayFast.packedGroup 6 0x2384362916900b60ef4058846d0d1e23bc31982a90496085c02d84b50d2607cc315827705020a0c11988d3073201420f9cfdf1dd63f2c2da81f28dd311b41c7805b03361764a2b94e30b820e3c42f82a9209511b61c7805b04e611b42ec94570b8a0a22236c38f00b60ef4058861303cf007462c419b871e231c0cd827300b639a438d82888337231c05c80bb0dd20e3c00e91691772066c0c8818302ee1c0446e87df0bc2176c2e1811103ce138482f8945219e11b20cdc38f0dd22ee400e91690336198c46888dd803a237434d86a502c6067435c87670b8a170c349807f0e5e3a846cc904315e1237634d8747096a12c43b388dd01bd066e37488c7177200743ef8c49289a176c89c86dd0b82170c05d838f003a02e49228bcd033613b25e6c1b905192ee61c794d6976f12c41fc8d42972b059c13e48c7871e09f446385e1071e016a463c01d2606184c47086e901621d1c3548747003a1b6c11188c68b43016c2d046e9871e45a45ca855f0dd202e48b2907f00b60fd4a6b870109ba19a482f87df052210942398bb18eaa3ed2374c55f071e348c27480450e06059c1de46dd8dd21b741338cbc972b0d041c7801d0abe1f843b38597a0fe165a5bdcedd08663b925bcc01d001a005473e891896af15a42b38bde96931bec35a86b311dd2cfe96683b896671e043414b318342498490944fb89f62b5212dd43b04b52cb63ee839a965712bc2c24b27866e2c4e34091e4961f046c90e4b0d87f24c3a575ccc905212b9600e887c953f16dc2dc8fa080a33eec7d18f271dbe38942db80730b7a014254ec2eb0cf6497c961463b99f618ea539c079045e47fa120c27b176609041ca4a6d86360c9c5ab4a259ff23fac21b8ff69443112490a47018e421c024a3c947143b43a48174a078226066402184ec93c7170c1fc8b7a920f153426289070b0e1c94a0e49bf806207d2248cbb913c612445d8499f95ca2f3a4c5c0c3282a12d24b8d3a716990bfe8ff862b05fd2176158885d0896252a249c49312e22cb24bfcea10b3125ee21b8fec92e32ccc24c8b30892725c42498495169925c659c849f1675258e3418736918314fc24d413389ea094c460813292af2f549704949a81e2ce21d0cd51074236ca2d0c5e10af616847348c6511c20aa237ec7210e4e1bf249dc35314490e961d283e0926f3c1c77b491b8e7e2c3c3a08b0c8b4316842ee4905964e43d247ac01d118a318a285c8eb0a1501960328d4286ff23d41bf4829a51e3a822e3c44912910dfe1bf89628a3f171c414409f8a3e027a45ac0b104f50a6614c8e36913b498445a488b8b6e42d243dcdb31b260b2c6fb4875a04e3c341658f7a89372d2424d8b3890bb3e1c81d82cb1e351ec64cc89a30c0e269a399c18f29091bfe7588d870432365a341d2050d05111637984448c3f1ca419d45df8bbe175c2ef81670c3e08b42ea8a5f003a199c46d82eb05111b3610391fe8c3f08ac05986ef003a177c2ea88c5045a059c19d801d00d2276c2f8828886ff0dfc43a45df82ce304a2e8c1790229111637c80b2845718740b3c22b0bae016c0b388850dde1be4138801d088a0ff42c191070eaa2fcc7da444587ca092c02d82750456085c0b386f9110a1ec445d84fc82cf08ac2eb8166835b34bc193880882cf323402d822b16364a5c10b827502ce1ec47138ee11f561b347e04167835a016c1158b1b088a059c10b827504e23ed48188f1105ae177a0d6c05b163611141fa929702ce09d400e81ad0dfe227461c861f0f621ccc32a85732462222c2e846ff9636059c3d88fb48bbf393c7a68f110cf210049aa444596361ec4222824b07ca2c6c115821709f9111658d816700b609d4138887b0bbe1ec4222885d220e153445f45df8dfe2c4c50e86550bbd21ee58d81670456085c12583e50f622e2a2efce590882400a0d6d2c3252e2f5a0b3cc8d126e12a448d81ad00b64b0c11583fd0dae0074104816720b6177c1ca90bf0e4228c22efc05b04e2299c2ef83e50496016c115821704ea00745f9890510f613f249bc05b04e2245a0d6c1ad0161246e02d8b1b07fa323413884f5122e12a42a685df0456007448285e502ce3452482c05b04ea092c1f2801d1a5e2f345f98f9a90f7255c7c28fa105963d5a158ce591c320b2c702422b80b609c400e890504561bd430986ef011e2eda115c07900b608ac43d8271056253540dc874b050e1854a148c770c0108ae02d8275120a0ac4115887b12861854a1485ed02c64d548188f111f6a0b5c4c9422b856224141159297123508ae1158b948563007443d82b10e96185463b8a72924f1a948ac490580b62214a1486150bda0d0434e81e2910b1bd40f141ad89d2078a02dc01d00b622140d686130baa334a0d6c01d00b6221430986db0dce241447e88e103592416442805b0dce1b6c6704903933e0a845844885910a007402d866511a2185446ac5ed02c52216646805a901329b4150897081cb074c07246d7880608ca35ed087288d01be35e806f159a2bac29b8ae287af0f5c902445588aa1b5c40488848ba325ec509405b8166007402d86130e8e078c46a405b8ba2175c961861528520bac2f681e300b6175c48285d125860baca14890307ea22742eb81e31556302a481c2770162240c0208d0d0222425a482c6150bda174496182eb2852175c1fe80b10562) (ReplayFast.packedGroup 6 0x134e15387db0fae1f143e582f123d250d216fc0c9035a09341b488090336041c16882a1172e2e9c08c8141054e03643c2870d162d0b460cd8965035a09341b4880913f60b7c4ec89e1170a50ca064c1ad049a0da440480b704760e244e99107051225940cd80c903f60b440a589fb05be27644f994330ad61f6c3ee81b30f8a050c17889f7054a299a168c22f0cb9093640480b7049a052c269819b020e0b441278563084622cc4a245639d2652145ca921085a302dc126814b0cba1cac168820723c60c249cb89530476048401e8a8a85a306b440484d30336041c12680b705420dec5cb82d119ca0464a4280d923de2e9a269c0b7049a052c40481d30cba014453d89190542181439587270c56528c5d38957172e4a042b1831717c62fdc2eb84d292af081c9cb8cd112a600f40bf460590120c9c05b8051049a0a8448c8bef0296019c32e801d049e255c302877b172e1b348f8875513623e3a4abc24f1461254e10391e3047a237a48cc0b7069301441be8a7a849b02dc126837d06f627fc0288984849b202416f824d00ce0c9c4fd87431e090b7e32e8119023627642ae89f4849b202419389fb0e8602dc051819b06f62c5c16887d7290a1f2c13b865d046a08ec4f0814106960a9c4ec81ff840e08ca0a5c0a303362024193837b02960b44a4289528297028c0cd837b10120c9c150810712ca19740a5823b174e08cc0a08207172e046415380d90f0a1c341cd414b8146066c1bd8809064e0a8408389650cba441c8f18bdb172e15ac065811901b22e9c1c58bef02962c5ca4287dd16b606cc258814317d6299c2a68b3082972024051819b020e052a0cdcacf054226120a5c1ad1d19028e051805103fe288c0a5874d096212d49d0910701ae066c1fe8afd12ad052e511805103fe34bc32e814b040e0b7c1c4824d03f60da41a481ad0412028c00e81df123234fc257806b220e035c6b5893b1b52360a48cc55b03be2dac48c83bb8776011a5b5d1652441288e32e814b040e07fc0fd82df06d20d241c481ad1a5e028c5ad826f1552441c918875485bf07fc32e814b040e06b4697820903f6028c0288a7b003a181416f837d1b6e3e3c07183488c0b077c2ad912f237a2dac0cf42df835a34bc3a684b12742441c11d82df05da211a0ffc65d029634bc051925b03fe496c1058207003a0b4c2eb8605063e1a4c25a81bf04fe46cc55441ff8cba052c1038d2f01460e242eb8693096a2aa20a5c2330cb9028e32e82330cba081c104801d11ce28c426a8a23234634bc393862b0502052c05188bf0aaa14a49b784e103fe1eb2621c24d148d1a5e00d869698674e345bb4c2d872a185413e4c2386f60dac56791c5174d1226251848913e52aa605e92950a3d29760398a5d09f90f6e23183da8c2f1a8434d85d3055623f430b4a298de62e04a1485ed02c63232510ca21203a10c481948f587d24fa222bc5c307ea177212fc45704bd11d622c8aa885a3041c23a42bb859e0aec1688e6086bf08ec1af81bf14511d3e11d82788c370ff473445bd8d4a515a23ac3271d0d0e7e3a3869f013a174c47a81e3287e186a068c0d108e9080e1cf804b07d21d3a099c04b0b7a0884101409b8316025c28d929d0136168c0994c1781c626ea35fc0270d7d123624693b6982b02149084c1383da2342510c43f14412bd63a48af486ab1b041aa4bd9a642346a5d5c04117b122f60f688bc8bd300742f442df97560b7a5ffc49d090a2efa5fcc66929f92fce2a694ea95eb1adca404a958626275a1bfc27d06fd05b67c880731f7a389c0b684fe8dd31ba457a837b152902de03980b68b97141c28285cb07bd29865da84a6894b29844b784a514c52fbe3a1873917f102a630e84b522d202a2554d2b921062aa25efd0cd11d92f760b389ba97af085c03c48c188c64a1a24dc3d907a5094ea2b85d919c64b1202ad4792546014c02a8252818f13fc24d88c1018d2f560df81b9033115c69708570979b070c185951697531c9c9b6936296bf15046564affa8ae2bfc2ec4af183221c0a2cbc6250b2d2b4e7508a44956b1a9419d4aa1a2d22a822e8c33718150bde7c28d831db60bdc77340f381e61742559c20722712aa6018825725752a2e6c082d294370a7450d4a29a39a44824a3d45723c925164a28ab306d62aa24a2c36f06f62d7a46ec0691155234e0398227216908a611482d515a5231e37a8a5e8ddb01cc07186ec8fbf0fb45ff47ab845e01e2380c1670bb91bb61f590b483cb1dac85340859282014c004808503060792374c38306fa2a2a370c50f2a1918ce357837721cd165e35a918c88db32d481c42c99d123d6c1648edc80b709fc13c4051871e014402d94d6813b00743a385d30139066e5f787aa80b7066c1c7805104f2007402d85d5047e334a02dc05103360e3c00e805b03e617d413c405b80a20e3c13e855f22d21a4c25a907f0bb201440cd82170496016c11885c31d42251a02dc05122d21a4c25a907f0bb2170c2e285c119a2016c2ec85c50176515c40788aa80b73a845288ab5145101460cd838f003a184c02886e70db6016c14981f38cc623ba028c38f00b6165c058805101760e3c02d819b03e6412c5d482a991ea17620f9c38f0dc21bb4111805b0dda184c00e808f0bb101468b4838f00b61a4c25a83bd01622aac374838f0336174c47a801d0c26))) (q (q (ReplayFast.packedGroup 6 0x9c469a84d71a8109c6044824b0ad6159ca97881f10321de43d188012a6e105c2c7827118ce089c4df427184964c644328c9304e2322a0f3c1670b8e079c00b82530b92342a0f3c5eb0162079c30a45eb849617bc2f885eb1a063304a9b88070f6a21e22f5c0170bde171c2e7c4351a41173647592368b93112c6a045c784ea317a2a5c225137d14663d1883c84eb152c13a824b09a604e412d80b10b8e226c44c88a5155621443cc90672a6e146444b45c782ce09922b1c74b1241152e26984fd8c3a13f428cd107250d13f603980c30ace159455044d380e609cc2b280c104e650548d4448f84e6262a240c7572a4511b62d892f2879315ac2b4804b07d20f22207c433081d11762b5856904322402211c5c712f640021d9c46d1ffd0e7e10d871705210d9e20184b483cb441c11f884b23fd01de49386eb00ed00168e5834f16b60f941b383f5002e07940028dc31b7a111c6a941e59dbe37f42238ee4800b3efc01585b311a607d4002804b0f423e8c0f28e2086cf0f94a658a5c86bf012c376434f87ca0ff451e8a5c86933b642268ee4868736e49f28d82860f2ae42f588fd2851073695e827a836307340d842f5896e145a179c0b104f90ba6003930e85c7223c00b42df889a005a0ebc1d72891071e0e385ad11a217f2168c23313210b2e034828a8593095c43c42af93820abc2e68eae855f0b2c492424f93b6172414088d1055e259a03dc24f00f5036e06d84c52609096e0b3907e835f0a041d940e183da198205bc54103a2469c86f8a7881470b5c7574077966a1b7c4934017816e028c0708077140a20240ea83111a5e06bc0cd87db10e21a54026865314f6005c5dc41cb80161a5a0d7c34901c105be1c4874e814701dc18880a301c2202469781d5245e29ec8b491c502de0dac61182a113c105bea19903d17e1028e40480e124b6028c5f882a113f1028e3ed87c5014634bc0b782f103f606bc39c87dd1092072a0b7c0e1054a0a9c0b7824d87120d7a0e5d1ff091e4ed20d7ca7b00a203820cdc3332849052e11a943481c3066c0a586c501c234ba0a5c0770cba08b43ca81af1a5e052c6168395212e37ec1599183156a12020a5c19b04760a24393814b039506be0cd80770cba0cdc1038795101234bc2118107035e08ec60181ca835f30b41ca909721623a4a0a5c0e1070e1b1403b8809035e041c126814b072a3a4ca42827c82971b1403b81af0296197411d910704f64a84a4285d71a7e12bc3c094791632068483f84f0849b1a9403b41cb81c21b140e580770cba093419d823b040e2094335424d81c21b1411d8077035e096c14380cf049a460c13d425b8cba4ecc03b424d849a3abc0838808849b195461982a113f9072e03b81af0476274c14481bf019e0d9c13d9183212e02fc97a80430f6506be58d81e328521a72070ca7b01c20e2c29991ef017e01dc02180b129410386070816f93c20a845d340e181c205bc0d780a38296028c4ec41af901206bc19d8076835f0d0c32e820709f6041c1b981af17ee2f943a18164835f19b45f182a113e905be12681cf06260a9c1b9814100e6072c0b789fd0cea4dd4a129279035206bc3ee87d703f61c4435888110f9647fc4fb834b13e608d45dd845d051211f43aa865920f105be0a0837303960a9c039816f0fba1f5c3c288110f9606bc1a5920b069e08d45dd870f0e22441c17981fb05120a1c32c81bf05422fac5ed94090eaa11720b7c37302de509428c41cb854e1f0c3e087cd0fae0d3c383839a82df0a9c1b981410cba085c0e5810702320c6c3c2825b0f8605bc3e680d90e260d3a12dc2f50e122c5a126c24d00ed05be153837302821f1c3e1878b0f7a1f340b7934705c6464c1a5424d90120c4415382e906e605041a1810702321e1412d8311049a072c1a18d3f059201ac06c8c3718de203c15942c9a86627ea12dd2070cd2078c32e8669176a1d1c00e88ad14fa165c2e988ef0d3e2a6446285ce849b175c32e41ad8cd20e7a070c373028203845fd814b17320c4c1538a7102321e145f78b168297197419b807681c3073c1a1839506e6197439f832907361f6c3e280e11732081c53881070cda3a4c12d8be681c31a3c1a182e9054e504c62140d3948e0c4c52b407780ee34ba064c27704f2059ca3c40a385422e5a03bc0d3049a02dc051838b14f60e244b28077035a032431286290e420da400e82a1286627643ed88710cbe27f433a93c281a7093405b80a307162fbc1c4819b00ee06b440489fb172e052c58b811900ce152c3ed40a38cba028c11780d2814701dc05b80a302960b42069c0e1019201dc0d6862b0e421cac12680b7050e034c0dc82c9095e51e4908827b155229aca2f875485931974944821700e60b22070c0c90cb206b4315824d016e197410b807304e209bc1199289272a0384164c3e509f9038603b81ad019218ac1268d3f101e12bc15980e10507215c39140e195521a8c1648489267227ec0708e2080ef0324390872b016e197410391e320ee0c249cb895304760a0c563812100ee30a46c086a929c5032605b865d003a032414ac20723c647c48f28795051a08ec34281c304661b54183880f052903261268369101202dc0d680c905be014453d856313f627644f081d509a650ca2b1c0b705be014453d80c9035a09341b4880903a60a845cb8ba7250a) (ReplayFast.packedGroup 6 0x16b447785c51322301c13d414f80620f9468583bd001600042ec85c51a9d02262f792970bee1342000c0331a1600c41f28c5f034a02240008d270dea1854a1485ed02c60f0a000c03309d231e42718d2502d201cc2279289187a0374000876b0f42533c64d4089806613a404484e3029e3212044c0330ad6138c26e80891a72548c40c880125ee54dc6a68ddb199906960198d0b09d2317c27184dd034a053c2b38c7919ea326c1348d1c834b159c6548c8519fe09a469c414f8872005a06dc5c503d617742ec85ef03e61852054c71d01b5013e379822a8063342c4358031006615ac2b385690aca013c054852f04460f3c0d28bc7177a2f0c4918931029e23b41e0819907b231820d2c52f26ca00cc1f981a4879f013c9b2856b0ace15a40ef8199029e0f3c1f984a9221249a45fe43cf8066159c2b48bc109ba304485f4223809e14bc9b280330ace15a42d783cf03be0664871814f0952088c5e043cf809e16bc2979365006606960d2822389ba14120d2c5690aca30841508a0c815300cc2718d40809f317c1fe804e80db01b43fa84811a69013e01984e3077a1374007804f190205a46a0404f8066138c2b585670ad2159455e8ac3157e2b042e383d90b5e1492018c033034a00cc2738c5f006613a41e7803118be088c6874031806613a464a8031015200cc02784e91a1e103c6818463252e2c84288440f849600cc21c8411100e1db45088cf11bb61e021e7cc5f07f2013a111cd11089e005a027c033009e13a4680404f8066013c0d2c4e91149013e019804f081e1fe43d183cf1a22069468185ef252e2e0436d86e7003a088c5e583f116ea1194430440f84e201b465987ab18750f3e02783cf1876100c9af8ce7192a16cc039854a879f013ca678c94834b00cc3f98801082210e42738d0e81df059c863404f89d200ca00cc63d01de0062019c03318be013c8b2886a80db15ac2b49520809f342c027806d1a81013e652804f1a9200e46a285b503490d166a081e78892005a0d2c449167e1512036c06d1a15026e04b809503cd01b6036886b1a92026c620802d068a32040d283cf220213dc69a87e30a361fbc87283c908c6345a1e7c3e507d209d468b4345988200b40278d45019a1d44690429f805a00dc61b427588c6278c04f84ab0b02001a04dc06d01360f9402a41a5809e35146408d21006e033204dc04f1a8a21ac036801d007635240d28c81006e44040668d35013634820d2c1912909026e04d841c819b103c3ff93fa80db317c019c86b068a0b7c0198d0b068a35241e784df00da319c64286cb04ea20f441c883b0f46216443388831b42144c7498c6d0a4231ba036cd49068a11b46858033079e137c0368d41068a013c6a485690d96113c13a883d10721e8c42c80cd1b42322c97084c515ea105a036cc9b1a4a31e413a8519019900ce685846d068a35240198d1d2a5e207c40c87a3106e09d469284e518f2033464d40339a160d140198d490ad215942d781a500da0a7c2dd8be1089e35042b485650aa6163a2ddcd350a0a140c2dd81bd0e4a14a42728c80853f16bc14f85c7a46e1c7c483429f809e2bd41a28d490ad2171c14f89f51426181c507429f8ad217245f38be30d96153414f8d3919524aa496945c981562b843038ade8b8f15440ef8c0126d901b62b3856900da2d5c60d8a0b0c16181c0558b43183e014456d406d8b5e01b42e385670b5e01b42e480a50b9a139428281bd14d225cc3bf80ab145517362b38d39195254bc5408973103e0a7caa345c9889e29a22e3cd350c6a54bc40f87a30a0a140c0db871f0d0e161c27285bb18ce31d4018881b25a609c46398217248631aa2ddd52f103e1e8c0668ca4834b1fe43fa87a30eae20e4a978275034a34e406684e518fd01b691d85670aca2f1c5cf83d3185629fc0368d170b761fe43fa87a30eae4b4ca978ca08b771c341388b4e8b1f30943038c20898b13145f3446d868a10ec00b44178ace15a42b28be1098a2fa21e7c4d71a1509c62b5856927f90226044856b0ace10e441a82708067013c0198d44868b013c6a2403387fa00ca13ac44f0a8900ce68583f91a2e0f94019846d0fc61fbc20183c91881069665484d71941013e13a8c5f009e431c6a483451a1616d40d283e5115e34821a2c86b07fa06920f3ccc12a6e340a0d2c1a51a1609d40f38c5f086a005a0f3c1e71a4109c62b38565087254920d2c1e7009e09d46a48567068a0f3c20b889704e2228426b8895113209a485281a4882f352413a804f03ce0d140828569287e0ffc20b86190c3a0f0c2f681bb0e8e24840308c9105b2292a20bc2e1082e01cc43244178f3e215430c861d0d8a2e8432d43cf8c32187460c8c4b07861b1410b82e10d1e18ea1a2c345217a311a1a2c56b0ace42f463c8c670c32306404485b72626178c10b8c6d082e095c3bb880684e3159c2b284390822200c3ab883904e25494453427189be54bc44a41e78bde1864027cd4904ea079c435804f0bde16bc0b383bd00164c3449c800f04e20ffc2e683cf252e2d941a243cf8ad2159450680dd188109c6435824b003a059c1ff8c350b5e315402585ef0ad615a41de90bd0016311c625930d10ca11943cc87ef079e16ec43f8614809f09d462f81671a42079c6a4886b077a005c1ff843904e2013c61f84d7188909c600b8439217a)) (q (ReplayFast.packedGroup 6 0x2342000c0010fa503660009282818b000406c40c180021e4204cc0010365023637586df01bd00c6028807322d202340cb916900a201f4018866918121cfc0398b1f1026162c329801d0e7a15f49d3884506d621c418e809905422ca45a38b25237e091c1eb4099806219a402889b5135626b409491bf048e44b4767408d80a245a40398493006219a46048b1f0ca601f4311919a80fb01cc0604065894e1c2a018c03100a201a2018c05100fa019401880c523ca081c89a84b9071a256a03ec05122d201f41b4838d011a02645289505208a01cc22182a112e10266046807d071a014403280c5003a1d1c176811112aa256c33f80a718a254441c6895b00ca45a445e828b037e06e404c80ef033102668b484b5031e42f404c41118e8e2d22046c0c50bae023403e838d00620144032916914a204cc0c7920702220fd48e58c51032e1aec25883248267294403e838d00a2019409982b3056a006c5bc85a323ed04ce0188051055e204a088cccb002d023603e838d00a20314377895512b60bb4105808d14a245a449f868d022212c49899106822300c48b494f92a221d549fc8fa9064a01cc088408d8bae031203ec05100ca0314381953300fa175c059407d8552019603e808d08ee0144032803122d21d54555881282231e3458a408d8aae4d14042d107117d01f62ab9169176e446a032c031018a45a41c7838d0326065437c86f1031a021403e93a100ca257a03ec47d0dae175c1038a51050a472c15786ba80cb063437286f1071e155c8b484ab220e47fc6a180650a0201f2042c38d071e47ec8b48193071e00c45518812806304e4088838f0266021401880c50abe4d0404681b927660a32046c1992766023209cc111071a0e3c04280c5276610b2099c03102220e3c1c681950266024409c909f109e13ca09cc13302220e3c018916900e6204c06b8579284504ce088838f010a187c0624111806201440c340ffa3620cea077c98b0d263a7c40940db80e6065a042c0c5003a01442e9869f063100c606d8085071e00c413e408581b600c40629169010a1bf4077822d002e0a248ff84b1129d03be06d808509ca1c0a042c0db018a064c9a0822d010a011408888aa810b031411680db03264d041c68031010a0a2206dc0cd00a24c4c16540cd803a239a04cc3c7002d01f61c6809904fe2b4403e86fa818b01444c840af803a230a04dc0c5002d021688e82e280db393400b40338816005a018c18f15e100662e583dc8007108c1d94001806201b46a280011a8221ac00180330032139c26c8c81010a00dc23180cd1a410216001886b07f2170c364815680db00046a08a2900650006001886b002e000421884491a4223046a240038006345a018c0030002345c4358d0b07e641fa00cc5c325b9000e01980030c8600c400c8057803a236c027859b0b824b141348a90809f236c2ec88d50b59006600c8d44806300646a28001000e059c27e400784e64c4a001c019000e000c0008d091a7600c461f83c90fe6200402780ef1a3a54dc2698cc6809f000c0038d09006230fc1e487f310021fe43af8895000200cc2478cc7026654dc65b80db1a3900c600188950262328422e8cb68033000c69a886b003200042018057006613641a2803309b20074000803b000e159c2b28cb31a1e09c43fa87f31072200404d948b2706057425785470a9210dc3688d0319e2119c653818902fa03fc48888c3102900660038d0b0b62079c00c8003006600c414f83b70fc61fbc1e48c3f09b23112018c03309ce138469c4019800e342c1f48c40800f00cc00184dd1a69000e0008033096e000c43584e920fe32041ff83e500da3102001cd0b00061f8c3f780068007159c2b480312a46006425e84bb000616441db83e507d200046408c4119ba01048468085094d00c640b8753000f0f24138800110d6310465d840300ad00060198c5f000221ac11183c1000e345c0188c812a46205c3ab87530fd20f24138888d188232ec6a2840301b500c601980af09b234d2003c033015e136469a803310d600c41e08463015e18442bf8581013e001c4ae804f07ca088c0008c5f190235142269526815f088c6408c5f00020b7c6a28d41006200cc1e085ef04d244240008c5f0ace15a42258169159602a456440318ace15940d280af15c6317c0188be8815f005c62f8139000211340a7886b0ad615940f984ab14ee0f940578d45172200ca057cc5f015e000421a822318f2041c8e88c9a83e7317c000844d029e00cc0f98c5f0b9e000209cc14f034a21ac0008c5f006604e438c856b0ad215945668add15b223642268ae7145a13648f08ab106462ba41e98b7f0936118c296414f80e610440d2886b18be159425a840f02ce053c1ec8acc8823317c16f8000881f336459c43d98446317c64381691a9906960d283d910d6088c0d28033033e1bd411584b4834b00cc0d286f30002317c2b385650aaa2fa421a92971a4106962aa800118be159c2b281a517d1088e11183c18002317c2e780168447088c1e083d9829e005a054c9070e3e02a21e7c503147214121e0c033052717bc1348615218e17dc36d8167052509a637386148447139c01941f388322e046a241a5889a35120a7c00118be11342258d4c806302ac50a4001806600c41f28d0b000202241de800f029e1a8434d86650be6) (ReplayFast.packedGroup 6 0x20e04180f1803e302a041c0f120e207ac10b822f00e6020c0b6804507ea0ff40f8830d000a2d6c03485ff071a2f744b489b908f22c0c4d941f1810605b41fe81eb01e2017c022802307ea41c40db84e5012e16140688bb082db020c10b9071028b0f94050c07314a9020e8388083068a3f02041d0bd00e608bc10b80f100be07ac0418023008241c46df8ee11f36051401040838ca6017c0e181b7010607f483881c30b8a0a2c55c85d8810742f41178217003e41c40418e2702da36e421a84411b7636f4050826482db41c400f8217045e42f404180731f3605168388e270b8a07ac2258435088205141f48fb51f7a3eac0408fa4828b41c452a40839c4e020c0398ee125da16dc0f887a10ed61fac35f83b91b7102ce18685d8803f017c0e181b70b8a007c180870503420adc159812b0c9202cc11d910728b606dc02f8145045e070c00f870520e206f418080b305660adc326823b06ca04ac18690ad038606dc1808ca30e0a0adc0d0942b02da13c2059c05f036e070c00f8705060241c40a281bd045e0adc10b896302da08542eb87b30e0a0adc32682b3194602cc49d82ca816702cc1b281fd0009085600f9071036e0c0402f81c30e0a258c1598ca30f020d4c634416d836e070c38283010566328c02f907103d60fd43c08353048a0b4c0228022803f08540a2822f003e41c41a282170bae0c3400288c714be1bcc018816c861b085c0b38004842b41c4a7b401fa0e2007c15780f10429007e00f907101e2526a00fd07103d6017c00f8d2b2162526a00fc145068a0f9410b805f20e2070c0db83cf09d242b485881fd00e6007c186803110c50f3e838949a868b17142ec81c3006d085615790ad1ec505162e2805f042a0c0483894f7038617142ed8037835e1994077828a806b05e40c280b4805300dc01a80288153005c0a28559068a13b444881b7225a02a41c686690e920264a7d83cf240a107c00143cf94a20cec66590e516e50d1644881b7225a02a4501855907e613741e741458ab245a404c94fb071a52145da8941002e108434c8891036e280c2ac94fb071a44d45868508815300742ac8749071a1e3a04cc54d015101462ae8b83040e293c0ea811b00a22ab44e88073163a47fc0a291e316fa08d411d80cb16ce2adc0a0834501321c1c59640519026051402843d980622e32028ca4f03aa15745c1820700a2478c5c689d1046a08ec5b3837121fe1f6c3eb877d0f962c3ca1a8b71054a483c03a8232828b27443668b7d019607648f1823b16ce15745c18235040e072c1ed8031171a0dc49c783d911120514340808b170e479484f87271a9e4bfa1edc9d10d9a2df406581d923c608ec5b3855d170608d41038aad156e05041ecca4f271e046c444809901161f447f743d785c2367a08fc3c907fa45341ec871b023e0f5a1ecc3fd077a003c1e483c716c61d2c2e9865f0b46002425783d90d520994111912b207d0f661fe84af077a003c1e483c716c61d2c2e9865f0b460f64190910687b30ff41de800f19d90f5e1e483fd078e2d8c92d83bd001e002c30d84570af61c6c470925d24be138c26e94eb095e1ba40da81b7037232e423d821b084a22747c843d18e8e22b21e3c3c907fa0f1a1e4c3fd067e488a1e3d14d1f4d0f061fe83bd001e0f041e388f70b8a488a1e3c3fd077a003c1e088db0012431c3f395330e8e0674111903f095d0f061fe805729c619ec49f92c30d6612d492e888517e9024e0d78780803311ac00c405b8126016c05a43b78c8e037a1cfc4c3002d0ae615c839e874b1d243798582871b0e340b39313074a0ece2c381b905950e960b381c906d90e363a4822a86db1114115435d8086030c05f825b17650d56053823286a301cc3178c16868b050404c87d106a109261ae824886471c044c8405780ae199c961431d888e005a18cc42f08e90bb621f801684af021c2dc825709990b7e0e58d4e855b02ac00b42a98c0e005a14fcb9d1e210a16304801682b71a6c2f9883081ef168c07b84db0996056c31b82e282d305a46b182191ac909ce83f8b8e84e3253c00b40c1a3aa0302135c02b07ca01cc3b087630fde1e6c3ae81f51f3616341fa83fd1f4a3ed402583cb0906005a134c36d149d0966140827a848f16fc18f422989d609ac32b42238e4a19fc1d2405380a611ea093c79517d9027e1ca8b8f072d02061ed89e308c6002400a81270956027c2c0808084432dec76c420ba0da09e49ea41f3805651120f7c0bb008d07060e08b5f143214d450f41e7843e32220d9d2e105c5028e16a80a2834b288451241998006005a096c12d00d63e6c0c3c8f51f4905a611382211cbd055e3a78990829f08ec409408d8e92521a00dc6f70dea006ca35835319fa1914077873b0606023209cc645182504ce7ff93e51e35031e65882b88037191400d82b5018e023418186eb0dbe07bc4ed80310f2a0e42063c64503de234200dc14f011a19149e586f70272040483982ad003600341c5835302660da401881ef0cd2055c50183bd018e132447583d106a9031e2d4868d0b36109423987551c061eec06390332036394421d894882af0034402414f871601a209cc645056e0d4c09c86450e7504e61c5830300d20232088c11104b22e2a099c03102660e2c06141338c8a00c4a334111a0563c547dc8ea91ff208a46f740ef803a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec2ec4149895e09c207dc009007a085c08980450cd21d1c0f284bf124212bc414805b948a03ec02d4113807a01140078009132201a408688130226174c2eb93c7024603f40a988c50e8e067408181bb04460c544de41139322204c0868113007a0114020800b02da081c3948233037204440a493c70246224407e41498bbe22440a480171a9e0e5c14c416d9322302439f810d007a0cec55d810282a71a040ce414d8126158a0a4c36906fd0516121836082630cbc19240d1803a0342096c43d143904ae2158016825312442448bdb091627ea091c04d1812048c92d812907ca01cc193837d09264e9a094c99100e60c9c91787db0efa26e458791c1168a5104591412380e613fc091806b2219048e091807309fe26e41938486824701cc27f8107070e1b143a583971d26048c0838387064e4f9c39c87dd0f160a3c4db890702ca26d2091cbb512821b141cb807309fe0f9403591eb24220ab46aa411180e6065c409807302220dec1be84ff006203f2088c07d06224e9a081c073020626aa067c99100d20cec3948207130e1a2c067828901be17e4124410d80e64ea451f410385422c92080ca51000d03f603986ce81db050490440e7a9c619aa056c47301a203d46264027833e05ac01340a19112293c3ba8b8280b33a4c42382d5057e3b22029c05900a5022600d811c810f02ac05684fe8103001c0e48cd480e327bc1508bd080cf0cb40034037963e001a013c07309fd001e0038dbf004e04c400f4027803e3b84794814d023e00dc7cd401f800e36fc00f92891f35007e0038dbf003e3efc0138f2900f2085c770803787aa1e643d28f29000e36fc8ff8201272a3e92013c22f0b8a0c8a00fc2ed1f69001e00b8067193201cc01b800702da3e9c7708f9b1f7e16547da84331f56007c7d285c3150608cc2ee401f9dc200dc7cd80071f7e16547da807307d2009a003c01f000e00dc7cd807107ca0fa43c08fa480e300dc7cd80731dc2019c64c8f84806f01cc00f80670142459410b8fb501c600dc1f283f51f4a012c770802b216a01c42d98fbf04d62f72031c069171100de83f801e804f007c21984491f563ef404b90d10ea214747468163095a3f0200fc03701ce01cc7708e2700ce2a1c64c801f1e7a009c0b385dd11f6018c7da811f1f3616e447a93e301023e92031c067006e009c07381670bba08cc47d801f1e7a32647708e2704ae3e6c0318fa5070a486c12f8faa80c7007c79e8ee11c4e039c01b816700ce3264543835f063216dc7d580891f81009e713801f1e7a021c0338c9900e63b8401385c30b8a4f4c11b8f28803f00dc073806702ce3e9c01b80e702ce019c03185d3003e265a031ca9d006f389c7df80371f7e28f47cd8ee10b6601cc7138067044e03743488a5d0b2a23d47d5801f1f6a3e9403189e281cf01cc7708e2700ce264410b8a87046603b47df80e70b661a441a7811f1f563e6c541818681db005c71390c70c3a3eac5d683c1298902062e18f9b1c4e22ec21a80811f55039e1a88fb4814302846df84571f4a012c00f899104963b840158c9901c60d7c44580710b1a16cc7e087611f7e1fbc1e5845905263eaa050c11f1f6900de08f831d1f69007e6df801f006e3ed41f584571f4900de08f801f87ca36fc7cd83e918fa3e92002cee1003e001400a950d042e17143b781eb006e17640d78093137a295412586171ea100de03980152a1a085c1f28f851f36007e00284dd003e001401b83f5002a0ff48a8800d03d6138c0508103036a05240a98585212e1d5428f80ec81430054a8685d70b8a07ac32280fd0daa4c8494a88c50036247a01bc0152a1a17140f585d90d421a6c33281af09ba0c7c01b82ab0be623440df85fd02062a6c94a4005801a00141de8ee1002a1dbca868217000a01cc0508e8d01ce2a7c08082e1021a2954088812d1b7d044660280a682033e847dd80211f0a37143c08a831f6210d42198e2d091e3f12050c005002a543410b876f001a0ef40398e8d014204046c18db9153e068c010879d092a1edc24b82a282030fb47cd40fb80e611f48a880fb17fe038c1a140fb80e60bdc6dc8ed91f2a2a7c1af405b80e62e2a002c0152a1a085c0a280152a1a175c10b876f07ea0ff48a8807300b60c340028b5b13760e342a7844280b70054a86876f07ea0ff42eb83e5003e016c157821480b7040427780fd001a425c1b681950316016a078c2070e35007e07881fd0222007c1a9808300be41c40e181b7040e217c33d87b301f504462eb8353003e41c40e1885f0cf6497408f86931f6903ee47284c6803f070c01b907101f61eac00f85c50bb20f9412240fb86a6092c838801f00be070c0de81eb01f604a4091950d0ede217c1a28645061a0f9469583630cce0f3a07dc353049641c402f81c30b8a0ee4a86821710be190407d816303e103ee02f83b9025603eca868353038606dc42f82170e6e1dbc1258083003e41c42e28721050218aca4f8eb90cca17641f283cf136248c4115811087730ee4559872120e217140f5859e87730f6c1dc411192b204421edc2070d4244e21dcc30501be17140f588310bf20ee21e7c395076a16921dcc1c305150d4e00f881283fb08bc2e285d907ca41c400f81fd048b0fd41fe82159b7e3b847d28fb50096330a0fed139042e1714838807303e317640b6c3e514a9) (ReplayFast.packedGroup 6 0x13fa0bccb1d218a05e49c441f380622d4a0bcd0c5006207ca098c32502624e6a0b6c2af02da0b5c0bc421b803a24520ccc1990062082e842853d043606640ebc20b24b6075a105d25b0521066610a81990a8642120ccc1990416086e4d082a11615082e29782150a72086c481822314060264519801d095e082c4d286730b5628ba111c215043614bc29c890314060074257822304171adc0e488910fc2082c0da867d17bd088e4d2833303ad086e29c890303e31adc0f8829103ad08565498213854225f20ebc341000d0666297853f0a621adc513819917f2269454984990666269451381d7151e209c19e8006841739a44aa4199952612640cc8a8d03fb059c4c8419992fa289c2ba83e500d612d403f8dea8323003c3704183998a0a420bbc22d16a9035ea42842a81ab1a94073404181ae0104103819101aa496419d40d58082060c0bb850f003a135406a8095122d0106020898d01a904761be81fc8083064492c80d5078e47fc0c881990162060c2c3871d031e010410591770322060c2c3871f22d249640cc80b9003a010419d8c1d17561a0c3ac811d09d5066606a804127aa0644018861d22ca066206bc34101aa060c0bb819124b212c4109801d0082035c59e4197a3a21bfa06ac8c901aa39ec00e8197175645443aa4197806202e404a8a17032d03560c780d506820ce435282010ba1084e05c899081ab007410a80d51756084c05c806881ab08540398031045a085c0c7819104361a9406a421b81ce035606a84df12fd0856116818f0322085420284e909be035210ac3e500e6085c1fa859881ab080406a4213803a05dc0c18bab2a520ba2100d0311e220b747ed40d59d663c447ed8deb205a40c4814802b01a907fe13c818f04f507f61b88b6683eb008c10488aa83e70dec1bc84fe83e315641c68bf882170cbc08540ed86e603b202dc5f100b5079e1c3828e838b00240e241e5892e2ffa0a2c6c10289072633483d08377096c06141b380364c8201cc03903e5066e0ea819a8347184c2cb418787ca20a2087c10f06060eda0bcc2c105b239820b6ceaf1f160afc157415384ce0fc20a4c4a92461051e29e93fe825725040058a60822728d44d1806b15f503de944820c81c30e4c018839081a716dc2d9903681932abc544832914a502ce11c80c8813f0b545214089952a2712041ca6d01a501b633280e0804b175c4bc401f932a0a8457c400b8226011400f80b1003e00940898045008209f413d800b02f2064c0c282e3180e003e17e827f0169002e00581130082309a005c113008209ec012806d013e0114007800b0e8e1d9c12a8281037501b604f801f004a044c0228041001e002c05982070d9a17543ca80b105e622d42d6823b0112020c613806d19a604ac07b84eb13b615649d040838226007c02280410166009445a820705e602c40c980828113044c00f8045008202cc01288b504760bcc05882070f2a003c38e872104c22d540448521028e0e540c982e316d24b820a3c113008a010417986f109d504ae35b86e514fa0b8a07dc1c3131103a614682fd016902ce1a0801e813f027c8ff80410226011400f80b1029222d204fc041022605b4022801f0162309c45a8025001e22e41098207047e21f41a04083980e0b8a036c12b072a09c437286f105fd007e036801f007b0a44003401f803e01b4012871b0a2a070c307401f8226059c089804104f60114012806d007a08ec13e812b0326309c13886f10dca18ac06f868523fe0c1400682b9003d00f6020811300da027c01e80b318b6020a059c0410226027c01e802501660c2c3428113008209ec11d806d001a0ae400340b380da044c020827b050208ec13e8025001a377c18081e718921d1c6138179030a21ba01ec113008209ec11d806d004a00f4007800d069e2bac6c08cb9193e2eba04fc23f04f501b60c3802480b717ec0364025822600f402081a3004a016c11985c514a202ca02dc0250675013e4a68016804b013c01281a30226011400786a50ba61a7c058816d00b603a40ce405b809e044c0228041034622d417980b10d3e1a940078395013e21a454d88ef0ca2136c26581b2809f00943a581a3042e044c01e80450082003c11985c50bae05b407d8c270cbe168c11f804f0f020994750805a804b009419d80250346044c0228041001608b42eb80b10f2a47fc2598284804b04040d1803d0466085c0898073008a175c01291df243612cc8228ad327d62e2a012c03d0346175c1198025208a1b8c88381af03921eb2012c00d0566068c01e85d702da085c0898073008a0104012800b02a608d413b827b220e1e041b484b3028e2d6c9dc81e501ba385c71d8e45057a0fa486b8aa716ba2dbc1288a4083cb356c6e9875d0f321fc4164930d1bc1051e25985ff028e07946d78d5b1b7a0af433c89cf13a226044e48a09075507960f28e3b1c8a07ae2dc88f483cb07942db85b900ae3fea0f2c1f503ca1e6498687f105923faa0a3c1471da2277c4eb82a7138907969f188f5086a4c348054153807a068c2eb821700e601140208153220e1e042598ec11e8a383c6d18f490b72037447a41538226068c01e823302a6010493381c9807a044c119815302da0e520ddcd4f0135068e19c818b8436001a0c3c03d03fd05b6007800b001213520a9c23f1a7903ee01e82330b8a)) (q (ReplayFast.packedGroup 6 0x35403b86a50fda013c1fe84e312a1013e35287ed0046015417d91ff0186013a06ac11100ee011c0118055172a2ecc23780d51af220aa06ac077105617541188217008e008c1f2824b0b3201545d98b9504f2007406a85ad0486460c84b8d8116c2224a06ac3e50496166402a801d0c861904322866711264d245b080e31282139c06b800b02661dcc0e040778d4a44f48ff86a50786011c00e85d90b7e455c36e802300aa01dc0768111002e09f41ae80d481db12ac03bc6a5078600742ec85bf22ae1b743a484af0b05011e02386a501da1bac37b811b0b0e0cec03b81b90e51046e023811081db011c0118396808f1a9419d81b3068208b4023826f025d011e02a86a500460cec4648341045a011c13d8017180e223c1e3881c808f4de40d984e30dee139c023866b048218fc60e40238d4a015407680230ab620ac118822d006205cc33593210c7e139c08d81950e9a0eec57e806904f60cec11e8c1c8237008c352882b0062139c0b9822d0ab60cec5ec874d024a04840bf8afd1a5601a2011c6a5023600c43358643258205cc0d9833b068205dc0928121004613b49b283c7246234ac08840238d4a046c018834102e64b040d9833b02ee06dc3358643037a281c09081250046070c02a8729047a07fa08dc6a5003a0d04116803117b2414c02091b881db1a942ec803122ad03563aa90db034901d625880748167095430040b18f0e4db204ac141064e073c1bd8119054e1e141cd87070e120eb4076405580aa02540f18110812f07940944095812a4c4c04b85df04c9025e04a93130596025430e8749239d02560b3805703c501ee41886a10bb101d63aa823880b7016c02b406386b60d5202dc16700d2016c2eb816714be015401886e7003a28a42ea8153018633541cf405b8bae059c52f8a29023e0e942748a5f006206ec11b811f218e231c031802680ab177c35284d101a900ce02984030066025447c80792462030c84b80748067014c201803303e1014e0298055007601ea02ac053012a1c8402a91092545014e029803325121eac8ff84af0492005a029c06900664a243d5908d270629cc257805b051100ce04a838d016200741188053006608bc41740538b7e0c1ca2b4033812a0e3402b80b10462007401986130e9221fc047856d0b8207f44aa85870b0615c40dc8aff095d00ce04a838d00ae02c411880972512185494b83c324ba42dc02981b908f612bc01940538ac61d2ca6a84af00a6203c908899e812f025c04a916903be08ac30a805529d60f0a04bc03b121e02ca04ac11b00760254487809701674a8405980c2812f025c1178095006218543ca861c812f02c404ac7ab012a046c01d836703a64e8c00b9289012e522c0e6812c812f025ca37409583ae046c04a803b06ce4e8c00b928900f208c400e8d4f024e294421441d783ae175c03c41d7823600ec1b381d327464a2402a82df0471046e00b83670236075a108c27b05f5046e00e80790462046c2eb805704220d9c00b9289081508462f78c59252d046e1b380172512046c5a081fd86da094a08dc36703e102c60fe9289023602c460c41f1802e075e944887683a70d9c3aa869307f6454208dc5e10af618542ee80570e8e19f435440c18c4a091c55c407f8182250c585807f16222c0412b8a3480ff26440608b0b0e8a268c03f8369071e0e2c0e98a928227437c108407f96020664060894303ae046c10d807f022612d46f641d7823619a40608b0b0abe154c5498b0902862a4c58089a30e8a01cc3fd8aed06d252c435c85a111c5046e08d8a3483a72be40a087fb1601046e4d280c11616268c580894303324584422877d0656046c57d807f022612d409a8ded0abe0fda08dc0c1128626945858af305de2bdc4d1916110822034580811b160e4784902948316120efc582840926ad046e19580c11616250c48d841500620fda060c2510182075c54940c184d6099c08989a3146a074c580825f0156280c0f880a909522c245838b050286046c0658261018109ae2ad855904d5099e03c826684d7097c549426784ce2a4c92d833106823702133cb01134605740558d5f290a0fdc6bb426186f62bca12fcb1116022bcc4d1892b1469095e8b38af284a306645804211839e14d42bb40138cf61942004c0090026084446f4249929e09ea02dc05b0509091656391e28473069400b423787ea537a111c2230942128c542422392ee127c4ba41ad901e0a0a0bcc073002105c60cc8016824f478c11e8126825f0a1c6078288819f24347c8401182f22d3406f812f035a2d1c0088749019d004658e8011044613fc0d68b47147e037c5a88b5302e247845a54223835a2d1c0088a3f163a037c5a8803116a648bc1be86550fb2216c59d91e1169607ce29b839c835b28fc0ea8b1d01be2d44339866d11fe07ca097cb1d01be2d44194800681bf26440088a3f066e2c74193800680232644111812f002206b419d8222802305e45a6812f22d20e4435c855902f22d340978223067601a43a480df0d3a19f433d94fd29d606e4008412f963a04bc5a9822302f22d3419d8a3f1376496427f892b167504be0bc8b4d0ab626ec27f8b25044628fc08c852f16a60c4439c93e70fb61df458e817501ba04ba111cb25147e0c6c0034179947e2c7419381790446210c27f42238062214c5a941f383e6) (ReplayFast.packedGroup 6 0x76c1d48a48808f047c30e8167004e01548a680170c2a01642ad8047072a2a9412981b529a9011e0a283b51fb6033c6748495149d009e08f861d02ce41fc013819f00b2011c0b58aad05422602023d29708ee2db2013c61d02ce016494480d3004e54f437140278c3a059c98a9297004e0164069878100aa17fca9e8ab9041a11cc5298a4f149a29244b580471195009e02b8089004e08aa044c05702ce431c1fe8476804f015c1fe816700b21bcc37a803103760e344ac802680b3016485e8059023e13a402a813109be01140b3838d07ea007486380ad0ea9016602a816d0112016c02c89910dea4b14380408985763a3416d82c51d8d01c615b87e51259014e0b18d0500e202544cb93c700a6023c11d856f011205c44f892850fba1e2c3ed87c513ae025c152824d023604840f389e8812f1e048fe82f113ce07ec14381c329e9023e038809513da014c6828997042e01cc4ef836b011e441c2b789e513ae022431082a72866025c3ed87dd0fae1f1440887cb2482482c0b1811905e21e143d481ab037902560ea8162811f01c46828235011e02540b140979a0a0a9c1b5807113da0314a1989f10fae00c43e58a01024102564eb89df03aa025406281d6811f4f1c11f8053132e0074047407180a634149e38997003a07641508071034a025c11a823f0196023e10383370d0247c4184872f011d032e5c98313018a05745e940c5854e0c4c1b5834d2509025e6828071034a0dac15081d900a6265c10b8073220e15bc5df8b9301960c4c15380c5158a00c45e986af250a4a043ed87dd0fae06a43e288110f961c54905943502c60bc43d4846108be12145dd40718542014c68293c7132e08ec04b856f07320592029d3c7132e014c07c820700e208ec04b828705120da40df91a080e3265c07c820700a60a846828071033a2f4c0ac8ad5204a2f120accd0500e20ca402981d9054206745e98655034a0dac35786270a5e50943eb87cb278e265c07c820703961b34152909f02b24304a1a8ac5179208d42938ba905110676029899701f2081c1508d0500e200c409081630cda13ec5e240f980a60a840ec8d0500e20ca44cb8217172606740d2836b054e0c5ca128bd30fb61f5c01881cf0f8a1f2c09092792482280407c87a9046a1e047ac419d80a60a8468280710652025c0b2c17106fa2f4a029c0711a0a4f1c194805302ca05c44f889ed036201540b7819c836301c40298d05278e0ca40b2817113e227b40738f930712067609086d9002d05c60e7800682cb01c40298d05065205c40aec0310381014e6828997040e059402940f9854a0a84a028b93267a01c400e8d0503420dec58b80970fb6069415a82b30f8a0504920859d0b46005407c81b3178a0f7c2854159854a0dbc0a092550fa21e2c48e8016812f4f1c4cb82a103b208ec3c0819d024205742b78b93012e2f240ac811b261234140d082a517a60c4c39c839b0fb61f148fe83d31789025e0ce812102860a849e38097071634145e9853b074e058a04bc50d033a048415093c723be2efc11d81d90a6606c41b281bf05164d8c04b41b184761ae45e987390f5d067615093c723be2efc1c494a326e614cc36084271792025e00b84af012e3f520aec2a116e201c41948007267a01c41948b170fb61efc0ae93c705420154a508bd3184e195405281b11792046c152819d05cd059602a831100e627b44d78997040e0cdc3a181d300e2058c4ef94a102de27c4a3b81211ace19540b281070f91075e4f880311305074e4f6831100e61d0c1b58997040e1b3419b89e500e2058c310819b0fb61f743eb87d90f7e212440887cb10b612344f5816503a606ac0a08983006227c432a86af286a036417286d30ce219bc2d9862f074645d20b2c1d5054a2b544f3867302ca0b3497141d380aa0d2c8609255046a27a44f882890b7a2bd20e7c03100aa4f1ca50831103830484062c0c502c506f622f846109062eea0d9d1ff220e07ec11a8c31294d031604a81a5018a046469641a585422e8a04ac9d7012a277a0cec10702c505fe19d8006818b041c1b980c482e3275c4f789c513be0c5c4f8416394c60a844b7405380a608ca069c0551f4d02d60b185da809702d401a8881061d0126193891280573fd4015804909d20cfc26f804b20fe40c48148635000e393c0398f1105ae148a025c68f29c901267fa81531e2213a403984011bd60fd4807804b07ca40c4445873326a900ae7fa815309ca00ac0b8902c805700ac94482328057137c022831100aa000c944804900e624a47889031205e40a4069802b09ca40b436584710c624abc857815d15de4d549f08e4e82ef309c1cb4049a512000c02a845700e63c4479a900f1bd6034c02481f682e754f489c415397ae0a7a099c00b094d04b6474881c824f047c1c685d914064b12092d1ff1299048656282a11305046e11d8a6681df4de42e288b9033903b602090b081c711a4a5440d7869237f206ac2bd1d0501de0018006809f174c350800303da17d432f40478a7a005a011c66301de0672001c073008e0154027827900ee2e5406b8bb301aa0f9401180e30952460c84b801720da000c2c0805504f208ec6c08b611aba22441da40e380ee23240238055009e2e5406b84050b86007435287ed23fe30342d686430c8a18fc35e833a81af011c011835c809f))) (q (q (ReplayFast.packedGroup 6 0x15400480330466011c00485d300aa016c55c80cb252e11dc02381670012174c02a805b1572032c94b8017009600cc90d808904b60ef47278c7109ae263c06e803b000d012e0b38692808f0154080816700aa178439689468077059c02a803b0bc21cb44a389dc807700ec01ec96d064e24d201dc0550012016c55c8b12807300cc0694035976604ca014c2d30f5a002c0e284a6804b003c00fc0090079003e1a080099322002402a801f004a019401a823d00621a7c014800b008209f419c80f3030a02bc066800f009500a600f806509ea002402a8025006a00a40c68181032200240128055003e0194014869f0066264402a8035047a07bc19c8c83019d00d64c881ff039a13d2012c009000600244c8803500aa09ec012803908362642012c0090d3e00e400f802509ea00d402a899112be18ac13d805509ea09c42ac84b0807300d400f800905e6264201ac0090006009400f800900aa004c014c4f11816055c2c94025804a002402a89910d3e00a48ff9107047a460c01a402980121a7c00180790016007c01481b703c2141c08a894108260f8c01c402980121a7c014403581de309a014c00b00aa264419c92af02be03ec01440258016457a00fc009132200d402a801f004a0f245014035803e1d2c00483c922f10096613801306b9007e032805f08ae009403f8009006a02443a0858b1816183402a83111322481401d84151cfe041408388410bca0b1c10987cb054a0be41b48389006247fc00f821d0296011a032c0030011017e22b8009079245443aa815280770a844ce403586720022012c47d116d007615982b5002a4c42004c01d00122ae4144828d037e06e40e1886f03150076004801d0c1e070c0c18076803b01b400480c1051100264c885c50e0200d4350869b035e441c13d8025001202e40e6883f24b200ec30680bb00e9002638d85c50d360074004839502a2030405a4025806a06bc38d85c50d360074350800913221c0400581ff072a25040a880f92a1a0094312811a806b26442e28701006a09ec02f800b011e019400a806e80cb1714032950d026602ca047cab926e1017e01a8c0b220e02945514047932209ec0188189039a00ec02340359322171411f808f00122644137827f050208fc11e8c0b0b8a1c0433d8ae524ba309c01a816d22761ecc9708aa3023e11da01ac00b006a061402f8262801326442e287011816055c5d98279035e0f9c1698f630f5a19ec0058009094d02ee3aa80f681671a045e640a58e96239455c80b30511024615089a080df2ae46864065850e0a2c84a872b00c9016608e83d9156d010e07a80ec805309ec13c8013802600c40ca8041031200a44c8826f220e302c021803b0006011a01dd10718ae00ea023c21d002e16243aa90350a7a082c14d8a1a80870d04014c043002600a4390871f02fa0624023833b01d2081c07081c327760bea023c26f01fd010e3538028807744242584029802600a405d826f032a0104001822d099e13ba014c013032a4424088401380265214061864b0052008c01d822d0bae21b4097833a807700a432592a300a6441c3c089608047008c01d80290026192c9508043072a011c0298265030d011e11685d70676299409740438052004c061864b212e0e54021822d072a011c2eb8b3310e5011e1ca805506761a2c56a8d19220e0b7c3c990ed00e9010e061822d00860cec5328ad48087175c88380588047008c05f40398b020222014c46f00470244009864b045a0a1a009c64b212e4a840118003005211bc26b809100260a1a014c06f004601e401480890ab2010a014c64b220e08740618055000601bc00b802300f2521412592a106d20294044826509620f942a688bf008e00e4735802901a2181c03f81e900061bfc77f81f91cce302a068cf231dfa3b1478693a509ed00e634783e5011211f400b8003043a14bc02a803901a201fc7c286070e6a115480486ab251a0b8474d40d18006022411380d1240a314c6ca8c0a81a30f94a868e71032d011e03c806f0112000ca42909718924efc023406fa90a008c001806f07ea0fe41f285c30186192c883834701a2302c501886d0eaa3a7a068c003002e01e4061824b00aa08742b0854d117e1e2406882271c8224da068c07f1336181c7fa8e97126e12b481b406f8c961e02021c64b122d004e02181f926e217a439380132271008e03c9097002e008c037954102b2010c83f83f5023e0344816899b00fd05660218a7520fe0fd408f80d1173605cc3aa406f8006521427a40238006521427a80c3212e4a8402a95410086008c9a088d680470e548b7806f0682047ca9e401d803a008a060c01d018101ee00e807a82a3007459b4145803a07d2098c01d0529049e00e815a824300740e3411b803a093a087c01d0c2d03e600e8150819f007460e40cb803a23c2062c01d14dd02b600e8688812f00744774095803a2312047c01d0b590226750840500a50166454924f0372217a023cbcf096101160158ea4804f00746b8400d88fa003450180270d2500fe11184a4804f11f40068a0302ce036a006c61d00b250a4932822b008a009c01f800d008e41fc02a827718ca049c119874b021d016611583bc80af005461783e0808f08ac349402780aa01642ff92970c3a059c013852f229a047c02386e3041a293c4b58a4d08ee) (ReplayFast.packedGroup 6 0x116c22884530b6200b2028c00d00ee2e3401e8aad07061ce45d2802303b2066c1cd8c0b1112014452c403d801a00bc0a4800d017e017c01182a116ee017439c802303b2003401e8889271e0e6c3ee87d50fb6208c14b801100b22d9c2d38b870aa2003452790bf01321c740588b82807b00bc011803d0536175c03f40598712016202fc02305422df202ec00d017e204c1b8802306d201641508b6680b300348d290be807b0a84011402f80460a840118053005e2224527806b00b200f402e80a0807b293c011806b271e003401e8aad03be0174134819b022e1f6c3ec877d0ffa216c09a810500be194c2ad926b09ea48c41df83af08fa0fba02fc00d00ee2e3404c8b8703e62dda02ec00d00ee2e341c0811d23be004202cc053005e2224527802300d64e3c0068b7d026e2e0c01e8aad03be156c595403d949e4e3c0068077171a0e0c9f382690fba026408c87d5170e2d64a488516805f003403b8b8d0e7200bc03f80530046293c035803d155a0e0c0288b5914b21dea028c33700a100f6017807f012a293c029802300d600bc03f800702f2003403b8b8d0e720cdc02f8b59023a1dea017c29b00472744011829d1325008e011800d005e274403b89d5004e271c3038059130251dc2a1805d139a2fcc2a688f3007a3f0a02ec00d13a201dc4ea89c70c0e25ac0ea86ad119a2b5c443803d081a1b344e440238622003403b89d500b226049f387d910b651dc409805513a2271c2a188cd06ea27344e184c1004605da02cc00d24b600be4b5802f11122744006807713aa1cd4a3f805913020ec429d87db139a21c404c805c80b30164006802f0a5e01dc4ea910900de0e041b889a9234a270a037c00d005e14bc884871d00b251fc013888903361f5c3e5881304f2528c11a89c322fe01bc4e6936f13950166006802f0a5e0164884871d11120da4a3f806f139601d49b789cc80eb0034017807713aa14dc4e3406f83361f6c43889d1001a01dc4ea873528850166444800d005e14bc1b4819b0fb6208c03b89d513020e5429d89cd013248fc4e5402f902600bc444896b28fe001c19d8981001a01dc4ea83b10fba1f543ed887113a21cd402c805da886272a02cc00d00ee275404c908705ea2732017c00d00ee27544e8947f1816156c02c833b004e00bc7e1405981760032017c607138d0036054808d28fe02a400689d5013a2604065802e801b302c04683110152030c006947f0392030404285d303462b92017c0a913aa016403c806f1302469c42087cb0a82074403a88a3113e1d0403989c30d5e02940a083770c66179c3e7805d0c0618b406c802f24ae18e495d80eb0eca1ee433b8796811b02a402c807900de02344ea8a3701222602046c0a90186016403c806f001a00c404680b7130101d605480c300b201e4037800d0122260403a8a3713aa023405bc9c306de503c50489c680eb302c03a831114a2081c064407580de02a4048898100b201e403a89d5016e270c065c0a900b201e40378a371816053c18891e3007901d605480911302016403c806f001a01d40e48369139a044c99f40918122027605480cb013a270a065c0c3001a05ba04ec0a900de030c0ee809d13aa01641b886af00ba271a048c8890152030c02c807900de00344b593b106d200c413c89d504760242064c0330465030e02c8073228502a6150805991260162046c38b0119016603789d100e60044006829b00fe025402c93a6812b0c440288a5880b30da402c808d829e09e203cc079011a222423e889300ee54f467789d50a5e15344b29477138e273461c86070d5a2b5c00480c30c562c9a046c079112601dc4ea847d138e009c303868f28fe02349188980811b01dc4ea8543207224f4356854d139901e624e801680ef156403c866900ee0c445288291011a006c1038a96811b01e43348077052229441888891036e009c2ac808d2376083c04a407780ee01e601385590e921bec35a9341115a280c2c381b700f2280c05484a929ca47fc054c5590e921bec35988ad140612bc054811f0cad030e0618082818b0ebc06b822108921d4477140c394b2127401e40bf817e00c42ad9259019205fa05fc031043a03f405dc2070ab6072c884871f0e421e0c144828d01f604cc12e826f17a902169708084817314cc0a240b58166014a00ecb8f05f20072059c0fd021a048c40940af80121782052c9d5139e260485189c2813b0e3c03a407b8b860f0c03d409186e2270a014c0291ec5023e0088b2f147502262eb8008810f12d443b407980f2047c11440798e8e031203ac0090cd2009c04e406f9a66273a00cc1c3003101b61fc827480830104a42406580aa3222016c02d0405017624c81468033017400c405f80aa05ba025c6a1024d00e6094847f00a5009e006838d00720e3402a802724ba19f433d82eb15723562013c02700961b9c379800d26260eca013c04b0c26009a025cc8d001a08ac93287f6808f1da40518e6e80770e34006c04b006200ec061800d00be011c1b680170c3217bc084400d809600c402f80470076003486383fd0376005c1b68c7080bf017c2eb804680bf00ec4c8404b80761872023c03b0c3a00ec3f38747004a00c401d80550bfe043c2e98693096a50fc86380c3002e01cc06f8e4f124213fc66c808729b6074429f83a9136500ee0b384b5008e)) (q (ReplayFast.packedGroup 6 0x1f424984ff0e82019c4268c09164e040a002c5d7006d00060008005000e1782000c00500a60014007800728ae01ec004800100ee002a007c00500a600040048077000a003c9af84b5003d003e0068c69000a001ca72800e8013004c0048007000a538c00680e718d200f4161401380260024002800100a606b400e4013800a001ca6f400f800a00240d682328013001c002800f008e002400080050462007c0294009800e0014004800f8066003a004c009008e00b40064009800e00140198009001f000c7d34009800e001401980d304f609f4a718001001a0024116800f0bca00740328521002a00648c24009800e0014a734007800e0022007c00500a5001e0028053000a001c0098001045a08c42e9801d001e015c076400f800201540074013800e003419b8005000208c43538003003e00742f280710342038c10f400f806a22d2003c007001e0034002802704f208fc04b823d0e9e09f401481af0c8a08cc60a8caa801f003400b801b01921eac007801280370014013800101921eac009878104de021c0414017800a081c8f186cd22822c9c340808b035a04e492e802e8027000400e400f800a0534031400b896a008a002c03300160224006800518b600ac11940058016003c00081670026006c0028016801f0034005808900421834119802b000d002e007803b001e00fc04480010326002c1a0833b045a01240e58795007100fe044800f001600040b38341045a04ac5da833b0072010413d85fb0135003e0008003001e1754116800d0bca13c43ca9452806b049400b402b8522081c52d4005800a0312011c005106500860028060803f00149e7401d800a208200dc0051db1004e0028ee480233c8c002c027002200ac02280110056003400b80050066089c0098003008221ec0d38001089a05ea009c003000a00cc1138d7a80230034008801d0036085c0068011006608cc009805b0e6600040028033000e0af400f80210742005a010c00100e61d743d087eb0b72001470c8f890d2209b43ef8f7907ca0cd45418f80803f0014102401b8022006c0064013801a00140854011801a0014008801300aa00040018073001a085c0028033004222c443d80dd004607ac00f8017086a21d443b806d2029007e00680010006001442e801e804700144974021801a00040018005002e008422682b0804300144a5401f842e0034000800300e600140109366803b0014021401b800a055406a8006800b00040028003000a003400d801f004600d400e8990806b00cc1e687a6804700ac00fc005003608b401f80f5003a002c46e401d81ea03b41794005803e006c013800d006608cc1048207003a41549f8809f0009007601187ad01ea00d400580690171006e00d804b0342415400e819309d5012e019804b009a0be40b0802a809b007c025c01b004e00cc00e8031031e064c1038233009235b410840498006233c01e401d8256006e00e8003003e0074322801b004e00cc119866b012e1a6c350804f0be6478c1ab8120803b0074009804a808f011c006401d80960034024807300a23e1410b8991044e007402640518092012c02a83e5015e085c116807304220494010404d806608641eb81688093012c0068055120a012402883e500b201341168009227101660398033199e4222028c04b015e08b402a8c830421013679882e11ce901260198d6f05c23762022c225000d010e00382cf057a3d9a01fc2c7001900ee0208b94803b015400e402b801200ec01589a70c1a26944cc87b1033250bc006403b854201fa015c60d00ee0034018801700fe1d0c0cc821502ea012405589a08023000c1614001801a00ac01d85d700220004944803f14b6001a01fc245026100ee008801e807302b40674011800600340088041005b004c163401180560ff41fa8001007609ec01d812d002d000600080db075e00ac1fe801100060034788903104020b840224011810200aa000c02b07fa26442eb8c0900e6004403b80fd0e6a0fd48a8810d00760f9415089b30c4200042b989b480030754199875b0ce641f41e2804d06b2000448586c71e3900ae0158053005a01dc059402d8056044401c928905a200ae01c92890056000c0218fa680570ebc02c811f005a00340158007064e00fa016c05100b22ae447290bd005a1d2c1de82551059016600680510d3e1a9c02a8053217a41fc02e83370bca2e3c02c405d823e003485e928908ae179439883cd126639a465883b680b332c41594051a51201447d34047808e001a028d4e3217a014400680c70bc9014602a90bd001a09cc2f240438466002201cc039014e539419f90bd008600b4011805116fe421c0db81c312761e02028c043217a0cfc016803929ca193c07880708097001c051800c808700e404994e48073047c01c804300d21c6c02d907f04b1010e38d803900b653942e28321009640fc021907f04f5010e85e833f251201cc047820d021900e602191510071010e19f83af0056003201ec0551bbe010c5c7402b955600ac05e402f8956411c05e402d82da0032011c2d3001b008c1508ba5007a00bc01181d9001a01dc4848b8d155a0e0c02887db0fba208c3c587711022202c5bb80ab0a8649c409f891d035604ec0a1813d16ce2e1c361854d013214a42958b83096e101c27c88892a7a53c423e8b7d01ca) (ReplayFast.packedGroup 1 0x4a00040068179004e0014088800300ee03f405a85d7181219541548010800b00040398005000205e4034810d00e6003405a80770062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29231 : (runProg 6 (evenMask 217) (s29231,get4 s29231 0) p29231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h72 h76 h82 h87 h88 h90 h96 h102 h106 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29231 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R (R Z7761 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z927,(R Z4877 u72 72),Z927,Z927⟩,⟨(R u116 Z1860 116),(R Z5825 u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2761,(R Z6909 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3875,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1168 87),(R (R Z5048 u76 76) u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2032,(R (R Z6151 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u127 Z3051 127),Z7100,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4388 u90 90) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R (R Z5282 u102 102) u120 120),Z1381,Z1381⟩,⟨Z2235,Z6535,Z2235,Z2235⟩,⟨Z3227,(R Z7258 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z707,(R (R Z4754 u72 72) u90 90),Z707,Z707⟩,⟨(R u32 Z1515 32),(R Z5573 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2495,(R Z6751 u82 82),Z2495,Z2495⟩,⟨Z3439,(R (R Z7613 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R (R Z7810 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z976 24),(R (R Z4901 u72 72) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1919 u102 102),(R Z5857 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6973,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3994 u72 72) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5087,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2048,(R Z6211 u82 82),Z2048,Z2048⟩,⟨(R u116 Z3108 116),Z7145,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4572,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,Z5346,Z1403,Z1403⟩,⟨Z2338,(R (R Z6611 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z7288 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R Z4780 u72 72),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5663 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6785,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z7651,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1057,(R Z4950 u76 76),Z1057,Z1057⟩,⟨Z1937,(R (R Z6011 u44 44) u108 108),Z1937,Z1937⟩,⟨(R u113 Z2943 113),Z6999,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4046 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1292,Z5152,Z1292,Z1292⟩,⟨(R Z2108 u42 42),Z6311,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),(R Z7195 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4640 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5394 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2364,(R (R Z6675 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7437,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4813 u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5774,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6825,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3572,(R (R Z7681 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z5017 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2003,(R (R Z6084 u44 44) u108 108),Z2003,Z2003⟩,⟨(R Z2991 u42 42),(R Z7040 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u24 Z369 24),Z4216,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1308,Z5182,Z1308,Z1308⟩,⟨(R u106 Z2172 106),Z6444,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3211,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z677,(R Z4726 u120 120),Z677,Z677⟩,⟨(R Z1495 u95 95),(R Z5524 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2398 u102 102),Z6730,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3351,Z7576,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z4840 u72 72) u102 102),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1815,(R Z5803 u102 102),Z1815,Z1815⟩,⟨(R (R u116 (R Z2699 u114 114) 116) u120 120),Z6856,(R (R u116 (R Z2699 u114 114) 116) u120 120),(R (R u116 (R Z2699 u114 114) 116) u120 120)⟩,⟨Z3620,(R (R Z7718 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7768,(R u65 Z19 65)⟩,⟨(R u87 Z949 87),(R Z4881 u72 72),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1873,(R Z5829 u120 120),Z1873,Z1873⟩,⟨Z2768,(R Z6915 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5056 u76 76),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2036,Z6168,Z2036,Z2036⟩,⟨(R u127 Z3062 127),Z7110,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z473,(R (R Z4409 u90 90) u120 120),Z473,Z473⟩,⟨(R Z1389 u95 95),(R Z5304 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2240 u108 108),Z6547,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3233 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,(R Z4763 u72 72),Z711,Z711⟩,⟨Z1534,(R (R Z5581 u90 90) u120 120),Z1534,Z1534⟩,⟨Z2504,(R Z6755 u82 82),Z2504,Z2504⟩,⟨Z3454,(R (R Z7625 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z7818 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z984,(R (R Z4912 u76 76) u102 102),Z984,Z984⟩,⟨Z1925,(R Z5863 u120 120),Z1925,Z1925⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6978,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z261,(R Z4002 u72 72),Z261,Z261⟩,⟨Z1259,(R (R Z5106 u90 90) u102 102),Z1259,Z1259⟩,⟨Z2061,(R Z6219 u82 82),Z2061,Z2061⟩,⟨(R Z3120 u108 108),Z7156,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4588,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1407 32),(R Z5360 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4785 u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5678 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6806,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,Z7660,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1074,(R (R Z4971 u76 76) u90 90),Z1074,Z1074⟩,⟨Z1941,Z6032,Z1941,Z1941⟩,⟨(R u113 Z2953 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R Z4088 u76 76) u102 102),Z300,Z300⟩,⟨Z1296,(R Z5159 u102 102),Z1296,Z1296⟩,⟨(R u106 Z2113 106),Z6328,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3188,(R Z7216 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z645 79),(R Z4684 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,Z5408,Z1465,Z1465⟩,⟨(R Z2371 u42 42),(R (R Z6687 u44 44) u108 108),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3293 127),Z7454,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4818 u72 72) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1787,(R Z5780 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2633 113),Z6830,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,Z7689,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3849,Z146,Z146⟩,⟨Z1093,(R (R Z5024 u76 76) u102 102),Z1093,Z1093⟩,⟨Z2009,(R Z6104 u82 82),Z2009,Z2009⟩,⟨(R u106 Z3003 106),(R Z7044 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4276,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨(R u106 Z2182 106),Z6472,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3215,(R Z7238 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z689,(R (R Z4735 u72 72) u76 76),Z689,Z689⟩,⟨Z1500,(R Z5531 u90 90),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6735,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,Z7587,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4863 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R Z5807 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2719 49),Z6863,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R (R Z7736 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7781,(R u65 Z23 65)⟩,⟨(R u87 Z960 87),(R Z4892 u72 72),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1893,Z5833,Z1893,Z1893⟩,⟨Z2778,(R (R Z6941 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5068,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2040,(R Z6187 u82 82),Z2040,Z2040⟩,⟨(R Z3093 u52 52),Z7121,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u106 Z492 106),Z4456,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,(R Z5311 u120 120),Z1394,Z1394⟩,⟨Z2303,Z6563,Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,(R Z4768 u72 72),Z715,Z715⟩,⟨(R (R Z1547 u90 90) u96 96),Z5613,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6760 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3462,(R (R Z7638 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R (R Z7826 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u116 Z1016 116),(R Z4924 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1929,(R Z5869 u120 120),Z1929,Z1929⟩,⟨(R Z2880 u52 52),Z6984,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z270,(R Z4018 u72 72),Z270,Z270⟩,⟨Z1277,Z5123,Z1277,Z1277⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6244,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3140 63),(R Z7178 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4606 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1412 32),Z5378,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2350,(R (R Z6636 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7361,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4790 u72 72) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1733 u42 42),(R Z5753 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2547 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,Z7666,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1079 24),(R (R Z4977 u76 76) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1946,Z6052,Z1946,Z1946⟩,⟨Z2961,Z7018,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4110 u76 76) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z5163 u102 102),Z1300,Z1300⟩,⟨Z2121,Z6408,Z2121,Z2121⟩,⟨Z3197,(R Z7220 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4704,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1471 u31 31),(R Z5415 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2378,Z6718,Z2378,Z2378⟩,⟨Z3318,(R (R Z7481 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,(R Z5786 u120 120),Z1796,Z1796⟩,⟨(R u116 Z2681 116),Z6840,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3595,Z7698,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨Z1111,(R (R Z5028 u76 76) u102 102),Z1111,Z1111⟩,⟨Z2019,Z6120,Z2019,Z2019⟩,⟨(R u63 Z3023 63),(R Z7051 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4298,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1362 u31 31),(R Z5225 u90 90),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6495,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3219,(R Z7247 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z694,(R (R (R Z4742 u72 72) u76 76) u102 102),Z694,Z694⟩,⟨(R u32 Z1504 32),(R (R Z5548 u90 90) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6739,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,Z7595,Z3397,Z3397⟩⟩,⟨⟨Z885,(R Z4867 u72 72),Z885,Z885⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5811 u102 102) u120 120),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u113 Z2733 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,Z7746,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R (R Z7798 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u24 Z971 24),(R Z4897 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1911,Z5853,Z1911,Z1911⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z6966 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3984 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5078,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2044,(R Z6200 u82 82),Z2044,Z2044⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7132 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4480 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1399 32),(R Z5335 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2319,(R (R Z6584 u44 44) u108 108),Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,(R (R Z4775 u72 72) u102 102),Z719,Z719⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5624 u102 102),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2524 49),Z6772,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7645,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R (R Z7844 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1048,(R (R Z4938 u76 76) u90 90),Z1048,Z1048⟩,⟨Z1933,Z5960,Z1933,Z1933⟩,⟨(R u49 Z2927 49),Z6993,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z281,(R Z4034 u72 72),Z281,Z281⟩,⟨(R Z1286 u90 90),Z5137,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2095,Z6272,Z2095,Z2095⟩,⟨(R u127 Z3154 127),(R Z7190 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4626,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5386 u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2357,Z6659,Z2357,Z2357⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7426,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4795 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u42 42),(R (R Z5758 u102 102) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2551 49),Z6819,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,Z7671,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1083,(R (R Z4988 u76 76) u120 120),Z1083,Z1083⟩,⟨Z1978,Z6072,Z1978,Z1978⟩,⟨Z2987,(R (R Z7030 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u24 Z356 24),Z4174,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1304,Z5168,Z1304,Z1304⟩,⟨(R u106 Z2168 106),Z6424,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3203,(R Z7228 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),Z4714,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,(R (R Z5518 u90 90) u120 120),Z1481,Z1481⟩,⟨(R u106 Z2386 106),Z6723,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3325,Z7569,Z3325,Z3325⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4829 u72 72) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1808,(R Z5792 u102 102),Z1808,Z1808⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),Z6847,(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩,⟨Z3615,Z7710,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3866,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5033 u76 76) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2028,Z6139,Z2028,Z2028⟩,⟨(R u63 Z3037 63),Z7095,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4303 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5255 u120 120),Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z6507,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3223,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z703,(R (R Z4749 u72 72) u76 76),Z703,Z703⟩,⟨(R u32 Z1511 32),(R (R Z5558 u90 90) u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2477 u44 44),Z6746,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,(R (R Z7607 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z889,(R (R Z4872 u72 72) u102 102),Z889,Z889⟩,⟨(R u116 Z1850 116),(R (R Z5815 u102 102) u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2744 113),Z6894,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,Z7752,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R (R Z7762 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R Z940 u23 23),(R Z4878 u72 72),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u116 Z1863 116),Z5826,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2764,(R Z6910 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u87 Z1171 87),(R Z5049 u76 76),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2033,(R (R Z6152 u44 44) u108 108),Z2033,Z2033⟩,⟨(R u127 Z3056 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R Z4392 u90 90),Z455,Z455⟩,⟨Z1382,Z5288,Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6539,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3228,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z708,(R Z4758 u72 72),Z708,Z708⟩,⟨(R u32 Z1516 32),(R (R Z5574 u90 90) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2501 u108 108),(R Z6752 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3445,Z7617,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7811 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z978,(R (R Z4902 u72 72) u120 120),Z978,Z978⟩,⟨(R Z1920 u102 102),Z5858,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6974,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,(R (R Z3995 u72 72) u90 90),Z244,Z244⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5102 u90 90),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2049,(R Z6212 u82 82),Z2049,Z2049⟩,⟨Z3110,(R (R Z7147 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4574,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,Z5348,Z1404,Z1404⟩,⟨Z2339,(R (R Z6612 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7292 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4781 u72 72) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5669 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6786,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,Z7653,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,(R (R Z4966 u76 76) u90 90),Z1058,Z1058⟩,⟨Z1938,(R (R Z6012 u44 44) u108 108),Z1938,Z1938⟩,⟨(R u113 Z2946 113),Z7000,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4048 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1293,Z5153,Z1293,Z1293⟩,⟨Z2109,Z6320,Z2109,Z2109⟩,⟨(R u127 Z3166 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4678,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨Z2368,(R (R Z6676 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7439 u44 44) u108 108),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4814 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1773,Z5775,Z1773,Z1773⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6827,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3574,Z7683,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R (R Z5018 u76 76) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2004,Z6096,Z2004,Z2004⟩,⟨Z2992,(R Z7041 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z372 24),(R Z4220 u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1309,Z5183,Z1309,Z1309⟩,⟨(R u106 Z2179 106),Z6448,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3212,(R Z7234 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z682,Z4732,Z682,Z682⟩,⟨(R Z1496 u95 95),(R Z5527 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2401,(R Z6731 u82 82),Z2401,Z2401⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4859 u72 72) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R (R Z5804 u102 102) u120 120),Z1817,Z1817⟩,⟨Z2700,(R (R Z6858 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3632,(R (R Z7723 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7769,(R u65 Z20 65)⟩,⟨(R u87 Z950 87),(R Z4889 u72 72),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1885,Z5830,Z1885,Z1885⟩,⟨Z2769,(R Z6916 u82 82),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5059 u90 90),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2037,(R Z6175 u82 82),Z2037,Z2037⟩,⟨(R u127 Z3063 127),Z7111,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4412 u90 90) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1390 u95 95),(R Z5307 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2241,(R (R Z6551 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R Z7268 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,(R Z4764 u72 72),Z712,Z712⟩,⟨Z1535,(R (R Z5584 u90 90) u120 120),Z1535,Z1535⟩,⟨(R Z2505 u108 108),(R Z6756 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3456,(R (R Z7626 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7821,(R u1 Z38 1)⟩,⟨(R u24 Z987 24),(R Z4916 u76 76),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1926,Z5864,Z1926,Z1926⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6980,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z262,(R Z4012 u72 72),Z262,Z262⟩,⟨Z1260,(R Z5111 u90 90),Z1260,Z1260⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6228 u82 82),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z3125 63),Z7157,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4598 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,Z5362,Z1408,Z1408⟩,⟨Z2345,Z6628,Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7346,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4786 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5679 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6808,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,(R (R Z7662 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,(R (R Z4973 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1942,(R Z6035 u82 82),Z1942,Z1942⟩,⟨(R u113 Z2955 113),Z7012,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,(R Z5160 u102 102),Z1297,Z1297⟩,⟨(R u106 Z2115 106),(R (R Z6332 u44 44) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3194,(R Z7217 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4694,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1468 u31 31),(R Z5409 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2373 u42 42),(R (R Z6688 u44 44) u108 108),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3296 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4820 u72 72) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z6831,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,Z7690,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1094,(R (R Z5025 u76 76) u102 102),Z1094,Z1094⟩,⟨Z2010,Z6107,Z2010,Z2010⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7045 u82 82),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4280 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6475 u44 44) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3216,(R Z7241 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z690,(R (R (R Z4737 u72 72) u76 76) u90 90),Z690,Z690⟩,⟨(R u32 Z1501 32),(R (R Z5542 u90 90) u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6736,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,Z7589,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1825,(R (R Z5808 u102 102) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2727 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z7741,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7782 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u87 Z961 87),(R Z4893 u72 72),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1894,Z5834,Z1894,Z1894⟩,⟨Z2788,Z6944,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1194 24),(R Z5070 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2041,(R Z6191 u82 82),Z2041,Z2041⟩,⟨(R Z3094 u44 44),(R (R Z7123 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4458 u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u32 Z1395 32),(R Z5327 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2304,Z6568,Z2304,Z2304⟩,⟨(R u63 Z3239 63),(R Z7274 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z716,(R (R Z4770 u72 72) u90 90),Z716,Z716⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5614 u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6762 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,Z7642,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7828,(R u1 Z42 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4931 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1930,(R Z5870 u120 120),Z1930,Z1930⟩,⟨Z2912,Z6985,Z2912,Z2912⟩⟩,⟨⟨Z271,(R Z4026 u72 72),Z271,Z271⟩,⟨(R Z1282 u90 90),(R Z5129 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6255,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3151 127),(R Z7181 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4608 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1413 32),(R Z5379 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2351,Z6639,Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4791 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1734 u42 42),(R Z5755 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2548 49),Z6816,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z7667,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1080 24),(R (R Z4978 u76 76) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1948,Z6060,Z1948,Z1948⟩,⟨Z2965,Z7020,Z2965,Z2965⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4112 u76 76) u120 120),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1301,(R Z5164 u102 102),Z1301,Z1301⟩,⟨Z2125,Z6412,Z2125,Z2125⟩,⟨Z3199,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5416 u120 120),Z1478,Z1478⟩,⟨(R u106 Z2380 106),Z6719,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,(R (R Z7482 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4824 u72 72) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,(R Z5787 u120 120),Z1797,Z1797⟩,⟨(R u116 Z2682 116),Z6841,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3596,(R (R Z7700 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z167,Z3861,Z167,Z167⟩,⟨Z1112,(R Z5030 u76 76),Z1112,Z1112⟩,⟨Z2024,Z6123,Z2024,Z2024⟩,⟨(R u63 Z3024 63),(R Z7052 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4300,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1363 u31 31),(R (R Z5232 u90 90) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2187 106),Z6500,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3220,(R Z7248 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z695,(R (R Z4746 u72 72) u76 76),Z695,Z695⟩,⟨Z1506,(R (R Z5554 u90 90) u102 102),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6740,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R (R Z7600 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z886,(R (R Z4868 u72 72) u102 102),Z886,Z886⟩,⟨Z1845,(R Z5812 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2738 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7747,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7799,(R u65 Z28 65)⟩,⟨Z972,(R (R Z4898 u72 72) u120 120),Z972,Z972⟩,⟨Z1912,(R Z5854 u120 120),Z1912,Z1912⟩,⟨(R (R Z2804 u102 102) u114 114),Z6969,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3986 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5079 u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2045,(R Z6203 u82 82),Z2045,Z2045⟩,⟨(R u116 Z3099 116),Z7135,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4502 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1400 32),(R Z5336 u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2326,Z6603,Z2326,Z2326⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z720,(R Z4776 u72 72),Z720,Z720⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5628,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2530 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R (R Z7647 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R (R Z7845 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u87 Z1051 87),(R Z4939 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1934,Z5991,Z1934,Z1934⟩,⟨(R u49 Z2930 49),Z6994,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z290,(R Z4036 u72 72),Z290,Z290⟩,⟨Z1289,(R Z5148 u102 102),Z1289,Z1289⟩,⟨(R Z2104 u42 42),(R (R Z6275 u44 44) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7191 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4634,Z618,Z618⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5387 u102 102) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2358,Z6667,Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z7427,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4796 u72 72) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1753 106),(R Z5759 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2594,Z6821,Z2594,Z2594⟩,⟨Z3560,Z7672,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R Z4989 u76 76),Z1086,Z1086⟩,⟨Z1999,Z6076,Z1999,Z1999⟩,⟨(R Z2988 u42 42),Z7032,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4178 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1305,Z5178,Z1305,Z1305⟩,⟨(R u106 Z2169 106),Z6428,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3208,(R Z7229 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4716,Z669,Z669⟩,⟨Z1482,(R Z5519 u90 90),Z1482,Z1482⟩,⟨(R u106 Z2387 106),Z6724,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3326,Z7570,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4835 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1812,(R (R Z5793 u102 102) u120 120),Z1812,Z1812⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),Z6848,(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,⟨Z3616,(R (R Z7713 u44 44) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3868,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5042 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2029,Z6140,Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z7096,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4304 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,(R Z5274 u120 120),Z1371,Z1371⟩,⟨(R Z2214 u44 44),Z6512,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3224,(R Z7253 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z704,(R (R Z4750 u72 72) u76 76),Z704,Z704⟩,⟨(R u32 Z1512 32),(R Z5562 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2478,Z6747,Z2478,Z2478⟩,⟨Z3432,Z7610,Z3432,Z3432⟩⟩,⟨⟨Z917,(R (R (R Z4873 u72 72) u102 102) u120 120),Z917,Z917⟩,⟨(R u116 Z1854 116),(R Z5816 u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2745 113),(R Z6902 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3652,Z7753,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,Z7764,(R u1 Z8 1)⟩,⟨Z941,(R Z4879 u72 72),Z941,Z941⟩,⟨(R Z1866 u108 108),Z5827,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2765,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2765,Z2765⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1174 87),(R (R Z5051 u76 76) u120 120),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2034,Z6155,Z2034,Z2034⟩,⟨(R u127 Z3057 127),Z7106,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4404 u90 90),Z459,Z459⟩,⟨Z1387,(R Z5289 u120 120),Z1387,Z1387⟩,⟨(R Z2237 u108 108),Z6543,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3229,(R Z7264 u82 82),Z3229,Z3229⟩⟩,⟨⟨Z709,(R (R Z4759 u72 72) u102 102),Z709,Z709⟩,⟨Z1518,(R Z5577 u90 90),Z1518,Z1518⟩,⟨(R Z2502 u108 108),(R Z6753 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3451,(R (R Z7618 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7813,Z35⟩,⟨(R u24 Z981 24),(R Z4903 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1922 u102 102),Z5859,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6975,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z247,(R (R Z3996 u72 72) u90 90),Z247,Z247⟩,⟨Z1235,(R Z5103 u90 90),Z1235,Z1235⟩,⟨Z2050,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2050,Z2050⟩,⟨(R u116 Z3112 116),(R (R Z7153 u44 44) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4576,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1405 32),(R Z5349 u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2342,Z6615,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R Z7327 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4782 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5676 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R (R Z7655 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1063 87),(R (R Z4969 u76 76) u90 90),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1939,Z6015,Z1939,Z1939⟩,⟨(R u113 Z2947 113),Z7002,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4068 u76 76) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1294,(R Z5154 u120 120),Z1294,Z1294⟩,⟨(R u106 Z2110 106),Z6323,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3177,(R Z7200 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,Z5404,Z1452,Z1452⟩,⟨(R Z2369 u42 42),(R (R Z6683 u44 44) u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7446,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4816 u72 72) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R Z5776 u120 120),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6828,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3575,Z7687,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨(R u24 Z1091 24),(R (R Z5021 u76 76) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2006,Z6100,Z2006,Z2006⟩,⟨(R u106 Z2994 106),(R Z7042 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z375,(R Z4244 u120 120),Z375,Z375⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨(R u106 Z2180 106),Z6451,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3213,(R Z7236 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z684,(R (R Z4733 u72 72) u76 76),Z684,Z684⟩,⟨(R Z1497 u95 95),(R Z5528 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6732,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4860 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1818,(R Z5805 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2706 49),Z6859,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R (R Z7725 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7771 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z951,(R Z4890 u72 72),Z951,Z951⟩,⟨Z1886,Z5831,Z1886,Z1886⟩,⟨Z2773,Z6934,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5063,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2038,(R Z6176 u82 82),Z2038,Z2038⟩,⟨Z3068,(R (R Z7113 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z483 u42 42),(R Z4420 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1392 u95 95),Z5308,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2295,(R (R Z6552 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R Z7270 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z713,(R (R Z4765 u72 72) u120 120),Z713,Z713⟩,⟨Z1536,(R (R Z5585 u90 90) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R Z6757 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z7633,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R (R Z7823 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u116 Z1005 116),(R Z4917 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1927,Z5865,Z1927,Z1927⟩,⟨(R u24 Z2863 24),Z6981,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z263,(R (R Z4014 u72 72) u102 102),Z263,Z263⟩,⟨Z1273,(R (R Z5112 u90 90) u120 120),Z1273,Z1273⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6232 u82 82),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3127 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R Z4600 u102 102),Z579,Z579⟩,⟨Z1410,(R Z5373 u102 102),Z1410,Z1410⟩,⟨Z2347,Z6631,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R (R Z7348 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4787 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5683,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6810,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3517,Z7663,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1077 24),(R (R Z4975 u76 76) u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1943,(R Z6036 u82 82),Z1943,Z1943⟩,⟨(R u113 Z2956 113),Z7014,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4106 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,(R Z5161 u102 102),Z1298,Z1298⟩,⟨(R u106 Z2116 106),Z6335,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3195,(R Z7218 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4696,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1469 u31 31),(R Z5412 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u106 Z2375 106),Z6695,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7469 u44 44) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4821 u72 72) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,(R Z5783 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z6832,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R Z7692 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,⟨Z1095,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1095,Z1095⟩,⟨Z2015,Z6111,Z2015,Z2015⟩,⟨Z3018,(R Z7046 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4284,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R Z5205 u120 120),Z1355,Z1355⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6476 u44 44) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3217,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z691,(R (R Z4738 u72 72) u76 76),Z691,Z691⟩,⟨(R u32 Z1502 32),(R Z5543 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6737,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3380,(R (R Z7592 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4865 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1831,(R Z5809 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2731 113),Z6865,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,(R (R Z7743 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R (R Z7789 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z967,(R Z4894 u72 72),Z967,Z967⟩,⟨Z1896,(R Z5835 u120 120),Z1896,Z1896⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6961,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3910,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1195 24),Z5072,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2042,(R Z6195 u82 82),Z2042,Z2042⟩,⟨(R (R Z3095 u44 44) u52 52),Z7127,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4460 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1397,(R (R Z5331 u90 90) u102 102),Z1397,Z1397⟩,⟨Z2312,Z6580,Z2312,Z2312⟩,⟨(R u63 Z3241 63),(R Z7276 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z717,(R Z4772 u72 72),Z717,Z717⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5621 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6763 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3465,Z7643,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,Z7829,(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4934 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1931,Z5955,Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z272,(R Z4030 u72 72),Z272,Z272⟩,⟨(R Z1283 u90 90),Z5134,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6264,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3152 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4610 u102 102) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1414,(R Z5382 u102 102),Z1414,Z1414⟩,⟨Z2352,(R (R Z6655 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R (R Z7378 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4793 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R Z5756 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2549 49),Z6817,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R (R Z7668 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1081,(R Z4981 u76 76),Z1081,Z1081⟩,⟨Z1950,Z6067,Z1950,Z1950⟩,⟨Z2978,(R (R Z7027 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,Z5166,Z1302,Z1302⟩,⟨Z2135,Z6416,Z2135,Z2135⟩,⟨Z3200,(R Z7226 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4710 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,(R Z5511 u90 90),Z1479,Z1479⟩,⟨(R u106 Z2381 106),Z6720,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3321,Z7567,Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4825 u72 72) u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1798,(R Z5790 u102 102),Z1798,Z1798⟩,⟨(R u116 Z2683 116),(R (R Z6843 u44 44) u108 108),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,⟨Z1122,(R Z5031 u76 76),Z1122,Z1122⟩,⟨Z2025,Z6135,Z2025,Z2025⟩,⟨(R u63 Z3025 63),Z7058,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4301 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),(R Z5234 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6503,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3221,(R Z7249 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z697,(R (R Z4747 u72 72) u76 76),Z697,Z697⟩,⟨Z1507,(R (R Z5555 u90 90) u102 102),Z1507,Z1507⟩,⟨Z2454,(R (R Z6743 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3417,Z7601,Z3417,Z3417⟩⟩,⟨⟨Z887,(R (R Z4870 u72 72) u102 102),Z887,Z887⟩,⟨(R u116 Z1847 116),(R Z5813 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2739 113),Z6880,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R (R Z7749 u44 44) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,Z7801,(R u65 Z29 65)⟩,⟨Z973,(R Z4899 u72 72),Z973,Z973⟩,⟨Z1917,Z5855,Z1917,Z1917⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z6971,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3988 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5084,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2046,(R Z6204 u82 82),Z2046,Z2046⟩,⟨Z3101,(R (R Z7140 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z530 15),(R Z4556 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 Z1401 32),(R (R Z5337 u90 90) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2329,Z6607,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R Z4778 u72 72),Z721,Z721⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6775,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z7648,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1052 87),(R Z4948 u76 76),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1935,Z5999,Z1935,Z1935⟩,⟨(R u49 Z2932 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4038 u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1290,Z5149,Z1290,Z1290⟩,⟨(R Z2105 u42 42),(R (R Z6276 u44 44) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7192 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4636,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5389 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2362,Z6668,Z2362,Z2362⟩,⟨(R u63 Z3270 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4797 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5764,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2610 49),Z6822,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R (R Z7678 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R (R Z4993 u76 76) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2001,Z6080,Z2001,Z2001⟩,⟨(R Z2989 u42 42),Z7036,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4180 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1306,Z5179,Z1306,Z1306⟩,⟨(R u106 Z2170 106),(R (R Z6431 u44 44) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3209,(R Z7230 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z671,Z4720,Z671,Z671⟩,⟨Z1491,(R Z5522 u90 90),Z1491,Z1491⟩,⟨Z2390,(R (R Z6726 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3327,Z7571,Z3327,Z3327⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4836 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1813,(R Z5795 u102 102),Z1813,Z1813⟩,⟨(R (R u116 (R Z2696 u114 114) 116) u120 120),(R (R Z6851 u44 44) u108 108),(R (R u116 (R Z2696 u114 114) 116) u120 120),(R (R u116 (R Z2696 u114 114) 116) u120 120)⟩,⟨Z3618,Z7714,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3873,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5043 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2030,Z6143,Z2030,Z2030⟩,⟨(R u127 Z3049 127),Z7097,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4372 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R Z5277 u102 102),Z1375,Z1375⟩,⟨Z2229,(R (R Z6516 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3225,(R Z7255 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z705,(R Z4751 u72 72),Z705,Z705⟩,⟨(R u32 Z1513 32),(R (R Z5563 u90 90) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2479 u44 44),(R Z6748 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3434,Z7611,Z3434,Z3434⟩⟩,⟨⟨Z925,(R (R Z4874 u72 72) u102 102),Z925,Z925⟩,⟨(R u116 Z1856 116),Z5823,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2750,(R Z6905 u82 82),Z2750,Z2750⟩,⟨Z3654,(R (R Z7754 u44 44) u108 108),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7765,(R u1 Z18 1)⟩,⟨(R u87 Z948 87),(R (R Z4880 u72 72) u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨Z2767,(R Z6913 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R Z5054 u76 76) u120 120),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2035,Z6163,Z2035,Z2035⟩,⟨(R u127 Z3061 127),Z7107,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R Z4408 u90 90),Z471,Z471⟩,⟨(R Z1388 u95 95),(R Z5300 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2238 u108 108),Z6544,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7265 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,(R Z4762 u72 72),Z710,Z710⟩,⟨Z1519,(R (R Z5578 u90 90) u120 120),Z1519,Z1519⟩,⟨(R Z2503 u108 108),(R Z6754 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,(R (R Z7623 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,Z7817,(R u1 Z36 1)⟩,⟨(R u24 Z982 24),(R Z4904 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1923,(R Z5860 u120 120),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z256,(R Z3998 u72 72),Z256,Z256⟩,⟨Z1236,(R Z5105 u90 90),Z1236,Z1236⟩,⟨Z2053,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2053,Z2053⟩,⟨(R u116 Z3115 116),Z7154,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4580 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1406 32),Z5350,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2343,Z6623,Z2343,Z2343⟩,⟨(R u127 Z3254 127),Z7336,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4783 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5677 u102 102) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6791,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z7659,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u87 Z1064 87),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1940,Z6031,Z1940,Z1940⟩,⟨(R u113 Z2952 113),Z7009,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4086 u76 76) u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1295,(R Z5157 u102 102),Z1295,Z1295⟩,⟨(R u106 Z2112 106),Z6327,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3186,(R Z7215 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z643,(R Z4682 u120 120),Z643,Z643⟩,⟨Z1464,(R Z5405 u120 120),Z1464,Z1464⟩,⟨(R Z2370 u42 42),(R (R Z6684 u44 44) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3291 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,Z5779,Z1785,Z1785⟩,⟨(R u113 Z2632 113),Z6829,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7688,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨(R u24 Z1092 24),(R (R Z5023 u76 76) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2007,(R Z6103 u82 82),Z2007,Z2007⟩,⟨(R u106 Z2997 106),(R Z7043 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z406,Z4274,Z406,Z406⟩,⟨Z1311,(R Z5187 u120 120),Z1311,Z1311⟩,⟨(R u106 Z2181 106),Z6455,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3214,(R Z7237 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z688,(R (R Z4734 u72 72) u76 76),Z688,Z688⟩,⟨(R Z1499 u95 95),(R (R Z5529 u90 90) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6733,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,(R (R Z7583 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1819,(R Z5806 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2707 49),Z6861,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R (R Z7726 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7777 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z952,(R (R Z4891 u72 72) u120 120),Z952,Z952⟩,⟨Z1892,(R Z5832 u120 120),Z1892,Z1892⟩,⟨Z2776,Z6939,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5067,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2039,(R Z6184 u82 82),Z2039,Z2039⟩,⟨Z3071,Z7116,Z3071,Z3071⟩⟩,⟨⟨(R Z484 u42 42),Z4432,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1393 u95 95),(R Z5310 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2300,Z6555,Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z7271 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z714,(R Z4767 u72 72),Z714,Z714⟩,⟨Z1546,(R Z5608 u102 102),Z1546,Z1546⟩,⟨(R u49 Z2510 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3460,Z7636,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R (R Z7825 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u116 Z1006 116),(R (R Z4923 u76 76) u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1928,(R Z5866 u120 120),Z1928,Z1928⟩,⟨(R u24 Z2875 24),Z6982,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z267,(R (R Z4016 u72 72) u102 102),Z267,Z267⟩,⟨Z1274,(R Z5114 u90 90),Z1274,Z1274⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6236,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3128 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R Z4604 u102 102),Z586,Z586⟩,⟨(R u32 Z1411 32),Z5374,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2348,(R (R Z6635 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4789 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6811,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,Z7665,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1078 24),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1944,Z6044,Z1944,Z1944⟩,⟨(R u113 Z2958 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4108 u76 76),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1299,(R (R Z5162 u102 102) u120 120),Z1299,Z1299⟩,⟨(R u106 Z2119 106),Z6344,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3196,(R Z7219 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4698 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1470 u31 31),Z5414,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2377,(R Z6714 u82 82),Z2377,Z2377⟩,⟨Z3317,Z7472,Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4822 u72 72) u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1791,Z5785,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z7695,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,⟨Z1110,(R (R Z5027 u76 76) u102 102),Z1110,Z1110⟩,⟨Z2016,Z6119,Z2016,Z2016⟩,⟨(R u63 Z3019 63),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4296,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R Z5222 u90 90),Z1356,Z1356⟩,⟨(R (R u106 Z2185 106) u108 108),Z6487,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3218,(R Z7246 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z692,(R (R Z4741 u72 72) u76 76),Z692,Z692⟩,⟨(R u32 Z1503 32),(R Z5547 u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6738,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,Z7593,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1840 u44 44),(R Z5810 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2732 113),Z6867,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,Z7744,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R (R Z7790 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z970,(R (R Z4895 u72 72) u120 120),Z970,Z970⟩,⟨Z1897,(R Z5836 u120 120),Z1897,Z1897⟩,⟨(R (R Z2801 u114 114) u120 120),Z6964,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5074 u90 90),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2043,(R Z6196 u82 82),Z2043,Z2043⟩,⟨(R (R Z3096 u44 44) u52 52),Z7130,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z512,Z4476,Z512,Z512⟩,⟨Z1398,(R Z5332 u90 90),Z1398,Z1398⟩,⟨Z2318,(R (R Z6583 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3242 63),(R Z7277 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z718,(R Z4774 u72 72),Z718,Z718⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5622 u102 102) u120 120),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6769,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,Z7644,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,Z7832,(R u1 Z44 1)⟩,⟨(R Z1046 u23 23),(R Z4935 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1932,Z5959,Z1932,Z1932⟩,⟨(R u49 Z2921 49),Z6990,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z273,(R Z4032 u72 72),Z273,Z273⟩,⟨(R Z1285 u90 90),(R Z5135 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2083,Z6271,Z2083,Z2083⟩,⟨(R u127 Z3153 127),(R Z7184 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4620 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1429,(R Z5385 u102 102),Z1429,Z1429⟩,⟨Z2356,(R (R Z6656 u44 44) u108 108),Z2356,Z2356⟩,⟨(R u63 Z3267 63),Z7424,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4794 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R Z5757 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2550 49),Z6818,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,Z7669,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1082,(R (R Z4982 u76 76) u102 102),Z1082,Z1082⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R (R Z7029 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4156 u102 102),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1303,Z5167,Z1303,Z1303⟩,⟨(R u106 Z2167 106),Z6420,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3201,(R Z7227 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R Z4712 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,(R (R Z5512 u90 90) u102 102),Z1480,Z1480⟩,⟨Z2384,Z6721,Z2384,Z2384⟩,⟨Z3324,Z7568,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R Z4828 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,(R Z5791 u102 102),Z1799,Z1799⟩,⟨(R u116 Z2693 116),Z6844,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3614,(R (R Z7707 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5032 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2027,Z6136,Z2027,Z2027⟩,⟨(R u63 Z3036 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4302 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u31 31),(R Z5244 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨Z3222,(R Z7250 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z702,(R (R (R Z4748 u72 72) u76 76) u120 120),Z702,Z702⟩,⟨Z1510,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1510,Z1510⟩,⟨(R Z2476 u44 44),Z6744,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3418,Z7604,Z3418,Z3418⟩⟩,⟨⟨Z888,(R (R Z4871 u72 72) u102 102),Z888,Z888⟩,⟨Z1848,(R (R Z5814 u102 102) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6883,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,Z7750,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3706,(R (R Z7808 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z975 24),(R Z4900 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1918 u102 102),Z5856,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6972,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3993 u72 72) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1201 24),(R Z5085 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2047,(R Z6207 u82 82),Z2047,Z2047⟩,⟨(R u116 Z3106 116),Z7144,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4560,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,(R Z5339 u90 90),Z1402,Z1402⟩,⟨Z2330,Z6608,Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4779 u72 72),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5643,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6778,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7650,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1053 87),(R (R Z4949 u76 76) u120 120),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1936,Z6007,Z1936,Z1936⟩,⟨(R u113 Z2940 113),Z6997,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4040 u72 72) u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1291,Z5151,Z1291,Z1291⟩,⟨(R Z2107 u42 42),Z6300,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7194 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4638 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5393,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2363,Z6672,Z2363,Z2363⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7430,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4798 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5765 u120 120),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6824 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3566,(R (R Z7680 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R (R Z5012 u76 76) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2002,(R (R Z6083 u44 44) u108 108),Z2002,Z2002⟩,⟨(R Z2990 u42 42),(R Z7037 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z366,(R Z4200 u90 90),Z366,Z366⟩,⟨Z1307,(R Z5180 u120 120),Z1307,Z1307⟩,⟨(R u106 Z2171 106),(R (R Z6432 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3210,(R Z7231 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z676,(R Z4724 u120 120),Z676,Z676⟩,⟨(R Z1494 u95 95),(R (R Z5523 u90 90) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u106 Z2393 106),Z6727,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3328,(R (R Z7573 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z788 79),(R Z4839 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1814,(R Z5802 u102 102),Z1814,Z1814⟩,⟨(R u116 (R Z2697 u114 114) 116),Z6854,(R u116 (R Z2697 u114 114) 116),(R u116 (R Z2697 u114 114) 116)⟩,⟨Z3619,Z7717,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3874,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1167 87),(R Z5047 u76 76),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2031,Z6147,Z2031,Z2031⟩,⟨(R u127 Z3050 127),Z7098,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4384 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,(R Z5281 u102 102),Z1376,Z1376⟩,⟨Z2230,Z6519,Z2230,Z2230⟩,⟨Z3226,(R Z7256 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z706,(R Z4752 u72 72),Z706,Z706⟩,⟨(R u32 Z1514 32),(R Z5572 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2494,(R Z6749 u82 82),Z2494,Z2494⟩,⟨Z3437,Z7612,Z3437,Z3437⟩⟩,⟨⟨Z926,(R (R Z4875 u72 72) u102 102),Z926,Z926⟩,⟨Z1857,Z5824,Z1857,Z1857⟩,⟨Z2753,(R Z6907 u82 82),Z2753,Z2753⟩,⟨Z3661,(R (R Z7759 u44 44) u108 108),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29231 ok29231)
