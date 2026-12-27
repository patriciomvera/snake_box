import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s12976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9002983993249698086980) (lf 90117) (lf 90117)) (lf 8634058123378647646346) (lf 3227987) (lf 113263388786766)) (node (lf 1237015) (lf 48934106603545) (lf 963877533110681628) (lf 15838576735)) (node (lf 15503646887) (lf 16443547845) (lf 13690732568) (lf 7969876226739257507860)) (node (lf 66524816023605) (lf 1711436585663037532) (lf 13691191336) (lf 8707691958588081111082))) (node (node (node (lf 1089541) (lf 1062968266563846232) (lf 1089541) (lf 1089541)) (lf 13893189830) (lf 3309923) (lf 13691224176)) (node (lf 10537361555) (lf 120960977617050) (lf 13422460963) (lf 1062960569982378058)) (node (lf 30240126951443) (lf 15906726091) (lf 117661435084824) (lf 6789149506826970382372)) (node (lf 12550815898) (lf 3490073) (lf 98964368982068) (lf 134152767569976))) (node (node (lf 13356032135) (lf 64327403610195) (lf 3408249) (lf 90166329114636)) (node (lf 120956816408724) (lf 778319) (lf 13087244372) (lf 11140382732)) (node (lf 64324987297813) (lf 7852679251) (lf 810733702887145500) (lf 115459727441956)) (node (lf 1459221259480481796) (lf 3195187) (lf 117661435084864) (lf 9002983986652628320312))) (node (node (lf 10403094675) (lf 64327672045589) (lf 3441023) (lf 81370840555540)) (node (lf 352291) (lf 1925315) (lf 117653515862040) (lf 15838576652)) (node (lf 101167352135846) (lf 66528306077785) (lf 102258876825640) (lf 6789203551122010554406)) (node (lf 8486466154191170060422) (lf 3293509) (lf 13691846768) (lf 134154915053656)))) (node (node (node (node (lf 1138821) (lf 9003002008747719229510) (lf 1138821) (lf 1138821)) (lf 130306960629963) (lf 3211609) (lf 119860458373204)) (node (lf 14429642899) (lf 14564384969) (lf 112163273752630) (lf 945863680263340100)) (node (lf 1333122668064743462) (lf 7986815079) (lf 119852807749656) (lf 7748524305053594992660)) (node (lf 35737953443865) (lf 974959) (lf 981902372551442472) (lf 8707836073776157229098))) (node (node (lf 4630814725) (lf 22549495886) (lf 3285391) (lf 963883578008715342)) (node (lf 12550627475) (lf 51133398294557) (lf 117661435977814) (lf 990910671653404760)) (node (lf 100617462112403) (lf 7584194667) (lf 963883575726948376) (lf 7969759141945038684196)) (node (lf 1441187619047669792) (lf 3408159) (lf 112163609296950) (lf 7969876246530466807864))) (node (node (lf 1138699) (lf 51132995624981) (lf 3539321) (lf 111057050353676)) (node (lf 778273) (lf 942181) (lf 13087244400) (lf 972870983906312204)) (node (lf 101716973625493) (lf 16443662515) (lf 927851484870721564) (lf 134151425392676)) (node (lf 918844288368394372) (lf 3350935) (lf 963883575726948416) (lf 118760409858116))) (node (node (lf 12013756563) (lf 103367511432038939215151126) (lf 107214866432024) (lf 909817291058266148)) (node (lf 1400995) (lf 1876069) (lf 8321826840) (lf 1062968266563715084)) (node (lf 1515577) (lf 13872496543863466164312) (lf 113254932676648) (lf 7969822193439333613606)) (node (lf 14564270277) (lf 3227975) (lf 113263120416846) (lf 9002902928456405270596)))) (node (node (node (node (lf 1138823) (lf 9002983996548232970314) (lf 1138823) (lf 1138823)) (lf 129756131049668) (lf 3391835) (lf 981902380201885782)) (node (lf 963870385950048390) (lf 104576584825608357357961242) (lf 112163273785402) (lf 1062957271447494724)) (node (lf 1053944578863022218) (lf 15503777959) (lf 13691846680) (lf 7969939277134040809492)) (node (lf 1515702) (lf 3187075) (lf 8053981224) (lf 129754318340146))) (node (node (lf 11074183301) (lf 50033618231379) (lf 3482023) (lf 981897976786665550)) (node (lf 14698373275) (lf 1567320846287716380) (lf 13691805820) (lf 1062970465587028060)) (node (lf 1482805) (lf 15906717924) (lf 8322187288) (lf 7231952429390097743908)) (node (lf 581699) (lf 3309861) (lf 112162400862262) (lf 891813888269008952))) (node (node (lf 11476885643) (lf 51133264076869) (lf 3391869) (lf 6980100108)) (node (lf 86441664369572614215221262) (lf 1925349) (lf 98959536488472) (lf 891813885987192844)) (node (lf 1098977826827436180) (lf 112434528969722038816768052) (lf 7896134290838605381660) (lf 7969903257133114802212)) (node (lf 12027736550504854511682) (lf 3473729) (lf 8053751872) (lf 118760544075846))) (node (node (lf 1220629) (lf 119311441649815) (lf 13086916632) (lf 90166933577764)) (node (lf 88255274414891845003001860) (lf 7047258149) (lf 98964099989528) (lf 8117396136133673811988)) (node (lf 35737953558569) (lf 8389615707) (lf 7516717096) (lf 107763280150566)) (node (lf 12175256455500754599946) (lf 3195211) (lf 13422755924) (lf 7969939303522319876164)))) (node (node (node (node (lf 1204363) (lf 9002984000946279481426) (lf 1204363) (lf 1204363)) (lf 5302214727) (lf 3277149) (lf 119860458553434)) (node (lf 1269787) (lf 121510733373595) (lf 113262784528448) (lf 1062958370959122502)) (node (lf 7315169293) (lf 13282196222757368004648) (lf 119860189937688) (lf 8117540251321749930004)) (node (lf 11585104751532957843482) (lf 3350935) (lf 109963243290676) (lf 111063023042616))) (node (node (lf 4765048839) (lf 981902380672499858) (lf 3309941) (lf 981902374027870294)) (node (lf 10478164982626875818004) (lf 14832738461) (lf 113262784905294) (lf 11006148620)) (node (lf 64324987412501) (lf 7584211023) (lf 8053981208) (lf 8707691955289546227748)) (node (lf 1630403) (lf 3309863) (lf 13422460992) (lf 8707773031077955321912))) (node (node (lf 1206980094170578948) (lf 48933972254741) (lf 3506557) (lf 909808494965243924)) (node (lf 4362346525) (lf 1925351) (lf 13422100504) (lf 1062950674377408524)) (node (lf 101717107957927) (lf 8121147507) (lf 109963242799144) (lf 8707836070477622345764)) (node (lf 113812943986823) (lf 3178821) (lf 8322482240) (lf 129756465823826))) (node (node (lf 85771907383428) (lf 118761685827734) (lf 13087211544) (lf 13556768842)) (node (lf 1026919682161262724) (lf 6778560549) (lf 100063611633688) (lf 134150351650836)) (node (lf 66524279136297) (lf 14020088513050675347548) (lf 13422460968) (lf 101166478721066)) (node (lf 120410282221707) (lf 3211601) (lf 119860190183514) (lf 9002956971651933814852))))) (node (node (node (node (node (lf 155655) (lf 9003002007648207601732) (lf 155655) (lf 155655)) (lf 8634058124478159274122) (lf 3277139) (lf 113263388852302)) (node (lf 3691192343) (lf 66526426882073) (lf 981891931620196380) (lf 16375513183)) (node (lf 1035927981061849222) (lf 16443547813) (lf 113254932676632) (lf 8117450179329202356244)) (node (lf 31339638497305) (lf 1007735) (lf 113257751363624) (lf 11409358890))) (node (node (node (lf 2483134469) (lf 1098999263142936668) (lf 2483134469) (lf 2483134469)) (lf 1695946) (lf 3178857) (lf 13691224184)) (node (lf 10537361547) (lf 120410617757850) (lf 13422460995) (lf 972892974609006674)) (node (lf 92487031301390908245950482) (lf 15906726059) (lf 13691125784) (lf 6789167521225479897124)) (node (lf 532543) (lf 3522841) (lf 112162400370742) (lf 7305793459875714990136))) (node (node (lf 1646727) (lf 48933972369429) (lf 3424633) (lf 778252)) (node (lf 14765236378) (lf 1810649) (lf 117660831383638) (lf 828755793682972684)) (node (lf 101716973740197) (lf 7852679219) (lf 112160655540252) (lf 118758262374436)) (node (lf 11953940565910645915652) (lf 3326259) (lf 13691125824) (lf 1062950674377801784))) (node (node (lf 14161191059) (lf 64327135043605) (lf 3506559) (lf 1062930883168428052)) (node (lf 417827) (lf 1990851) (lf 119852807553048) (lf 1062957271447273484)) (node (lf 101167352135830) (lf 66528306077753) (lf 102262634922024) (lf 7231952430489609371686)) (node (lf 8486466157489704943750) (lf 3342661) (lf 13691846776) (lf 15838576744)))) (node (node (node (node (lf 1204357) (lf 8117513259410799607882) (lf 1204357) (lf 1204357)) (lf 130306960629957) (lf 3227993) (lf 13691125844)) (node (lf 12282159239) (lf 14564376776) (lf 927848737836482614) (lf 972885278027612228)) (node (lf 1333122668064743460) (lf 7047274567) (lf 7516717080) (lf 9002902902068126203924)) (node (lf 66524816023593) (lf 974943) (lf 117655261069352) (lf 101167015591986))) (node (node (lf 1220741) (lf 2752590) (lf 3375473) (lf 963883578277150798)) (node (lf 14698111123) (lf 68725718605853) (lf 119860459233370) (lf 118754235899992)) (node (lf 133602945179827) (lf 8389501035) (lf 981897974504865816) (lf 6789203550022498926628)) (node (lf 175926223028280) (lf 3490079) (lf 981894682144096310) (lf 882806689014251576))) (node (node (lf 2885787659) (lf 64327135158341) (lf 3187075) (lf 115455096930316)) (node (lf 221207) (lf 942183) (lf 85764591550488) (lf 828760191729549324)) (node (lf 134702591025317) (lf 16309182643) (lf 927853683893977116) (lf 882795693897973796)) (node (lf 1026930679425286276) (lf 3375425) (lf 981897974504865856) (lf 13154189380))) (node (node (lf 14161240211) (lf 103367511432038939215052822) (lf 13691543576) (lf 945846088077295652)) (node (lf 1466531) (lf 7315726437) (lf 819754091852234776) (lf 1098997064119549964)) (node (lf 35737953558581) (lf 13872496543863466164280) (lf 5637668904) (lf 828753597881057318)) (node (lf 118760746303684) (lf 3293511) (lf 117661166649428) (lf 7748542345840383574084)))) (node (node (node (node (lf 1204359) (lf 9003002010946742485066) (lf 1204359) (lf 1204359)) (lf 129757137707210) (lf 3490139) (lf 117661435297878)) (node (lf 10330573015638421454868) (lf 104576584825608357357895706) (lf 927848738104918074) (lf 909835982755938374)) (node (lf 2885984269) (lf 66528037642281) (lf 113263120072728) (lf 8117513229723985657876)) (node (lf 1515700) (lf 3219847) (lf 8322482216) (lf 8707836078174203740210))) (node (node (lf 13221666949) (lf 102158438020456222141603906) (lf 3539313) (lf 981902372551442516)) (node (lf 1286173) (lf 14832853197) (lf 113262784577614) (lf 129749620686943)) (node (lf 64325255864371) (lf 15906717900) (lf 981902372551442456) (lf 7305739405685070168100)) (node (lf 614467) (lf 3326245) (lf 102262634971194) (lf 8707755016679445807160))) (node (node (lf 13624369291) (lf 64327672078421) (lf 3416479) (lf 129749620613132)) (node (lf 1269911) (lf 1990885) (lf 100059182333976) (lf 909828284765110284)) (node (lf 1098979476296204436) (lf 112434676543674628493180980) (lf 8043744272225569259548) (lf 7969939285930133831716)) (node (lf 12027736546106338197510) (lf 3506497) (lf 981902372551442496) (lf 129755660517446))) (node (node (lf 46731190542357) (lf 118211661586583) (lf 117658683621400) (lf 1062939679261450276)) (node (lf 98967120789636) (lf 7315693637) (lf 100059853537304) (lf 9002839851673342902292)) (node (lf 35737953558553) (lf 8389615675) (lf 8053588008) (lf 129753513033766)) (node (lf 12175328513094792527882) (lf 3244363) (lf 13422788692) (lf 8117513256112264724548)))) (node (node (node (node (lf 1597579) (lf 9003002015344788996178) (lf 1597579) (lf 1597579)) (lf 7449731147) (lf 3318163) (lf 119860458618970)) (node (lf 3959660571) (lf 120410684874907) (lf 13087146048) (lf 945866978798223434)) (node (lf 1400999) (lf 1925227) (lf 13422755864) (lf 8707836061681529323540)) (node (lf 102816351084699) (lf 3326221) (lf 112162266611764) (lf 118759604551736))) (node (node (lf 1237127) (lf 1089988771729391762) (lf 3342709) (lf 981902374564741206)) (node (lf 121506572230805) (lf 121510666272924) (lf 117660831105108) (lf 882795691481792524)) (node (lf 31339638464533) (lf 7584194665) (lf 8322482200) (lf 107763145932836)) (node (lf 1663171) (lf 3326247) (lf 119860189937728) (lf 7969939296925250109496))) (node (node (lf 3422724115) (lf 64327403610133) (lf 3539325) (lf 945837291984273428)) (node (lf 4362346521) (lf 1990887) (lf 13690535960) (lf 1098979471933243404)) (node (lf 101717107957911) (lf 8121147495) (lf 98964099989544) (lf 9002983975657512042532)) (node (lf 127008023109831) (lf 3195205) (lf 13691846740) (lf 134154512400466))) (node (node (lf 98966516703378) (lf 118211594469526) (lf 13087244312) (lf 14093639762)) (node (lf 1368103) (lf 16443613413) (lf 102258876825624) (lf 7305793440084505690132)) (node (lf 66524279136281) (lf 1711436586065756268) (lf 13422755880) (lf 7231952432688632627242)) (node (lf 120410416439435) (lf 3244369) (lf 119860190216282) (lf 8117540277710028996676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1062957271447568452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 121509793849541) (lf 3424599) (lf 113263388885070)) (node (lf 5838675991) (lf 66526426865689) (lf 107212853706780) (lf 891820484734795844)) (node (lf 57727112241189) (lf 15369543845) (lf 5637668888) (lf 8707745989688981749780)) (node (lf 66524279119913) (lf 1007727) (lf 117653516222504) (lf 129753781469226))) (node (node (node (lf 4630618117) (lf 1099008059235991656) (lf 4630618117) (lf 4630618117)) (lf 1695942) (lf 3211625) (lf 963883575726997582)) (node (lf 12550643867) (lf 1810525) (lf 113263389466702) (lf 990907373118521426)) (node (lf 92487031319405306755432466) (lf 15772246187) (lf 13691191320) (lf 93469494558756)) (node (lf 516155) (lf 3490077) (lf 981884780365217846) (lf 7453367412465659838520))) (node (node (lf 1646725) (lf 51132995625029) (lf 3449251) (lf 107758515421196)) (node (lf 14765236372) (lf 1802456) (lf 117660831416406) (lf 11408850956)) (node (lf 101716973740181) (lf 7718199347) (lf 85769960554524) (lf 11006705700)) (node (lf 11953940565910645915652) (lf 3359035) (lf 13691191360) (lf 9003074058645175894072))) (node (node (lf 12013723795) (lf 1761367) (lf 3539327) (lf 882795693293994020)) (node (lf 1351843) (lf 1990819) (lf 7516520472) (lf 972892974139195404)) (node (lf 101167352037526) (lf 66528305946681) (lf 13422297128) (lf 7305739406784581795878)) (node (lf 13490512069) (lf 3162439) (lf 13691846780) (lf 134156257230956)))) (node (node (node (node (lf 1335429) (lf 9002956974950468698186) (lf 1335429) (lf 1335429)) (lf 1062970472097464516) (lf 3277145) (lf 13691191380)) (node (lf 14429642887) (lf 51133398278219) (lf 107214598209590) (lf 990899676537126980)) (node (lf 1400875) (lf 7047274535) (lf 8053587992) (lf 7748542319452104507412)) (node (lf 66524816023577) (lf 14093861976347205419070) (lf 117655797940264) (lf 7453313365971596410930))) (node (node (lf 1351813) (lf 2752624) (lf 3441009) (lf 981897975981359182)) (node (lf 12550627467) (lf 68725718556701) (lf 13691805808) (lf 1062968266563772504)) (node (lf 6863008549520194945170) (lf 7584194661) (lf 113257751363608) (lf 97867541135396)) (node (lf 175926223028256) (lf 3178789) (lf 112162400534582) (lf 8707746009480191049784))) (node (node (lf 5033271307) (lf 46734814781461) (lf 3219847) (lf 118753631862796)) (node (lf 778267) (lf 106994141370981130044981282) (lf 85766202163224) (lf 12348489740)) (node (lf 134702322458773) (lf 2007157) (lf 963882480913006620) (lf 8707745998485074772004)) (node (lf 1026932878448541828) (lf 3408193) (lf 113257751363648) (lf 129755526299716))) (node (node (lf 14161436819) (lf 119311441748167) (lf 13691805720) (lf 972867685841567780)) (node (lf 1351717) (lf 7852597349) (lf 98960341893144) (lf 90169885884436)) (node (lf 31339772813353) (lf 13872496543863466033208) (lf 117653516058664) (lf 8707691956389057855526)) (node (lf 1663051) (lf 3342663) (lf 119860189937748) (lf 8117477227315245695044)))) (node (node (node (node (lf 1335431) (lf 1098989367538286666) (lf 1335431) (lf 1335431)) (lf 129757137707204) (lf 3539291) (lf 117661435363414)) (node (lf 84628054252200188107210772) (lf 121510733439179) (lf 981891933633462330) (lf 972886377539240006)) (node (lf 7315218469) (lf 13282196226605860044900) (lf 13422460952) (lf 8707809040083765051412)) (node (lf 11585104751532957909034) (lf 3285391) (lf 819754092523339828) (lf 107764488110136))) (node (node (lf 13221798021) (lf 133605361377491) (lf 3178869) (lf 117656066375764)) (node (lf 15944730714125) (lf 14832853149) (lf 963883583041880142) (lf 828743699054886924)) (node (lf 29140480991253) (lf 15906668748) (lf 117655797940248) (lf 7453313358275015016484)) (node (lf 680003) (lf 3162407) (lf 13691846720) (lf 9002902921859335503928))) (node (node (lf 13624500363) (lf 51133264076821) (lf 3441021) (lf 738671709124853780)) (node (lf 1261718) (lf 1876163) (lf 102258474024984) (lf 972878680487821324)) (node (lf 1499191) (lf 16443654372) (lf 819754091852234792) (lf 8117513238520078680100)) (node (lf 12027736550504384708614) (lf 3522881) (lf 117655797940288) (lf 118760812511306))) (node (node (lf 83418980840614172431630340) (lf 118761685926086) (lf 117660831105048) (lf 13154115652)) (node (lf 125355399856260) (lf 7315693605) (lf 112162400288792) (lf 9932963860)) (node (lf 66524816023607) (lf 8255135803) (lf 8322023464) (lf 8707836071577133973542)) (node (lf 120410416455883) (lf 3260747) (lf 117661166927958) (lf 945863680867319876)))) (node (node (node (node (lf 1597587) (lf 1098993765584797778) (lf 1597587) (lf 1597587)) (lf 5302181903) (lf 3514795) (lf 119860458651738)) (node (lf 6107144219) (lf 120960977617098) (lf 13087244352) (lf 972888576562495562)) (node (lf 1392806) (lf 7315742795) (lf 113263388508184) (lf 9002983966861419020308)) (node (lf 102816283967642) (lf 3326229) (lf 98964100251700) (lf 12348883000))) (node (node (lf 1368199) (lf 1089990970752647314) (lf 3252619) (lf 981902374833176662)) (node (lf 10537353364) (lf 778331) (lf 13087146068) (lf 972867685371379724)) (node (lf 64325255864357) (lf 1657386792662171752) (lf 85766202261532) (lf 108862657576996)) (node (lf 1728707) (lf 3424553) (lf 13422755904) (lf 9002956965054864048184))) (node (node (lf 5570453523) (lf 64327672045637) (lf 3359103) (lf 972858889748545556)) (node (lf 303139) (lf 1892547) (lf 113254932480024) (lf 14496235532)) (node (lf 101717107859607) (lf 8121147479) (lf 100059853537320) (lf 1062939679261524004)) (node (lf 7896134315035445444742) (lf 3227973) (lf 117661436018774) (lf 14496366680))) (node (node (lf 98966046916740) (lf 1777753) (lf 927848736091652124) (lf 852063)) (node (lf 10847144912192706764834) (lf 15906676933) (lf 102262634922008) (lf 7453367392674450538516)) (node (lf 35737953542185) (lf 1711436586065756252) (lf 13690896424) (lf 7305739408983605051434)) (node (lf 8043708269824413548682) (lf 3260753) (lf 113263388557390) (lf 972885278631592004))))) (node (node (node (node (node (lf 1106053) (lf 9002956972751445442630) (lf 1106053) (lf 1106053)) (lf 130305886871749) (lf 3490135) (lf 117661435084884)) (node (lf 12282159251) (lf 1549304248486510676) (lf 13691805736) (lf 909834883244310596)) (node (lf 57728185999399) (lf 1099008066820014244) (lf 117653516058648) (lf 9002893894868871446548)) (node (lf 66524279119897) (lf 1007711) (lf 8053751848) (lf 8707746001783609655338))) (node (node (lf 4630683653) (lf 13893189830) (lf 3260777) (lf 981897974504915022)) (node (lf 14698127515) (lf 68725718605909) (lf 13691805780) (lf 1062964968028889170)) (node (lf 102816619602099) (lf 1941613) (lf 13691224088) (lf 7231889378995314442276)) (node (lf 516151) (lf 3522845) (lf 100063611715638) (lf 7748515317645549535288))) (node (node (lf 13422870660) (lf 64327672045651) (lf 3506553) (lf 108858027065356)) (node (lf 270363) (lf 843877) (lf 119859854671962) (lf 882798990016725004)) (node (lf 134702591025331) (lf 16443662547) (lf 112163609083932) (lf 129753378816036)) (node (lf 1026932878649893058) (lf 3391803) (lf 13691224128) (lf 115461874925636))) (node (node (lf 14161207443) (lf 48934106587207) (lf 107212852920344) (lf 891802892548751396)) (node (lf 1368227) (lf 8929278100447367282850) (lf 8053391384) (lf 118754235842572)) (node (lf 100617260679318) (lf 66527500640313) (lf 13690732584) (lf 7453313359374526644262)) (node (lf 14564270279) (lf 3211591) (lf 113263120121934) (lf 8117459212916736180292)))) (node (node (node (node (lf 1597573) (lf 8707836091368343273546) (lf 1597573) (lf 1597573)) (lf 120960038027460) (lf 3359067) (lf 13691224148)) (node (lf 14429905047) (lf 104575551798932480008470554) (lf 107214598537270) (lf 107759119622212)) (node (lf 12550758539) (lf 6912794663) (lf 8322023448) (lf 9002920916466635718676)) (node (lf 66524279021593) (lf 3162371) (lf 119854821228584) (lf 107764085456946))) (node (node (lf 1613957) (lf 1728595) (lf 3457393) (lf 981897976518230094)) (node (lf 14698111115) (lf 1567320846287716436) (lf 13691805816) (lf 120953259155548)) (node (lf 8929061901273685835922) (lf 8389533805) (lf 8053751832) (lf 101166076067876)) (node (lf 565315) (lf 3195173) (lf 112162400829494) (lf 9002893914660080746552))) (node (node (lf 5033517067) (lf 64327135158293) (lf 3375485) (lf 120952655151116)) (node (lf 778263) (lf 1892581) (lf 85769960259608) (lf 882806686598234124)) (node (lf 1098979476296319124) (lf 68727597867093) (lf 112160655933468) (lf 7969885242734605287460)) (node (lf 1630279) (lf 3440961) (lf 117653516222528) (lf 134153572876356))) (node (node (lf 7748434236364146507923) (lf 119311441748119) (lf 113262784528408) (lf 990882084351082532)) (node (lf 3557105701) (lf 7047258181) (lf 98961684070424) (lf 101165002326036)) (node (lf 31339772813337) (lf 13872496543862660726840) (lf 119852807749672) (lf 9002839861568947552294)) (node (lf 12175328519692063694914) (lf 3162443) (lf 13422690388) (lf 9002920942854914785348)))) (node (node (node (node (lf 1597575) (lf 8707836095766389784658) (lf 1597575) (lf 1597575)) (lf 1695823) (lf 3244381) (lf 117661435396182)) (node (lf 10330573028833030774806) (lf 121510733439131) (lf 107214866972730) (lf 990900776048754758)) (node (lf 7315218445) (lf 13282160193960349040680) (lf 117661166649368) (lf 9002956945263654748180)) (node (lf 11585104751532957909018) (lf 3326211) (lf 98964100087860) (lf 108863999754296))) (node (node (lf 4764852231) (lf 1089990970954113218) (lf 3277173) (lf 8322482260)) (node (lf 51129237020685) (lf 121510733389981) (lf 981897981551394894) (lf 828752495148040204)) (node (lf 64324987412517) (lf 7584211047) (lf 119854821228568) (lf 828752498369429540)) (node (lf 1614019) (lf 3211559) (lf 113263120072768) (lf 909828286778523704))) (node (node (lf 111062084173963) (lf 64327403610181) (lf 3473789) (lf 882786897200971796)) (node (lf 2214830105) (lf 1876131) (lf 4295295000) (lf 101162049536012)) (node (lf 31339772796967) (lf 134706416615604) (lf 98960341893160) (lf 972867686445547556)) (node (lf 118211393167559) (lf 3547567) (lf 8053981248) (lf 129755928952906))) (node (node (lf 83418980840616371454885892) (lf 118761685926038) (lf 119859854393368) (lf 13288333382)) (node (lf 1026919682161262724) (lf 7852564549) (lf 981884780365135896) (lf 129752305074196)) (node (lf 31339772715033) (lf 68727329366109) (lf 13691846696) (lf 6789203553321033809962)) (node (lf 113813212455051) (lf 3178833) (lf 119860190117978) (lf 8707809066472044118084)))) (node (node (node (node (lf 7158066364012550996100) (lf 9003002018643323879512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 13893189830) (lf 3228003) (lf 13691191408)) (node (lf 6107389979) (lf 990912328639266970) (lf 13691846851) (lf 990902975072010314)) (node (lf 1466419) (lf 7181262891) (lf 13690896408) (lf 9003001981259928535060)) (node (lf 12550815914) (lf 3424537) (lf 981883682867068980) (lf 129754720993336))) (node (node (lf 1630343) (lf 48933972369477) (lf 3375481) (lf 81370235961356)) (node (lf 120956816408724) (lf 778327) (lf 13087211604) (lf 828753594659684364)) (node (lf 64325255864341) (lf 7986913395) (lf 85769960357916) (lf 111061680865316)) (node (lf 1459221260487139394) (lf 3162419) (lf 13690896448) (lf 972878681561825336))) (node (node (lf 10134659219) (lf 51132995510293) (lf 3383707) (lf 990873288258060308)) (node (lf 319523) (lf 1990891) (lf 5637472280) (lf 851980)) (node (lf 828762948696850582) (lf 8121147447) (lf 100063611633704) (lf 6789167522324991524902)) (node (lf 8486430125394151096454) (lf 3260741) (lf 119860459274330) (lf 129756868477016))) (node (node (lf 98966516703364) (lf 66526426882133) (lf 107212853379100) (lf 15838576703)) (node (lf 88859811120682653817520134) (lf 15906676901) (lf 13422297112) (lf 7748515297854340235284)) (node (lf 35737953542169) (lf 1711436586065690716) (lf 117661435084840) (lf 828755796904312874)) (node (lf 8634004080183119200394) (lf 3162451) (lf 981897982155374670) (lf 8707836088069808390212))))))
set_option maxRecDepth 524288 in
private def p12976 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x109a42bc0630471210601688408ab700fc0ee445186e211821dbc04108a10c5e2ad8316875b019c42142cb8542080a164c361050d0b1e19282008357013418e81aa81fb00fc0f140f185960eb407882c9058e048c1db80fc85970ed41df82ca90ab0f54224485386da11241ea81a890a3018c03c484f85be0d52424c39907c50b2e07e82cb024515561258350884b10940d543b1876203c203fc07f012905ce0b9855480eb098c03a435785be0d5a41ec2ed027220f21d7c2f1075e037241ec3431079211e17e83e4839707940e543e1807e011a1d8c3b107c206ba0d9c30b03652116136803f03c120f61b0825b06a120ee036834b025d20d618081ca847709b411d482f83d2072a0b9c17302e205dc276417389a205cc2ab40f9805a0c0c07c4825834a0dcc1d547c586e60dfa150c0b105411bc604d8373032d1b26045801f0252058a1b3c3130f850d961b387c306ca20921b3c36106ce1f121c0c32f070109ee047827a80cf01ac03380d48147030c41e80a30221112e051844a878f0f1c1e645a186e20dfa2cfc08f04f10a7e0de81bb053d16760fa82228b3702ac06a41c186e20704226837e8b2f0e9c1be455b87260f6a229c0c5018600ac02180a080f701ec22980c500be156a229c59b057201ea03ec05f00f901ee229807b0b41150601781c888a7166c2a0859701b2114c2d0455b805601f227cc0a7056a030a229c1ad07a60f341e483a5086e114a278c3a507a5028605080a3003d11961a3823a875f0c641c983ae88c7026c1b9819888c306b41bf83a1886e0f3204bc1a90742025a22fc07301290e9e1d3845a88bb027c1ba819888b31b2408c878888a70a94159859f0b3a02741b882910172093c1be44518622078203dc5410b2e156c278819300f616740c48073055a1bc2226c3c908b1112e0fb8056888b01cc05c441581260e8c20a443d81b206b2219c3d508650e861d083d2886308c4148441d88060f7a209c37105210e5e1f0839687af00ec06a40d181a21082149c02d105d0a3e388884684670af414741f3857a21220e6c1bb039905e60bc84f883a3009c41d41c1857a0a4a06ec0dd106901de0138076836706c40e840ff81be03fa07ec0df01f906ae0d981f2832b06940ca40f181ba03c2092c0e30249068e0d181aa8353068c0d441af835e07020dfc1af037d074e0d881d2836b06d411943d587ae0f521d1c3d70745034620e80d0874b10741d243c9883a104a1d0c41d074100161e4800487670f241d9439b87920e6a1e1c3c9078510be218842e880b1114202443788a61142208c45308210f1e22983c68757117c1d5440f88be103a1e2c45f078910a62148436883310a420c440d8852103220bc43d082d0fee21e83fa87e710f41f94409889a10221fcc44d07f10e3e225838e87ff112c1ff438d88ca0e32210c4630719107e230838c875711741c642cd883e0b321cbc421059903461d580d0800b0e5c002438f871e00120cbc1a5032d06660d2819885230af41484269857e09a2135c2bf04d507c60d981f083df06cc0f743e7836e0f9a0e5c1b70395169e07485a6906f06f442241c5835e07120eac1a5106d03ce0d881d4806300c407941c7836e071a101c1bb040507f60dd81fc846f06f411b410381ce040a088c0e9022104b6075812c847306f411c41e183720782097c0eb025d078e0dc81e283bf06e40ef41dd83720772100c1bb040108f60de823c883703a420d40f7860603da1cfc445073d0ea61d480d0909b009c0e143bd888a0ef2203c41d080d0eee1dd8122887310e41a847f1814a02f221cc3e1087101d602d807487cf0bf41f341c3835e070a388c7110482096c12b86fe8e231c44127824b0e011c4638882630fe11fce12787f28feb098c12787f4909702bc06a43a787ae0e9a424c09f06ea08c414841cb805e072a221c445088505e60bc884909ae05d42694849831a05ec2ae4179831e05e40c584f290570c1441548478e0e200412187f88abf1c7c401824d103501d60d7802700ea0e740e144f98abe13e23edc6f90fb609343e7428f813a08c414745a783760c9417341cd840a07322afc5a7031205cc2af45a78ae605dc2d344f989f2139c0b8850c908b018c11e412381c6048a11dc1bd00c608ea421c1bd0475210617f80f4907f00ac02347e98fd208643f7483d814a030a20dc32500aa04421f0c41b07c120ee0d780b7038a01dc1cec3e307920e72415c03501e90536188882a81ef03940a680f6907306bc17981c0877f112c1df40f7806203da415c0e710550a4e04e8292906f0dd404f819680ef04e4131805b00ed20d617880f083ab0c3c01c81d4888f0e441ec4395872a10dc1a94435811e058a1f7c3ef08960f620e2c2f7004e098c0e241ff811e09da03fc3a1083a111a03dc07f001601ea030c1bb064a01540ff405f80c2017c06a43bb877e112c21a41c9836e07221ccc39907750fae20d83ea9067112c1f743e5836e07321c8c39107c920c60db8830884b05241f84403872a100a1f3c20b03990e4e1c9842482930e4c1f340f381ca052407943c1836e072a1dbc3b7089a0f02418c301039920be07280f281eb039407a43b588960ed207cc0e501f10cd6044808d003d0cce19a82d10665022e0458087003d20b605382a0905701040814829878a117c22741ad834606b2413c0bb01a9) (ReplayFast.packedGroup 6 0x6cc34a42b1807e22aa157c2bf059102de17e830505a60b0415e86710ce6190419d822907ee0ff41c88833083206cc45486670cd207942f082050cde0abc1bb82b1115a19ac05b825311621952338c2fd05d20b3c338802f0ca60cec16082bd0cf6072411483f7072220cc0d9831d0c8e192443181f50bed19ee0f281e90c8e193418ac30b03660d841c883148ce30bf408c86808ca3004c18286710ca20bf408c86b28cdb00b401f81e7008d004e00986748bff19e414485da838706cc34240138d060b4c174867d0bfe004c0e180270cda097420481bf07b210741ff81b48cdb0b4c17486b10cbe0a1c20483f707f21aa41c883db036606fc34b824b04761a920e1c01305a60ba420081c3035e10761ec83db07220fe40d982870d621a9c34c825d0d5a09b411b820d85820afc33c820d03ea1892143c2c11149070e15f825706c20a1c0e1401385fe0ba420e83d9072206cc009441d88ea06fc12e866e802719dc174840905fe19b43268013083a00a4200864a883b1d5433581b5083a06fa33cc2bf0c0d19b617482c1004a0d12321c3f90455004e13682d3059e210c00981e703c117fe33e868305a60ba416085ff0c8600942048401035e0f641ed839110660fe40d988a904520cec33d82ff0cd6199c33486790cd919ee35386990d421ab433cc29504da08da321c5ff0cfa190c3414409857e095c1b081bf050f1024143464385a60ba4160864105fe194c19d822907ee0fe41c883db036607140df8257049618fa2ffc67d0d0603b4183864305d200a420081af07b20e4441981b3115219e410482c1057a0afc33d8677052a177c2ff81d70c2122a616082bd115118fe325863f0c8e08ec32648ad857a22b2200c24b080122c611d866c868b0d140d74401838610740dac2bd057e0d040da42af857a0afc1a08247055e10040da48af8d8a01e2157c2bd06ee091c157483f907e195a456c377055d0c7616082bd063a07ba455c1e5008d06ce16082bf036517ae13685ea915301340f848a7805a011a452c33b045120a623a834587ba08aa188c34502450b1e02a82c6808301040efc31103bd1d5612e824b0ea90666414819887bb0fec1ee437986e20a9c1bc47bb8f761f0412587a89147106c11148a183ae0892135c085050609aa046c2cf05a602341d3823d0026077a44fc32104052276168820290bf084c107884f85fa0f02411c30507812076073811c902b2054411828d10392016153823110351e2617d884f06611e160dd81b705c20b54198820c8f030d1c11b475d859e0b64198474782220472394c03303910bd617c82f48e4f06240c5852e8d8f1d7439386c70b891c9e0c5818f0a011af61ec877d10be1d7a2c8c5910d791b1e0c485248d8b002c00980468d7716443c24115822a046408b8726822b1b1c08a86ba8b23164435c81150d89164608c85908e4b0cec44640158ee61d1c08287e2801b003400a80468af70a3c3888259047e1c5a2b8c41b041d159601783e687630be401483b088b311642b844d98aca15ec0c684d88d7b1ce436c81130f01164608b872488b3116439481170d7915c63c486e902261d62272c5910ae20634272475d89b616040c6856682b3054c0ac815085eb0bcc177875c85e30bc417a82f910090ebe1868105075d1ff603c815088b3045422c434b85d60bcc3fe406d869601b2300c33b0c01226e19d85e091331f7c36e81190e85225e3e185a382321cda2a1c5c50b7e150c28085a300e6035c0bd8882911b1b7c08c87448f0b1b843c281130e8d17d603382388a2f145c44685f1050217d244ac71304961c0a449c175031a13d2049c0db01252246217833c81730cf421981ac81370dcc04d80b906fd223e06d80d9099d222e01c80fe888b0ab422244639116118a438c43706f101b6036823c80cb019443847978f3218043cb488d850a0a0c2f545178a2a145c13f851a85cb0b9411e488782f6221a444c18d1111222e41487c491130a1404a42a1837a0a84263488781ae0a14039834f1105117e06b845e910b03f40f543a581b206a442a8714812b01cc06d82ad03520f3c1e9839f074a0252441c08306be01fa440c17f00f5029605281270341032e07380eb02c1025606580948e2b0d3c1b647058e2a08fc382427580be01e2046c27704ea02340ef487f837a06e413a487d8256058a43bc373069e0df21d3c27910ee09d205cc3a7017121ee042809680ff01fc1b64879811e059a43bc089047909ae1ae826a90eb00a40e1487383360352438c06901a921be047816490db03640d4441188220f32065c0cb017121ae28885b5031a178a285c18f0a15025e06d80968b1713942c882830b1521a6305832f0c1d219e19785e490cb06a442a836e87d700240088046807b00f401d816687730ee41f580f290c700fc0ef4317862e06ba41ec05b107910fe1d5843f06d92136177884c877704e41dd4233855208ca23ac2f9005206ba239c2f70385105e239847505cd100620b840090c3014c14c82008c030864300483d8686048a1ddc05b06860eec41e43038606052e01680f481f3052c07c431588460c5242fc39101e5074e10c81d287270e4c1ed485d8646044242dc02b10b300f4023441f86460cc21c9c39306290da61b48443083d074e01c830f03a50c9602a832504050e861d0837a881310241ed44278852)) (q (ReplayFast.packedGroup 6 0x181c0ba81db014e20b423280be82eb0afc102409580c6167415f809502ea184c2e0861700020d341c380c9057e14840e1c18d03860e840d44175812a018c2ce82bf0c290256031859d11420b14000834d070e033406482b50a8e179428881b30bb5018e0318175057a0afc11488a10a3206342dd406382ea0afc15e80630c72174c0e18001038e0bec35983130b11018e15e8063114217da031c17500020d341c582bd00c609f4144836d08920f542dd80c90351018e0ba809500020af445085bb038e0c0417d81c300c617b20e1c001069a0e2c064833b0385071e04a8355000105d60ba82bd057e18ea0bac2bd114217e204ac001069a0af404a81c704fa07d411281d70bf2071c000834d0692025413e81f5057a07bc0b48435041a06340ba84f6841b14240bd85a483df00040e3834d012a09f40fa822503ae0af40f785ba83eb0e2c15e80c9057e174c31d823510a5071e04a81c7057e0af431d85d30a6608d415f82bd03ea0a1431941f5800207be1a6838b0192214a0e3c09500020d1c11281d703fe0b141528001069a0e2c1c382bd0bda17e42fb85fb0b5614640bd828506da1aac220833b10e102560008347044607d40e3882d044a0b140f781d70a8e000413e81ef0692083421a81690bca08ec3068525012a171211dc27d00020d341c580c906da11241ea823b0352140211dc27d00020d341c580c9019e01fc03985fe841b09f4000834d0192150c106860f0a4e188c2d88073031a220a106c001069a0e1c06680c90476083430681b30a49083613e838b041a17fa11dc5ad0b5e222427a41c78b3a071c15a81ef8cf20afc0f78616838f00041a3822503ae088c0fa82c303fe0ad40e385da846b0af415f82298ba60634299420d82ea0e92102c5c10c2e222429041db857a0afc2a9859d0a9907361a3882c8397192c0f541c78bca16a42888547110e178a0e1c1a910aa0daa0d9c2ad0b2e11120a4c1db0449018e34886ad04b208fc33188370d4d004e0dd82fb05cd00060e582c500c605240e188a10026018c2ce86830002072c0e185db039a087c0eb81c70365070e0e1806283df033406482bf0b821534290843d09e211120e6c1cd03ea0f94019841d0c220a540f7825b049e1a8a0f7c65d0482196a055c0ab003d07360e6825704a6090434682950d110736345824b04ba1a8c14a86a8836707bc3554063857a0afc0e681b30d0608140eb8062840b089403141b38d060af40d9406385820af4031862683df095c34740b181620a8a0e5c1ef0d060af415f81cb03de070e34182bf038616740f841c385820afc0e141f18c2a185c1a7860683df1a0c0098001051207c410282bd03de0acc0d9406385820af403142078c360d3c30e4205851207c434185e3069e17920f8c00104fa0a242f8838b019214542dc818d10c907be357825d04c21a3c33080330781073634181cb8c7618cc15e82bf069e18f20e1c6250c520d3c31541b38bda17ec1a785f882931a0c15982c10bfa18141a7860280c718bc1a786308003070c341800100c619140e181b302921a0c0008063023219b433241c38c8605220d9c00106760b0411483f7072206cc33b41498d060004031833b00260b040a4831d0396070c0e681b3036b06d41f441cd8d0a1a4c01781cc83970cec160822907ee0ff41c88419036622b4129869483870bb435483150d2d06d61fd822882931a0c00080630026072c33a406385da0a1c20483f707f20e441ed81b3038a06fc1f0883880031a0c1768235040a000434884090d5a052412e826304961ac433186a700c609b434c81b307220f640d780250ca5018e0318239052a08420a4c2ed0d22102435681bf07b20e441ff81b3036a1a64353826d02920acc1064149857a0afc3194001840e081434182ed05820af416481c3029207bc19081b307d20e441f983d9035e000401281f10c9107be13e81cf0d060bb41258263002607bc320863f05be0cc20f7c683002608ec19841498c8a1a1c45483f1029206cc34281e7007e0abc344824f107d070e10282c9040e1a0c0f786450d0e22a41fa83f1080605240da8689055e070a0f7c2c9040e1a0c176801305820af40df83d9072220cc1ff81b3036a0c841bb864903de0c6c1984377857e190434d81e70bd50c8632386410d250abe0f38376840f081411a868305920bb410782070812191434388a907ea1034157825b0482195c344802b05722142164c32100260cc2103c68b0c9a190434e4205846a004c102840b040e190c326869d11520fc40a481cb0591190e009882e8817004c102882f0d59081611a86830582193c20582530d62081432986430d41193e10582070d060b0420582530c9e1a7c321c8a90c860fc2205c68305820abc20583fb045508d611a80130c9700bc1f246118cbe096c354441d84a6098432e42e786420b9a200c22b07f60fa211ac68305da0af415f86750666107401284090c8210040d786ad0d421a9c1ec823507221ac40d982950d3209b4308441d8666194a11ac2ed08120af4152825d037e19e420e82350c11190601288a907de06ba1eec3dd035d08ee12b8263049608ea1f0c0250496192c31f864705b619340f3884484770b7c190869b0d261a7411d865886ef211413682db075902de01683e08027004c34180b70ca10c76160831d060b08a41fc83f08593) (q (ReplayFast.packedGroup 6 0x6ec0de81870496098c03c870c830f0b8c16a8355003a003c0dd81bd101a093403c870e82bf06dc0dd81bd0fda202c125881281ef01e42af407f838e057c17182d506aa006c0dc81bd030e06540cc84a709560d3c03f827b0952201411882c3103101fe0cc84a702be061c0ca80f7038e06ec0de807f00360654255848906be0a9c00b817b0e2a110421b8876833307340c3c1b702be071c07b847f069e0b8c16a8355037a07f43ed40c7818e06620afc0f7090a073425840f7846e057c07b81bb037a0dd426382b3053903de0af80f702eb061c25c40f782be132416081c7034a08dc0af84c102ea03dc00d81b9037a0ce41c6842107460f243c282b3098e07cc262827b091e11ec0bd81dd08bd05d60dd81bd054a0aa414e84c682bf08ec238823b02be071c1b981a5030e072c259820705820f2c1d58175097908ee0e380b305c60b541aa801d036e003c0de834f00f21f6a11cc21f097108de11b8373096108de11b84b1055a129a11bc1c70962129c1a7837d08b60f5421e81ca846b036c0d4415f838e06e40de835d06be057a116c219036e06e4385824b0df508a60dc81bb037a1c3410c8708838f071c257422785de2134185839681ef06e40de835d01ed08360c1818f00f5081e0c6886c838706ec0de81c2840b06e40de848b04f612d20eec1b9037a021404181dc81ef0d7c0ee40bb81ee095c11f87bc8037081405d801a840b081425d82e305aa0b8416e8417050a130a05dc28304fe11c200dc4bf050211e200bc01d002e006c0078467057202ea102c27d10fd08061e386f083fb0074007807883eb0bdc1a1805d078610ec2aa41f1876a07820f7c219019e0fbc0d541e581620aea0f0c30f1115077e38e824d10310776247827b0989076e13e857a839b0ae43c241cb893a126c0c3849905aa0b840dc81bb06620cbc3e982190fad071e17082d5066206dc0dd8210838711dc058846883670cbc3e24195856a05fa0c3c1b90376089a0bfc0a7053d05d60dc81bb0672089c259416f837206f4041808502bf123413d84ba82af063c0c5850e829b08241114133824e064a094c17f02de1572091c1870aad045609e87e081130224033827682130bc417a874d05d61d2a07ec05301a903de3d382410f5d03c638382530e05033e01281ae804f009c0d74003868604cc00140cd85a20d5a05fc10d032902f60b281670256064a05dc46d08d6007a052c3130211017602e831080ff0b541718487095e129c25684b109560c4c1a78355102901ae107889f0429001e162807f00d602ec06a808f058a01ac05f80bb01aa020415c82a50322001c07b81790f36033c07880bd0b89001e16282b9000e01fc05f80a500d602ec06a82a5010202cc06640bd850a1402035c0bf000e01fc05e806a819b0ccc06688690b7e147c304860f01b61142066c0f10b8a171c2e18501065e0a143ac86e90ffe0be406640f181e2187c30d85250c46036c197845081e3224c0d183cd086e03c42918527069e0e02078c285012d033e199886906ca1832035c87f04ee09e401f80d500d60b9405040a58a820f940f282d3074d01fe16282b9066601fc16282b9017e02cc07881e5019e029441087ff05de1ba4066c025035e0f8c1ed839b07f201641158049009a085c0fe880e814b01fc16282b9000e03c406786c703ca010c1a580a50f521efc36a833b004a0f7411640a58322064c05280bf058a17d40dc82b90016028406a815d023a228c07e82cf05b603d41aa80cc819f0b1415c80ce820f062c28540ff8a7206242eb40f180fe001c16282b9017e010c0f581cb036e20ac18082d305ae028411b80cf01aa1b1c3cd8193032205740ad813102aa0334374881710421d643ba879300ba008c08280f0819b21a407f81190dca033437540ff8eb603343a940e1831214ea067c0cf01c21854140852481c309fc1428520819f147c30382830c1903360f88231040d01fe16282b9017e17d419985dd0bc6176c2f085df04fe219c1188816801703a440e4007858a0ae405f80070012002c022802f005600b419980cf0a2e08e4066822503fa038403f87510eae1d64300874e81c31b9c44d86e880ff0ccc2ed811900fd033e0678279017b034c05e40cf858a0ae405f80cf0446077c431811d05b21fc408840cf84020b1c16f811d047a07fc0a640cd83ba078411182d904010306094815e815f028405e4095822a1e1c3a681130dc501fe03f871b0ffe093440b407f8e0a096412187f680070c340ab81070632108c1da83bf01fe000c091404b81c2012c1c74035806a208a038c37b070a0cf2031c2a703e500061608175019a09f40318001069a0e2c16080c9019e0afc05782b303660a2431285c90c5214a40c6809500fe154403880a7018106ce16080630b6e02bc1598001036607341aa830105f608520d9c0630582071c0d981c30a91071e03182c10a25070e0008063069a0e2c16080c9019e070c2f440af89f2018c05780008387063404a41b380c60b042f340cd83660b141598001036602fc03180af869a0e1c16080cd019202ba0d9c2c102eb018c15e85cb00020d341c380c90a5618bc31681c30c6102fe15a82c4815f152c302851d036617f2055c0af01550256039828500fd018e04a800100c60b0c05f828904fa16741a6838b0192178c2da886b10a502fe2ce82bf0c2a) (ReplayFast.packedGroup 6 0x134c0b584d68253060c094407b80f61564189859882db060c0be816d09e50606111855a824706140c08123031a2202091c1230ae5041e1c2846081ff139408380fe81c303842ec4061844a01820ccc1990a9d09463ef87d10dba06ac3ea424f85a60cc2126c5770bc60c4c2f0424b83a2136204dc0d700e60ab404d41db80aa007a0d3c60d0afa0c4c30541998c42170c0cc8618834306340d340af801602ba09fc25b027d061e05481a082ff002c0c340cb819605fa09cc25103b503c6125813901e1092e3fd880104c21c020edc25703b5080e1018210849300f403441c78492071c3fc42478b0e15ac0c684de848b062c0c4852c838b157c0e287f30379090e03c815880ef010c022807681630844058821484830a6c14b885e847f00ac45741d183a213fc0c5851a818b002c06180c50056028211dc0d300ae022a114c6cd0e5e044c3bc40698116007c06a806902cd02461eb8090841b0bbc1c981be830b0834114817d030a1432114c22900f508e601782b0846f1d8c39881050f5508a60c7818b09d905be0b786b6812f02042b3809709b507be3bd86cf02261cc2099c5670b02136c0d3857e824307bc36640dd82ca04cc0b3408783c2048406e402980520c340828086843f087c114422d820a1ae2114c1190e79087e08c81ab0e7d080e10182990429086e09883b0840f063c0c48544840b022c0c841b583a608640da41d1831e06242de404f863e013c10c842503a500de0e880368357086418281aa83fb04643d641f980a2007a0f9c08f02ca050c43c41ef8f3e045c3bc418189a2135c0c084e683cb023c439843483bf023c0938166806700cc42741dd842a0acc19241db82721c7a0e6c1f70445072e0ae80d4838f097c0de41c5837a098c2af41418daa0d8436b413f84c609843fd413984b2096c12a880280070d8c1768002824b0bfc20f41038206028404580d48123024406a40b58f420504377408785de0c5a041c13f0e91006e00d81d280ef028406a4075801e07e402b406f815a02a400f405b810e01ba025c5a1089a104a01bc2f7004a0d0c0d8805b04c6071403a813900ee0f641ef80d7016a0efc214883d024a0d4c041837306fe118c21b804b006e0ea20e1c1050ee501de1318077073a11ca0dec1bd03861c5c12e86fe838709141238706837b225438f41bb90ce1782066c2fb019a0cc20dcc2ed06a2109c18c407585ee04e403a41b785ee10e443a40f783160c4c07b41a7850621ea0ccc2ab013a104c208886c832b088c02040ab87720782007c00f015502be00780ae8143003c0504187801e114a0bfc00f0d91022e007808a82f7003c19a401f801e007a0bac1130ebe04143bf416f8d7e041436b415f85e607ba060c0870181031e1b987c5018e118206cc0d908c103de19e8433034502c6159820280ff0cbc1bd401d84da0eda00dc447035d005e388828f03b6077a007c00f038e006c238816f0396063404b400f85c60b541aa81c702be02c400b80f702f601fc0ba82b3001e08640ca81b90376007411084b6803b06e40dd8231044212d2007c24d003a003c0dc80790e1505d60ba817b05c60b541aa815f002e03dc0bf807f80fe06ec0de819882ff06f400e800f00f21c5c0dc880704320a9403f81b703760acc0c3837102fe0a44207844f06f20c9c1084187890601cc0e1417f837206ec04e821f08f905d60dc817b05c60b541aa81bd100e057c10c817482f7005c0e3834f0162098c125801d001e05d403c822881ef005c05882e305aa0d5400e81b7001e06f40bd817f048a03da0bfc01d001e06f440d825f00f21c5a0bdc01d001e06f412e824b04c601e438940178162057c17182d506aa06e40dd81bd002e05ec10f817f0432201c122880882ff1e14252417b830e005e059817f0572057c00082e305aa0d540e3801b037206ec0de84b109560d3c1b881cd046212a413d821f0912129400b81a706be05ec10d843e839b06e40dd81bd100e08640f2417f80fe06ec0de81cc816305fc05881c703ba0d3c15c84b083bb0b8c16a8355036e06e40dd87e903ba079610f84a483bb02c415c817f8162057c17182d506aa06dc0de817f030e200c3fc828d0f0a12aa0c3c1c7069e1e1425840b182be0b8c16a8355038e06dc0dc81bb030e02c40ee81e5069e121415082a90fce086411c41e5836e06f440187f9051a120c15682a083bb0b8c16a835500fe071c0db8497092a0d3c153880281630b8c16a835500fe071c0db81b9037606f4058821f092e124c1a787e8830f01fc0dd81bd030e06660f28490830f0b8c16a8355038e00740db800f037a061c3fc834f090a01e423d80730dfd061e0db82e305aa0d540c381bb03721fa403f81c7003a003c159819503ba08c424180790332070a0eec1b705c6007416a82e105ba003c2408079082e06660398706832b06e40dd8265043e081425c847d110e11ba0c3c15f05c60b541aa81c7003a003c0dc81bb069e093c10f84b900f208b20afc2e305aa0d540e3801d036e003c0dd81bd030e1fac3f7834f048e093c258815f0dfa0ae403c418785c60b541aa807f037606f40c38195101a09140af8199039b0adc058849083330b8c16a8355037a06ec0ca880d048a057c00d8811030e0ae4255849f04620a242544195830e0b8c16a8355038e0d3c12e84b10572057a0c3c01d001e)))) (q (q (ReplayFast.packedGroup 6 0x21bc07f81a500c60c4c0c7818b02ae0004283837306ba024c04a8079069e0da2049c339007a088c07c81fb0211018e04280e10d8e021404e8189008a05a40bc81230182010c005801f012a018c0d68093111d0276363850d01fe0cbc0058043008a025404d85450127028415c80c280c721bc29a837307a60f2c1e483c500c614dc0b08075023e02fa042c179024601140b480c10086002c00f8141013a164c2b184e70ae6036c0b4817910de163415f808501fe048c0988373035a0f3c1e583cd073e101421b832f00fe06cc03b8093027202e419c811d0286160a09cc1b9066e0c2441240938b1a139c042834106860cfc134813904fa001c29f407780ee0984049409d808a05a40bc81230182010c005801f013a15d40b4817910de15b41ae82bf01fe0cbc0a28141018e15820a2c339023a15a40a1c0550445031e1b988250856113c19e836306f5027607f804502d205e409180c10086002c00f818d09d20cbc08e8141021a015426a80c7054a02740f482c4813b083c3634073810a035c154809d00e610520a0c10f023904f61f382c4825b04b406a409d813a10c209dc73103fa1b3a097c86f025d04e6100843c825b09bc1d6412b87060daa06ec0dd0af1000e3e587710f9e1e3c001879482530edc08e41038c6e14c41358634812f01dc04b402184fa0082073c0e70205045e0d8822681f303e40ec8224817b034c05e411581e6111c067410983f20472041c067047900b6016810901061bb2084c13b027a1be207ec065025901de03b858d0502139a03bc27f00ed03e60e6801e81bb17bc18985f0817b015c0bd40bb86c20eba01ec2450b9a063c01e40b58e661c8c390804f0e6902be05d87ba812f161426f82830b0d025612387270a0a063c2e8403d848a140a01bc037007a05ca034c8970dad00c6018879a80bb0bbc17987c280a30194097404182821b6a01ec12902d500de0b6803709da05c42754037831205dc2ca4031822a1d0a016c0b50e5d005e366872f02321e7a00ac0150526050c0c88017007a229a00bc19102aa00dc00a82930286052c16882cf005a20ac01880f9108203940b4804303d602bc1628041002e014411181e3011207cc0478185003e046c117884b033205fc02e87830dbe045c3f1405d86761e4437b83bb0fc90146430841b0396047200bc01501ca00b41498143008600dc020803103220554098814b05a20ba441580f91082084420d811d02ba072c07e8203003e085c033801704560fdc1fc83bf07b606fc02e4041830e067a01bc0150526050c016803101f205a43368191008200dc42c81f3051500de13e814b05a620ac4208289075a00040c180970fb600dc19d87f50de9010600a882b1082056a01bc7910dee1f943e6867f0dc200dc3e94021827203c200ac0150d8a0fac0068021047200bc0e4884f003e21641eb81910082167c0284041851621e413d824100d9008600a8191032600840a386c50f120104028808f0b3e09dc43c80d5032a0d1c14d823c80a3145c44c40418f120a2c43c811b0d7500860c98191002a1b14028803f008e008403480dd011e09dc06a8041042e088c14d8007058a0aec11e8209017a042408d83450129037601f8047005606041db811d0836049c0a84069802a014401f8047005606440c9828b04e201a4020822302920564095811c80830fac431804105b203743a34069807e011c01583eb02b203741294051832200541128051028a167c28b8459015601a20a2c01500a2056c126888d0fc5014611281910d8a0c9c199813303420a2c0a280508343023c13d80d5047a059e14b829b041d05160c981910d8a0fac00681331086005c015814510b608140b3413385be093a034c5e30a2216d40d085dc80a3179c2f885790bde16e419c80f6802b014403480450322064c0aa81470266070c08d887903ba07ac0ff841b058a20c4159878103ea005444687250b16087c11686c083ff002c087824883eb106c0fa87df067609420eec19100a2064c0a38133023621e40348225038605a40f480ab04a9061e0878187003d02ae0ee8210802b1f4c3b980150fb2099c05541f58eae208408c86e683870bec20f413382661aea0bfc7df06761f720adc2c3042904ce3c48050812f181c28f887b0b7d01e603c809704fe0a0c28240978a1a0a042e840798baa141c14285ce80ef0a142704051832601dc00581ff008a010c0b481f5003e014406a815b015e05fc0a2819102aa023c0ae84f9000e0ae442b827d03d2025c0c181330e4a070a03bc00b00f201dc0c8815d023907fe0ad817f05720cca0adc045008601e400581910326056c0fa87fc80f301140c981f5032201e40ac811c83eb017c032815082570c1c0a8812b0b4d01763c7805d0f8d04ce098818302661cb43a087450e761d2418981f480d306440f38239007e0114003800b03fe090c10886bb023601540344243807e064402281e7000e08e40ff800b02d2090c08e815b10f209560c181330e4a00520e1c1c30fc5090e01f8191008a079c00382c50016072c00782ba83ff0b140c98191066605343ae82b3110a1e24044808f03fe08f412180bc83f30b1c111415b82b601940fc80d484a7217408e41c7867606d20e2c065003d06f6139826f03d506160ff81e704f5060e30f85c30a460684309417d838a06f413081c682d7) (q (ReplayFast.packedGroup 6 0x4140018001008a002c1d88131026a007c03e86f2803f04c4066401b800a000c42080070032000435f876b0e421d843b281e704721da43b180290016070c3b7400b868604dc1b08257036d001600c8001000621040028721039e010c022801b003e1d9c10c800b10521d8a00dc72100361afa014c7210037044c3af400580020014366400f826204d403e86b4800b073c0018841000e00040218045000a1cac007801f02261dda007c05b0f1900160e78003108200640008043008a00a400f800f039e006c011803901be06c401e84750f5608dc3d2804d03a60fb41cc83b3010e001201ec3d90722074c3cc401b8e62009400d401f864603a402a841b00c2007c112820900ce0b2a014c0010ef2000c420800102261cba005c00f00070004001882b002d000e02280430002006400180070d961b3c36b86d906761afc01486b701ca038c1498303026200f436d81e706861b440da86d300161ad402f81db0241002e177802704c6045c1ef832b0729000e000812101d2000400380190086011400b82930606053c02f801f0092000c00080170526001c181814f008a03d41748025035e0f8c1cd8059016609d2003c00100860114005800700a6048201ec6d70d7e1b5436780410db60c3412b820c800f001c000800b008600f411181e3059e052c00b403d808a03ac021800100ca007c0038239001608440f3801910de075c01e80bd037a043c02882d30692052c05781a700d100f607580d500de0594028883b05b609dc0f1400b807a001c075801900860114032801f001601bc087805680170194111800a807b0064021804500a60472005c75d026604bc0f14007801600640008043008a00f402780070f86012c2d1400780a6001c3d9876d0f72016e0e982190801001e029804b000d014e07580550389001e08c8006809f03ac36b86d10db21afc19d8065036a007c02a86d2809703ac4158065003e0154110821100961b5c36886d90d7e071c369404b8f3e012c3d887ab02be1eda025c33b0f2d006e39b87330e421cd4177801a807b0ccc01e800b008a03ac0218065003e01540f482c3041d00f600781ea8017011402180010032002c01e81e90096082c162404b8016011402180010032211c01ec84100ca03ac00f803d009605d4397404b81d6019400f804f0096055402d8265012201bc02980fd043602d202dc04f00b61cdc399872105de045202dc47502261af2027c73102261dea025c04b0e6e1ccc39082ef03c22124067404b88ea044c1ec875f03e21df201ec16f0d6e1b4436186bf0d9e013c23a86d307b2014c1c883b501e6078413281550121006608d800b10820004114400f83d21594162400b80020482003c7390d6e1ccc39a833b03550006022804300c6016c0078001031e001c103801901fe176404a832f0135001e02186c705720312000c019008a010c09180ff02f205a40038001044607b404281fb01950006031800f00320004022804300b6002c0bc8169007a141c1448089030a10d4047801f109601b201ec0ff007a0ce4286835d02ae0cbc0634007800e0114021806300b6006407f800b001e14340bc80a101aa022c08d808f0a0e0d7403a850906ea0c4c00081a5007a0ce41d5842b067a0cbc0ab4019801e01140218063001605e40c5818900e6133c05080d50116046c00c80750a6d00660bc800b008a010c007818b031205a407f812300c6016c00c8535013e14ec04a832f04620a9c0254007844a079c0034073808a010c0b481790246032c022804300c6016c21e83d307920f2c007818b031205a40bc81230016006429a80730a6e046c03ac0750d8d01ce1e2817903aa117408f810d00e608ec0f68233012901ce0bc816902c5006621a808f0196047c06a884b0132028429b8073099d003e022804300c6016c005812302f205a400784d70032138421a808f0196047c06a884b0132028427184cb00e70dd421e83c7032d006607f800f09ce0114021806300b6002c0bc82bf06ba046c0808019003e022c073859b09c60dd403c401989ce006426584e9065e031c19c84dd08961b1a00cc01909ae10f41e5807309ba03e43634073834a0ce41d586c706ea01d4271400f80ee15cc022804300c6016c07f800f0192035c29e80070aea079c144832f044a15b42b4835d0672031a007c063023603fc03b8573008a010c02d81a5001605e400780810116023c11d856d057e0d74363807503ee15bc2b4809f06ea0ce40688421080e0874135400f8016010c02280d5001e048c0bc816910fa01cc041818480e70114021806300b601dc00580d5001e15bc1ba80a10a7a15b404b8073012901de022804300c6016c005817902d2063403b809901a6003c050858f0a7e0dd421e83cb078a065c08f816280ef063407f8077065e164a03bc0450086018c0c6805b0b2603fc06d81ad079a10dc1e7839f02f20354047808106e6118403f80770129016e02d80930ac615840c684d48127002c0918179024e01bc049407989ae13a427184cb065e0aac06c405b8016048c0bc8079024e027400f805f00ce02a402d409d824605e409380ad0127046c0ce40858a1e1334284832f05560702031c00b024605e40b48043008a030400f8141010a018c03cc0790312063c2d9407989fa062c27d4063810a01140b4817902460304021800b003e) (ReplayFast.packedGroup 4 0xcc39483c1113a084a00cc02101e200640118718804b009441c402d82fa001e00380010af1001e000802d000e062428a4007800e17bc01880db0a2900c60d483d1085e179c19c85f301ba0cbc19e40078bde08940e780070252001428a8235079e101406e8517051620841978102800f088c06e800701b6068c1e783bd0a5e042c05280ed01de03ec27780310239001e06e8217000e17c2018c0050836077c0c88068800f001c13e82c50be60a94197810701ed001e0d483d1085e0f3c221836f07120d641ad833d065a128c2508006805b00042dc402384be008a014c015029d008e12e86f8803f04ac1bd401b8002216a00cc0f1027e008412f881e801f000405b400b831e0d9a003c32904560fec1664005800200140e18333024a107c1628565056605340468517002a1e6c3e48743006207441d8400585860ccc20f82fd024a00140e1857100020054145823f03ca00b40a9803700f61e72002c32306660ae40514003808e000600a8045000600040f4813c800300043ce80031082001c00c8001008a0014365816f0d6e1b3c00783b0800b000c42080010e5e001c000802302261e2c00d8105000a000c000800b00520ec409b801f0f6a079c3e040298f52079c3d1400b8036000c000800b0ef600a40e187ae805304dc05d400b8036))) (q (ReplayFast.packedGroup 3 0x85411582b9003a0fe41ed824b0dde004409d800f0449000e00b875d044a00fc001802b04460004006801b066604cc0a680130031004602e8026801300440048002803b00ac13a40198032001a00dc0010f120fac0118859003600bc1618333026600b400e822500d6059c0964023800a047200fc51f0046136c29185250626007a011c527069e149200fc5250a4e148c19786c7003d00863cd82590ddd005e0008021005e0f04168884f106a00d435d804707d60f5c088819b005200540918016804308fc0178239008e004401d88270186029c1128020803f008c221801f06d6115c1c48890804710b422a80708043) (q (ReplayFast.packedGroup 2 0xc00b800b00020b1400d8214800300041258009002e0ae400e8007001a0014420801b004207ba006c0b101560b440a58590801700042bb83330002178400f85e30376002a001c0170002085c001800d001e08ac2f0801f0bc615dc12683f900161b5c3d583db0049003e000824a801b000c10b80170002) (ReplayFast.packedGroup 0 0x2a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12976 : (runProg 6 (evenMask 217) (s12976,get4 s12976 0) p12976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h36 h38 h40 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u68 := (R (R (R u72 (R (R Z401 u70 70) u71 71) 72) u80 80) u104 104)
  have u4 := (R u68 Z141 68)
  have good : Claims4 f s12976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7762,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1922,Z3701,(R (R Z5793 u38 38) u120 120)⟩,⟨Z512,Z2246,Z4168,(R (R Z6527 u30 30) u94 94)⟩,⟨(R u87 Z961 87),(R u113 Z2575 113),(R (R (R Z5003 u38 38) u76 76) u96 96),Z7132⟩,⟨Z1407,(R (R Z3203 u30 30) u64 64),(R (R (R Z5283 u38 38) u84 84) u124 124),Z7432⟩⟩,⟨⟨⟨Z35,(R Z7846 u116 116),Z35,Z35⟩,(R (R (R Z2025 u71 71) u104 104) u111 111),Z3773,(R (R (R Z5815 u38 38) u120 120) u126 126)⟩,⟨(R u79 Z645 79),(R (R Z2344 u111 111) u125 125),(R (R Z4561 u36 36) u106 106),Z6623⟩,⟨Z1238,(R u113 Z2732 113),(R (R Z5023 u38 38) u76 76),Z7176⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3437,(R (R Z5586 u124 124) u126 126),(R (R Z7642 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z130 65),Z2139,Z3859,(R Z6035 u70 70)⟩,⟨(R (R Z720 u80 80) u94 94),(R u63 (R u15 Z2421 15) 63),(R (R Z4672 u106 106) u126 126),(R (R (R Z6921 u30 30) u70 70) u94 94)⟩,⟨Z1308,(R u49 Z2920 49),(R Z5113 u124 124),(R (R Z7242 u30 30) u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z3555,(R (R Z5719 u38 38) u96 96),Z7681⟩⟩,⟨⟨(R u65 Z437 65),Z2155,Z3883,(R Z6159 u116 116)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2535 113),(R (R Z4931 u76 76) u84 84),(R (R (R Z6990 u30 30) u70 70) u94 94)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3085,(R (R Z5247 u84 84) u96 96),Z7320⟩,⟨Z1815,Z3639,(R (R (R Z5758 u36 36) u38 38) u120 120),(R (R Z7726 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7793,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1958,Z3726,(R (R Z5797 u38 38) u106 106)⟩,⟨(R u79 Z551 79),(R u112 Z2273 112),(R Z4436 u38 38),Z6547⟩,⟨(R (R Z995 u4 4) u24 24),(R u49 Z2596 49),(R (R Z5007 u76 76) u96 96),Z7139⟩,⟨Z1411,(R u63 Z3241 63),(R Z5298 u84 84),Z7481⟩⟩,⟨⟨(R u1 Z45 1),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z3823,(R Z5826 u124 124)⟩,⟨(R u79 Z656 79),Z2355,(R Z4600 u38 38),Z6675⟩,⟨Z1264,(R u22 Z2757 22),(R Z5030 u76 76),Z7197⟩,⟨(R (R Z1627 u24 24) u30 30),Z3462,(R (R Z5608 u36 36) u38 38),Z7647⟩⟩,⟨⟨Z194,Z2143,Z3864,(R Z6071 u70 70)⟩,⟨(R u15 Z730 15),(R u49 Z2511 49),(R (R Z4728 u120 120) u126 126),(R Z6941 u70 70)⟩,⟨Z1328,(R u113 Z2947 113),(R Z5149 u36 36),(R (R Z7247 u30 30) u94 94)⟩,⟨(R Z1760 u106 106),Z3613,(R Z5726 u96 96),(R (R Z7692 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z449 65),Z2212,(R Z4076 u76 76),Z6203⟩,⟨(R u113 (R u65 Z856 65) 113),Z2541,(R (R (R Z4936 u76 76) u84 84) u126 126),(R Z7029 u70 70)⟩,⟨Z1394,(R Z3092 u64 64),(R (R Z5260 u84 84) u96 96),Z7338⟩,⟨(R u68 Z1859 68),Z3645,(R (R Z5766 u36 36) u124 124),Z7740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7811,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1973 u70 70) u104 104),Z3735,(R Z5802 u38 38)⟩,⟨(R Z562 u76 76),Z2318,(R Z4480 u38 38),Z6563⟩,⟨(R Z1074 u86 86),(R u113 Z2636 113),(R (R (R Z5012 u36 36) u38 38) u76 76),Z7158⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z3318,(R (R (R Z5310 u84 84) u120 120) u124 124),(R (R Z7586 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z69 65),Z2084,Z3830,(R Z5831 u126 126)⟩,⟨(R u79 Z660 79),(R (R Z2372 u38 38) u48 48),(R (R Z4620 u38 38) u126 126),Z6695⟩,⟨Z1288,(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R (R Z5041 u76 76) u106 106) u126 126),Z7228⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3495,(R (R Z5624 u38 38) u126 126),(R Z7657 u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z2147,Z3874,(R (R Z6091 u70 70) u116 116)⟩,⟨(R u15 Z741 15),(R u113 Z2526 113),(R (R Z4923 u76 76) u84 84),(R Z6973 u70 70)⟩,⟨(R Z1339 u94 94),Z2989,Z5166,Z7267⟩,⟨(R Z1786 u36 36),Z3617,(R (R (R Z5736 u96 96) u106 106) u124 124),(R (R Z7700 u30 30) u94 94)⟩⟩,⟨⟨Z459,Z2224,(R (R Z4096 u76 76) u106 106),(R Z6223 u116 116)⟩,⟨Z888,(R u49 Z2545 49),(R (R Z4977 u76 76) u124 124),Z7114⟩,⟨Z1399,(R u63 Z3127 63),(R (R (R Z5265 u84 84) u96 96) u120 120),(R (R Z7343 u30 30) u94 94)⟩,⟨(R Z1893 u38 38),Z3663,(R (R (R Z5772 u36 36) u106 106) u124 124),Z7754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7836,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u40 Z1978 40),Z3746,(R (R Z5808 u38 38) u120 120)⟩,⟨Z618,Z2330,(R Z4524 u96 96),Z6595⟩,⟨(R u22 Z1095 22),(R Z2671 u36 36),(R (R Z5016 u36 36) u76 76),Z7163⟩,⟨(R Z1471 u30 30),Z3328,(R (R Z5548 u36 36) u120 120),(R (R Z7635 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z104 1),(R Z2131 u106 106),Z3848,(R Z5854 u120 120)⟩,⟨(R Z694 u30 30),(R u112 Z2389 112),(R Z4648 u126 126),(R (R (R Z6906 u30 30) u70 70) u94 94)⟩,⟨Z1298,(R u63 Z2814 63),(R (R (R Z5054 u76 76) u120 120) u124 124),Z7236⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3505,(R (R (R Z5710 u36 36) u96 96) u106 106),Z7665⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2151,Z3878,Z6139⟩,⟨(R u15 Z761 15),(R u113 Z2530 113),(R (R (R Z4927 u36 36) u76 76) u84 84),(R Z6980 u70 70)⟩,⟨Z1369,(R u63 Z3019 63),(R (R Z5225 u36 36) u84 84),Z7285⟩,⟨Z1798,Z3632,(R (R (R Z5752 u96 96) u124 124) u126 126),(R (R Z7721 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z2240 u111 111) u123 123),(R (R Z4116 u76 76) u124 124),(R (R Z6503 u30 30) u94 94)⟩,⟨(R Z915 u86 86),(R u49 Z2551 49),(R (R Z4989 u76 76) u124 124),(R (R Z7127 u30 30) u94 94)⟩,⟨Z1403,(R Z3198 u64 64),(R (R (R Z5270 u36 36) u84 84) u106 106),(R (R Z7423 u30 30) u94 94)⟩,⟨Z1906,Z3690,(R (R Z5781 u36 36) u124 124),Z7758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z7765,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1923,Z3703,(R (R Z5794 u38 38) u124 124)⟩,⟨(R u15 Z518 15),Z2252,Z4172,(R (R Z6531 u30 30) u94 94)⟩,⟨(R Z967 u84 84),(R u113 Z2576 113),(R (R Z5004 u76 76) u96 96),Z7133⟩,⟨Z1408,(R u63 Z3237 63),(R (R Z5290 u84 84) u124 124),(R (R (R Z7441 u30 30) u94 94) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7850 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R (R Z2027 u71 71) u104 104) u111 111) u119 119),Z3793,(R (R (R Z5816 u38 38) u124 124) u126 126)⟩,⟨(R u79 Z646 79),(R (R Z2347 u111 111) u125 125),(R (R Z4563 u36 36) u106 106),Z6655⟩,⟨Z1259,(R u113 Z2733 113),(R (R (R Z5026 u38 38) u76 76) u120 120),Z7190⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3439,(R (R Z5599 u38 38) u96 96),Z7643⟩⟩,⟨⟨(R u72 (R u68 Z174 68) 72),Z2140,Z3860,(R (R (R Z6059 u30 30) u70 70) u94 94)⟩,⟨(R (R (R Z721 u70 70) u80 80) u94 94),(R u128 (R u112 Z2492 112) 128),(R Z4688 u124 124),(R Z6934 u70 70)⟩,⟨Z1316,(R u49 Z2921 49),(R (R Z5139 u38 38) u96 96),(R (R Z7243 u30 30) u94 94)⟩,⟨(R Z1736 u36 36),Z3561,(R (R (R Z5722 u38 38) u96 96) u120 120),(R Z7685 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z2156,Z3885,Z6163⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2537 113),(R (R Z4932 u76 76) u84 84),(R Z6999 u70 70)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3086,(R (R Z5256 u84 84) u124 124),Z7333⟩,⟨Z1817,Z3641,(R (R (R Z5759 u36 36) u38 38) u124 124),(R (R (R Z7730 u30 30) u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7804,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1967,Z3727,(R (R (R Z5799 u38 38) u106 106) u120 120)⟩,⟨(R u79 Z555 79),(R (R (R Z2292 u76 76) u106 106) u124 124),Z4440,Z6551⟩,⟨(R (R Z996 u4 4) u24 24),(R u49 Z2597 49),(R (R (R Z5009 u76 76) u96 96) u120 120),Z7144⟩,⟨Z1412,(R u63 Z3242 63),(R (R Z5300 u84 84) u120 120),(R (R Z7567 u30 30) u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R (R u40 (R (R (R Z2052 u8 8) u36 36) u38 38) 40) u48 48),Z3826,(R Z5827 u126 126)⟩,⟨(R u79 Z657 79),Z2358,(R Z4604 u38 38),(R Z6679 u116 116)⟩,⟨Z1265,(R u22 Z2762 22),(R Z5031 u76 76),Z7215⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z3465,(R Z5612 u36 36),(R Z7649 u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z2144,Z3866,(R Z6079 u70 70)⟩,⟨(R u15 Z731 15),(R u49 Z2515 49),(R (R Z4904 u76 76) u84 84),(R Z6959 u70 70)⟩,⟨Z1329,(R u113 Z2958 113),(R Z5157 u38 38),(R Z7254 u116 116)⟩,⟨(R Z1762 u106 106),Z3614,(R Z5727 u96 96),(R (R (R Z7694 u30 30) u94 94) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z2214,(R (R Z4086 u38 38) u76 76),Z6211⟩,⟨(R u113 (R u65 Z857 65) 113),(R u49 Z2542 49),(R Z4966 u76 76),(R Z7030 u70 70)⟩,⟨Z1395,(R Z3093 u64 64),(R (R (R Z5261 u84 84) u96 96) u106 106),(R Z7340 u116 116)⟩,⟨(R (R Z1865 u104 104) u116 116),Z3649,(R (R Z5768 u36 36) u106 106),Z7742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7814,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1974 u70 70) u104 104),Z3739,(R (R Z5804 u38 38) u120 120)⟩,⟨(R Z587 u4 4),Z2319,Z4484,Z6571⟩,⟨(R u22 Z1082 22),Z2665,(R (R Z5013 u36 36) u76 76),Z7159⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z3320,(R (R (R Z5312 u84 84) u124 124) u126 126),Z7625⟩⟩,⟨⟨(R u65 Z70 65),Z2104,Z3832,(R Z5838 u106 106)⟩,⟨Z671,(R u112 Z2376 112),(R Z4624 u106 106),(R Z6703 u116 116)⟩,⟨Z1292,(R (R (R Z2803 u86 86) u120 120) u126 126),(R Z5042 u76 76),Z7229⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3496,(R (R Z5661 u96 96) u124 124),Z7658⟩⟩,⟨⟨(R u65 Z238 65),Z2148,Z3875,(R Z6095 u70 70)⟩,⟨(R u79 Z747 79),(R u113 Z2527 113),(R (R Z4924 u76 76) u84 84),(R Z6974 u70 70)⟩,⟨(R Z1340 u94 94),Z2990,Z5178,Z7278⟩,⟨(R Z1788 u36 36),Z3618,(R Z5738 u96 96),(R (R Z7703 u30 30) u94 94)⟩⟩,⟨⟨Z472,Z2230,(R Z4098 u76 76),Z6227⟩,⟨(R (R Z911 u84 84) u86 86),(R u49 Z2547 49),(R (R Z4980 u76 76) u96 96),Z7117⟩,⟨Z1400,(R u63 Z3128 63),(R (R (R Z5266 u84 84) u96 96) u124 124),(R (R Z7351 u30 30) u94 94)⟩,⟨(R Z1894 u38 38),Z3665,(R (R (R Z5773 u36 36) u106 106) u126 126),Z7755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7839,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u40 Z1980 40),Z3756,(R (R Z5809 u38 38) u124 124)⟩,⟨(R u15 Z621 15),Z2339,(R (R Z4544 u96 96) u120 120),Z6607⟩,⟨(R u88 (R u87 Z1156 87) 88),Z2700,(R (R (R Z5019 u36 36) u76 76) u124 124),Z7165⟩,⟨Z1490,Z3380,(R (R Z5557 u38 38) u124 124),(R (R Z7638 u30 30) u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R Z2133 u106 106),Z3849,(R Z5855 u124 124)⟩,⟨Z704,(R (R Z2399 u106 106) u126 126),(R Z4652 u106 106),(R Z6907 u70 70)⟩,⟨Z1302,(R u40 Z2871 40),(R (R (R Z5056 u76 76) u124 124) u126 126),(R (R Z7238 u30 30) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3506,(R (R Z5712 u36 36) u96 96),Z7673⟩⟩,⟨⟨(R u1 Z414 1),Z2152,Z3879,Z6147⟩,⟨(R u15 Z764 15),(R u113 Z2531 113),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z6981 u70 70)⟩,⟨Z1370,(R u63 Z3023 63),(R (R Z5233 u84 84) u124 124),Z7286⟩,⟨Z1808,Z3633,(R (R (R Z5754 u36 36) u38 38) u106 106),(R (R Z7722 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z2241 u111 111) u123 123),(R (R Z4120 u76 76) u126 126),(R (R Z6511 u30 30) u94 94)⟩,⟨Z917,(R u113 Z2572 113),(R (R Z4991 u76 76) u96 96),Z7128⟩,⟨Z1404,(R (R Z3199 u30 30) u64 64),(R (R (R Z5275 u36 36) u84 84) u124 124),Z7424⟩,⟨Z1912,Z3691,(R (R Z5782 u36 36) u126 126),Z7759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7766 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1955,Z3719,(R (R Z5795 u38 38) u126 126)⟩,⟨(R u15 Z519 15),Z2258,(R Z4188 u126 126),Z6535⟩,⟨Z974,(R u113 Z2577 113),(R (R (R Z5005 u76 76) u96 96) u106 106),Z7135⟩,⟨Z1409,(R u63 Z3238 63),(R (R Z5292 u84 84) u106 106),(R (R Z7442 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7852 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R (R Z2028 u71 71) u104 104) u111 111) u119 119),Z3794,(R Z5817 u106 106)⟩,⟨(R u79 Z647 79),Z2348,(R Z4592 u38 38),Z6659⟩,⟨Z1260,(R u113 Z2745 113),(R (R (R Z5027 u38 38) u76 76) u124 124),(R (R Z7191 u30 30) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3456,(R Z5603 u96 96),Z7644⟩⟩,⟨⟨(R u72 (R u68 Z180 68) 72),Z2141,Z3861,(R Z6063 u70 70)⟩,⟨(R (R (R Z723 u70 70) u80 80) u94 94),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R Z4692 u126 126),(R (R (R Z6935 u30 30) u70 70) u94 94)⟩,⟨Z1317,(R u49 Z2932 49),(R (R Z5146 u96 96) u124 124),(R (R (R Z7245 u30 30) u94 94) u116 116)⟩,⟨(R Z1737 u38 38),Z3589,(R (R (R Z5723 u38 38) u96 96) u124 124),Z7687⟩⟩,⟨⟨(R u65 Z446 65),Z2189,Z3886,Z6195⟩,⟨(R u113 (R u65 Z847 65) 113),(R u113 Z2538 113),(R (R (R Z4934 u76 76) u84 84) u120 120),(R Z7022 u70 70)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3087,(R (R (R Z5258 u36 36) u84 84) u96 96),Z7334⟩,⟨(R u68 Z1848 68),Z3642,(R (R (R Z5760 u36 36) u38 38) u126 126),(R (R Z7732 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7807,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1971 u104 104),Z3729,(R (R (R Z5800 u38 38) u106 106) u124 124)⟩,⟨(R u79 Z556 79),Z2300,(R Z4444 u106 106),Z6555⟩,⟨Z1023,(R u49 Z2598 49),(R (R (R Z5010 u76 76) u96 96) u124 124),Z7146⟩,⟨Z1413,(R (R u63 Z3247 63) u64 64),(R (R Z5301 u84 84) u124 124),Z7570⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R (R u40 (R (R (R Z2056 u8 8) u36 36) u38 38) 40) u48 48),Z3828,(R Z5829 u120 120)⟩,⟨(R u79 Z658 79),Z2367,(R (R Z4612 u38 38) u120 120),Z6683⟩,⟨Z1282,(R u22 Z2766 22),(R (R Z5034 u76 76) u124 124),(R (R Z7216 u30 30) u94 94)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z3488,(R (R Z5618 u38 38) u106 106),Z7650⟩⟩,⟨⟨(R u1 Z201 1),Z2145,Z3868,(R Z6083 u70 70)⟩,⟨(R u15 Z734 15),(R u49 Z2524 49),(R (R Z4910 u76 76) u96 96),(R (R (R Z6971 u30 30) u70 70) u94 94)⟩,⟨Z1334,Z2965,(R Z5159 u38 38),Z7255⟩,⟨(R Z1763 u106 106),Z3615,(R (R Z5730 u96 96) u124 124),(R (R Z7695 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z452 65),Z2217,(R (R Z4088 u38 38) u76 76),Z6215⟩,⟨Z864,(R u49 Z2543 49),(R (R Z4968 u76 76) u96 96),(R (R Z7042 u30 30) u94 94)⟩,⟨Z1396,(R Z3094 u64 64),(R (R Z5262 u84 84) u96 96),Z7341⟩,⟨Z1871,Z3651,(R (R Z5769 u36 36) u106 106),Z7744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7816 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1976 u70 70) u104 104),Z3741,(R (R Z5805 u38 38) u124 124)⟩,⟨Z588,Z2326,Z4496,Z6583⟩,⟨(R u22 Z1083 22),(R Z2668 u36 36),(R (R (R Z5014 u36 36) u76 76) u106 106),Z7161⟩,⟨(R Z1469 u30 30),Z3324,(R Z5510 u96 96),(R (R Z7633 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z71 65),Z2121,Z3842,(R (R Z5842 u106 106) u126 126)⟩,⟨Z676,(R u112 Z2378 112),Z4628,(R Z6889 u70 70)⟩,⟨Z1296,(R (R (R Z2805 u86 86) u120 120) u126 126),(R (R Z5045 u76 76) u124 124),Z7230⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3498,(R (R (R Z5708 u36 36) u38 38) u96 96),Z7659⟩⟩,⟨⟨(R u65 Z239 65),Z2149,Z3876,Z6103⟩,⟨(R (R (R (R u79 (R Z757 u71 71) 79) u80 80) u95 95) u111 111),(R u113 Z2528 113),(R (R Z4925 u76 76) u84 84),(R Z6977 u70 70)⟩,⟨Z1341,(R (R (R Z3012 u106 106) u124 124) u126 126),(R Z5222 u84 84),Z7279⟩,⟨(R Z1789 u36 36),Z3619,(R (R Z5741 u96 96) u124 124),(R (R Z7707 u30 30) u94 94)⟩⟩,⟨⟨Z483,(R (R Z2236 u111 111) u123 123),(R Z4100 u76 76),(R (R Z6495 u30 30) u94 94)⟩,⟨(R (R Z913 u84 84) u86 86),(R u49 Z2548 49),(R (R Z4982 u38 38) u76 76),(R (R (R Z7125 u30 30) u94 94) u116 116)⟩,⟨Z1401,(R u63 Z3140 63),(R (R (R Z5267 u84 84) u96 96) u126 126),Z7390⟩,⟨Z1899,Z3666,(R (R Z5777 u36 36) u124 124),(R Z7756 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7841 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u40 Z1984 40),Z3763,(R (R Z5810 u38 38) u126 126)⟩,⟨(R u15 Z622 15),(R (R Z2342 u111 111) u125 125),(R (R Z4552 u96 96) u126 126),Z6611⟩,⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R u49 Z2706 49),(R (R Z5021 u38 38) u76 76),Z7166⟩,⟨(R (R Z1494 u94 94) u95 95),Z3420,(R (R Z5570 u106 106) u124 124),(R (R (R Z7640 u30 30) u94 94) u116 116)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R Z2134 u106 106),Z3854,(R Z5856 u126 126)⟩,⟨(R (R (R Z718 u70 70) u80 80) u94 94),(R u63 (R u15 Z2417 15) 63),(R (R Z4664 u106 106) u120 120),(R Z6912 u70 70)⟩,⟨Z1303,(R (R Z2881 u24 24) u64 64),(R (R Z5062 u84 84) u96 96),(R (R Z7239 u30 30) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3510,(R (R (R Z5715 u36 36) u96 96) u124 124),Z7677⟩⟩,⟨⟨(R u1 Z426 1),Z2153,Z3880,Z6151⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2532 113),(R (R Z4929 u76 76) u84 84),(R (R (R Z6987 u30 30) u70 70) u94 94)⟩,⟨Z1375,(R u63 Z3024 63),(R (R Z5236 u84 84) u96 96),(R Z7290 u116 116)⟩,⟨Z1813,Z3635,(R (R Z5755 u36 36) u38 38),(R (R (R Z7724 u30 30) u94 94) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z2242,Z4160,(R (R (R Z6523 u30 30) u94 94) u116 116)⟩,⟨(R Z939 u23 23),(R u113 Z2573 113),(R (R Z5000 u76 76) u124 124),Z7129⟩,⟨Z1405,(R (R Z3200 u30 30) u64 64),(R (R (R Z5278 u38 38) u84 84) u106 106),Z7425⟩,⟨Z1919,Z3692,(R (R Z5789 u38 38) u106 106),(R Z7760 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1956,Z3722,(R (R Z5796 u38 38) u106 106)⟩,⟨(R u79 Z550 79),(R (R Z2263 u36 36) u48 48),(R (R Z4220 u38 38) u84 84),Z6539⟩,⟨Z979,(R Z2593 u116 116),(R (R Z5006 u76 76) u96 96),Z7136⟩,⟨Z1410,(R u63 Z3239 63),(R (R (R Z5296 u84 84) u106 106) u124 124),Z7451⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z2029 u71 71) u111 111) u119 119),Z3797,(R Z5818 u106 106)⟩,⟨(R u79 Z648 79),Z2354,(R (R Z4596 u38 38) u106 106),Z6667⟩,⟨Z1262,Z2753,(R (R (R Z5028 u38 38) u76 76) u126 126),Z7192⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3458,(R (R Z5606 u96 96) u124 124),Z7646⟩⟩,⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z2142,Z3863,(R Z6067 u70 70)⟩,⟨(R u15 Z726 15),(R u49 Z2509 49),(R Z4708 u126 126),(R Z6936 u70 70)⟩,⟨Z1318,(R u113 Z2946 113),(R (R Z5148 u36 36) u38 38),(R (R Z7246 u30 30) u94 94)⟩,⟨(R Z1759 u106 106),Z3591,(R (R (R Z5724 u38 38) u96 96) u126 126),(R (R Z7691 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z2191,(R Z4052 u76 76),Z6199⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2540 113),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R Z7028 u70 70) u116 116)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3091,(R (R (R Z5259 u38 38) u84 84) u96 96),Z7335⟩,⟨(R u68 Z1853 68),Z3644,(R (R Z5761 u36 36) u106 106),Z7737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1972 u70 70) u104 104),Z3733,(R (R (R Z5801 u38 38) u106 106) u126 126)⟩,⟨(R u79 Z557 79),Z2317,(R Z4468 u126 126),(R Z6559 u116 116)⟩,⟨(R u87 Z1063 87),(R u49 Z2610 49),(R (R (R Z5011 u76 76) u96 96) u126 126),Z7151⟩,⟨Z1414,Z3317,(R (R Z5305 u84 84) u124 124),(R (R Z7578 u30 30) u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z2083,Z3829,(R Z5830 u124 124)⟩,⟨(R u79 Z659 79),(R (R Z2369 u38 38) u48 48),(R (R Z4616 u38 38) u124 124),(R Z6691 u116 116)⟩,⟨Z1287,(R u22 Z2768 22),(R (R (R Z5040 u76 76) u106 106) u124 124),(R (R Z7227 u30 30) u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3489,(R (R Z5623 u38 38) u124 124),Z7651⟩⟩,⟨⟨(R u1 Z213 1),Z2146,Z3873,(R Z6087 u70 70)⟩,⟨(R u15 Z737 15),(R u113 Z2525 113),(R (R Z4919 u76 76) u124 124),(R Z6972 u70 70)⟩,⟨(R Z1337 u94 94),Z2977,(R (R Z5162 u38 38) u120 120),Z7260⟩,⟨Z1765,Z3616,(R (R Z5732 u96 96) u106 106),(R (R Z7696 u30 30) u94 94)⟩⟩,⟨⟨Z455,Z2219,(R Z4092 u76 76),Z6219⟩,⟨(R u22 Z875 22),(R u49 Z2544 49),(R (R Z4972 u76 76) u106 106),(R (R Z7107 u30 30) u94 94)⟩,⟨Z1397,(R Z3096 u64 64),(R (R Z5263 u84 84) u96 96),Z7342⟩,⟨(R Z1892 u38 38),Z3661,(R (R (R Z5771 u36 36) u106 106) u120 120),Z7747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7835,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1977,Z3745,(R (R Z5806 u38 38) u126 126)⟩,⟨(R Z590 u4 4),Z2328,(R Z4512 u126 126),Z6587⟩,⟨(R u22 Z1086 22),(R Z2670 u36 36),(R (R Z5015 u36 36) u76 76),Z7162⟩,⟨(R Z1470 u30 30),Z3327,(R (R Z5540 u96 96) u124 124),(R (R Z7634 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z101 1),(R Z2130 u106 106),Z3847,(R (R (R Z5852 u106 106) u124 124) u126 126)⟩,⟨Z689,Z2383,Z4632,(R Z6905 u70 70)⟩,⟨Z1297,(R u63 Z2811 63),(R (R Z5049 u76 76) u124 124),(R Z7235 u116 116)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3500,(R (R Z5709 u36 36) u96 96),(R Z7664 u116 116)⟩⟩,⟨⟨(R (R Z244 u70 70) u71 71),Z2150,Z3877,Z6131⟩,⟨(R u15 Z759 15),(R u113 Z2529 113),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z6979 u70 70) u116 116)⟩,⟨Z1343,(R (R Z3013 u124 124) u126 126),(R (R Z5224 u84 84) u96 96),(R Z7284 u116 116)⟩,⟨Z1796,Z3620,(R (R (R Z5750 u96 96) u120 120) u124 124),(R (R Z7710 u30 30) u94 94)⟩⟩,⟨⟨Z484,(R (R Z2238 u111 111) u123 123),(R Z4104 u76 76),(R (R Z6499 u30 30) u94 94)⟩,⟨(R Z914 u84 84),(R u49 Z2549 49),(R Z4986 u76 76),(R (R Z7126 u30 30) u94 94)⟩,⟨Z1402,Z3194,(R (R (R Z5268 u36 36) u38 38) u84 84),Z7411⟩,⟨Z1901,Z3689,(R (R Z5780 u36 36) u120 120),Z7757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7845,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3769,(R (R (R Z5814 u38 38) u120 120) u124 124)⟩,⟨(R u15 Z634 15),(R Z2343 u111 111),(R (R Z4556 u36 36) u38 38),Z6615⟩,⟨Z1235,(R u49 Z2719 49),(R (R (R Z5022 u38 38) u76 76) u106 106),Z7169⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3434,(R Z5579 u124 124),(R (R Z7641 u30 30) u94 94)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2138,Z3858,(R Z6031 u70 70)⟩,⟨(R (R Z719 u70 70) u80 80),(R u63 (R u15 Z2420 15) 63),(R (R Z4668 u106 106) u124 124),(R Z6920 u70 70)⟩,⟨Z1304,(R u49 Z2914 49),(R (R Z5071 u84 84) u124 124),(R (R Z7240 u30 30) u94 94)⟩,⟨(R (R Z1733 u36 36) u38 38),Z3553,(R (R (R Z5718 u38 38) u96 96) u106 106),(R Z7679 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z2154,Z3881,Z6155⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2534 113),(R (R (R Z4930 u76 76) u84 84) u106 106),(R (R (R (R Z6989 u30 30) u70 70) u94 94) u116 116)⟩,⟨(R Z1388 u95 95),(R u63 Z3025 63),(R (R Z5245 u84 84) u124 124),Z7295⟩,⟨Z1814,Z3637,(R (R Z5756 u36 36) u38 38),(R (R Z7725 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z2245,(R Z4164 u106 106),(R (R Z6525 u30 30) u94 94)⟩,⟨Z941,(R u113 Z2574 113),(R (R (R Z5002 u36 36) u76 76) u96 96),Z7131⟩,⟨Z1406,(R (R Z3201 u30 30) u64 64),(R (R Z5279 u38 38) u84 84),(R Z7431 u116 116)⟩,⟨Z1920,Z3697,(R Z5791 u38 38),Z7761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12976 ok12976)
