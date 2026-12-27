import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008906383028650038) (lf 57349) (lf 57349)) (node (lf 135801968418983) (lf 138552156323904) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313305) (lf 115455096979538) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105473) (lf 9003056046445689634876) (lf 2105473) (lf 2105473))) (node (node (lf 112709673787531) (lf 109960826978320) (lf 112709673787531) (lf 112709673787531)) (node (lf 11806492703664705601592) (lf 8855446079352376918102) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1044909887320621064) (lf 1908841) (lf 1908841)) (lf 3195179)) (node (node (lf 33537051025421) (lf 136353133035548) (lf 33537051025421) (lf 33537051025421)) (node (lf 129206375243915) (lf 990896932522786854) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194345) (lf 91266713518118) (lf 16175194345) (lf 16175194345)) (lf 3490139)) (node (node (lf 3825541129) (lf 136351656640566) (lf 3825541129) (lf 3825541129)) (node (lf 134155184259268) (lf 122608163684412) (lf 134155184259268) (lf 134155184259268)) (node (lf 141303956185273) (lf 882806689282687032) (lf 141303956185273) (lf 141303956185273)) (lf 13086556188))) (node (node (node (lf 4630585349) (lf 119860190797914) (lf 4630585349) (lf 4630585349)) (node (lf 66524279119913) (lf 1008919579651211342) (lf 66524279119913) (lf 66524279119913)) (node (lf 843843) (lf 134148203995224) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 9002920943954426413126) (lf 17248952545) (lf 17248952545))) (node (node (lf 11745222791) (lf 7896134284241535614992) (lf 11745222791) (lf 11745222791)) (node (lf 1459221259480481796) (lf 860290892048072712) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803273) (lf 9002839847275296391180) (lf 136905372803273) (lf 136905372803273)) (lf 3408193)) (node (node (lf 1826977) (lf 16643981352) (lf 1826977) (lf 1826977)) (node (lf 112713499443340) (lf 1004418177033715754) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 882798990822244394) (lf 16309182643) (lf 16309182643)) (lf 3260771)) (node (node (lf 1433647) (lf 14362935382) (lf 1433647) (lf 1433647)) (node (lf 189122443157590) (lf 945863680263340100) (lf 189122443157590) (lf 189122443157590)) (node (lf 16846315707) (lf 1044936275599687736) (lf 16846315707) (lf 16846315707)) (lf 138551552344092))) (node (node (node (lf 13355901063) (lf 981902379597906006) (lf 13355901063) (lf 13355901063)) (node (lf 138001260109979) (lf 1117024662405972080) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1044956066809086032) (lf 3178765) (lf 3178765))) (node (node (lf 10805715081) (lf 12482723868) (lf 10805715081) (lf 10805715081)) (node (lf 113812943986823) (lf 1099000913752653832) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 1098955282677628940) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 6510092321) (lf 113263120072744) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998050958) (lf 122607492595762) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 846774591849726002) (lf 16980549861) (lf 16980549861)) (lf 3482023)) (node (node (lf 16107552912) (lf 138552827412566) (lf 16107552912) (lf 16107552912)) (node (lf 9224371956933029675210) (lf 108858027212870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 882808886426894396) (lf 139105067245789) (lf 139105067245789)) (lf 1597504))) (node (node (node (lf 2885902347) (lf 1135043458626453624) (lf 2885902347) (lf 2885902347)) (node (lf 68723839311901) (lf 1080987069562355808) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155989721284) (lf 828737105475076104) (lf 134155989721284) (lf 134155989721284)) (lf 3359007)) (node (node (lf 12416376969) (lf 113254932578332) (lf 12416376969) (lf 12416376969)) (node (lf 1044945627757707400) (lf 1098955282677751820) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194347) (lf 828753598149492774) (lf 16175194347) (lf 16175194347)) (lf 3293521)) (node (node (lf 30239724199943) (lf 11677466670) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668770955282) (lf 1004418177973239864) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 1098976173398786098) (lf 2039929) (lf 2039929)) (lf 3391869)) (node (node (lf 7852171315) (lf 117661435084852) (lf 7852171315) (lf 7852171315)) (node (lf 15101305037) (lf 111057922941002) (lf 15101305037) (lf 15101305037)) (node (lf 115457138689183988937637950) (lf 945859281344397372) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 16912769148)))) (node (node (node (node (lf 90119) (lf 112163273785402) (lf 90119) (lf 90119)) (node (lf 9076653869361651925142) (lf 1117015860944044096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095471648) (lf 1044950569250971730) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 9002902928456405270596) (lf 8658067521) (lf 8658067521))) (node (node (lf 13691363466) (lf 927851484065415184) (lf 13691363466) (lf 13691363466)) (node (lf 1597507) (lf 9150666047623862812768) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 8560280116893024223240) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162419)) (node (node (lf 85837127663781805736280076) (lf 11677319208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314768011) (lf 1044957720237375526) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 8560280133385698639910) (lf 7852679251) (lf 7852679251)) (lf 3293533)) (node (node (lf 1342104577880973322) (lf 136351925076026) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 65426915254343) (lf 122608163848252) (lf 65426915254343) (lf 65426915254343)) (node (lf 1121531563521933496) (lf 8117459206319666413624) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 107214597963804))) (node (node (node (lf 1105927) (lf 138551888470140) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 981902379933450326) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 122610311331932) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 111056580640842) (lf 3219847) (lf 3219847))) (node (node (lf 44531361898509) (lf 8265123208911926280208) (lf 44531361898509) (lf 44531361898509)) (node (lf 125907840344261) (lf 1004411577682149384) (lf 125907840344261) (lf 125907840344261)) (node (lf 1117020816129425608) (lf 8117414146134136815628) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522881)) (node (node (lf 1826971) (lf 113254932578344) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 122606955888682) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 93465736773674) (lf 68727597867061) (lf 68727597867061)) (lf 3260777)) (node (node (lf 11745452175) (lf 16644636792) (lf 11745452175) (lf 11745452175)) (node (lf 51133398212635) (lf 990899676537126980) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 945857084065988664) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 119857706909736))) (node (node (node (lf 9740061023700435124228) (lf 1135024766928781398) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9224227824150620029082) (lf 1008919579919646798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 1099005860212703312) (lf 3375377) (lf 3375377))) (node (node (lf 5570453523) (lf 13825064988) (lf 5570453523) (lf 5570453523)) (node (lf 118211393151111) (lf 882810539720867852) (lf 118211393151111) (lf 118211393151111)) (node (lf 1126030764498567338) (lf 1044912086612508684) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3244363)) (node (node (lf 1368227) (lf 136352864600104) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 122607492759602) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 7305793456577180106802) (lf 8121147447) (lf 8121147447)) (lf 3228021)) (node (node (lf 30240126951443) (lf 136354475212896) (lf 30240126951443) (lf 30240126951443)) (node (lf 9224371956382669815962) (lf 1044957722384859206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 8560172059089269456956) (lf 141304224719037) (lf 141304224719037)) (lf 1671363))) (node (node (node (lf 11476770955) (lf 109960826781712) (lf 11476770955) (lf 11476770955)) (node (lf 16912982202) (lf 1135039061183922288) (lf 16912982202) (lf 16912982202)) (node (lf 7449927751) (lf 7453331357280361742344) (lf 7449927751) (lf 7449927751)) (lf 3178789)) (node (node (lf 12416458889) (lf 102258876825628) (lf 12416458889) (lf 12416458889)) (node (lf 1663051) (lf 860288695038050342) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 846767995316830246) (lf 16040943823) (lf 16040943823)) (lf 3227987)) (node (node (lf 100617059360903) (lf 524340) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309248211) (lf 1044940129259290680) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 846777890384609336) (lf 66528306077753) (lf 66528306077753)) (lf 3359103)) (node (node (lf 11363716799950966136882) (lf 109963377115190) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1135030266232520908) (lf 115455096930384) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105567) (lf 103361341423676) (lf 2105567) (lf 2105567)) (lf 1080971124630487086)))) (node (node (node (node (lf 1138823) (lf 1135009371618508858) (lf 1138823) (lf 1138823)) (node (lf 35737953558581) (lf 117661436018774) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564941984) (lf 1098993765584617535) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 1044942872669454404) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 1080973871396290576) (lf 5301739535) (lf 5301739535)) (node (lf 680003) (lf 122610311200831) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 9002812825677532119052) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3424567)) (node (node (lf 270351) (lf 524328) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 1099000915765919782) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 6936804527508742930474) (lf 16577896691) (lf 16577896691)) (lf 3440993)) (node (node (lf 102816082649227) (lf 13825065024) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 1004411581708681284) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 7748542339243313807416) (lf 8389615707) (lf 8389615707)) (lf 13423370268))) (node (node (node (lf 4765048839) (lf 123158994116704) (lf 4765048839) (lf 4765048839)) (node (lf 103916399648939) (lf 1135024767264325718) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 1099005860212703327) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 990902974870650954) (lf 3293443) (lf 3293443))) (node (node (lf 10035389081661512728588) (lf 3489988636) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1630279) (lf 74773166751752) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 882782498147827724) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 1564815) (lf 138546787024936) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 1004406082942500914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798452) (lf 6936804531906789441586) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3195245)) (node (node (lf 16040452239) (lf 14631403610) (lf 16040452239) (lf 16040452239)) (node (lf 104576584825608357357961242) (lf 107759388057668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 1098979471933505592) (lf 70926889558125) (lf 70926889558125)) (lf 138551552344104))) (node (node (node (lf 1188972292932182020) (lf 1080983770423492698) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 35738222026805) (lf 1008923977966157910) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 6789203534629336137736) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 134148204101720) (lf 3522833) (lf 3522833))) (node (node (lf 1237127) (lf 16107044892) (lf 1237127) (lf 1237127)) (node (lf 8486466154191170060422) (lf 1004413776973873164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639378441600868458) (lf 801731998506172454) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359055)) (node (node (lf 6778429481) (lf 136353133035560) (lf 6778429481) (lf 6778429481)) (node (lf 1513262256791076880) (lf 860290895269298232) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130775) (lf 9002902918560800620594) (lf 16712130775) (lf 16712130775)) (lf 3252619)) (node (node (lf 133603213631667) (lf 13690732596) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1099000917913403462) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 891816085681651772) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 14362894422))) (node (node (node (lf 11476885643) (lf 1116971880478474256) (lf 11476885643) (lf 11476885643)) (node (lf 532543) (lf 8855401038958056620110) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 8117414143935113560072) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 3959660571) (lf 117661166649372) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 1004410480183771174) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 9002857875967457067046) (lf 16040714415) (lf 16040714415)) (lf 3211609)) (node (node (lf 1035923583015338118) (lf 14630469684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810643) (lf 882810542942093372) (lf 1810643) (lf 1810643)) (node (lf 113643749955258445950812216) (lf 846777892263657528) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 10939924496)) (node (node (lf 93696104730989123407757334) (lf 927851486883987514) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 120952655151184) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 990895278289256508) (lf 2056415) (lf 2056415)) (lf 117660831105076)))) (node (node (node (node (lf 1597579) (lf 13691846851) (lf 1597579) (lf 1597579)) (node (lf 66524816023607) (lf 136353133691000) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 122610311200856) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 9002956971651933814852) (lf 17249050865) (lf 17249050865))) (node (node (lf 11745239183) (lf 963882480107700240) (lf 11745239183) (lf 11745239183)) (node (lf 1728707) (lf 1004396184519131144) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 828739302619283468) (lf 136904835915977) (lf 136904835915977)) (lf 3440955)) (node (node (lf 1319067) (lf 14362001448) (lf 1319067) (lf 1319067)) (node (lf 121509793849485) (lf 882798991828877354) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880275) (lf 7748461266753439596586) (lf 16577880275) (lf 16577880275)) (lf 3539297)) (node (node (lf 1053944579064422562) (lf 16643981376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553853078) (lf 107757508788287) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 909828287046959160) (lf 16980599019) (lf 16980599019)) (lf 123158389325852))) (node (node (node (lf 13355786375) (lf 138552156905596) (lf 13355786375) (lf 13355786375)) (node (lf 138001394393259) (lf 1135026966287581274) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 6789032397843495747592) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 120952453791824) (lf 3211529) (lf 3211529))) (node (node (lf 9731956873) (lf 136347495235612) (lf 9731956873) (lf 9731956873)) (node (lf 12027736546106338197510) (lf 1044957718224109576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960523) (lf 76971720179724) (lf 7449960523) (lf 7449960523)) (lf 3162439)) (node (node (lf 4362346525) (lf 117653516058664) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 1004411580500721714) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 7748461271151486107698) (lf 16980549875) (lf 16980549875)) (lf 3342701)) (node (node (lf 1425552) (lf 16913105020) (lf 1425552) (lf 1425552)) (node (lf 121510733373595) (lf 1099000917779185732) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 1044936275868319800) (lf 68726792364093) (lf 68726792364093)) (lf 1597492))) (node (node (node (lf 109960827576454) (lf 1117015865977405536) (lf 109960827576454) (lf 109960827576454)) (node (lf 68723570860085) (lf 1008926176989413466) (lf 68723570860085) (lf 68723570860085)) (node (lf 827461) (lf 7231952413996934955016) (lf 827461) (lf 827461)) (lf 3391773)) (node (node (lf 14429642887) (lf 100059182432284) (lf 14429642887) (lf 14429642887)) (node (lf 128106595147913) (lf 76972190007308) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211023) (lf 828753596270444582) (lf 7584211023) (lf 7584211023)) (lf 3178833)) (node (node (lf 1315106070263562244) (lf 1080987063388209192) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 50033618214931) (lf 1004410481391730744) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 9002956961756329164850) (lf 16577781975) (lf 16577781975)) (lf 3506553)) (node (node (lf 133053390676130) (lf 119860189937716) (lf 133053390676130) (lf 133053390676130)) (node (lf 123709890977997) (lf 122609103208522) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609204125884) (lf 909830484191166524) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 15033983072))) (node (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 9150666037728258162766) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 12550627467) (lf 136352864600092) (lf 12550627467) (lf 12550627467)) (node (lf 129206509478091) (lf 122606687223846) (lf 129206509478091) (lf 129206509478091)) (node (lf 70926084186193) (lf 945847186716491814) (lf 70926084186193) (lf 70926084186193)) (lf 3342681)) (node (node (lf 7046766631) (lf 102266795671606) (lf 7046766631) (lf 7046766631)) (node (lf 16443482309) (lf 1004411581171810364) (lf 16443482309) (lf 16443482309)) (node (lf 136905775554793) (lf 882806687403638840) (lf 136905775554793) (lf 136905775554793)) (lf 927848735286345744)) (node (node (lf 101717107859607) (lf 131954818023488) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 7248535632) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 8560280145480326545468) (lf 2023615) (lf 2023615)) (lf 138551552344116))))) (node (node (node (node (node (lf 90117) (lf 1008913531129298998) (lf 90117) (lf 90117)) (node (lf 135801968418967) (lf 1117005965339246656) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555800609) (lf 122609640079442) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067577) (lf 7453376426261984362564) (lf 8658067577) (lf 8658067577))) (node (node (lf 9664831626) (lf 112159850233872) (lf 9664831626) (lf 9664831626)) (node (lf 96718788228421268288241696) (lf 8855446081551400173658) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454243881) (lf 74774039101448) (lf 62129454243881) (lf 62129454243881)) (lf 3309867)) (node (node (lf 51131384569869) (lf 138552156323868) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 1004423674323501094) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 1098969576328790054) (lf 17248952553) (lf 17248952553)) (lf 3195229)) (node (node (lf 7046897705) (lf 12482773050) (lf 7046897705) (lf 7046897705)) (node (lf 48934106587207) (lf 1004423675799896124) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 9002893914660080746552) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1335324))) (node (node (node (lf 106501) (lf 123158725419104) (lf 106501) (lf 106501)) (node (lf 66524816023593) (lf 1080977173689270350) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 134155384815704) (lf 942187) (lf 942187)) (node (lf 1157563659344281824) (lf 945864778902536262) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 13892706439) (lf 9150512881256066826256) (lf 13892706439) (lf 13892706439)) (node (lf 1459221259480481796) (lf 1004406080123928584) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063176) (lf 7305757406889440149516) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961)) (node (node (lf 1269911) (lf 16912449576) (lf 1269911) (lf 1269911)) (node (lf 120960038027404) (lf 122606955724842) (lf 120960038027404) (lf 120960038027404)) (node (lf 9224480056519836713138) (lf 9002902914162754109482) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342691)) (node (node (lf 11142328850567594852366) (lf 14631370842) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 189124053770326) (lf 1004418178778546244) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846250203) (lf 101162318168120) (lf 16846250203) (lf 16846250203)) (lf 1335336))) (node (node (node (lf 13356032135) (lf 1008923975214694486) (lf 13356032135) (lf 13356032135)) (node (lf 138001260044443) (lf 1135039060915486832) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 747672310303211528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 120953527566416) (lf 3244301) (lf 3244301))) (node (node (lf 720655664502898824) (lf 524316) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 127008023060679) (lf 1004393985764278284) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 9002956940865608237068) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 1319057) (lf 117661166649384) (lf 1319057) (lf 1319057)) (node (lf 1071978770998018190) (lf 1004423675128807474) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 846774592386596914) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506545)) (node (node (lf 1966224) (lf 123159932829786) (lf 1966224) (lf 1966224)) (node (lf 8191345281055680184474) (lf 122608834773062) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 7748515319844572790844) (lf 139105067245757) (lf 139105067245757)) (lf 1638563))) (node (node (node (lf 5033517067) (lf 9663905808) (lf 5033517067) (lf 5033517067)) (node (lf 68723570810909) (lf 1117015866581385312) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 9002839845076273135624) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 1319049) (lf 123151745187868) (lf 1319049) (lf 1319049)) (node (lf 1044945627757707400) (lf 1099000914021089292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 9002839861568947552294) (lf 16175194343) (lf 16175194343)) (lf 3342673)) (node (node (lf 10847144912193109426215) (lf 13423198254) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 102158438020456222074355730) (lf 105015709204536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393817) (lf 7231970454783723536440) (lf 66528440393817) (lf 66528440393817)) (lf 3416479)) (node (node (lf 4094107701) (lf 119860458373172) (lf 4094107701) (lf 4094107701)) (node (lf 16980386013) (lf 122609103372362) (lf 16980386013) (lf 16980386013)) (node (lf 2105595) (lf 103359999246396) (lf 2105595) (lf 2105595)) (lf 16913031292)))) (node (node (node (node (lf 155655) (lf 963877535123947578) (lf 155655) (lf 155655)) (node (lf 9076653869361651826838) (lf 1135030259721961536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471083827036192) (lf 1044957723190165586) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034801) (lf 7748542345840383574084) (lf 8658034801) (lf 8658034801))) (node (node (lf 13691388045) (lf 963880281084444688) (lf 13691388045) (lf 13691388045)) (node (lf 565315) (lf 122607492390962) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 6789149493632830849036) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391797)) (node (node (lf 10478164998020038606860) (lf 426024) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8634058124478226456770) (lf 91266713640998) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 1044926380263669798) (lf 7852679219) (lf 7852679219)) (lf 3318163)) (node (node (lf 1342130966160039946) (lf 138550948364346) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 48934106488855) (lf 1098983325056270396) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315186360) (lf 8560181064089500958776) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 102265520603164))) (node (node (node (lf 2617319431) (lf 113263389466702) (lf 2617319431) (lf 2617319431)) (node (lf 33539064487979) (lf 1008923977697722454) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 1099000919389798492) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 1044946171204337738) (lf 3227907) (lf 3227907))) (node (node (lf 44531361882121) (lf 9150593946049359642640) (lf 44531361882121) (lf 44531361882121)) (node (lf 15369576645) (lf 1004413776705437704) (lf 15369576645) (lf 15369576645)) (node (lf 1117024664621465800) (lf 8560136003903971360780) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3547567)) (node (node (lf 1237135) (lf 117653515960360) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 1099000916034355242) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681444) (lf 1098971775352045610) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309929)) (node (node (lf 16040452267) (lf 16913072252) (lf 16040452267) (lf 16040452267)) (node (lf 67626072694859) (lf 1004423676336767044) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 990893079266000952) (lf 2072701) (lf 2072701)) (lf 123156241842216))) (node (node (node (lf 1188959098322862084) (lf 1008926174237950042) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9224227824150619963546) (lf 1080977173957705806) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 747672312182259720) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 134148204101712) (lf 3408145) (lf 3408145))) (node (node (lf 10109185075051814371347) (lf 14362001436) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8486466157489772093634) (lf 882782499154460684) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314408036) (lf 9003056020057410568204) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747)) (node (node (lf 1400995) (lf 113263388508200) (lf 1400995) (lf 1400995)) (node (lf 62127843434513) (lf 1098983324385181746) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 882803388868755506) (lf 7986667575) (lf 7986667575)) (lf 3277173)) (node (node (lf 32439150206995) (lf 138553498501216) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810525) (lf 108858899685446) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 882808888305942588) (lf 141304224522429) (lf 141304224522429)) (lf 13825761358))) (node (node (node (lf 13624254603) (lf 112159850037264) (lf 13624254603) (lf 13624254603)) (node (lf 16912982202) (lf 1135043459230433400) (lf 16912982202) (lf 16912982202)) (node (lf 7986798663) (lf 846751502105542664) (lf 7986798663) (lf 7986798663)) (lf 3195173)) (node (node (lf 101165808402568) (lf 13690732572) (lf 101165808402568) (lf 101165808402568)) (node (lf 58829979639883) (lf 1004403883113906214) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 8117414160427787976742) (lf 16040943791) (lf 16040943791)) (lf 3277139)) (node (node (lf 127005875364007) (lf 1638452) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 101162318291000) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 846777890921480248) (lf 66528305946681) (lf 66528305946681)) (lf 3383707)) (node (node (lf 1499191) (lf 1116992771199598646) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 122609640030288) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 1098981670956695612) (lf 2105535) (lf 2105535)) (lf 13423370292)))) (node (node (node (node (lf 1335431) (lf 1135014320964337722) (lf 1335431) (lf 1335431)) (node (lf 31339772813353) (lf 119860459274330) (lf 31339772813353) (lf 31339772813353)) (node (lf 1153045214564941984) (lf 1098993765584724050) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 107759387934788) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301985295) (lf 1117002668415320080) (lf 5301985295) (lf 5301985295)) (node (lf 1614019) (lf 12818677855) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 6936804511016068513804) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506487)) (node (node (lf 778273) (lf 1638440) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1004400584847409194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 7231952432688632627242) (lf 16846332147) (lf 16846332147)) (lf 3473761)) (node (node (lf 129205167055019) (lf 14362001472) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951430) (lf 909834889686761540) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 909828285704781880) (lf 8389615675) (lf 8389615675)) (lf 13691805724))) (node (node (node (lf 9597689991) (lf 131955086876784) (lf 9597689991) (lf 9597689991)) (node (lf 103916399648923) (lf 1008926176720978010) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1099005867393450088) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1098989367538155594) (lf 3318163) (lf 3318163))) (node (node (lf 10035389081661512728584) (lf 13422100508) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 47834057990151) (lf 122604674023432) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255283307) (lf 7748515293456293724172) (lf 8255283307) (lf 8255283307)) (lf 3260741)) (node (node (lf 1826959) (lf 100059853537320) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 882810542271004722) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250566708) (lf 7231952437086679138354) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3244397)) (node (node (lf 131403384971407) (lf 15034056800) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357895706) (lf 122608700719172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 8560280143281303289912) (lf 68727329366109) (lf 68727329366109)) (lf 11678277678))) (node (node (node (lf 9731907719) (lf 1117012567442522202) (lf 9731907719) (lf 9731907719)) (node (lf 35738222026781) (lf 1080981572004216918) (lf 35738222026781) (lf 35738222026781)) (node (lf 893029) (lf 6936777487219280986120) (lf 893029) (lf 893029)) (node (lf 3391763) (lf 1099005860212736104) (lf 3391763) (lf 3391763))) (node (node (lf 1499287) (lf 16643981340) (lf 1499287) (lf 1499287)) (node (lf 8486466157489704943750) (lf 122604942393356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517284) (lf 9002812839971183280166) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457359)) (node (node (lf 160532187643908) (lf 138552156323880) (lf 160532187643908) (lf 160532187643908)) (node (lf 1513271052884099088) (lf 1004406083345154104) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 9002920932959310135346) (lf 16712130743) (lf 16712130743)) (lf 3408249)) (node (node (lf 102266796662946) (lf 123151745286196) (lf 102266796662946) (lf 102266796662946)) (node (lf 68725987057693) (lf 122609103142986) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 7748524327043827548220) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 14631067738))) (node (node (node (lf 13624369291) (lf 9664200720) (lf 13624369291) (lf 13624369291)) (node (lf 516155) (lf 9150548944137946316878) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 8560136001704948105224) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 6107144219) (lf 119860189937692) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519691862294538) (lf 1004411579695415334) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 882796791798988838) (lf 1974385) (lf 1974385)) (lf 3227993)) (node (node (lf 1035927981061849222) (lf 15033172020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443400389) (lf 882808887433527356) (lf 16443400389) (lf 16443400389)) (node (lf 113643491687329514818043960) (lf 9002857885863061717048) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 878297594512916496)) (node (node (lf 101717107957927) (lf 1008916280176803898) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 122610311200848) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 1044938474623008828) (lf 2056383) (lf 2056383)) (lf 119859854393396)))) (node (node (node (node (lf 106663500660870) (lf 113263121031246) (lf 106663500660870) (lf 106663500660870)) (node (lf 66524279136297) (lf 138552156946556) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 127558314950744) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 990899676335767620) (lf 17249050849) (lf 17249050849))) (node (node (lf 13892722831) (lf 1008918476381487120) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 1004400582565707784) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 7748461250260765179916) (lf 136905372803301) (lf 136905372803301)) (lf 3506491)) (node (node (lf 1319063) (lf 14630469672) (lf 1319063) (lf 1319063)) (node (lf 121509793800333) (lf 1004410480452206634) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 828755795830571050) (lf 16577880243) (lf 16577880243)) (lf 3162467)) (node (node (lf 1053937981793255562) (lf 16912449600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 107758515519556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 9002920936257845018680) (lf 16980599003) (lf 16980599003)) (lf 131952334995484))) (node (node (node (lf 11208351879) (lf 1008919577168183374) (lf 11208351879) (lf 11208351879)) (node (lf 138001394393243) (lf 1080987069293920352) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925315) (lf 6936606350433440595976) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 127550328864848) (lf 3260681) (lf 3260681))) (node (node (lf 88520417976457) (lf 11677319196) (lf 88520417976457) (lf 88520417976457)) (node (lf 12027736550504384708614) (lf 74774039224328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255266891) (lf 990868890010124300) (lf 8255266891) (lf 8255266891)) (lf 3211591)) (node (node (lf 6509830173) (lf 123151745286184) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 1004413779524010034) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028069) (lf 828760193877082162) (lf 139104933028069) (lf 139104933028069)) (lf 3285391)) (node (node (lf 1966254) (lf 123159127523406) (lf 1966254) (lf 1966254)) (node (lf 138003407855819) (lf 1004413780866187334) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 9003056044246666379320) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 12215148598))) (node (node (node (lf 1138699) (lf 1135030264486920288) (lf 1138699) (lf 1138699)) (node (lf 68723570860061) (lf 1080983771027472474) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 828737103596027912) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 14429905047) (lf 102258474123292) (lf 14429905047) (lf 14429905047)) (node (lf 128106595131529) (lf 122604942458892) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 828753596807315494) (lf 7584210991) (lf 7584210991)) (lf 3211601)) (node (node (lf 160535408967684) (lf 11677368366) (lf 160535408967684) (lf 160535408967684)) (node (lf 63227757748243) (lf 1004411580903374904) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577781943) (lf 1098976173398622258) (lf 16577781943) (lf 16577781943)) (lf 3539321)) (node (node (lf 1089973376620322978) (lf 123158724870196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853197) (lf 990902975072010314) (lf 14832853197) (lf 14832853197)) (node (lf 1056887) (lf 7748542341442337062972) (lf 1056887) (lf 1056887)) (lf 16107462768))) (node (node (node (lf 9887580933094851559428) (lf 138548129792016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564855) (lf 8265123247394833252438) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 945830694042075144) (lf 16577781959) (lf 16577781959)) (lf 3326247)) (node (node (lf 14698111115) (lf 138551887888412) (lf 14698111115) (lf 14698111115)) (node (lf 113813212455051) (lf 1004418176765280294) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323242088) (lf 91265371340838) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359067)) (node (node (lf 31338833174537) (lf 12214337590) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810629) (lf 1004413780195098684) (lf 1810629) (lf 1810629)) (node (lf 136905775456441) (lf 7748515317645549535288) (lf 136905775456441) (lf 136905775456441)) (lf 981891930814890000)) (node (node (lf 135802102669479) (lf 136352864600128) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 14966161488) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 990895279363031100) (lf 1958111) (lf 1958111)) (lf 878304194132918326))))) (node (node (node (node (node (lf 155653) (lf 1135014320695902262) (lf 155653) (lf 155653)) (node (lf 7010591510958326464662) (lf 981902372551442496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 70925010280529) (lf 990907373118521426) (lf 70925010280529) (lf 70925010280529)) (node (lf 8658067569) (lf 891820483728162884) (lf 8658067569) (lf 8658067569))) (node (node (lf 112159850864778) (lf 1116971880478670864) (lf 112159850864778) (lf 112159850864778)) (node (lf 11806492703664705601568) (lf 9298167939321234718810) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 1098953083654373384) (lf 66527500754985) (lf 66527500754985)) (lf 3326251)) (node (node (lf 10478020867438799962124) (lf 1117005965339246620) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416439435) (lf 1044940128051331110) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541480) (lf 1044926379995103270) (lf 140753663541480) (lf 140753663541480)) (lf 3244381)) (node (node (lf 7046766601) (lf 13423296570) (lf 7046766601) (lf 7046766601)) (node (lf 65426915254355) (lf 1044957721713770556) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812360888) (lf 7453376419664914595896) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1597468))) (node (node (node (lf 4630618117) (lf 123158725681248) (lf 4630618117) (lf 4630618117)) (node (lf 16711622839) (lf 1117005970708299854) (lf 16711622839) (lf 16711622839)) (node (lf 13060808272824844976194) (lf 1044956066809110620) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3162371) (lf 990900775847329862) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 8265105194513416765456) (lf 13892968591) (lf 13892968591)) (node (lf 1459221259480481796) (lf 882780300131205128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465828) (lf 846753701128798220) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473729)) (node (node (lf 1269903) (lf 4295393320) (lf 1269903) (lf 1269903)) (node (lf 990904631520952460) (lf 1004423674591936554) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 990885382684540970) (lf 2007157) (lf 2007157)) (lf 3178857)) (node (node (lf 11142328850567594819598) (lf 15034024032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278219) (lf 107758515585092) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1098979471933440056) (lf 16846250171) (lf 16846250171)) (lf 13423108136))) (node (node (node (lf 7305658333200028598407) (lf 1008923977362178134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010609527555859234970) (lf 963883583645859918) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 747672310840082440) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 1098999263142838352) (lf 3293453) (lf 3293453))) (node (node (lf 5570224147) (lf 1638428) (lf 5570224147) (lf 5570224147)) (node (lf 118210990497927) (lf 1004400582834143244) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 1044912086343942156) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 1843361) (lf 123158724870184) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 1044957721042681906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 8117414167024857743410) (lf 2023543) (lf 2023543)) (lf 3539313)) (node (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1004423676470984774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 882808886963765308) (lf 139105067049149) (lf 139105067049149)) (lf 1638595))) (node (node (node (lf 9597722763) (lf 109960826683408) (lf 9597722763) (lf 9597722763)) (node (lf 1548474) (lf 1135030265090900064) (lf 1548474) (lf 1548474)) (node (lf 7047274567) (lf 7231970428395444469768) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 1515681) (lf 131948911951900) (lf 1515681) (lf 1515681)) (node (lf 127556839325832) (lf 860285396503117862) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194319) (lf 7231970444888118886438) (lf 16175194319) (lf 16175194319)) (lf 3162451)) (node (node (lf 10847144907794660253702) (lf 12214255668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698602707) (lf 122607895248952) (lf 14698602707) (lf 14698602707)) (node (lf 70926621122649) (lf 7305757431078695960632) (lf 70926621122649) (lf 70926621122649)) (lf 3506557)) (node (node (lf 7852204085) (lf 123158993305652) (lf 7852204085) (lf 7852204085)) (node (lf 139103322218701) (lf 1098989367538212938) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 990895278289190972) (lf 2105591) (lf 2105591)) (lf 107214061076526)))) (node (node (node (node (lf 155659) (lf 1008913531397734458) (lf 155659) (lf 155659)) (node (lf 9076653868811560468630) (lf 1135039055815114816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668572) (lf 115455969452114) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034785) (lf 909834882774548548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1171471) (lf 981894679593959440) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 122608163479612) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 747674509326467084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424565)) (node (node (lf 10478164998020239958028) (lf 12214255656) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8043708269824413548682) (lf 122606687453222) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255332435) (lf 9003056034351061729318) (lf 8255332435) (lf 8255332435)) (lf 3375457)) (node (node (lf 1342130966965346314) (lf 1638464) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 65426915254295) (lf 1099000917242314812) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410180968632) (lf 891813888537444408) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 107214866432028))) (node (node (node (lf 4764803079) (lf 117661435977814) (lf 4764803079) (lf 4764803079)) (node (lf 67623924949035) (lf 1080981571735781462) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 127550597431391) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 1098989367538090058) (lf 3252619) (lf 3252619))) (node (node (lf 44532435656717) (lf 9150666003643397701648) (lf 44532435656717) (lf 44532435656717)) (node (lf 15369609413) (lf 122604673957896) (lf 15369609413) (lf 15369609413)) (node (lf 1117024664621449416) (lf 9002857861673805905932) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178821)) (node (node (lf 1564823) (lf 123151745187880) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 1004403883919212594) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389300) (lf 9002956957358282653738) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3342697)) (node (node (lf 11745419407) (lf 13826097230) (lf 11745419407) (lf 11745419407)) (node (lf 50033349713947) (lf 1044942872669577284) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 1044936275599753272) (lf 68727732084845) (lf 68727732084845)) (lf 123158389325864))) (node (node (node (lf 9740061023700435124228) (lf 1008926176385433690) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9224227823600260169882) (lf 1117005970976735310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 860261) (lf 6936741458422261956616) (lf 860261) (lf 860261)) (node (lf 3457297) (lf 990907372917162066) (lf 3457297) (lf 3457297))) (node (node (lf 5838659603) (lf 14630469660) (lf 5838659603) (lf 5838659603)) (node (lf 7896134315035445444742) (lf 1004410478438940684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408036) (lf 6936741474914936373286) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293515)) (node (node (lf 1466531) (lf 117661435084840) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 1098976173398679602) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130803) (lf 7748515314347014651954) (lf 16712130803) (lf 16712130803)) (lf 3309941)) (node (node (lf 32439284424723) (lf 1135009369000722484) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057755) (lf 122608834936902) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 9002893916859104002108) (lf 139104664395965) (lf 139104664395965)) (lf 13826023502))) (node (node (node (lf 11476787339) (lf 963849490866176016) (lf 11476787339) (lf 11476787339)) (node (lf 16912982202) (lf 8043744299713359953998) (lf 16912982202) (lf 16912982202)) (node (lf 6912794663) (lf 7748479262460251439112) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 1269787) (lf 136347495432220) (lf 1269787) (lf 1269787)) (node (lf 12175328519692063694914) (lf 860290894061338662) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 8560136018197622521894) (lf 16040911055) (lf 16040911055)) (lf 3342675)) (node (node (lf 819750800901554310) (lf 1671220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832787653) (lf 122607895412792) (lf 14832787653) (lf 14832787653)) (node (lf 66527500640313) (lf 8117414170323392626744) (lf 66527500640313) (lf 66527500640313)) (lf 3408255)) (node (node (lf 31339772796967) (lf 1117002670965456950) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 6376063056) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 945859281747066940) (lf 2056439) (lf 2056439)) (lf 13691805748)))) (node (node (node (node (lf 1597575) (lf 13423370304) (lf 1597575) (lf 1597575)) (node (lf 66524279136309) (lf 123158994157664) (lf 66524279136309) (lf 66524279136309)) (node (lf 140752589668512) (lf 1099000918718709842) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657838145) (lf 1098986069003206724) (lf 8657838145) (lf 8657838145))) (node (node (lf 9731956875) (lf 1135017066924834832) (lf 9731956875) (lf 9731956875)) (node (lf 1630403) (lf 860278797419986952) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 7231952416195958210572) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 221199) (lf 1671208) (lf 221199) (lf 221199)) (node (lf 121509793849541) (lf 1004403883382341674) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662547) (lf 7305739408983605051434) (lf 16443662547) (lf 16443662547)) (lf 3490145)) (node (node (lf 129204361715851) (lf 15033172032) (lf 129204361715851) (lf 129204361715851)) (node (lf 999917328870719638) (lf 909834883244310596) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 8117477220718175928376) (lf 8255135803) (lf 8255135803)) (lf 117660831105052))) (node (node (node (lf 10134560903) (lf 131955087138928) (lf 10134560903) (lf 10134560903)) (node (lf 138001394393267) (lf 1080983770759037018) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 134148204101727) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 115454627168336) (lf 3350935) (lf 3350935))) (node (node (lf 10035389081661512712200) (lf 117653515862044) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12027736550504854511682) (lf 1004423672310235144) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 9002902897670079692812) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 1116992771199516712) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644899552838074382) (lf 882803389875388466) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028083) (lf 7305739413381651562546) (lf 139104933028083) (lf 139104933028083)) (lf 3260781)) (node (node (lf 8781505959233624260750) (lf 16107798640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 1098986074036666436) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 990893080339775544) (lf 68727329366077) (lf 68727329366077)) (lf 1335348))) (node (node (node (lf 13490004103) (lf 1135026963804553306) (lf 13490004103) (lf 13490004103)) (node (lf 68723839311931) (lf 1117010369023246422) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 9002812823478508863496) (lf 7852564549) (lf 7852564549)) (lf 3424531)) (node (node (lf 1761431) (lf 16912449564) (lf 1761431) (lf 1761431)) (node (lf 128106595147973) (lf 945832893937762316) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441600868452) (lf 6936804525309719674918) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490127)) (node (node (lf 160535408967720) (lf 1008919572671741992) (lf 160535408967720) (lf 160535408967720)) (node (lf 1513271053890756624) (lf 882810542673657912) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880279) (lf 97862441107506) (lf 16577880279) (lf 16577880279)) (lf 3424633)) (node (node (lf 1089973376620322978) (lf 113263120072756) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1567320846489067610) (lf 1004418179181199434) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606779068) (lf 8560181066288524214332) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 14631329882))) (node (node (node (lf 13624500363) (lf 13422952464) (lf 13624500363) (lf 13624500363)) (node (lf 516151) (lf 8265123242996786741326) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 846751503984590856) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 3959644179) (lf 123158724870172) (lf 3959644179) (lf 3959644179)) (node (lf 99740291233317385788735498) (lf 1004413778718703654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946257) (lf 8560172046994641551398) (lf 62129856946257) (lf 62129856946257)) (lf 3277145)) (node (node (lf 3825541159) (lf 16643981364) (lf 3825541159) (lf 3825541159)) (node (lf 1728709) (lf 1004410481660166204) (lf 1728709) (lf 1728709)) (node (lf 113643749955258445145505848) (lf 7305793459875714990136) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107212047810576)) (node (node (lf 101717107957911) (lf 113263120072768) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 127550328799295) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 103361341489212) (lf 2023663) (lf 2023663)) (lf 123158389325876)))) (node (node (node (node (lf 872488965) (lf 117661167542358) (lf 872488965) (lf 872488965)) (node (lf 35737953542185) (lf 963883583377424462) (lf 35737953542185) (lf 35737953542185)) (node (lf 876647) (lf 7248535640) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 1098986069003272260) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745222795) (lf 1080976070419546128) (lf 11745222795) (lf 11745222795)) (node (lf 178127595151426) (lf 860288693024784392) (lf 178127595151426) (lf 178127595151426)) (node (lf 132506789388489) (lf 828739303156154380) (lf 132506789388489) (lf 132506789388489)) (lf 3350935)) (node (node (lf 1319055) (lf 15033172008) (lf 1319055) (lf 1319055)) (node (lf 120960038027460) (lf 1004411579963850794) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315731) (lf 7453331375972059414570) (lf 16846315731) (lf 16846315731)) (lf 3195235)) (node (node (lf 1053944578863022218) (lf 1671368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 66526963769431) (lf 122608700489796) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 101160975990840) (lf 16980598971) (lf 16980598971)) (lf 136352529055772))) (node (node (node (lf 13355835527) (lf 1008919579315667022) (lf 13355835527) (lf 13355835527)) (node (lf 102816351084699) (lf 1117015866312949856) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 630578719991365640) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 7248478288) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 426012) (lf 9731940489) (lf 9731940489)) (node (lf 118211393167559) (lf 122604674187272) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 1044912086343876620) (lf 7181262891) (lf 7181262891)) (lf 3227975)) (node (node (lf 4362346513) (lf 136347495432232) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998051014) (lf 122607492530226) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 9002839868166017318962) (lf 16980582645) (lf 16980582645)) (lf 3375473)) (node (node (lf 16107552912) (lf 138552290541646) (lf 16107552912) (lf 16107552912)) (node (lf 120410684874907) (lf 122608834707526) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 1098979471933669432) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 12483584058))) (node (node (node (lf 2885787659) (lf 1135039058432458864) (lf 2885787659) (lf 2885787659)) (node (lf 35738221977629) (lf 1117012568046501978) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 828737104132898824) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 1237129) (lf 4295393308) (lf 1237129) (lf 1237129)) (node (lf 127556839325892) (lf 1004423672578670604) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449927727) (lf 8117396146029278461990) (lf 7449927727) (lf 7449927727)) (lf 3244369)) (node (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1004413779926663224) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 9003001997752602951730) (lf 16577650871) (lf 16577650871)) (lf 3187075)) (node (node (lf 3825639475) (lf 131954818023476) (lf 3825639475) (lf 3825639475)) (node (lf 16980353243) (lf 1004423676739420234) (lf 16980353243) (lf 16980353243)) (node (lf 1007679) (lf 909830484728037436) (lf 1007679) (lf 1007679)) (lf 16644333688))) (node (node (node (lf 1206973497100812292) (lf 109960826880016) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1564847) (lf 8855419057754612645974) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 74772696924168) (lf 16577781927) (lf 16577781927)) (lf 3424553)) (node (node (lf 14698373275) (lf 119860458373148) (lf 14698373275) (lf 14698373275)) (node (lf 129207314784459) (lf 105014501244966) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242064) (lf 990883183661285414) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3391835)) (node (node (lf 57728185999399) (lf 13423263798) (lf 57728185999399) (lf 57728185999399)) (node (lf 2007261) (lf 122608163618876) (lf 2007261) (lf 2007261)) (node (lf 141303956283625) (lf 882806687940509752) (lf 141303956283625) (lf 141303956283625)) (lf 1135014318145765392)) (node (node (lf 135802102669463) (lf 113263388508224) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 134148203995216) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 9003002003250161090620) (lf 1958079) (lf 1958079)) (lf 112163273752630))))) (node (node (node (node (node (lf 548869) (lf 102265520652346) (lf 548869) (lf 548869)) (node (lf 9076653869361651925158) (lf 1117012562409111616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 1004423677276291154) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 7748524331441874059332) (lf 8658067553) (lf 8658067553))) (node (node (lf 112159850864778) (lf 112163608985616) (lf 112159850864778) (lf 112159850864778)) (node (lf 11806492703664705568800) (lf 9298276025712291807322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 1044909887320686600) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 10478164998020239958042) (lf 981902372551442460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 129206509461643) (lf 1044926379995160614) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 1098969576328855590) (lf 1990771) (lf 1990771)) (lf 3277149)) (node (node (lf 10920940896786378440712) (lf 123157785346106) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106587159) (lf 103361341546556) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315284664) (lf 891813887195267128) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13086654492))) (node (node (node (lf 565253) (lf 136352865214584) (lf 565253) (lf 565253)) (node (lf 16644513974) (lf 1135020369217814606) (lf 16644513974) (lf 16644513974)) (node (lf 1892581) (lf 1044957723861254236) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 9002956972751445442630) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 8855401004873196158992) (lf 1187857) (lf 1187857)) (node (lf 13758963909) (lf 1004410478170505224) (lf 13758963909) (lf 13758963909)) (node (lf 1080992019110461640) (lf 7748479264659274694668) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506497)) (node (node (lf 1564827) (lf 13422198824) (lf 1564827) (lf 1564827)) (node (lf 120960037978252) (lf 1044957720505810986) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528306159669) (lf 1044928579018293290) (lf 66528306159669) (lf 66528306159669)) (lf 3211625)) (node (node (lf 11745452199) (lf 16107765872) (lf 11745452199) (lf 11745452199)) (node (lf 67626206978123) (lf 122608700555332) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 945857082723811384) (lf 16846119099) (lf 16846119099)) (lf 13423370280))) (node (node (node (lf 1122313) (lf 1117010368419266646) (lf 1122313) (lf 1122313)) (node (lf 9224227824150620029098) (lf 981897982155374670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 8117315064743311228936) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 127550597431376) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 1671196) (lf 5570256915) (lf 5570256915)) (node (lf 127008023109831) (lf 1004403881369075724) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1098955282677694476) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 15100813457) (lf 131954818023464) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192783) (lf 97863783407666) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 9002857882564526833714) (lf 8121147479) (lf 8121147479)) (lf 3178869)) (node (node (lf 32439284441139) (lf 138553095848026) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029609626) (lf 1044943972181205062) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 8117450201319434911804) (lf 141304224719069) (lf 141304224719069)) (lf 1671331))) (node (node (node (lf 10403029131) (lf 9664004112) (lf 10403029131) (lf 10403029131)) (node (lf 16912982202) (lf 1117024662674407536) (lf 16912982202) (lf 16912982202)) (node (lf 7047274535) (lf 7305757404690416893960) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 1515657) (lf 138546787024924) (lf 1515657) (lf 1515657)) (node (lf 127556839309448) (lf 1004400584578973734) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175194287) (lf 846767994779959334) (lf 16175194287) (lf 16175194287)) (lf 3195219)) (node (node (lf 10847144912192706764806) (lf 12482723892) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16309215443) (lf 1004423675531460664) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077785) (lf 7453331383668640809016) (lf 66528306077785) (lf 66528306077785)) (lf 3539325)) (node (node (lf 7852236853) (lf 138552156323892) (lf 7852236853) (lf 7852236853)) (node (lf 16980353229) (lf 1099000918181838922) (lf 16980353229) (lf 16980353229)) (node (lf 2105583) (lf 1044938474622943292) (lf 2105583) (lf 2105583)) (lf 112163273687086)))) (node (node (node (node (lf 9518817189505810874372) (lf 1116999922454822970) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1515577) (lf 113263389507662) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 122609640243282) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034753) (lf 107758045757508) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154255887) (lf 1008916277358231568) (lf 3154255887) (lf 3154255887)) (node (lf 614467) (lf 122608700391487) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 801717704855011340) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359031)) (node (node (lf 270363) (lf 12482723880) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 1098983323579875366) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 9002812842170206535722) (lf 7718199347) (lf 7718199347)) (lf 3408225)) (node (node (lf 10994736881380318601226) (lf 1671232) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 135804116164807) (lf 891820484734795844) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 9002902921859335503928) (lf 2056315) (lf 2056315)) (lf 10939269148))) (node (node (node (lf 2617368583) (lf 119860459233370) (lf 2617368583) (lf 2617368583)) (node (lf 94905178124558541550665754) (lf 1117010368754810966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 127558314983528) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 9002956974950468698186) (lf 3285391) (lf 3285391))) (node (node (lf 10035389073414974177288) (lf 327708) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1026932878649893058) (lf 1004418174752014344) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925227) (lf 7305793435686459179020) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 1826967) (lf 131948911951912) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 860290894866645042) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 1098971775352111146) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3178861)) (node (node (lf 16040452263) (lf 14362968150) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961290) (lf 1044957722250641476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732084797) (lf 101162318233656) (lf 68727732084797) (lf 68727732084797)) (lf 138549404860456))) (node (node (node (lf 1188972292462395396) (lf 1080983768276009050) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1548349) (lf 981902380201885782) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 765686708812726280) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 127550597431384) (lf 3490065) (lf 3490065))) (node (node (lf 5838921751) (lf 15033171996) (lf 5838921751) (lf 5838921751)) (node (lf 8486430125394151096454) (lf 1004411577950584844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639371844329750628) (lf 6936777503711955402790) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342667)) (node (node (lf 3557105669) (lf 123158993305640) (lf 3557105669) (lf 3557105669)) (node (lf 1513271053890756686) (lf 1099000916571226162) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130791) (lf 9002893911361545863218) (lf 16712130791) (lf 16712130791)) (lf 3342709)) (node (node (lf 11289920813158069854226) (lf 13422297140) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53332555816989) (lf 1098987168514957382) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 7453376421863937851452) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 14362632278))) (node (node (node (lf 13624270987) (lf 1008885487810969616) (lf 13624270987) (lf 13624270987)) (node (lf 2064573) (lf 8265105228598277226574) (lf 2064573) (lf 2064573)) (node (lf 16040927463) (lf 846751502642413576) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 1946378259) (lf 113263120072732) (lf 1946378259) (lf 1946378259)) (node (lf 12175256455500754599946) (lf 1004406082137194534) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 846767996659007526) (lf 16040911023) (lf 16040911023)) (lf 3178841)) (node (node (lf 1035927981531652258) (lf 14362001460) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443482323) (lf 1099000916973879352) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445950943288) (lf 8560136028093227171896) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3506559)) (node (node (lf 93696104730989123407855638) (lf 9150566945342316298294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 14965997648) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8560235109484052758588) (lf 2056431) (lf 2056431)) (lf 113262784528436)))) (node (node (node (node (lf 1335435) (lf 138549404860480) (lf 1335435) (lf 1335435)) (node (lf 35737953558569) (lf 131955087179888) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 120952655151192) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 945863679793578052) (lf 17249050873) (lf 17249050873))) (node (node (lf 9731956871) (lf 927853683088670736) (lf 9731956871) (lf 9731956871)) (node (lf 1663171) (lf 1004393985495842824) (lf 1663171) (lf 1663171)) (node (lf 132506789404873) (lf 7305739392490930634764) (lf 132506789404873) (lf 132506789404873)) (lf 3391803)) (node (node (lf 86441664369572614215221262) (lf 13825065000) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 112713566560397) (lf 882810541734133802) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 828755795293700138) (lf 16443662515) (lf 16443662515)) (lf 3514795)) (node (node (lf 837765199679471754) (lf 16107044928) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553951382) (lf 1004413780731969604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 8560199078488010473528) (lf 16980599027) (lf 16980599027)) (lf 119859854393372))) (node (node (node (lf 11208302727) (lf 136353133650040) (lf 11208302727) (lf 11208302727)) (node (lf 103916399583387) (lf 1117012567778066522) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 134155384815724) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 1044950569250865232) (lf 3178761) (lf 3178761))) (node (node (lf 9731956877) (lf 123151745089564) (lf 9731956877) (lf 9731956877)) (node (lf 12027664488512300269574) (lf 1044940126038065160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 945832893065330700) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 2214830097) (lf 13422297128) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 1004410480989077554) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 828760193340211250) (lf 16712114419) (lf 16712114419)) (lf 3309933)) (node (node (lf 16174669969) (lf 16644669560) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139083) (lf 1098986069003329604) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 9003002001051137835064) (lf 68727329235005) (lf 68727329235005)) (lf 548916))) (node (node (node (lf 13490069641) (lf 1135026965952036954) (lf 13490069641) (lf 13490069641)) (node (lf 33539064504349) (lf 1135024767532761174) (lf 33539064504349) (lf 33539064504349)) (node (lf 958565) (lf 6936804508817045258248) (lf 958565) (lf 958565)) (lf 3375389)) (node (node (lf 12282159239) (lf 95661001654300) (lf 12282159239) (lf 12282159239)) (node (lf 110514274869385) (lf 1004418175020449804) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 7231952430489609371686) (lf 1957999) (lf 1957999)) (lf 3539279)) (node (node (lf 160535408869380) (lf 1117010363385823272) (lf 160535408869380) (lf 160535408869380)) (node (lf 1728595) (lf 882806688410271800) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1098976173398556722) (lf 16577880247) (lf 16577880247)) (lf 3449251)) (node (node (lf 133053122240674) (lf 117661166649396) (lf 133053122240674) (lf 133053122240674)) (node (lf 15101305051) (lf 111057050468426) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054572732) (lf 9002902924058358759484) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 15033720928))) (node (node (node (lf 7453250302387237781643) (lf 13691387920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516143) (lf 9150593980134220103758) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 9002857859474782650376) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 6107389979) (lf 131954818023452) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 105014501179430) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722695761) (lf 891803991053746214) (lf 62129722695761) (lf 62129722695761)) (lf 3293529)) (node (node (lf 2751782921) (lf 16912449588) (lf 2751782921) (lf 2751782921)) (node (lf 2007251) (lf 891816085010505788) (lf 2007251) (lf 2007251)) (node (lf 113643749955257345633878072) (lf 7453367412465659838520) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 112163273441296)) (node (node (lf 135802102669491) (lf 123158724870208) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 127558314950736) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1098981670956761148) (lf 2023647) (lf 2023647)) (lf 131954482479156)))) (node (node (node (node (lf 73733) (lf 119860190535770) (lf 73733) (lf 73733)) (node (lf 66524816023605) (lf 981897981886939214) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 14966161496) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 1098986069003436100) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892706443) (lf 1117004867438575632) (lf 13892706443) (lf 13892706443)) (node (lf 178125514752004) (lf 1004403881100640264) (lf 178125514752004) (lf 178125514752004)) (node (lf 136904835899593) (lf 8560117989505461846028) (lf 136904835899593) (lf 136904835899593)) (lf 3375425)) (node (node (lf 1564833) (lf 16107044904) (lf 1564833) (lf 1564833)) (node (lf 990904631520952460) (lf 122606955659306) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315699) (lf 8560136020396645777450) (lf 16846315699) (lf 16846315699)) (lf 3228003)) (node (node (lf 8633913991695749628042) (lf 13826064462) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1549304248956297302) (lf 945863679390810175) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315739) (lf 990893079265935416) (lf 16846315739) (lf 16846315739)) (lf 138549404860444))) (node (node (node (lf 11208417415) (lf 1135020368882270286) (lf 11208417415) (lf 11208417415)) (node (lf 138001260109995) (lf 1135030264822464608) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 134148203937872) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 12214255644) (lf 10805715085) (lf 10805715085)) (node (lf 127007486189767) (lf 1098953083654496264) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 76973062357004) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 6509830161) (lf 13691846696) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 1004418177570586674) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114405) (lf 7231970451485188653106) (lf 16712114405) (lf 16712114405)) (lf 3457393)) (node (node (lf 16107552912) (lf 119861129461846) (lf 16107552912) (lf 16107552912)) (node (lf 138003407790235) (lf 1004418178912763974) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792886373586534460) (lf 7305793462074738245692) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1335360))) (node (node (node (lf 5033271307) (lf 1135039060579942512) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311925) (lf 1135026966556016730) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 8560117987306438590472) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 1515671) (lf 13690634268) (lf 1515671) (lf 1515671)) (node (lf 110514207752328) (lf 1044957718492545036) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449731119) (lf 8560118003799113007142) (lf 7449731119) (lf 7449731119)) (lf 3260753)) (node (node (lf 30239724216359) (lf 102266258800686) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512451469747699730) (lf 122607895183416) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 9003056040948131495986) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3219847)) (node (node (lf 4094074931) (lf 138551887888436) (lf 4094074931) (lf 4094074931)) (node (lf 139103053766861) (lf 1044957722653294666) (lf 139103053766861) (lf 139103053766861)) (node (lf 909407) (lf 8560199080687033729084) (lf 909407) (lf 909407)) (lf 16644595832))) (node (node (node (lf 1206980094170578948) (lf 900822189719633936) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11806208975238779568160) (lf 9298140915524447191126) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 990866690986868744) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 119859250946186) (lf 123158993305628) (lf 119859250946186) (lf 119859250946186)) (node (lf 120410282221707) (lf 122606687289382) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323209296) (lf 1044926379995037734) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3440987)) (node (node (lf 57727112241161) (lf 123157516910646) (lf 57727112241161) (lf 57727112241161)) (node (lf 2007237) (lf 1004418178241675324) (lf 2007237) (lf 2007237)) (node (lf 136905641238713) (lf 8560172056890246201400) (lf 136905641238713) (lf 136905641238713)) (lf 10939072540)) (node (node (lf 100617327796375) (lf 123158993305664) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800657) (lf 134155384815696) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445859000902036996286) (lf 1044938474891575356) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 981891933365026870))))))
set_option maxRecDepth 524288 in
private def p26075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7ba77ec0210542012c313c6270d5d3b3e1388ece9df700841504ef983e624d277bc06b06193bd61a68347112d3b7613886111da63b74779c69f1de31dac3434eef823e04c40614eed8e1e19663b186589dd7035407545978b32165c2214ee9879e26c20b8c14902e13b9e035830e926b052449a4ee589860c3c18580170b3e110a771c45b0afe129208ac11501613b8607983b29dbf136c27f4edd89b6057c0d2434187f602941a04edb80d60c4276cc59f06d20f1276bc3ed02823b3c2048ed58d4e1c5638b87149da709d410b8ecf82820a1a762c2790b4a3abe27085fe9d5b0fdc13c85a70bfd3a9e29e85d29d3f14840eb4733889a056233fc46d00620aea33ac1770c73055c319c04d0c5b19ac313c75f0c71076e215842f088a076c6d6845d08b636bc6be8db1004e3a9c64e86331d8635ac0ad81e11d3e34ec35686b103b2189c3168229046219fc3998d1b096e0634269805b00c616cc6c98dab06320222319c1db1b5a19c431986b50ce93a7e0ed8dad0ceb117475646298c4e19d40b241db83b6317400f86291b2606142228ecf1b5e055c336862d0e6612d47578db11d8a3a7c2664ed186ae0e02765c1a11d53029c0de458d8b3a17fa2c4c58d0bca1622733c6190b9d18a673381db18ba3abc6d88445085a10a47688d7d1b5e0614765830f1d5232740ab8d9d09ee10b42148e67061e0ca433586290db60d4c043c0a7010d3aa6194818502ae19ac31486db1d523672765c3151b5636742d984f702ae1344764ceb10cd93aa605584f706a53a8e0c281569ccf076c62e806b193a007402d8445030a055c336862d0c860e446ce4da78b66134a1c8c01d015601f20edceaf1b6210bc216842b084e2d8c751801100b63b2420f84230a12142c6d38d3b1da235f46d78e671b2601d40358d1b193a008c75486690c4e19d433f818d1d9608a466d81db02f207ac0b380311b0e0b5c1688391071e082a733cea31da235f46d782ab1ccd3b4614d8ecf9d5e12042304ec99d9236ba14ec28b05393b267518eaf090211142308ec9051e12d473382d71b3a361c27b8465099e3b36212872f0eba1c6a733c4b51ccd3b262408eaf08c23a8c6d884451b2601ac64e80231d92336c765867f0c4e19a47548ec703c234ea765cea31b2601d468d84b700b600442178427031606840b84ec99d4601ac64e802300ea346c25b84811d5e1184222846702f2055c33486270e36109414883751b4d3b1e011815a9d8b16cc1bd8daa9d6712d42674ea39d463aca761c1e702b50a9614582a49d8312dc2674ea39d46008c75b8c9c9d7f0a842698ebd8d623ac63a887329d473a8c01b8eb119b53aee0538eb989e606f205dc0bb01053ade05e80829d6311140bc81569d4700a401c8d871d4635f46d786690c4e1c6c33f8675006e336c232828d1d5e36c4222842f085605e40b381eb1d62346c25b84250a1634ec0ed8229031a01740318c9d1b2602f475ac317010d3a8e33886330d6a0a347514eb1885210bc01c8d8708ca00dc66d86690c4e19d4014817902ca06840cd4eaf9d5e3ac422f8d7d004e11140ab8179030a336c62e80371d653a86750867e9d6710bc216801a9d63117c6be8027051611141508daf00b6004422f8d7d004e111421784270d5a1ad431386330cfe19c40ab817919b605c40d381a11cee346a757c6710c661ad422f8ead9afa009c1458ea28c5f18bc3a585309d5311746d68445085e10b4215842716c62d940ab815b030a05e40f38c5d19b607640eb8d6b006e07fc0b882330036027407181349d4f008c6d88445085e10ac145829b08c23aa4753815b1a76079c0ec8d6b045208c468d805d096e3aae0c6867f0c4e1ab41524ea98516111433886330d6a0a92753c44508b636c40f0815a9d4b157406d82089d47111415246c58d8a3a863ae86ac9d3f13dc6ce4e679b5e11746d68445084e016c1478d9d09ee3a7c2678e6705e13a7e00c801106520cac1678d869d3b038c06e81349d37147c2d381d89d33157406d83968c97024426984cf0c0a0d2c2dd80b30ec21d8c3254e97822e1bf43b186629d2b15e42be85fe9d2701a40414e8b87ea105226ac2971d1507e623a81f9007e05ca268c4d508321342748c0e51d1f037c09a4e8d896a134a745c4c700ea0c3a744c41d09193a1e0028e869cff01a40d3819a8bb339fc33a434189e20d022ebc5d70bc617626a3c14d1a8d39b600380031cd93a1e28581ce8cf70fec1a046358c6a19ea360c70b0d811b36366867e9d0b178427f87691d071dac39e4e818eba1b1235cc6270d7139fe3ae87249cfb1d7433f4e7b8d761b1a73cc0031cef12dc0c54e7581aa04d2375c62f0dd539ce00380011ce3119415c47278c521c9a737c48f083e14aa35dc6290d7539b625a82f09cd70bc434086829cd3134c733c6c50d9b1d7439746818c661b3233bc6770ebe1a02732c75d0ce9398e003800506bd398605a8e5f8e2619363a0864c9cbb036400d4e5b81ae006a4f5c0d1003524d6021817292670fdc17b8340850b09c41424215842a087c108821d1269085610a89eb042624f210ac215044224ca6a3c51703ad34c672d8d471a61395e72b81e303ba35026a3c1e503ba351a72dc1e31cb534c66988e5b83ce077c69e4d319a6207846b94e59942a0d344434e579a6e077c6b4429f85160a7a72ac1410505) (q (ReplayFast.packedGroup 6 0x320a7bec13b1ef93e5617b83409f270ac416f4f91828e3e3e1f084129f1b0af41a18f8b8bea0e627c4c61305093e1e0a38e8a9f0b0a9c1934f838c9e1a9a7c0c61505093dfe2a085ce9efb3c6477681089ef718541428ed505753de632680b29eef116c2544f7580d602223a2c6a90e893dce0a384129ee3051c2084f599dc201627a5c4d909fd3d0e38a87429e7f137c0d24f3588ea3cea328c65109fd3cce37586b29e3716441d84f0789e6070a77ec12b01d53bee391870e9dcb051474546618d0a1982770c033006a04d2730c34d1cc23c6276bc1170e3d194632887449da713941a14ec389ca141275fc2bd07313abe04880b29d4f14840ec4e7f85163afa737c4491cdd39c613d8f349cd7052479f4e5585163bf233ac01f0ce9369e0a48f428edf113c6d3476d84e23b5a208c3f508211dae1fb8f588547008415147698b323aba3b1c0631cd51d860a48f4a8ebf09dc799475d84e23c6a3abc28b1df51d4625e8f068e970fbc7704741851a39c239fc4571d851c5e30a8ed28e170a5c77247018c2e3a9a204c14b1cfd0a1e1388286834709dc0d142f5851e0bd215dc3ed08110ad614682b484eb0a3415d41f184ea07c20d2c27703490bc614782f08d5709c472a428384e20a0a140c271050109fe138827e86bf0a441af42b7851a0ada15cc28d05710d76148835c86c70a441b143b387de0eca198c3f306610ebe1f783ae8cab1aac32a46a98d561aa2328c6ab0ca1045e38b81168cbb1c5c32e46d58e2e1b5234ec7170e01193e38b864e8ce71a7433946478d3a191a31fc69d0c7d003e385800e8e131c2c38446f78e161bda370c70b0dc1191638586448e771d0439f46d38e821b4a065c75701951a363ab868c8c631d8c31847238ec61d8237ec7630df91a5e3b186968d171d8c345471d8ed61c72329c76b0ca51bee3b586fa8da31dac36846958ed61a52347c76b0d1d1c8639d874a8e0f1cec38346f58e761bd2382c7510e091b763a886dc8d931d4436446438ea2190a378c75f0de11b6e3af86da8ccb1d7433246258eba1892372c75d0dc917863b685e08e3f1dbc2f0471d8ed21782212c72108491c6e38f84248ccf1c7421246658e361092330c7230849045e33281168cab199c08b46538cc2045a065c655019518c632980ca801f18c4007462b8c56003a312c625001d09ce2278ec2845f09cc11743b187de0ec219ac3f306690cce1f9833285df0a3c17742f3851e0bca176c28f05d90d861488360880f0fb42034f6782963d9a7afc1411ebd3d5613c8f54882b0fd420a4f3d8bde3cf279dc1491e753c8e1fc8f229e83052c7a04ef988fe3be278cc13f1e313b3e30a8ece9e4312f47904ef7852e3bda1b5c52106d53b6e14b8eda9edf114c7634e9b829a3a6a773c2971dcd19fe146867e9db30fdc76c41b584fa06d21a2c3fb0689065e0a581968337052c0cd419982960662157c293055d0f061fb83c086270a5c189430d852e0c32185c29706150cfe1fd833e867b0fec19e434387f60d0a103c27b040d082e13d820a841b09ec106424d84f20932123c279048d091613c824482e705240b9416f829205ba0cec14b0339074e0a681d283af05340eb4f6d85320daa0b6c14902d90b4614a82d087370fe41cd439987f20e621cbc3f9072d081613d8204841309ec10441d5829a07520ecc14d03b1067e0a5819e85a70a5416942cf852a0b3a165c29505950b3614a82cc861f0a5c1874311852e0c421c9c3f907250e561fc83949267139449943c987ee0f221e2c3f707890f0e1fb83c2878f0fdc1e3440f87ea103a206c3f50819104e1fa84129ecb0a547b24f61844a3d82798c14b1e613a661fc8e989d3f053474f4ea584f63a920fcc14903f1198e33181169ed7116c2528f698866150a33ec7570cf91a463ab86908e9b14bc15286b50e993d9e0d4806d03353d96021847f05a53d8e050809d00353d8613d855301a608227afc3ed0c2a101a208c3e308213d767a885049eb704e412980f1020d3d6607d809502693d5e09d8719020e197e355865e9eab1674123440b87da102a7a9c47509513d4627184e108853d3e13d80d304091c4638887558eae1d527a6c47509493d2e0d381989e9306bc28081ba9e8f17942f685ce931326244694f4587f2156416183989e870fe449a8f3b0ab20e627a0c297098e110a4c4c99904a62622124c27904911a1634e86849e7f3ce479d4f3d8bce175279dc03702e53ce623e84790bfd3abe30c8eae8c7b1c2c31e4f37828603aa79ac0d304153a0e0a4847502dd1a1e27f8e830d0d3cce04781a4849709e41254f31898e01d40ce4f2f80ba0622796c4ef09d6110a1d1c38307453cae02e818c882b188420a42a388960a8a794c4b700ba3c540c68f279cfa1902792c5ed0bc6162a791c0d5072d39ae14784bd1cd63c82150c02505413c86031818c9d57114425b828b00ba009475546b58e161ad278fc119024603aa78ec5030a0217fa49ac47f12693c6e30482829e330fb4308834d08113c5e14582a188a20a8278ac05d07213c4e22785b509a53c4622984b700ba3b1c0c58f0f9cfa19a2786c5970c2e17fa785c29507f60fe41694f098af616042ff4f0780c6062a344c75d0d113c160a18f038136030a780c18102ee335a70fc45708a6387a77fceff1c2611547254eff889e114470a41ef84ea) (ReplayFast.packedGroup 6 0x169c07e824a8b7b18242c885bca17712d47cec45120f923de0218f9c91df23dc47750b98c3a162a2c6c6190b193e6e7fb848c823304647cd4f738c3e3dca85bc475212142d60d381709d93017c76446978bc21a5c117505580be12d482a50b388e60b3a858c439033942be30e8583215b17d4282400b86be002c13a50ab9d9a4262826c45703ce41340ad50a98ace0e7a853c59b078142962188170a147131c18850a1888e41d484fcfc902ad427602f807ca13712d484cc4f7099d425e11881d8a12b017c25a82f0a127119401682b8a12307cc0b9501188ce4042847c465091d42360f981d6a11701cc03a824aa1130b2c169803905cd421e013815a9cd3017c25a8e6905e12ade028827b02f205dc11380e70afe2ada842cf3305493f7609c8fdca10703242878360a10309544b4507f8d521d6a39ac7210e690ed618c83b4a0fb0a9475e84cea0f73ccc1af4a9d80a205d40bb8a9ca0f315a42975077896e1dba764c3a505e524960aa85fd9d92133a028c5fd0bd60144492507588ca39ee27b848c9ce701fc1e88e8c8ebf018c25e832b05e11a1e02e86690ce219b473e86451d62062c03e8391099e134c26d86050d0e1d7a736c32b1cda39ec7394fb9888e119427b848d1f72133a831cebb0d06191481d4edd81263b725c9c05d00be2c5c8318b92a0e707940ac50718d5a0a92330c4bd0cc23c82837c63f009d41b673e818ca0d709f40dc5069805a013a833c4390a853f4e0138fd302b1419602e807ca0c709e413e819f898e01d40cf505b803e07843994051a0b60142830c4bd05e1417e13a835f20bb1bac35f462d8c5a055a007c00f0ce1416e13d827d1d0541662508582a0af004404250558cd219c43368e810c8a3ac4178807d0696133a829c459209541467ec8106a09f0604027504d8ce2191403f504b804e41267e9815aa08f119415a43b5876a3b6a822c03905a1410e03184bd05e5249613e8924a0830b6c157503f9d62134a266ceb109992c1613c827d1609273612989cca07b09e4132503b80ba01fa75dc22b161f12dc79548e78c8619b246dc8dd11b609544734b0580d2065a580c465005a09d257ec027053d2b9628780c906bd0146028903915c92bb62978a958e4219ba028c27915da09ec028896493a716ac134405193a6039c02849258a0a06ea028c27b13a624942b0903b04f22a5400f81d315ca0144582857f161e2bde22b850b15d314bc3a7867302b5014600f89250ac240ec13e844d030a1ccc338866b0c7a1c9c0288ebb0925274e49285eb0bf2161c574903b0bd6047c81e821715fa2bdc74589d307fe0df4580503da07617ac08f903d125a0df4209503d924a40ec29e837d116224c41e98b00924b40ec13d8975044e2ba410c821b124940ee81c8ae504f22bb613d81dd03c2077c5748b0f15da089c29e8268a07309e413d81d2a06f09ec13e816d806e05b2448c25f0eb9223e4488889911228841a5888e91130d341a38888912322445118349147540d60139033853a3ed67da81569f97147c7e550318c423dca817c5e50731400e240900305c540b609183c8a057007c0c0845703ca40a6027862d02b1189e0158021009e189c14f502781fa169c1e250258c2e14f42c34efb8c0e3bea811c095012e006a810c05300350f960a2861b07c93e0e7c182868b2703c42c9822ea03f156c106501d8c0e0f3415d4fe38c3e3a2a7ebc13f06923f5a0f8c54b019e07c2729c0690296006a520ca41068e289247bc34711ed36f66de8db90ad6394a6dec5670ada36f27a5ca89138e0f3c46a4a89879a0f4c4664a79890e3d2a456c365072522ae05184e51fc5228e4518a89115a0d2453c48a391460d341a58a76914722ac1a388a2a03713c40528342878f033c1e3501983a634c280bc6970d413fe67fc82a49f0305047c04893947a224c1a48a24895b227c531834d14cd12ae25584270959045609b864f0cba045280ace5f0161404e1b28396a02300ac0b3469b8d36041a369c6d30e25403e0e3822ea01b036c1cc500b81aa0e6277dc4071df616ea804c3650bda0f12803c299052e0f0a1e3c54b03dd0bfe17f80fb078d401617b90008cab195436b5003808e02ca800c5e30bce3ffe1e38ffd824a19ea34dc65d0d353fee09283c69ff3123c7fbc7270d5d3fd6770801a9fe73bec2034ff1828e10527f7c0f3020d3fb6310840c9fd70a9c18f4fe98d3a03cc2c88117070e0ec27f3c93505c93f960a3840e9fc70b041a14fe18c3217527efcc8102f2310a1f2c3e508253f761428fdb82123f6632e86a69faf02440584fd587ce0c9a7e9cfb505493f462f285ed0ba93f3e26986470e713f362aa85fe9f97146c2ff41a389be068a7e4c7270cd53f1e2d2824a9f8b186c2084f9f84c23e7a7d8c25b1f613f0e2fa81b49f830f4c7dfc60705753b7e389873b0c9a1c34778808f09b63b7c3af817f016539d61fc8e749f7b18242dec2850b7a1c8e39186a09f770a9c1734f7b82823dea7dcc7270e613ede30d83e51ee53ed633986b69f67169c1e440ef81de041a7d8c0f107a63d5a7d7c34d1ef51d9e06982088cbf197c3b34fad8a72173a7d5c2a705bd3ea615383209f4f11d47d2c03702e1045608a81089ee318847b84fa389ce14127d0c47502e13e7e30482849f3b11fc1684f9b824a030a7ccc0f307a216441d94f97830a))) (q (q (ReplayFast.packedGroup 6 0xa3c54785f70bd2160c1fa83f907d60fdc1fd8aa7003a07245788f6517220b8c5128a3d146e28bc197832d080610041d483a707160e2476b41c9974e2ee42b3844907f20fdc233817f0056123c39287291cca1894390901107020a641b58e73166e141c0e4852e8e6717dc32585e90b062f7c170844b004a0a9435686b70d7219cc76489050ad2159c5b2908702f21ccc0f090d51681421e170905f17b2039c559909318670cac5f749059866241282fc3f907f62bfc7b28bc29d930b84764846708ca29da764c2e11846009422582a50d6e18fc2fb85e90b0624142b68b6f070239cc2198ec901ce2b04768c18520d13b261fc83fb21122f42619c44b083e119c2328a77004a0fe41fd82a50d661c8429585b3185f2c347b28bcc94ef0fe41fd8b111eca2f42482c02508960a2c03c83f7185e2f9c15286ad1d0230cc33282eb063e2972175c3f507f60bac53b83cf120939ce1fc83f71ed930ce1fc83f70846141c7648f6d182930be012844b054a1acc390838108960fe41fb829906d63db4283852b0a5e16cc0f08b4897bf192c17083f907ee30ac2248bdf185e2eac6198c0705320dac5a18c190a16159c0f0874c9867192c1708c2b17be3b44617c2e1185611242f485f706ea301c2c18c190ace2ebc1fc83fb18160e0c5e28f65059a2c0c55a802b02fe123c3958c278c7a013a605c3f9145e0a9c52a4bdf975e00040028025003a2eac55a8375059a301c60c8bc50a120e0c82f4baf87f20fec2338465170b2c0c7b28bc496f711347634a8d874a420a365c51703b1192e1bb837f00f217a41fa83f90bee0fdc1928b7b0c962e9c5d18b9717560e9425a8a4f14b23b241ce86cb14ba1bac2c582252106351c59b464b85c22e145ee8c0700be0a2c15086ad1d0212d417983ab212a1ac475886b70c8e00942238525151a40d484e807f049e061409b864a970b0a2c15086b11d621adc32386ad1d020094170844707f20fec5c28bd517b240d40bc8af51eca26bc1c18bba970b017c25a82f300be39ca5bdc079064a0b842f483f507f217dc1fb8be31852307c6078bb3074a112c0128a4f14b20a941ce86ad14ba1b942c582252106351c5a44a8d8046113435686b71d021b943238673210e055c0c18179030a2dec02f807f170a2e0c5bf83a515192dee5bd81df175d2a362929083151a2ebe57a8b5d167607cc6a34a8da106017c177807f05e601f4211813701220d8406280c7151a2e160818b45956a039c5b34a8d87d62a340f4868b0cc52c9e22c908695730c6477b42b9806211b415c4897854e225a542c6c9212929c620387118e2215d2170cab917be30bc25a8a85175e0b846138a7118160e940018b27186614241b0800d000a0bcc3628f16800712d437486eb0d921acc17980031e2d2c9e5428baf05c2309c5388c0b15722f7c1d28c2f08a212d40138f170d5a1ac474086e51d620bcc8418063168a2c9c28b81d904622e142dc84d294e30fe41fb829906d62d141708c27185e2a145d7845106ee3db461985070b660a74359872103c214c2170c2e106e2302a170cab917be435c3568c2f150a2ebc22884b5051e0b841be8c330a1219942318a70a1b300e478550d7985e2a145d78c1b88a20a72543c6ad05392a161ba8c0b06fe30cc6178ab917be0b842f885e907ea17dc1fb8c1b0b060dec61385cf074a16cc543839d15090b361fc83fb059918be31786b293c7279446f83cf13c543568638380859b00e416b82cc95bf0a9c5194ab987f20fdc1fd8bf7164e2ae4605837506e20ddc5d78f6d184e30cc21c8455062601ac56f8025054a1ac47589077185d434e21c8f6c95730b841fb83fb15722b7c77b806b062e0c4c2188a7187f20fec60d908914e143161be85d095732ae45c28c2f0be217a4862837d184e17542dc810311a943165c28c2f0be217a461985d103ce16d44bb4ab9985e114c5fb8b27096e2ae432086471cfa1ce458784d30452274a5fbc3f707f62f2603a84c706252ae60118c2f20ca434c5d78bc9157202ac5fb4bc985c2306c1c18bc905ae4312869c291096e114c1508eab0d6208a475889d309a543465208a3ca19f0cbc1968ed6a19b004404150cb8462099a863c3f907ee4302862c3f907ee0fec16582cd086200441894a8184620992313c1770c4d29c61c18bc894a704bc090805701d5068e04981a2914f0fe41fd8a81219629c48638349114d29161d086f18de21aba445c3f507f60fe44458a2b06922872170d0c505c122661fc889907f20fec52983491489294e1fa83f914a10b8617083f507f229441708a5307f20fec5fb83471489294e1fc8a52a18f0fe409981210186015c5164f438c220d3478c8f4309fd0b8609983f902420fec5fb82e11502432c5388349145a431c45350cb82660fe409083fb068e0d3450e90c711412a0609983f507f204841fd8a6f15020d2c51588a5218f015c06142e197ee0fd41fc83fb05c229bc540834b1456229402b8fba85c32fdc1fc83fb218e309c18d8319185e2ebc5ef8451219a0d1c1a68a1d1142015c86582e0a19b0fe41fd8a7106920cac51688a71792015c865cf6515722c24864c02b1ca9431e1ff8c1aa18b17ec2f48504a187050430a8591079a097c44887238e4616ea562c5090a162b5c56290c185320daa567cacf1eca2b0a2dfc6070b7d42fe02b81c2a17b) (ReplayFast.packedGroup 6 0xdfc19650638902119c232800508c630ba82dc3f907f6416a81dc1e5000b1194233800520bd2ebe0c2815893df2a540ac441f95e600dc848400588ce11942fb84810bd200142c18a770ace107c196837b13de2eba20fc567082e107c3a644038a7a09ba002c37f065a00142328467082e3f4c0c280e720510016233846520c6413476584810306040c5678417083e3f4c1968b2908060dfc53b903b0e8e1d3c372867302b200141b083a506f62eba831c46708ca3b2c82f856d082e107c1bb837514ee0cb43a6c0270e99416e59c8f6515cd41361fc83fb15f63d945df503b882e107c83c502987f20fec5548f65152d30be2928103159e17a42fb81e51d9640a457981f3185d40a61fc83fb05963c2c00880391f760222765c3f907f62d6c7b28aea9d93061482d4acf87f20fec5674ea38a5639862d5826e985f160c1134bfb80d2066a5f1c12f0bee351c073820a970700ac8144b7b87ee0fec0358312967b069c0dc4b2987ee0fec18b8ef6963f159c8684adf896a1992556c13f1cc12a0e61b8c2b0b722e3251bc3a516b9288e5f183a5181d07262d9852a8207072414b82e107f20fdc22680231446040c5418a37181e0dac1ba8b4917660ddc1528c370d6e07843398b7a95070fe41fd846708ca30ba51bc02315062af451b8185186619c431e804d01562fea541c3f707f6113456f8a83095e0c2c01183f5155a055c338866b0c8a1ad43939065054a12340538bb309e62fec153888e955b060c5564adf8046113433481571866060c55e8aad81ce2db2541c2911cfa1994795850f0a1208a45a486cb186d271e01586748207288c0e4810307ee0fec1858431061a004417085fb0bd2141425b8023089a0fd41fb89c70ce219b435a8eb1054a42642698b9d0b560fa454149c7896e008c22681571866060c0bc89c700ba1cbc73e818b034205c454b80e715d5271e84c8aad01ce2d7a081ca23096e072401182e1089a040c4e3903b0c82191c73e8739161e426426982290b5609a45be49c78392271c5114a83896e01740118bf315be1cbc39b8e7d0c8a2a0a56fd07706fe2ffa541c18b1d9641924e3c103096e008c170844d138e2a0c555c3e704dd2a0e25b844d155642642698a8317e52aae3978e7d161e2a261148264938f17c42f483f507ee2a242ea8b831506272c1e789c695130c545be8b7521323af41524a8387ea0fdc1e88a891385040e5fb85f10252093c125805d00460b842fd85e90a0a040c468904d20c613dc5ff86cb1679040e25b844d02062a0c84c8f1317e60df45ff4a838e5e1ce473e8673161e095c7b74a2383922fdc0118b2905c22b7c5928aab089a17ec2f48505163e13dc54184d10e7219cc0ab8c330306288a541c3f507ee0f441e98a8295bf0b842268bf715be0c5458d903503060614511ca2316292b7e5fb83f507ee0fec18583e9095e0dec2d58e7f16352aae011844d17ee0fdc1fd8aab0ce219b43228eb100fe016c18984af15bd2aae011844d02ae060c5558b1495bf2fdc84c8b1e9557008c6198a2381ce2a62242c1e716f5120e19582b8839307245118aab06f617dc2f4858315be12d401182e1088e0dc41fc83fb090a055c619848302f22abc5608a9715663d942b38aa905c60e0c5174485851e19a433886b5054a2e8c5dc832d0a121992241c2e115be111c011815702f2060c25a828f00f217ec2f485051d460c847648509210e12142418a66a10f111c33290ab0d5a0a945ce4ec986e2039c5b04ea3888e2ffc53b909b15db0cac3978e8121292aae1be81c89447008c56f837d05c20dc45768aab186619c435a837b14452bb61b88bd505c2111c0738be70a120b845ae81830ad20794576815697a7119c015817f02c92b7e01182e117a62af456f86b70ce630ce2268ea297bf11340ab4adf95be0b825e9c2e101ce2db42f485f70b16307c2b68bfb0bf617a41fa83fb0a0a228c02b90d095bf0dec5d98a8f88960a9251bc3f907f600b40158c2e944b07944ba4a2397aa2e5c5558291054523f60a08615050e3b547af4655854e288a325c3f711f907263258bdf039219542f485f70b0627be1fa89ef11f20a9c480ca63079e24024f7c3f714ba0a9c47c48fd94ba0a9c51b465597be192c0e4865506ea0b844f7856718060e945128a8f07ee17c42f488fd07a6173c52f4a8f874a01e4099812107ee0fec1538a1f18662f0c1668ab317de030c055888c944b0fd41fb8a2493df0fd41fb8c23182a0e944f78a2595be29624f7c3f907ee0e7451482a7149d241648285690ace2d92482cc230ada2dba32ac2e117ce241432a856717b124162f485f70b05195632a8bd891f30fd41fb8733946e199e51e83cf11f119561fa8bd307fe28f41538a6288070fe41fd846708ca2bd47b28bba88031954198400b8846107400543a988960614247432d87f20fec233846505d72bc47b28b9083932f7c32582e10bd217dc2c18733172e2ee45d3856703920cb457882eb15e204bc1fc85f707ee214c1c0836b166e083407389ef03da2d62175c4670ace112414783a5174639cc17585070cce1c9c1d3c179091d0cb65dc8ba70ace112414783f907ee0fec7b28b9108ca0cb41d28ba305320dac7398b3705d6141c332874703c214ba196c12f07f217dc1fb885307020dac739843301ce082479d41c985c22ee45d3856700be)) (q (ReplayFast.packedGroup 6 0xe419f510187a609847af50ff87c2103287ec123041943ee1e5831ca1f3036c10546298c5219a2266c4cd0cd939e639787391cfa19cc73c81568ebb04e4130875c91cf1bf4350410f868e2472086c02320ca239c0ab410b8216043c08650f787a6201c776810ca1eb00fc0b950f380ce020a753cea7041943c61ef85ce97a7010c0b845d988ce2f4c2ec848ca1df0a0c83f857484db03f413650ed8466076275ec6030a5215c2734c5291cd119de75e8f1682cb19dc0b250eb80ce0222874c6a30d2207c2873c3e701153d7e7af8ed50d5539462b48e50a1cb1c4420550e38a9215d2859c2d9007242ca870d0e11317097c128898aa1c3260c12cc25913350956488892304aa243a84dc039059d3e6e7cd82a4a0f300440cd4ff988963fe2492c4531249198614786609cff114473f5037889241e20e4c44f039139ee2238e7a9cd740dc7355071827641c2084c3cf02112ebe2268baea023008c0ab458d84f216327e0c02505493a362288e8c9f5f111c84d4f7f87ce3dfa7cfc13f1f5d30ce00f8c32961305fc808459384b6164a40bc3e1081d204609c8f9e900f04ec7e042a185160a82355c6150d551e3e04d8ed28017002c584478b8f1e1e2c40882530f3d1e2e12a82610f151e3e403881704b61e3a86fc44b0ead437618b8f749297252c1a4894e9cef017473b50db88aa0a92806c55d2019436623784710bfd42d623a90b4a083117482050d788ba0aba369c2bb0da60cca868ca33111a0d2450f50ab8bea17bc2918f50a13b12fc189509988ee0b3a849c03d02690cd604984df06691a1e25b8686a113313c61e8f1119052da6028817902ea2da2843c129024e41ee7e581d8a0eb0fec04d8134a0e30f3c20346e98e0a1ba2831c1c703d1413627484428edb18543b6501d81220d2c26c83329da301a40ce4c2f8bce17bc2e74c0b8c2e160a3b5c1430ed64082084c0f302112fae09d810697c704fc1a4901c821304ec0844bbd8e321aa47674b2b8656292a520cbe717ee2caa516c3f507ee28cc47983d314710dae1bf836a92af0a9c514436b85460a34002848112ae112c0818377145a0dac56d8c1f18062d04013850f148219948384a41895e12d45bd8bd886d728b424083770546255c15882dd05460dac0738a4096cf0e0c28780c920f529062258027054a1ab435b86e50c7e3b445578a9b145f0e0c5724a2d8902040c4ab800b1a8e07cc5168a2f08960014563802703064222517c2a30562255c240800b1a8e07cc1bb836b145a112c0029063145e2d845b68b5d004e0e0c25a82a50d5a1ae4740827500120bcc1d2837d16cd28be4ab800b1a8e07cc516856d0896001401381831ff128b62258b65004e060c819436b8bee12042f4858b089628b460f8b65004e060c5f7836b1e2d28b62fd85e907ea0fe41fd84810a0a28b42b68a2f147a29041c18bea945b17ec2f484810a0a0fe45b08b6d16be0e0c27b8a2c95eb0d1c4cf45dd876217743294957974e0a8c158848106ee2e8c1c1837d17562bd44ab82e295eb0fd41fc8a2b07fe2e724abcba70bd20fe42fb848101ce162c5ac856d0306255a561c5170a8523e633284af16f50dae357872720e9002e57f82a30902302c0058af107f20fec0818ac306ea2ca457d8af507060dac50e400b98160a8c00285e90bee1204225802700162bec1b883771606160c5de88f880170a341c182a50d5a1ae4372800b04ea199401685090a1e2a5c5888be315cd302e15182b109020b7415185e90bee12046178c0b160530be8438af5185e0a8a605c3790b062ef41b6904d1815421e15182b10902418c0818ac2a0c72ca416e504d87062bea617c3f507f62be419583ff054e29225decb110ace2bfa20fc1a704950dae1958af88547107c8148185089a0fe41fb82a3209a0a641b5837706ea416c53b82eb03c23f4a151c48102062b3c20f9029003e11340028291054629dc2848bbd15e6421c3328669175e3b24831905b086630ba843c4af16f6421c5dd4bbd87f20fec7b282a314ee1424148848102062b3c2268005161a2ef4332872521252ef625784b516f62bd2151c29105460dfc17542a3883e40a40c2844d000a0fe41fd82a30d5e1c9c8498f65179a39ec5de5093883e40a40c2844d000a2c3473d8af885d70fe41fd82ea884307cc113441f883e2ef484985fb0bd212042828421123d424e20f84f71799107e1fd83f91eca2be41668af1083e10c42408103159e2c345bd802709ee42ec57a5087897a102458e506383c2079482d908d1d9510860c18420883f418c82d841f1d964364002844d0306421c0f28a7706fe2e44013905f211315b47fc5087a0c6416c20f8ecb03061134863904d052243640029087163a42245c89093159e2ca45dd84bd06fe29dc28486650cd20552849c48102054226831905b083e3b2c547c183089a009c0ac86710d6a009c5475087a0c6416c20f8ecb0306113486c8af3006e05242408103159e01a400d82931fa62e42831d0d915e600dc09785f7038a039c81dc20902e50cb605e8058800b119c232800520520cb482d90630843039c765432d88c6119c23280052052105c20f8ecb2076060c196441fa1b2107a002c18508ce1194210905b000a105c0f0832d94ee0dfc81a832ca0c70774002442188ca119c20b801f20c629dc210867102ad108621086b50546) (ReplayFast.packedGroup 6 0xfb41538a331fda28d2570c5511e452afe8648bb706ea304c61a8bcf055a0a9c18b8ae1169a43245db837507e60fc41f68351069e029c05584f309ee2afc61884a7230211c48cd8f2314392d3636c86e516992f3e8648bb7186a0fcc1f68bcf055e117461884f72107285c5078a150c423b0a5e7d0c9176e0dd461a8bcf0dce420a5e7d0c9176e0fcc1f883ed0d761b6c1a784f71862410416a8abf179e00b415b508398262d361f783f106ba420c28381d9169943261f883ed15fa1acc37a83a1184103d622c90c880c339f4030818d01ea18920e7c50f039d477e0298f36a3bb12d417951db8c220aea896c887142a0d24507419fa25a067c33d51d984f6154c2ff50a380ea428a8e9c04323a5475e0a2840ea3ab126c24a8442a3a711fc1674f0f9e1e056a8e8c9ab12d614a44d451cf8ab20e628e6c431085212a28e5cfcb03a92ba622b8ae88a33147428c85fea39315542ff851d0735471e23a817286ab0d548e2c6dd0d61470e28985110bfd47062ce824c9e7f12842824b6581263cfa5b1cb6516c604d2350c6590d4209fa8dfc54f0a9a110a27ec4d9069613f2059c13d016546f61128e70a37715442c151b98c2e14f425090590a0946de15e8ebf1f0704ac1a140b39f0602ca8dac499093e165a8d9c6170b9d46c615e901aa35f005c18845358a6a302a69dcd3b03c236c28d6c551073146ae30f840ca353263411189a8a34f11ec2ff44138c3e104a8d2c14903693f0e7e1820ca34704f414251a19f0602c28cfc6b515f946764b5898d04be26aa8cdc059006600e41a1508185a200f433d496792ce42044bb5199807201628cbc5ef0bc614128cac497093a165a753c0db201a3a645e98ea6a32714f46055191893612542cb518f86d60b820a9c1451fc5003e0078152a30f0a548c34a0d8c22181c50646038c1a180a88ec555223944462aa91108823051420850db8042436a5d7c01f175d463622990108aef15542bb50f98aba43e25e9c47f17a5400e27b90029fd30fbc7f4440187e610024f6c4f109ca06ea4f4c13920fd086e4f6821b044627a28c5cdad02f2336a4f6c9ed042e27ea8c4c18302ea34128c3c477088546166d0817919b1460e306840699c705e467149019202297266eccdd02f236ca8c0c46f08ba129a7bac3191ee945fe4d689b3068e26d233ec67d0d4514862908e98a13300e484c517d81c204d254ac1550a672a54299517b806e45d28bcc073077a03fa48fc4591fa5043e087891ea2ef33cc0bc8e10988f311c0c281771a1111e623c816ea0c333a40bb8c6e95eb269c57a89a498c326343b689a4989731840c0817518953186630817719c13c9e64381791889043e087891699bf3c547938e769913050c06149f593ea285a031c06320c1311e62381791911317e111821b12f531263598afc987f337c61f818302ea312261fcc3f18bd337e0c0818502ee337a8bac47902e130fe0bc8c3e8c6705dc31951738a1614c28b8c5090a6145be8b78c7302f231028b7c177030a33b2178c6c505e145b622689c6a2d731740bb8cda928725244a2839d128545a68b48c438302310a8b4ccd902ee316a7efd1691fbd310e0ba8c42a2d306140bb8cfe8c6700ac0acc01f0c6605628b3c9eb01d53f3e25b805d1f9e01f270fc4511c3d33de016802b19ed459627b8a16930b26344628253130941fe307907f050d458e2a390eea2c3005c04449f981e60f3c5f5474593ee1d144fc4f898c260a1a76ac459206927d61a38a0e8e8b0d1c4fa440b828218542058ed51f0113ee30984fb0e8a3e228afc11b0256030a8aec29505260b7a8adc1450bce3a2a889c577222545661ee85cea2af0d244fa507fa0fe15ca0b3c03102cd180e3078602a2ab36842b38da4a2a7367471f85691c7545460a0840aa1cb18342a3839d21c9453609c914c8c5b18b4027514f8c1e04128a6c25d21dd44662fa911920993eb61608044941717bc2f38fac8c07180c505514b8c1e0a0a8a4c1df1aad35066a081e11bd5451e23b82d2a28b026c19f47118e22101a877c60f21dd277e04b80448c73007c31c49d993be276c1e689d8a287025c06b8044904f184c082481d904e20941ce881ca2830f4452c513f8a8230ba082c13904ba44947ec81049fb704e412e8fdb2249205640a879104ba1faa4a5c06700ca04d2435c94b10d544f611981d2a27700f416751398982066a89bc1c7078d44d60388134a2670e74880513185320a4c1c0512f80220222290c0db0a420832896c4c103311c462a38710a2571f143e18442a253057c0f850598bce17d482c512788de129a892c13904ba0a0a891d123117a094c4b3512384ba094446051218a72447a103c209040e035c0b8511f8bde179c1f385cea23b0d9c1cb46fd8bde179c2e845e18dfa178234dc46f0949096e2c9825b01e21a6a88dc01f0c6630ca88cc2bd22214136276904ca227444c22151178032022288ac263118503661cb839301b20b3a889c299052a0e4a290c14d0532148422147df8fba1f7c22147d98fae1f6422145db81a6089479b457786ce3c8a2b9c5770bb615ca888c3670725443e0a2841491230874448510d80da066a32fc59101e616ec32f810683df1a440f7510b84c2233a884c60d08153fce06d820c92970ff44a545bf9fe616fa883c0e705cd44162f385f50b053d5e7ab82baa207)))) (q (q (ReplayFast.packedGroup 6 0x13ea2efc113072e046c40b439982261794745811b072a10341f783e1073213ee15e8a1287330fcc1f78a4686cf46bc221411387de0fc437c839902260ed453f41138df20fc41f78399140a0bb41b185df0226186c3108a7d120e09841b385b309f50d9e1cc86f906ce186c30f8621010e1bcc1768705094a3092382c3f107de0f84527461b87de0fc487f8a4e876b186c208439986ce021c37c86f30732051440b83b487330e6420784151fc60db425282dc87330fcc1f7811b023a0e642f285f521fe1caa379c7051d16179c1f983ef0de61ca47a282c302561cae1a18a468e5310cc7b6470587e60fbc1f8811b023a3d1453682bf09da0d0a379c433102e046c7a28f6c86cf1be404387290e0a0f84206840f0bca179c08d829907e60fbc1f88a29143e207c1b383990cf60b1c3794729823a103c384c3e10e0b0fbc50946f987de0fb451983ed07de212c1f98a7507e229ec14c808704e6446437bc343025629648e78ebf0bea155419e86f385f2110a378c33d067e17bc7fd43c387820f0c2f78ffc8dc741547b745a381fa3eca2cfc59f0b46110a36fc4e50cf51b6604d83428d0b0fc41f68a2a899717d419b839a890b11c42aa8442873f069c5e942ed86c60bb436f84f707e60fc41f68685090a0dec26586e91802159c1a786d9073d12161f883ed174a2e842b38485073d1a161b182ed09ee0fcc1f6868506c60bb436f8ba50dc60d8c60d82ec8dc70db460b46df88922f9236ec0a300351b6636e86f28997305c6028705090b2d345e743b587e60fbc15e8365148d0bb61768c1c86a30b5c15742ed86c60fc41f68567073e0bb437786e5179e0dd460642ed97620d8c22486f084e70fcc1f783f107da29ec15e8a74810f021c1b183b5090a11141a8827306f613dc17684cb21ba2f6a176c3f307da0bb41a786c78db61b1a265c4f707e60fb42d9834f0db61b84398872b099610740c28e7a890b0ed41b1808704e613dc1f983ed090a1a161a786df0dea1c12247c61d0a09121622e835104e613dc558848f07e60fb41a784850db20b5c35c8a5b1781123e1f983ed062e0d3c5eb86d91d020bb2139c3510856111460e85670e0a1bbc37c86f50d7219cc3948a5b17961a1400f81851d9209cc2478b4716d6119c0eb81f316151a1655d80bd094512161f983ed21050d461a883ef07e20aac15684850dca2f3c56a8a1106ca284a242c3f107da1bbc8548ad886a3111434283f307da121433486710d721b8452d83511796029c0558abb09470b5c8cc4485888a1a141f983ed090a1b646108350890b1114011827316d612145c38a930856109c1f586b91d02296c2518bcb17c23b1c0f08b4721da3a4415586cf867244ea342c3f307da13dc1a786e30db61b8433987310e563dbc26784d1083a14a424443b5810e11741b18c2d055a0ed461286e906ea30221dac3ef07da0aac50a83d7142509ce0c19072810f021c543836307e60fb45d88273076a1b641a8834f014e13cc3848319172a0bb436786851d262c646188750876b10a474086e505da2e541da89be84e72a1c5658a8717620d8c21583f307da1bdc1a886e30c8e19cc0118f6f20ca09cc0f08b1916e6425c59a49bf979e2e82382c3f107da42a237bca8717621bdc1b14703828a140c74546f781562a9437b8f6f03ca039c5ab46f7974a0fc41f686710dee0e82043ca8706c62ea461a8bad1762021c56583270e062ec42d9844507e60fb426884d309e610743828c1306a11c161f983f107da02ac55289bf05b22e3c15a83d50e0a1af24dfc4ab02a62852043ca8717620fcc1f68087172a0c7417686c70db60d44384c0a70115021e0358a87010e3adc55247038e121cda043ca8706c62ea45d886e9174216cc38180868e131c241ea470380d62ec421483f307da1c0c18989bd13760eec30d85ce8e070fbc1f882f71e0e268c15e89be810f01ac1b18a8717522ec41f983ed07aa1c0c36d808706a13c1e214844507e60fc45c7901b005a2fec15b8b190d7a12dc81f4c35950e0d8c5d48bb118370fcc1f684f7069e304e36f870707a91bc63788c1297cb2f941f983ed09ee0d3a378c3f107da159c14e86f1073d304e1f983ed053a1abc36d834f09ee3072251c3f307de128a543ca87182611143ab8c1b1575304e35786db088a0fcc1f68c1318430d3c0538f06950f0d8c2228a870dca2f3c6108445053a1acc38386f507e20fb41d083d5182e0dc46004c31834206f2610cafd0d5a3a0435c8c21152610bc21683f307de0fac00d805b05de2f84039806f1d3930861f983f1005200e415b8bca98270fcc1f6835117cb471414e4bcf8a120fbc1f8835c8dd30fbc1f8850907aa1ba41ae43d587de0fb41ea4bb787de0fc42848bb71e2d0f562d983d4976f3ccc1ae4b4d8dca1bba55fc06500d619ea176c3f307de12d41764a5b87e60fc482344a380be0bba1b1d0c9176e30842518be506c61bbc1f883ed07410d8e1f983ef07e23a0437282ed05de108c006836306ea304a251d0c9176e0dec61a90c9176e0fbc1f68375157e409c52d84f309ee30c422e8b4d054e28cc1f983ef07e2103420785e50bce187c08d811d09460e5c239834314d92d361f983ef07e20fb452c8a47149e0abc20782bd02360e5252dd0c9176e0dd455f902707de0fb45a68a591fda296a5a6d0c9176e0dd455f902707de) (q (ReplayFast.packedGroup 6 0xc7c02f832b113201fc1788a4714920e241c584b9097603cc2028ed683972b7401180311756116415286b70c8e03343588eb117ee2c940538bf307ea0fec61483271d823bd41a58a48819b01f4832805f164a2fdc5ee40cb9ce60e02018c061156a04341e190410646018455a8add004604341e182db07f642cc5e2828d07ea0fdc1748bf7164a30a45f9805d08a612dc1dd8f6f006213cc760872f0e6e39f4322818d00fa01fc05380f11116016486880290b2a18941d981cb019a0d6406586fe80632fdc5928c29096e114c56e805d00c22ad4011810d07862fcc22e82db07f642cc5e2828d07ea0fe41fb84a7111e10cc2318475014e2c0c03e80310c823db445386250cca0d6c60343bb80ba0fd41fd86710cda1914758807d1d82029c444410d95ba0eec5ee8c29231a19b47588bf7164a12dc22983f507f6133c0868bf306960d344aa43bb80c22ad41dd8bab059a2f141fc83fb0996115c2268c2b05c20dcc16d8bf3180e306419583831439132e56e8061156a0eec5d5802302ae19c4322805f059a2f14081837505b63064603838300fa029c4458bf287772b74011845902ae19c435a82a11851018656e85bf1856115c28a8bdd00c2008c0ab86710c8a2fdc5928f1517e501865fb8b2500ba0eec22b861b00462a441fc83eb07f605dc0c28b031eca2f1414684cb09f601f46148bf30c8212dc7e786871e52337c03086650b6a16c42d68f6f0396137423586968a2b16fc615845715ba008c1fc83fb00be18a40bb8b031eca2f143158515175518ae174804715ba04cc09083fb099618ac5f980c30656225a315c1330242030c19188868c53186c01181570ce218f4265804c8c370fe41fd802b005a2e122efc383160116fe56e85df17ba2fdc592805d0b7d177e56e805f0b7f16fc1bf8baa89f7008c315864309f516fe01184590a2b1d5c35b864709f701f4265c0ab17e50fce1958afd0d5a1ae474082b9160611d401b817100c6069c59242f185e22bf21e4c45713de45c21e1c2e1030606145a243bb8a1614245a190c7180d0e6e30385be867714241b0416580ba0cec20c841702ca062a19dc157059619a420e8e7d03150c26226818518663f2484742cb8c52055a161c3d302763bea098c53f0a6e110a089c4730595021e089808707e60fbc09882c307c2291a161d1d7022504c61618113810e0fcc1f689ba810f021c1cd811306760c241f6813105ee2852098c33b010e0e6c08983ed061204c4800439b8612021c1cd83f107da0cec528439b87b6401219dc2c30613021c19d830909f60d8e1f091d686131794184433b87da0fbc0438a3307de0fb41f8811314f50c268eb83711e4509ce1f08fe482630f6c50a4087810e0df4184839b07de0fb4098833b0612021c1b1851504e50d8e1cd813107de0fb451983ef07360fb4098884d10960c241b1904d0ded0d8e04383ef07da117c22d82dd14650cee15e8a3282630c240988365078504c6184839b05ee0d8c092833b201204c21b1c2f706120e6c1dd85ef06c60d0a1ddc2f706120e6c1f68365078a048c2658343057a2852184c30907360fb41f883ef14f6021c1dd82f707860dcc18e43bb87360fc41f68a5086130e6c1f683f107de0c2453d439b881a0e6c1eb870487371034745811b023a3e341eb8708873303f42d3824886d311cc82243398aa23afa098c13102560fac2ff833906c70af41cc433987360eec19e42ed857a3b4a089c5e70bca46da043c08702260b0e1eb91d6810f0bb4161833902260fc41f6808706d20af41b14369810e044c16182ed07da0fc4139836386120e02043c2ed05860ce4089808707d60fc41f6829906c60b7c1b2884306d2413419e8343060a0ef408e81311fe90d8e14c82c30672044c04383f107da0d8a184c3db14a10bb616183390226021c1f883ed05260bb41848363857a0b04421836900364134182809f0cf50c2614983f107da0d94421836906da41343788343060a1b72176c3f107da0b0c19c82ed02260d8c18483c905aa09cc1538a5087930a4c1f883ed05ca0af4160884306f60f0c182801a86130fcc1f882d705b6406c5e38c09179e1b9c35d82b50cfe118c7d28b0685870ce4089808707e60fc41f68a6f107620f418483c906ca177c161859f06f60f021e4c30907e60fb441e883b07e229bc19c8113010e0d942ef82c50586167c1bd83c500e6006a184c61b07e20fb41f98a6f0672044c04382e705be11cc16283ed07e620ec41e859f07e229bc1b28309079203ee07d801a86130c241f983ed107a20ec00d430987da0fcc41d883d07e229bc18485770885186e1f983ed07e229bc19c8113010e186c1b2838107b62922342c2fd07be0c7230dc3f307da20f441d83f114de0b5c2efc365222222b41ca85ed0ab2048c72e844306120f2219cc3f307da2884089833906ca1a122aac4e5224d0ce61f883ed1456044c13983390bea17bc19b902d072d0ce619c8113025619ec17b839987da285219cc273058e0a54089808707da0e5c2f68555067219ec181882308850ce60928339079109ce1ca8393025617d41a1411387da0fbc1cc884b07e629d41f88a7b109a044c04385df04e644647c183948bbf0e641f783ed14650e661f883ef0732044c27d83e112ae0e0227dc3f107de293a1ccc3f307de0e642ef8a470732177c089839307de) (ReplayFast.packedGroup 6 0x20e409c80f320a22042203c1290bfd0eb60138459210a2a321cdc32b1f821b1484a42c383c62c9a12cc091111203be3f786f70fc9005612c86e280071f2439487c500320a4c14b800307ce3adc1924003887e10b41498299002a0e0429285430c3e1f8c21f842d087610d43ec824f0f0a04ec149829705320f4c30382c30736386c7268e310cbe101c286800306c21c3c32c80ee802b093c3e2843f085a0f6c1f080150a86039c1d687870ff21fcc3fa860713f23bb483843ad887e0a4c14b83ad03ca07746ad8e331c3a076457e822904621ab441d8d2e875b10fc14982971a7635f40ec8afd045208c43568e7d0f7100561f083db0796093c00a837d05320a4c70b82971c1a15843e28e1d0a12039c6be858903ca1fac3c387f30fea2ba402b84a1075a008c3ba8f7d0fed00563e2843f052e3b5457e90530d5a39f41be80e7002a076411482310f7208743e04015802a10d47b081731a7605d40f28d068f73364c7908d1a8e5310fc21682930f72371457e86ad0d6e1b943398899112e1ca42a1861f06fa0a646f682971bba37c454687091a863a6c1e04729853237b414b8ddd0e520f9c3ea8df0912f225c6fb48998526371457e86b70ce61ac4758843f085a225c6fb88990a8620e41be87931be20f4c8d5883091330a5c6ee82931b8a16ac7468df4912f0a4c6e28b270f8a07940738d6a911709843e04889811e024c425c7750e9e1fba3dcc7b90f0a210e12e87c08fab0e943ea41658046059241ec01f08a617f40ab483b9cfa3c82411c293052e0c8240fc1771a091e9e10e87a68f8b45743e2481788a21d5a403c4db09b21f9e3f386f710551ede2f685e30b0d059e23681668e530f7c394474f852a0a5c8a2471f89420b721d8c13f202a0aea1c6c71f070a0e3474b83b08c3f187c87f472b852a0a5c37347098e121cac3d0474183f605ca395c85b079e215a394c2970532429a392cfb1100d1c2638483d107a62132384c799079a1e5a382c29505321bfe06a83948df314f489846f789e20a5414b80a506891bce07385888de30c9441846e789ca0cf212cc26104b11b8e12c898b13991b866d281e31bd51b768e283528d2f11ec2ae90448d0f04ec1e78f568cc70f7c189465589ca4262290c55d0a41190e0f281e31bed19062a9902483970d040e546318852419a315c5f50bce162a183c09f060d18a67288e4e8c3709f404e807302691786169843106250c1e183867a8b7f026c36f45b18aa20e5a2d6cf6505bd16560c08c6a8a2b04fc88444fb81a643d227cc55d1fe505ee015817a8397072c7b2417b82f6013a27ac075098e066a26ec6310cc5134e2848ae8833f154c8de4197832e027c0cf425991b6262c12c88e889971d3c3398154880b3aec0ef8e7d0cd23dba1f9c433085612a21e1c3f91f9904460d68170816b069c8528408815f02bc08880b48777182407983d11fb90ece0cb806d22690bc61118ece839f114c17840c98192073a1d7c5f522f6082a1adc459089a35fa1acc1b503750bc601186e2859b10c421484a4857310dc21784a4839b052c8d241cb9d3224d20b0c21f04be14a40f4410d88ba11cc16a84a8801f072c0118b93021a014413c827b03a62ccc15c800f12ca07840ee8bb516aa2adc486400f839a071c0af81610f6e003a15cc27b04fa256c0e3895c8397043413c8ac920722c145998b17045609945b8410d821a014413c827d12be057c487410d84f609e44bc40cd88a617f48c640ad88ce1232030c0d304f6018203fc0d304f61574030c5ff041a09048434031896e134a000cbf300020b840308bab00fe2f141668ab5186619b4758803116522f747d78c2880ff00041e182e1006201845d58b2917ba30a45f98e6d21410006000803100c22eac1fa83fb17e602a45e2807f156a0b6c05e888e81530fe41fd82d5022501fe018806117562ca45ee8bf3065600041fd807f0caa2caa03fc03100c22eac5948bdd17e60cac1fa83fb015201fc1538a2080ff02a40308bab17e601fc22e8001069a271c5818475054e129a054cbf300020fd41fd917e8003000403fc45318510006279803100c22eac5948bdd00fe000455a801f02ae19b47588eb3185100060308bab006213cc03f800105c22fcc5948bdd07f60b3416d8bc506562502000c03100c22eac5948bdd000a1234392872d0d7219cc0ab8c3300022ad41668bc50e820cac5f9407f878601845d5803117e613cc5948bdd185212d4267872f0e6e1ae474086e100fe2ad416682db017a2f1402c832b006e0ae4581407f80c22eac0188bf316522f741fc83fb02ee2c0c7b28bc506560d4c03180a7167a2c92030c03108b2018455a807f09e61d5c81a86b102ee3ac45818c291d82133c59284af081101fe0308ab50c3611640e180a71ca9018622c802700c20f0c8194061806202f45f983fb21662f140238459004e00c454883f507f20fac1fb806117ba2fdc5bd8b25095e10c42148c291cfe0a9435686b10d723ac476084f309f213d42528c1900fe02a41a388a511520e0c1c485910bc20eba054c3fb21662f141fc82b911422c0c1c18f35180e431c7b0407f806201e41fa83fb155a0d2c4dd406197e60fec85983f3178900c654883f507d60fdc1fd8add0046018455a810d078642cc5e28031175611641528bf318321adc32380cd014e02b405481cb17ba))) (q (q (ReplayFast.packedGroup 6 0xa5c16f8eb70de1033e3e8843f085a10ec21a839d019e1f7a080c2132251033e03d82930532033c1c080ef0f0214943c387a102021f0414b82990282224410e86a321861a343cb81e90b4607143c68f61038e1e22067c0cf11161f0412e80ef0ff1033e03d82930532033c07783810a4a07bc41480cf00f60a6414983810a4a07bc1e780f317d6196438780ef02760a5412c871f10bd09668ed8f19068e1df43a7883e83df0f3c09d86070cbd03be03d86f8819f07bc07780ce83df01ec89840cf8a7a1f4403d82970532096c2d190070782096436580ed0b1e0f4c7b087f9102620140e380cf0a961ec4117821303de1a6212dc13b00f60a4c14b882110ae096c87b8079064a20ba12dc293052a0b7416f84a100ae21441a6877a84b3149414b82990b46401c1e086cb01da163c7b08beb0cae197434a87650b761fe4409900f1009042614c807b05260e0421f842d028a104c7e2854280f7096412d882504b601ec3e080790282185413882870d4e197440c83db0f222054084882084e31e9c3f5425b80f60fbc00c808284b301ec1f0911682c309841dd411787ce0222047c2250c8101ee411808f04b601ec1e58831073a20dc40c81610b5614f41ee8117105e096424084a1106a201c7a187770e9e0a0c415425985260a5437982e282c307147b087fd07d20a5c14c85a31012071c3f6408f8dc60f8c12d81611046443c41c83ef0eee20d4403860507ae20bc2c8808f07e20f2c3c9813701e63fa41c6408f8122023c3f3416187c22062077c6150f8101ee38280ef0f2a03bc03d81178f260f9c3d0407b81de058412c8101022e09c4012841100be0f2c3cc879307b60a7c3cb86ad0d6e16443e08e810c8e050403d8f7b1f7a0d2484a41018f82097c3c340ef851204040774289851203be077825b073a12f212dc7050d8903be12d80ef05130f841f187c104c220e212dc0ef02030f5c1f183e10a1a1f02077c70507960a5c14c80ef02022114420813b0b460f74405825b109104060778161052a0a641c3810104e20a24159838303ce0df465a42b383ce0df4661428985260a64144838320a632ca144c293052a414c657410185260a5414b829906c2040414490531c160e0c7014289852e0a64144838303ce0df47174289852a0a5c0f3837d1c410406080837d07060a4c14a82891c12079c269428980be009414f86ad1d020bcc20c884320950406149829505320df40808e271c0e079c8294101820204ec1f8838907160a24303826320a6017c1498299173e386401185af0e7e2ba433484231d02433c17a428985260a641448e1903ce008c22b85330e7d0a2602f83f105120a64012829f0d5a1acc740872105e60bbc20c842305660cbc2958625182213721b0c2950532104402f8117004a0a7c35686b31d021b9439082f305de106421184b909760d846e9832b1bc10d8609d83f107960e0c1c2836116ee031c083865706fa1c746eb86070a55045e14982950532045a1c3c84d07b620c208bcdc3070636fa077c4bd0e0a1f440b0868f0f820f2c08b80ef070e1f321f7c05722b90e1e37b874f0ee63e7c39587e881df097407741178ca6045c12e884a822f0f2c1498295052e045c046833f10361ca43bc4271852a0a646518383194d045e30a8271027603cc14283ef052a0a64353869f022e17741c38dd28ca704ec1e5808f0d26194c41f86a11f3e1cac42f46538c2a09c409d80f307de0f2c1f3879d04ba1bec329870d1e3220d4395882a8df70a4c14a8299070e0e2c37d479da0a2468a349c2711fd21a4a347c8230d1d1ca602b82de8d43098412e87f88d271a9c408468f87960a0c41844bd887e10b421d84350fb1104614a82970532373c1c18dda850703cc1498295027620643e086150fda09747ab834905be015c3bb41618e0a10440b08795073a1e6412cc3e10f25058612c8411049e0f2c3e0821f0c1e04e414186a30d4e1a3432e81610f921a4c1ce87d50e52215a208c259049e0f2c14b8299097a083c3e0868f044a1e7420886a70cba3d6c3e4880f0b46214a208c6ab0eba449442c88610c021042347c7c1041e093c1e5868f0f2a04e43508693852e0a647ad87c91016168c420468f8f82093c1e5829705321a3c1e38789027209fc353865d1eb61f243fd85a30ffd1a3e3e0824f07961a4c347865d0d3e1aac3ea87c50f921e8430482808fab093c1e585cb08220f743cc884d0f9304e47f747c58f821ca442088570ffe0f1c347869f0eba1e5a3dcc5910c1216ea394c2970532168c13444bd84b210fc39481d7097a211c3c2c64104dd12f61be843f03b208c41148293052e0a6425e87b9070638bc6618d2d0f0a38623dcc293052a0a5c7108cb51c121e1469144bd85260a5414b87b908ae07946c28c971a2a35d402f8fc1097a41b435647b98706079414982970532364464d8d191af61e1602f84bd031a1dd67508afc8e53096414a82990d8a0df43ba81e50e511dd614a82991ab20e0c6a847299a6a0e0c69c46c585260a5c190882c84b30f2c12c86c489a7008c26946c58e0a1fc212cc24f087e0a5c14c86c50f0e07642d187f30dc603cc1f88293052a0a643f5915d00ae1dd409b8259020e195c2ee8653070e1bee8298e068dc709c43e045dd8df60fc41c1838b0bb91b168298293052a0a646a683831a9114361e58793105e) (ReplayFast.packedGroup 6 0xa8a3b5c3e70a7a3d1a3b2c1d904191d7603880e922f91486290874f97a640323a5c2a7147d027e04f86f88c5f11542d9862f1e2d1cd622d857f1585169e2b3829d0d661abc39087271cdd168e18c808a849303f42d390bd049213d474f85a28e57034c10647298b3643c2391c5510b0d1c7e09e80f30f391c56619801f184e19c2387c61109fd1bce1e886f28e130d941ca470583461e8a020c04121251bee24f849908851be6051801a8def0f9c2eb46f381e63c6c473875c8de32f4c1a091d28997115c0f28183099640da371c4530d623ac401885ab0c611b1621b842f09511a8621b847508e6011400d4493893609c42cf80fe80ff04a403f4491847609a223bc0810185105e2498417092104c623b91a68007000c098436780060d9a2cfc0030b3d1216001848481f7000c07d469d800646d234cc00323211a5600191be8d27000c8ca468f80064752346c00322cd198e001904c8cbf000c3b54659800642aa32bc0032041194e00190228ca3000c729464180063cb2319c0031fe918960018f508c0b000c78645978006165a2eec0031cb516f600189ea8037000c00d44438006110a2ddc0031d2a131409845af8b661342203c53108461dba12cd0770e6a07220d1c1a304b203c4127801703421ed410981bb03721efc3c1813904fe1a8c34f86911de204045b287cf0f961e3c15e87c2871b18741c64259802e057c0d1c14d02921eec7a780f1049e005c0d0820f044a06ec0dc87bf0fba183c2b882650f060a0412c81390d4e1f4c38a8f710fae068c1e79182824f049c203439b88a20e6a2c9c59b22b115c613780f08a6b03448ef453380d63ad2286c54d0a6913a630a8a0c860f13a41834087810e2e6a26ec08717e1134e0438bf8897b021c5f444bb810e2ff221fc08717d910ee00181a1002e3d8a20cc21f229910460c2911a87bb114c73c43bb81463eb20d1c14d029213e43e787d7088210bc21e8437073a12ea04dc09b0cf503c60d183b501e106967c08ef30349094e1f38fd08347068c0a6814b01e23d5420841a38fae1e0c09d814d029603c47aa87bd0346052425c8253199e08b43c180170f7e3e04353869f0d3a3bc45b287cb013610ec2df82e907761f4c49987c687770f3c3a54253802e094c0a6814909f21f3c3df87a302ea05e421f87dd073a458a129c3bb0f7509160f08af6834705340a580f11eaa005c0d081490f7e1f5c3d181b90376094c30a8ccd048a10640af869f189a1eec77884f903460f743c787ca8977067c3ef44b9802e06840dc40f181e21e0a1eec013086e015c1684245829a05241408f81041e0f743d540f1848a1e2c3f084b90f7e1ef43eb881101e20f4c353865d17d512e63f08245002e06843df87bd10221a9c32e843b037240c41e58f5a887f005c0a4815f033e1eea21dc017086b06840dd43d987b20c3a149c62121fd09163f08783048a09843df4245802e091414983bb82be1e8a122c2450f750a4e0a4814d199e052c66682470b1e096411487bf0f461f4c3c1821707a204e41dd82930b7a008c0f084571e1e2c3a122c14d0292052c12382450bda43f220cc149029605dc66643e383423ae21eec2171e9e200215dd1892315073630884d90ca23f5a00bc7a307c61f5c21d84190292052c3d981cd09ce06d4046813f0f7e185400b876d0576310c38980471ef1005e0db83dd088210bc00b843d086e020c3c183d30f8e1f8489582a7086910ee3d9843b039910663d981cd083210ee0db8770886b005c21e83210cc60c9a20cc7b307c60f7420c87d6885b4704132441986921f2a209c6190a090fbe30e8f3e839b07343e340b3812202ca0e6c1c3039a1f6c3d983ef07c60f743e587bf0f061f843eb834707a63dea1efcce102f236e20e6c41307be1ecc04c81cd04b217bc2f382650ba9104e3d9841907de01e400b843d07ba0c4c216831d07960f9c209442d87de02f404c81cd0bea05342178149086e052c15384a7187e45bc137919304ca089c09191c088331ecc00b843d07ba0c4c19082a70f850f8e3d987c707c602640e685e71f21104e3df84130f3621741dd884e8827184c209879f10aa03cc7ee44138f060eec3e943ef849e0fbc208c7bf04a71e0c12987bc824b04f47c44123829a05240a58123024a3f0a1f1c7b30f8e0f8c0e143ef829a052c1228247024a17bc0e643d987b20c4a1f1c1490296139c31081b5023a3e3a1f0cc8b02ee30e21eec0a509e207321d3c3cb1f090e362508ec2871737f40f08d44871333c40bb8c7684b303f412c438785ee3ffa1c2c4eb03690d8630780b2865f000c8c88f1c85eb183487142f390e221b41ce886e85df116431942e3800614f42f691b518150ace001861d09423d7214cca3f11ea0f4451942978d2e39c214ac467089a0e9a149c6090e460a02144c61501650a0e12f890284e3000c2d085a523a9096e18b8319070109660a6814b0b4e0932084c0a5013606e203dc61500f503be1f38700819f152410c857080f72ef48a8401984464402001c0030e0a01ec1498299019e00648d58799070203bc29287f510b6098c0848709109a096432e87650f721f0212cc7c90f810426067807b003246ac077885b0f321fd4131829905260e04292843f052e168c40681d91ec2200c0e385930d321a3483182130f59006608480cf00f6207400c8293052a)) (q (ReplayFast.packedGroup 6 0x82c57d8af11a8e2bf45b38ae688371b94517416787961dec15383810562002c09785f702ba082c6a3841b0cfe18d4298878b174607b40ba81670cf21ad414e8451181d18d61e5877b054e0e0400585f7025e05741058d47174e2d040f68635053a1ab473286748c6b1dec1538635174d106e1e583810d721ab420d8ba7053a18d62288c1e88371ae435686bf0dd6002c2fb812f02ba082c6a382b10c6a1e2c59b8b3f053a0a7c20d8e628c6b1b0c31a81ed0ceb05d40b34455801604cc097812102522d8c33a874b165a1d3457584550e662d8222ac00b0e9a2bac33a877b04360a9c5ac83cb06ee39cc5b7843908aa0a7435686b916be120c5ae8b7b064d1d36005874b025e17dc104867505621dec10d82a71e6a0b7a3a5c6750562002c3bd821b054e04a4099812f02422d8c06583cb07f217dc1fb814d21820e045b08d470a2e0e0c10584750886002c0948133025e04845b1877b054e0fd41fc83f705be2d7c01b83ff003629ec1808a368e9343046a383808ceb002c10d877b054e2d647658b5b07f642cc3138a9e851b11cc169421b8016178410d8b5b025204cc097812116c619d457585f7041617a4146858706ee351c5b08b2d0e670e0c298905d15c90a3610d828d095613cc3a4421b8cea1ccc00585f7025e082c146902504360fd41fc89428e6719d457f85e11786002c2fb812f041605d43998c2303ca115c7e9874b174d1d260058b6d079617c42f485ab0b9e13441bf8737233e2d62399c37f1a8e1b8e5d38b4108b207747e9467581963d4c2fb800b204a0a32065c45b0195002e005877b07f20fec7b28675054e039c16f40a981522e340ef8b4e8ceb002c33283588ccf2b040f08a9a81970f2c215845d019519960ae918f08b615fc7a9464b88ea129a2d3c3f907ee0fec008843da1a60c4a1acc3cb0be217a42e7828c80170d642d3800b06fe2e9a1acc5a7087a0d6417085e100160fd41fc83f706ee0dfc5d18b91070628a451583cf11e1169e005835905c215fc22d843d08b20a7435686b90b4e192c07383770c5e00b43138afb09520e0c23182748c97039c2d38459053a1ab435c800b15fe0ddc313862e8b4f10f41ac82e10b4e17861fc83fb02250dae02d801a86b3002c226836b02f200142f0829d0d5e1c9c24684f300160dfc2fd813306b21dec1e5864a8bc3002c21e85e10ac20dfc1b5817907ea0fe44a18ba68c972fdc18e45e187ea0fdc146853d0e6510f63bd82a707960c7421e877b054e0f2c1fc83f707f60c9c17382dd00d600e42f0443d81ce10f43bd82b11f5518be5598a97155e14c61c1867e887b14c421e877b054e18bc23990cd1e1518be5c885a795e6189c0738aa88a630e9c3bd443d8ef60a9c1e583270ef6029c005857f054e0f2c040831d17ee2dec21e80bd00360b7c01482b10a62116414e8e55157a1b8c54c453197660bac55384530ce90a361fa83f7053228b41e783cd11f502a60f081e71661002e005877b07960a342988bd10152169a298c28d0bd217c41e585cf00161dec22b85310c5e0a9c0548bcd06ea16cc5df8bc30a121d3429587470e923a043728eb10c962eec1d2833ba3ba003419d464b97ee41dc58e462f8ef60f2c2d38b908a630a34005877b07960a6c29885b3179a169e33385d28a63115c14e86b30e420a6c146800b0796108c1c0877b0796431c59c85d31ce6192c193442388ae07848b9428d8e961e4c3ca828d07960e040658357218e141c211846d161a2bc4573802703c218ba211c45708460a745d98b3703c214c43a38665096a12dc5cb8bf71635108e22b86ad0d661994390853103c2108c25a84b70b4e2fdc58947958e960a341e58b11186e2ee42368e1f053a1ab406585070f291e4e3a5828d0796032c28387931c3e16cc5888bb908da0a7435687958cca12d425b8a408f270f2c3a5838106ae2c3461b8bb30846115c0f08fd302ee039c55e474b8bd217c41e585cf0ef60fd41fc82a70f260dd46078c1f07061e543a547938ef60a9c2f485f10796173c1fa83f90f26308c1ba874b182a0e0c3cac795079a28aa3cac3f907ee28a23c9c5b30e971dec15383f507ee1d2c3c8ca39079e23ea3a6c3f90e9a0e74518474d87ea28fa2e9c77b0796174a333c3270196192e21c8b7a8ba702a418e45a787f20fdc59d90c117a9108e1fc83f716924304607400b85c2002c0bc864b089a0f2c2f885e90846169c5c685cf04dd169e170844d0016192c0bc84230ef60f2c2fd85f10bd20fd42fb83fb0b9e09bc5c485a716ea0a9c2828b7d0b062c7c5c045a78b66169c5c04423849e0f2c3a685f10bd20f2c12785d305c21dec2fd83f70cce0a9c18b83750a0a1e442118a231471108e0f384228f230fdc61b8bff17ce305427b83a51469199e33390351771199e0f38fd31766108e0aa866f0cda1c84758853108463c4a325c7930f220b843bd82a70bd20fd42fb81030b062b6c2b386670c951e4e17081790f26040c566479385c2113481a479182062b8a3c6c88f17dd1d362db8a8289bf064c13241a588aa1d32049c09309be06923c5cb3f07062ce23c4cc1503c22cfa3c3c37717b20e946014781a0ae01623bec01100b11dee1fa89b3118e0fdc774477986fe173a3b9cba71682300c1d68bd887a31dcc5328a5907a223fa3bbc3cf07a6297a3b9c9b1079a26e23b8c02b005a) (ReplayFast.packedGroup 6 0x314063813f0692159420083ab1dad07b6094800b00020dec0c7812f019202a410581ed0cce2cdc313905a84172ee4560862714ed07b6005800106f607b45538ba317220bac2848177009e18ec31f87210e5a082c090800b00020dec5538457019604cc1618011173a086c2b0828b022e030a145c3f507f2020c56680ab05e5086e75180ca83db115c0818027054a1abc39381ed0436189c15182e1058642dc579421ba0522aa4161820b85c2159c14a41ed804e0a943588eb10d6e18fc3568e7d026604840f6820b2052030c0ae80cb0bf604cc54081b5153207042798ec11579082e01480270c4e012c1518acf05c202ac57c80cb02060fe41fd8f6503e6074c7418229046206847978b1c83db0044065800b0002045e08b826e831f04a4559800b00020dec5d3818f0c4e417a0c7c00b00020dec5d38ab3003e02a45a080cb02060fdc1fd829f0d5a1adc73e863f20d2013c0c28aff05c207cc85b81d303ae3a0c00882310872068459183130ea22f62094c0e70205032e064820b0516308c0548b4f031e040c005800107f60dec5dc8027019604a456090b317a20a7c35686b90a62086c588412984160a2c0548b4f020617c4094817703da2c42145c10300160004170837b01ce2ee456081851da9082e08180e70415086e01b90b68417079c005800104160dec5ba420b83ce082c55190db0d6e18fc0548b31020617c4094804f03da2bba027c01f005605dc027420b8206002c00082e1000a0dec0738b8116ea2a8c2b390db1fee0ea20f6c1f31d06107c0e9418f825e30540f38b7e825f002c1b880008207078c0648b6f0206079c5a9410383c62db40f180c916de002c00085f701522cb4097818f0416074c114812106f62d641fb83f921822d8457581ed162a115c081850907f63aac5638f7501d62d74859866108da2d6a0c7c1e3020607b458a800b000203245b780a9165a115c0a6812f024209941148b6d06f603ac25b8b59006e063c0138ea1054907b60f180a9165a04bc2fb823103a6076410584390ec1040e10d81e301922dbc1708449000a0fdc1fc80a9165a43045b085090522002c00083f5020608245638b5907d20c645b6829d03da2d7210dc1e301922dbc1708449000a0fdc1fc80a9165a43045b085090522002c00083fb0b562db40818ac707ce241477b852b16ba2b7c3a341ed95be1ab2054c1c503da02a2104c00b06f600020f6c1e1001600041be81e316de308c0e283710f12039c33381ed15c6002c000837d186e0dec5dc82a10c4e1ab420d8a7683db002c00085f1025209bc132824d00d2045a054c0c90151078e06481e3049e082410781ed043a08842fb85e90b0e011c1fa83f707f623b45018a07141204ec4fc865b13f61934529888506923aba0f1c1e503c62e32104c1ed03ca060456041ed81920794065c00b00020dec76a8bb88193002c1be80008017032c00585f7025e03240f6918f02ba082c170844d000a040c1bf83771a8e2b1c5ac8b61165a0a2c14e83ad0a1e1ab447c8b5c8197002c2fb812f019207b48c7815d04160b840bc800501960dfc6a386e30ada25d40ee8b37004e3fe20f6c35903da0f2c1fc83f7041207940ee821b169d082606482e106b2060c0f685f7001617a42c2844d1fa608245dc435983da0324170844d00162d645b7829d0d661c841ac8b2d03c2142c482852e86b30f2c86a421ba1820e02104c56912e907b63bd82a706b1059e097812101d5032e064800b0bd217dc2c540c980161dec09783f90bee0fec10d82a708aa059c0658f6521660b0c105802904120dac1bb81ed074e009c57e86ad0d12413c5578a9b019240a21d3c2eb154e05d400f804e83db18dc31f86890d6e2bf41758b37174603260f681dd01910dae06582c307961dec10d82a70702169c2e9420987960fe41fb87488197059c22a877b04360a9c00583cb025e0fe42fb83f71722032c014820921820e046a3820b004e2bf401b86b7155218fc827420982ce1dec10d82a717221154005812f0bee082431a40cb82ce11541b580cb03ba2ce2065c36b02ce1dec10d82a717221154065800b079604bc1fc85f707ee053486083811a8e1b2c28b820b04522bf40f184750d5a2de42218e7d046212bc58e818f88ea05c400d81a100b6063a1b5c1670ef6086c1538b910196002c1e5812f07f217dc1fb83a71672053486083811a8e1b2c28b820b04522bf423a86ad088639f40b890b5095e068458e836b031d0e9e0b3877b04360a9c5c88455001604bc2fb81c504120e9a31acb3903ba0e9e48f817503022bcc79a8aa885870fe41fd828c82cf059c3bd821b054e43ea0b3c1671ce610e45bd877b074e086a0b3c4550ef6086c15380cb00160f2c09785f707ee0fec1c081670c6a2bfc5d3814908ea2bf435686b71d0219cc161867508860c4c28b8011207519d60a4877b06023b540c08ab3006e006a161cba707960e043b98bd90f0e1b2c8218b2304620b0c5c046358196086c1e5877b054e0e0422a8167001618d40a48475025e17dc33a82090a2e110c15882df02921dec15383cb006e006c180831c8ceb086c1e5877b054e0e0422a81670c6a351c79a867517462cfc55781dd0302247a33ac675166e2a9c517802d0302007c83786ec8ceb009c57e86ad0d6e1b9431f8a2f153600b482746358ef60a9c005812f0bee))))) (q (q (q (ReplayFast.packedGroup 6 0xbfe0098011092a124a083c2ff00a6041a212c501224d1006261831285ff039c17f43a590fe27c41a489f2867741ac17042ff85b6041c22e82ff095247340e1850300660044820906b05463adc1918313077e0ada0f4c76b03d1061e10b815f030d0c068ab888085ff070c281837f0b0e041c009845d0d2a0b6c01b80330022410404181b9064611541c2428f84f209c40ac4285889e12d414783a50a121c6c21286c90dd60cea083c37b020e0c041bf847108de16ec16d8059020e0c042d38375206212544ba84711e4615c400cc977117a25a44b980191215041e2d3837b05b60c04238837f0956410402c845d020e039c812410788e212ac23a84370866039c7b9819f0f6e161c00d86010bd6025417f82b701da03e403884010b1a273c00a8139050a1a9c32e89d9020d16b607c82b68b4f0dec073837f060211c423a846f086e10cc16d8059208239c42d385ad095516ee14e82650bad16b60eb8d3104ca0a7413745a78286161c2f5801b01ba020404a813500e60c8a2c6c8b111ba236447288e111ae3b74471458393ba27541a389da8ae326a44d0839d134915be1e983cd11e5106e07c801a86030b6c20d845d094e41042b7831506fe187407387b70b0e173c2b886950602006a2b7c2db00b2410405e852f86f60c8a295c45d05b61554234451981ba038c042450f80e60c42207c40f081a046c817448384f6034c09a447b84de091a236cc77015637aa235c143013204d20c3c1870cfa3b3a234c6d923351156263814b08e21a541f98f40883f3d04190441b88ba0b6c254408586b20212200c64107f710ec0da43f9834e13d201fc03f007604d21fbcb8b03c22cba1fac2110d550fae0528ed2876701c409a43ad8aba036c753801b0ca603e409a43ab8bea11ec04d82ce80830d24048813f0c9a1cec801870e800300040204131800204c21d4c0010eb90e9e00085ba865f000419743a38002186a1d0c00107650dae00091ca80c30004030435f800247221aec00120f50d66000894a85e7000428c42eb8002470a170c0011eb10b0e00091d8856f000474e42a38002436214fc0011e390a76000858c852300047e5428b800218ca13ac0011dc1086e00087688417000479c4209800239aa0f6c0011e1107a6000860483c7000474a418f80023b120c4c0011d21059e0008e8e82b300042ff4135800204d2099c6950b0d032e0008041059d00060658000825f0cac15b412189ee3b02064ca4d113e0d24531400184120002062c567001b0e0c52a400180022e9a005c4330856129a000c0c917720004064800d0bd217dc005858712e90006000856b01ce2d62005c0e700010016241832b150a1af2000c189000a03240c0800d0016000448f80c506f62ee2062c0050302003448f800b0002115c81580c5005a0dec17540c792d23d7c4b9400582ce031c002812104122e9a090cab3001a0a6c16f82b120be05dc48f400595660014170800d00160004090867102662e9c0978adb1ede307a099c00d164d04865f78ab3000a0b8400f800b000204cc090863d0d6a05640bb8aff0cca308c22b818f018604bc14f8ba6831f0034005800107ea0fec89682a5183e2e9c097831515b6073c5ec4159800a0b842f08bc3005a007c006800b000201340558adb123e04bc5d34005801a0fd41fd80050ee206145d7844d02b219ac0538727091a13cc3c640c7818e0626006820920a62a9a063c0c70312002c000837d06f63e4c10540f381e61a1a0c4c00b00020dec063800d07f2115c06283fb0b5a00348298af0825310ac25240cb801a414a063c00b000217a42fb80c702520df42c140c7818e032c00683f513b60034005876d139d032e03c800d0266048405580c310f9031e0c480c70016000409983f502420fec06581e30656063c5668ad101860c5489641e380160004569812f1739063e005800107ee0fec0978ab9172d062600683fb13a904be18d90d6819700840b381290afe158400683f907ee116414f86b30e42032c5718ac50a5d032e0658129801a0fd41fc811793ae276c081c39d12e9032e010829f0d661bd435b863f001a247c0bb8167018e00b400580010ac2012c1d180a7044a0dc40418afb0022471a063c5e104122e4422c801f001a4122062c01f02ee2e0a054c5230df5013e0bb8156801b063c094812f03da0314005800106f6032408180a917722a9c5d1802d0706142402783a30dde39f435c86e50a6209d41af8af108c600340f9816f03a606840d3822903122c6a027c1030ac2032c361863f009e031a065c561020614c4063c42115e102a606480cb049e02a40f1802708b20a9435686b30d721bd40638c1503d22b041c185df07461a2c01683a10c1a1d4c13a846b0add031e22c8027054a1acc37a86ad0d72040c0638aaf0c5e0e8c0f98561044d031e22c8027054a1acc37a86b70c7e1ab473e80cb00160004081802d0c4e41a4025818505c2031c1d18afb03e642dc0e98e8300222a0411481a1022e2c847978ad6818f040c2b085270aca031c2108afa818f1acc37a86ad0dca1ae4065824f07f20e0c15b835f06ba0e841a480c70d0e232a062c129001600041bd81ed0562063c09780c901520fac5a78a8b167e199c59b878b0a12007c01690db0d5a1adc35986b90dca18fc37a8275056e0d7c1ae804b07460e84234846b0122) (q (ReplayFast.packedGroup 6 0x15c7f882ef0b631e3c04942ef80ae18743bd4093931a258c4be89a50126267a007c05115420bbc00743678b3e130c1b383111db61474008915f0b620b4232ac321133916b67798b648a770b945e9916e83d33bac2b840c7818e07a4488890b0a762484307821f05021a8c34f87551de210b42b985ad0902438c2ba890d0a8a39c22d6c0c703d214ec067c9210ae62444485821f0c1e0a0434f8ef1085a033c486870f1ce1033e488821f0c1e0a0435187550a92033c75e85251246245488f84128ae7050c7f8891d073a246448980571dd514ee0f480c7075e1e72216c1b70f3624221d7c4a1122507a60638705085a07a42b982038286020434641e9818e0ebc2168a9d0a0614040f4857304de0994897829d0b3a11c40a18f1f1dd61944101442d875e07a402b899d155614ea1d7c0c7036e050c1d78b69187e10b413784130bea45d43b3803f04ca074487643af83d2031c0db8057075e08540b685ad0d8e104c7db85f50caa177c8c543af8172050c38281b701a61b741d784128d8f015c4ce45ad836e05b410a8b6900a6015c05c81430e0a1b1c73a8ff10ae2462a216c1b708f2104c1374335885a09ba0f4c0c70b5a2a743cf849509361404382833503d209ba2d6c0c70b5a17e413c902504cd16b602980b90e0a006c2d682648f3f031c3cec61d0c5614123cdc15d17a62d943c789168f2f0c8448a4795890601cc32b479398be266410b89808f23034c79b478d88a2133c8cf87368eb73c0462c47599b5a061462e474d854e2452342c6191d8515ce8af8f368adf13340ad450da0a635f20c3c98d1226258c4d2818712f911be0c0817518890cd6250899c841744fc3c6419980a2082a063c1431fe209bc30c820f0e0a06dc2868265044e09e42ce80d30e9a1e44280829f03ee1e4c3ca83e71e8e15bc03c80b7017e066407680c708b611bc36140c7890215741f38f470a4a127427782a705be1a1418e82b105d21e640638335132a233c4f489c8866b1e5c2b9860d0eb21d6c36a86a90502258419a8990818f25cc4b888bd079e031a3ccc1030f322654467914f13911e663cb860d073a264c08288ca8f2f266446989c50c2a0f3c7ed410392e6040c4b747958c3216fc17c8f7f09dd1e4e0698279028602e4029841b02691e4638282650b3a186428283e71efe1e3650586248e9b1c14137850d044e09942ce82791fe21864107874d053e0a8c2ae8791095215c422d878d0b9d1e460a1870500ae1d2c32984828e9b1c14137850d044e099413c8619036e1414761899d0286015c172874d075a451a29dc0bd0d5e0c9a286c61904ca1e1c2868505215e14ec31242b38a1a42bc29d82b282c3233c0b089c28f1b0f2c3c5c98d11fa26923c4c9ab131a23140b089a28f0f1874280857b051d1dee32a85048adf04642b783228e9f1d3c27c456f89ea0932270c4e309c10a6614c856f0f211dce8dd83730b6117860b880110bc11dc60a380c28ed733540bc8d6e8ed331c40c28df88ec32afc169475d9fe20fa2287c0fb0a1d1d4e02b82e68d6704647778f030d651d36000874ba1d60462399ca110e6628621afc35f239e110a3a4ccd702f235fa3a3c1751a19024e0af80928e83139c8bd4733873a285236ec6dd09051a5634a828e8e37186428285ef218a1752387c5e521590d561aa8fc08bf7009c23381790bf51b7602986c7883609aa1dcc31307720c9a35ec6dd1e2d18ee18b90d686a7020400d406386560d4c36380628a5f050c35f4203817e0934101863a88df4734773806b062609bc39485c308b611ba103c14b0586131410345218a5e0aba010c021009618fc35b8afc831f1574290818f1d4d1abe083810d0a55081e13d844309de0a4410343a18302320a0ccc19904f61abc11b86bc83fb09ec06d855d026a090c0ac419984f606641d084c503f9157e238855e8df705a400d46f58c321742377c11d0256028402c80ea8993132422145a585aa43748a245a18b4a168437d46ed9ea6407a375c45b05d6150a372c5f50bce161a371c473239d156613c8159031e156236cc4c909091b2655f80888d8717b436146af898a1aba361c4c909dd1afe1ac808889c3138400190588d7b04d40fec1fd02b11ace00082d28d5f08e40cc46ab85f619ea2b4ccc50ad2331a345c00105a11a1e06a8359003519fe2f682350419172e2e285ca8cfb13bc0ac4679841605ca33ac1fb02b115662d0844287870f0c2ac84428cd70f4c46f4667869227f2332c5a5088518a66de86288b97172c0ac432587ce0c922decc9d0ace327a277c55b0aae110a0c8c1a1002e09f40c882370b7a04d2275c1a1002e13bc27586618006441232ec4c302b1196e0f08c8e8c77056412682910abd18d611b82648c6718cc31a8e010ad637ca31ac5690ada37da319cd731ade159c6b5462f81e2186434985d08c3711f43a04605a39a06722ffc93d073a24e22fdc44b1f35038607480e106b102fe05f80b7026917de01991028be311342298cc88bd7185c2f4c5970b9d17862cf8400842b08544b28969043225d22e9c5d310e90f1607d83c48bbf402c2b845b98b3e0f022dbc5b90b6e392a2e9c99f069226922ddc37f1b490f260f285b30791169e25a80cc80df01cc03782b68b1b3b6418944939c7e07846aa446f854612a2083c37b020d115614881d6886f39c40cf84710951) (ReplayFast.packedGroup 6 0x11da1dcc4c70771031e28f80c68a5714ac083436985b20da20ccc15d033114be3058a788a3b05fc2ec44c986822f4a235c8830cce27fa216c86b129d0fd64d98877131e26b41a4807a819f033c4c943d9936e26cc1ce89ae84ef003c25c8276875301b41d443c380da01c415b43b980ea0f621d6c3b906410c4e190831307370f6c19343678dda12a21a9c2f3072d0ca63d2868c85df35f46c38c9d1b5e36741cd8d92859f18742c2410b9fb2042a159c439098a157c0ac418f831e3c8a13bc6250991095e312815884a30f0c0ac42498d3207b2110c977049225a20afd0e112cd018e031815e82e313ec0a1803f08d605c2103cce702ee31aa0c3c187132907562b885df031f17b41e1413b84420d544cc40c7846a0752049c58d088500668298dc4802b08d41ae400f802a003c48888af04ba242a00acff1001e00540498019132a2664306818f0c3225a4110824f018e120428088c30276095c4c1859d053a17542a283cb14e1063e4b4815fa22a266a063c0150126031c4c64093802a26540a18705003226641ce898d1326015c77580d5044e194c13d900d01860b141a9852e803300544b4898d001e1c1425088c304c60acc4cd4015801e00540af84810a06024c1aa8019040e16740c7897304a2261a103c355049e17541e588fd040d006604980150032003a0c7c14111fa0f2c167409382be0054007824f031e15c406a86e30952116c04986f50b3a26120c7c503001e093c382849d092e063c0dbc6930baa0df437a418f801e06dc1778227031e09da177c05702863bac13bc0630205057e00a800f049e0ca40af835504ee081a063c1b700ae031c172415f865200540a181b706ce15c406a857702be07a4113874f0aba3a64846876506ee0dc4617829c82bf0d9c00a857102861c140db805305de0054194836706aa06dc342815e86cf003c0db805705ce0b945e98fdf040e0ffc1bd8c468033018c00c4355843a088c4ba4015801e093c382801506521a6429e86f48653003c0318328802b003c12780150a7a464c2f686f482bf26944b1897d133e3b3c0af85ac802b003c00a8092865325dc124c26111790056007824f036e015c17285db17a6025c7ef8187002a0ffc1248c471f761d7217ac59d0de90b3e12785d50bae1674292907f131109de47e83cb0c32104c2f785d4840f25cc12e88ce830f442c4e540cf919609844e040c797a6025e7938185103d024e4d582611189018e12f825d11a9017e8cb85d0801f018c00780931242025c24085730286244402f8ff11dd6247448c81410a8e43bc060c21f1215025e031800f019e024e00783af0f3a018e0078913041e003c4888093124214ec35187550c1e018c281850109021c140db8ff1093a125c48e80970aea0bd42a28547121a15647538918812f24841ce8919031e089a049c063001e0eba031c00f1226003c10789110126248429d869f1de210b402f80c70e0a06dc0538ff1123a018c4908143073a0b9448c82c50759024e1078225001e244c0078ff1123a18743a98093123203543b94093801e2444485890d07ea1a8c348869f0c2a0fb430e81b7121209dc06391370a96243c8dc82491246246c2c8871d09ae1412031cc6f1be645b4674405f801e015c489400f801e018c02f80930f221e4a049c00f00be024c06381b718ae05dc66a85351f41024e167805f80c6015c8d4800f018e018c02f86af1ac6009c6b88451017a324c6b481b700ae02e4060870509e6029c35e899d06aa0ca419083fd0f2a024a02fc05700c646a402b80bd00c6003c0638705036e029c5a88c931ade017c6b1807f17a645ec7d2816d084e156c06982af0cbe0d8c20982990bbe1e2a02fc02508963f0435b864700fa419402f8d1109ea359a031c00f018e1c140db861d012e14040c38a9d00c6081c74185531ec20a3c1ae420783020d9a031c187012e125424d85010c3a003c0638705036e13cc0538d6918ae05dc66a8e8317a60b0c103878f1aca178468880631acd0d9e0ba8c40830f06dc0238097090212847f8800f1f4e126c21b8186859f031c00780ca812f003c06380970197032c0c1818118e5032e6b7818518ad025e007861d018e06dc03f8fa50a9e162a03fc76b030605d4676400f801e083c0db8097059e025c00783670a06140407380c70a3a034c13d81431fe241842b8900d00fe1b8c83a80ca8a3b003c1134367812e003c10781b7059e039c063916e859f05745e9878f059d025e38281b70a3a1404281849d092e0d9c0ae8e831f4201440fd8011012e0a7c2ac859f028603fc241453b8c1e0a021b3c0c701ce0d9c29d800f0e0a0b7c1139143054e006c3a58095031116c62f686d88a7714747f8800f021a06dc5e98497093a140c28080e7041e031c382836720c2050c11380d3031e1acc03c80bf0a5e03b4030879909de0f6c17e831c8a3b039c06381b70a75006600c897487ef0c6c87543ad844e0bbe13d83ac859f26a44c68963133e183c5b28ef30501003e7f88225018e1c140db82ef0d8e140425083670b6207b424a84a10286003c16782ff01950d9e02881771541003e2bf84a1014e16fc782863b06ce003c81c83f686cf3c142df84a10c7612542bf849b03da130c1b3868f063214741c046c7818e06dc29d916f17a616c2177cff1044a06dc023805705de12040c342ef836e))) (q (q (ReplayFast.packedGroup 6 0x86414386a30eaa15d41ce89190aee110c159819501aa006c1628044819f24ac4ba839d125902860dc8171019e162461f81a71e4a18ac05086b31e3e07540e185db0a6a351c2d6824d0c2e09ac4c280ca83ab05c40678c3f02ba3c9431580a10c3a42e4161855106a905c60dc81a3019e02843598f1f03aa057423a8f4902e213ec0e181e9008605a48d68355931a26944be89a1042e43a438b41e98c3a471c2d68f610f6e09c436541d5819e02840f481d5001e046c3de41d58372070c37781d483d3028406781e9037206a464481b90356068c0e1861d093645a42e98341098e1a5479841e983d2003c29a811b0d5d07a60dc81c30dde3a4c0eac5010369072e239868a82371b9422d9126819f033c3ac81b9039606bc050811b01a63cdc0e185711d4a15742bb81d9053a25ac13780630195046e06787590396028449a81e90ae2177c08d8143072a1c242f681c3135223144d2898d10ea0ddc1b889a312d6399c30183cf04ba1c7a0e5cc3f019f02840678f53039646a40ed41cb8142033c7a9845d03aa072c2b88e9906e20c9c4ce41d5819e02847a9845d0956003c280808300d62afc045831d079646a42e98c608397033c0508f5308ba12ac0dc800f239a24d48e3901b00224334189899c819f028423780cf21f215c2067c0a10956140435986c508de140c8e680cf08ba04340ea40cf814212ac8b48501001e1acc0dc86ef036a140c749821507c2267443a832712d602ac1be8772814302843b281cb01421acc78f80cf02e211fc17240cf839606e40d380a103860d543ac8f1f05ce098c8cb861904de032c125818713120e7406783751d310d560508fe7039730fc050c6b31e3e028423781b9034e11d40d08171038612840e583d9031e04ee1aa813b12d10f660d1846f1e92140c24e8475010601ac361855906ba1d9a0e5c1b9034211bc0d391c7219a1e4c0c7cc5d1b5e367468d8cdf1939028605084751e3e1acc0b881c3031e028478f86b3008606e47a481a70a0605a416f837f0396115419a41cb88aa34c4153896c831f028423a8f1f0d6605c43e780a108ea3c7c3598171038602847d0849d238e11d427d80eb023a3c7c3598171029242d40c782d5201a0fac3e3801b054e0dfc1bd810300ee1c2c14f8e67040209bc698418f814211d47d084e7093a471c78f86b302e20b7c0c781cb07b21946281847502923a942ae8573852215640ec41cb8a06127423a8149064215cc14f87670ab21784349859f052216a20c7c08300d6022c0e5831c814306e40c7801101a214d405086a1010601141dd81c305aa0b1424e85030a0212840da86511ce2155c20f83d88ca31acc159831307b1063e0d1835f031e12840e18f370fae457c32887bd06fe1b923ebc1a306be063c25081c30eb706e479b80d50132050c3eb868c86bf06e40698e711e6e03ac2fa81c3023a12743ed84ee831f063c22e835f03861a6c79b915f0d5f19443de435f831e0d7c06a86ae86bf1404281818f05aa06e422e81a30d6603ac08e835f0d5f0a9c1ec435f8fb60d7a0c7c18f01aa04ac0dc81a30fb1063e0dc81a30d663cdc07581c3023a13cc24b849d0a06140462581b505be3a4c3ee8e1f042a1d6c1f08fc10d623ac426784af08860bcc0c786af00351f7617584430fb7006c0cac19503691f6600d87d785be1abe23982d30d5e0d0403a81b48fab0a9c4da45fd88a6056c25b85fc8fa7406c0dc47d18686028c7d047cf8942070a3e6cf7b131d105e27b84168f970a8c221446f88de45aa3e4c45d1e991e5627887c88eb31d640c187948f9302940da47c7854e022a3e2c1a703711f0e29083208f8306e41c2c193070900fe00880ff007d1efe85a81a720f11ef60dc81c3013206d23ddd01b03791ee622d84a48f6b1b940dc81c3016e06d23d9c4c1098a078a3d8c0bf03851eb606181c28f4f2f4c16f47a580d60c723d1cda907062942264c4c91ec90e1e1ed83868b7b16f465047a19b42061462d479f854e253a3cdc37507291e660f38d688f2b06046434791854e3f523b2c7650b111e3e0ee81e51ab51e2e0d591388ef707846d2477398c6078422a8c508ed71944061476586fe0b9a3aec09903711d4e85c81c28e9f0e5447b447d801e21f21cace99126a0e4c1ca847d21e91d2e37a85868e3b11cc25346f58c3a070a376cd6b03ce36c236ec6630679091e2d082468d6709f40dcc6b303710ede1938321076e100236ccdf51be613dc6f1438588760e12363c4311e760e1235ece1503c2352a33ec1791bf1098e33e81c284c3098c4e888df04c2279a359c00f03750a0e0f381df1a9d098e1418a0104c623aa141c25d05051abe278914683970dc40e5469f93da451a342c00f0cfb3e8c0dc46798c2628ea0e5c1cb17a5199e2fa86c28cc3109c7b4465f8bc20c2a243c975124e121c4ee465d8bc20c42261c4bf098607b416645e1897e19722ecc4bf09da19822a5c54b1dea22741a48a4a852b0a542eac44d213d16fe4968929068e24ba2d6c2c30cf10d7e7c5835e89ab135427a459184f619f22c6cbd305b9162e21884290872107a2adc55b1f4916162188429094d15ce2ad855d09de0be416944d5a03613522a5c89b14920d2c530454593ea2852094c433025114ee47788f488ef198c1a1428f8c3a0a3a090c447024107361a381cc8063114c0184095812a) (ReplayFast.packedGroup 6 0x17741628687064e0bf200cc4b90702140c113827b0a020bcc22184af06ca0e642cf815f053e07ec00c808506b2024c18e401989e60c9c00c84cd08fe11bc1c383ff0395035e07382df221e180c883849d092e0dc41c580d7051a0fa206bc4b906e2140c32c838b044e083c1ed80d7032d0c0e183801a81af0e642cf80d70606164200cc4270031180e25090ae89933e9c3d343f58d26465a0eac1d50cce089a1cdcead03ee0e621c3c68b12e9065e4d989b7135e0e741fa40d78992035c1a08196851b127425c8387219a04b4146438787363ea419383710cb21b847b28bc907f606e217ec9b9118e263c37989b081270e1c1de82fd0125035e333820d0256035c36f828c899b37ec3c68dc685070a0c26644558c061152385c6ab0d5e25d21e1c3c3003519f633e8cea8ddf1e840c0818319011b7680c86dd1a6209e414843099c4a31fc1848e408d2b126c34a425184a2444a276c77709d900562f18014836713040d946ed829a006a26cc4b9001e20ca0bfc17f0e29010626c80408b6317d42d846958c3a1a5200ac5ef002918a610786288dc713c4370c2c10bbd1b760eb8d3085830b0432146c5987a061465e46c392ee22f41e9897284bb233c12e8994847f08fc0ac424189e2029412041b3836644320dfc3fb037d09462f282508d5f1abc0f286e08d57454c35591548d5f1e6437046ab8ad615b472441ef83de364a34fcdb71b56159c6d944eda282299215fc2bf09da0cf2236c46d19591a2e4f2839d13c10b4633d833f09da0b42342c8b711720e7445a457586822f4c2ba467798f6388c1848e368b4b16941134651a11a10cc8484643813e0d0a301c27903a5177e00d809f0d5512461348279026a12440ac45dd9eda0e02242c485201516a62b3852c8b4b13bc2944575867e0cf4051917484830904093813488df0e24237447f888211fa2abc869128e0d344a2454f99ca05dc63245499cb2285a2a3c1430ca6030a294c72b044d11062208d4089f733cc0bb8c7889ab119c16544cd9a7e07846e64241826a09040ec447fa0a63702237ced51b990e2e5708e99044d077e0ef838a8883079c8a441df83ce077c6ae4427884e079c0ef8d5a884f37dc0f08d4284a317b42fa85f904a104ee80d89350f29030609d80c0847f08fc1b5405f8c32017a20fc56b0ada332a20cc4b7096a34721fbc6190d09030648880c112410f862cb85d0876719dc268406d80da0eca1ecc35901050f3e30e8684874f19ec36e80a305a10d7e5138895069228fa08fc23f023d07562a781d486ab233c431834911910d4e25b8f9c86030c044fb4329936626b41a48876840713541cd8bc8839729942948a62832b14e42a08442831f187c157416b8dc6110c2428352828f34cc0f08d8281a346a449b8927043e252201ec2d1022600f417c867a813342040894069899a055a022c09912260114068814701320ca40348c3f01d6065427d8427055d03460dc806901a2011204cc7050d660ca40348045031e06e40e182e503963f9404c81471f0e0fdc2f3813500021abc49a816b01b61d842ee41ef9b2e159c6cd4195832a1c14022820303dd0ca61948355038606e402281471f8a072c7f2807907ae1e221aac06905cd0ca60228069031d09561bd8fec80d31c1403441efa21e1dc40e1411f898a16a2068c171038501a60dc8f1f023e01140a28195026a034424191c722b606d403484150f59072e04c8770831f06e40b8c6211f4502863bd8d36812b190c3764045808a02840e181b90286068400b8915012a1a32034ce9300d2050c3464045814201140f78912808b05c40e584e5008a06540508f1f1da63b0c38791970c3206e40da893505661d9c12589210d960954319417182e2072c0228ec30c3a063a0e5c0450f3a072a0f7c0450ec9072e0e5804501423c7c0f782b3801e098c126c61904dd07be007891d10ce245c4578349001e465c131824b0c32243c392892283970284489818f808a003c13186190372069c3878e7101420b9c0c7891d12422444457890d1232248c10c9132831f0dd4791412d89ca003c08dcabf0105020606a900d239e05ca022c24d032a070c0a180c3049a04b40e18f3701aa050c022811f032a3c7c040811b03960d0a040c24d025a070c02285db0a6a471c2d2808122c21d6a040c0a1049a04b40e1814301021a343bf87ab1e6e0354022819501e2093c220818f06320bdc3d48f6d0702149429e81ef0f5d063e18e867b06fa1b92096c12d032a050c061812d028602840c78329010224fa0c7c12d0a6a3cdc06a828d008a176c8e3818f049a0b7c1bf87b4831f063c096426b82960e9a096c24d0385047e08f812d01d5093605083af008907a64348941069225120eac5ed0a9a09da022c195008a12ac0dc81c30a6a3cdc06980d5238e07540da869b0d3e117416f41d5808a070c0c7c1430a6a06543b540458142244c0228501032a06e40da81a1001e1acc24080a1093a063c0ea891d1242244448c88af073a151c20c890a83ab1404328418f8142471c49a90cd05be1e6c48e89211222243448c8219073a063a022c7c50089065608e8efc808b01140b8c0a11225011600784b90142125c24e81b903522474488817101a639c41af8e930aae011416a841f122905c6490860d001e219c09f81a9093a125c25c85010a061acc240890d0a92)) (q (ReplayFast.packedGroup 6 0x4fc26b91db1e863b7c24084eb1175046627284f11d52046208fc13f00f2024408f85150e321aa446182f1115d047e30685ef0bce135c2fa8783073a232c791900b0aee0d9415886d31e96231c1538f7f064a12fc8c3411b8122135c2fa86490c9a1b4438983330a2a0ac41ce900b11950416467810f020a23441a681198042218a087c2a7118d0416467800f118a0d5446381050232139416e82bd115e043c465800f10c604fc1ce91830e321aa417888c2823313940078863027e1e0c24084a111a6046416c86428233183416f8045057a083c465839d0e210416272800f02360412087c3ef11a504161e584e50f06041417b831f1ffe0afc154859e820b1e447a54103808e011205bc0b702b103f622b84591b0503be00f862c81db285c443834b141d033e4d38875069a269205fc2c704a102e60fd816e816f13140cd40a9919e102c461409783ea00a409a40938522047c0ac40719ef62742033c2050ab61d9a030c073024e0efc1884057843a084c4bd4053835e19d2014c071047a42c40ec402180ae02f403385db001e024c15c80570126019c069814304f60d6403c8053001e029c05b80bf037203b400d90eb02621a84014816906c6067c4ef84ab0252129416286e3088a116c34686f7041e188c0318123023208cc04b81030042053c0fb81d903aa018411480fd047a319484e81610832313483e828518d1025e0678685017213a408285fe81271c1403381430ca6120c069805704f60d6400d86bf00f23eec1b180ed01a606e40b48131033e0344168916f1fbe467404b83e712d6311c1ff825c80cf015c05e80670089008614181cb0042078463b406780a603bc16f806701e21acc0a1805701be0d6400d82c5126a0eec35f80b702ce0b9c00784731dc6024c1f380a900c7018c11040a980a603bc359814300ae02dc03380f105ce0b7c49a800f08e63b8c0b380df06b21afc0dc82270af6006c1dd82c5012602a40eb85070ac200a413980a70232043c2df8389034a153a049c38101260c72054c37107b603fc2d083850151043e053805300ce03bc02b82e702861acc06f86bf01e20d6400d80290232089c2c0856105be24d41dd8273016e059c00784731dc601e4087838902a2053c12281cb03a608f422a822901fa427437e8233083205840ea8c65189a31a43c68285868e1d8a0eac9c7004233920b0c99502c2272a0e5c2830042314a087c00f021d048e63780211b8903be03380f101be050c02b86b306b2006c01480b702ce03b41428273041e01e4029800f014e06e411380ef0232072c005857f0dee075480d82c9024507560ea8582839713ac0e540ef930a46742ce80ee8397015c03c82d100ce03c4029800f014e04648b789350c86160c3a281cb0c2a19e2168c937124e251445986150209048e08983411f2a0c642ee41199b820084635406780ae02f403340c393ce19ac4f2406780ce011205cc93b12b2209c45b406780ae02dc02b81430172019c81e81668173015c0a1808904de0f9c11384030245021680586ff06ee3d1a02bc0b901e2194c05c82d3028614d406180f1010a006c241807300ae014c32a408581860b4c29a80b901e2003c042811901aa369c1bb8f230bea17e41e187bc82330b4c29a80c300ae06e405c80f100360b440428053001e351c06e811906fa395c7f2832722fd0466078801b00a6050c0dc83a3064225b2042c2d3028614d406180b901e21acc00d81b900a6037415b83a3010a0c8480c896c8173030c08c80b9060f1acc15b42d185a201d409d430382ea33d208cc11904ca06e404281a1002d0b4e07380c2846f0fa42ee42339b9631d43138cee8263099411b80f904661bec7e1409380e60ef421e405385a602f416980b90d66014c1bd91d680a704c4169805300ae0c0c157842f085610a4007809306fe0dd415b80850a1e07641838f2307561bfa183c2d1060d0c0e16980dd00ae0ab4029814301721acc1818134860f16242b88589060e121c2c18e3a860f1e3c69d43038a4201cc17ec7050035035e06b8cdc85a704c4022428d93c637920cbc6b3026904c6073819701e204c4153854701be050c142c6b30d7d04c61bf837b032e039c078854700f2194c7f2837501be050c00790dd02620b4c81c81670d7e03b415685d701e2018c14682848263039c0cb80f10a8e43741bf837b1fca003c2eb81b90682160c09842859bc237946ec8deb1bd20a6414284630b710b4e073819701e2151c86e837f06f6175c03c86531fca050c00784410d66059c076828d841e06e41a081d583961d1430986091485065e1bd80e706fe050c1378265032e09e40a682330ca606220cbc197016e048a0e5c745020a14ea0cbc5470232052c8e04131841e1b0c4b9876d12d1048e35981b904de09940b3859d01f2048c8d982268247048c1378265185e064437d81b48187050c3ae80c28127117404940d782ea3422049c71d0a55021607c86568033248c1e9891c800312e400c80e705ce039c30c85930942125c24e86930a02089c1f082df0b9e09ec2c883e7000222ac181400181ca18641b885c50b960e2c09882d30022000418680ff046e075200cc26f0972180c8838497093a006481c822703ee140c28085728033441c24e84970c06083c25c8227221e037c07280e704f60b7c06b838106ae140c28082f30032) (ReplayFast.packedGroup 6 0x16a20c7c6b307b10266239809882f703c4123416b93b627542c1834908f9059e0b3860d0c1e27da0b3ca3d0c2a27ea0b0c44d08b238420a8c363055d053e27b832b1f5e1cc423286bb0e4e1b6c15a8489073a0d3a0a1c037020104ee0f68044819b113427b8e89019902ee01080ba805b077401641358c3a161a098c1c30372139c0da407180e22792097c1a9037104a619e81b3067d049e0c18748824b1acc17941238046419208fc4f70bf5047680d8312823712dc7668ec08233008c0bc829481eb405c11740b98bda17940cc80b881af17940fb845481633c9431585ac811303242358223085901361078044805b01346af802d19a605e423380b118aa113404484f3091a1cb43398c32811301346af80b118aa00b4669844d011210d428e40d5804206f2058cd61016201346af8d5701ce34f40118c91004e353c0108b4b0a32356c2c48317063615b46a98d5d23ae39b41ff8a3d05ae3542058c02d19a601346af846702f211346ab8d6109ee175424640899aae01346af84f71ac1013605880a7001e035c6a7845d009a354423982d5094d01360448c55003e00b466981770162029c01580d71a9e01346ad40b1816203546a840d7805a334c04480f518a902c60168cd3011231540158177003e035c6a78d5b0162013608c804c8163035c6a78d5b0112315400f802d19a602c469e817b023318dc35c853106ea3562058c08918aa355c0558c91169602c206bc08918aa00b43138cd281ab00b4669808918aa05dc06a8ed51a9d03560168cd3011231540bb8d571ab60dec6ae83ff05aa1174086818f1289022601080890176353a044c02d19a63b540ba80e71a79018601082d9233100b6044802d01ce3152016c07b005a06e406a8d5f08ea358408c8c91003e069c68784b709e6003c7ce8d4f08ba1f1c254402d8372069c06a8d5f005a003c2508d571ec2054c09d85d2805b2d2c0dc80d51abe02246b081a71a1e068401684c30b0a354c3a886830d6a1a0440b8d4f05aa355c3af8d50805b06e406a8d5f011207e45a581af1ac2046464880d703da16042bd801f034e343c25b81a1005a117424f8d4f00c2354c3a88ea1102d018603083bf0632268c73f840d1aba0f344d240d796961ec2016c08901aa357c6ad8b4b037206bc0f685810af6052423a8d61023232440d38d0f096e07e40d084430b3e05ac1798d59005a1a0c3a8818b1aa6016c12d865c805b046464881b9035e06b436086b501ae354c33d8f651aa200b41c1812f1aad035e5a5806b023a1972044c1b9034e343c0d080d71922046c62a8d611a7a060400f8453096e055c33486711cfa1ad43a8818b1aa6016c044811d803e0c5c78b8d4e8237046c06bc0d51abe06e40d38d0f0342046462a8f351d4a0da42958d4f1ac21dd473b40d581aa31540dc81a71a1e068461986691cfa1d446a980d7192201ac6b084b70316002420880a70105035e06a8c55030a11340dc90110cd239f406b8d6081ab35840dc81a71a1e068406a811b992206e40d68b4b017a43cc15b40d59cee39f439780d481df061401680ee823306e46b081a1034e343c66f8d56821f19141c841058a02190a080c02100b1035e3e281a11cee343a06ac1211aad02ee251852a816743cc3be80bb05c102c607280df07b102a62e385c105d61f2a047c02b02ee03ba034c45300d1023666e818301ad00f600784b90a06117416a847305e6110c2f0838f007a0aba042c00f097215ec124828f04cd0006007800080f700840e140418042070c03d8041115d01ee88781048083021446180410042218c05887830232233c30a82890eda02cc04683cb119201ec46988c712663d2c209853d0d32399a03dc8cf00f6231417688ca810b230c10e88bc8083010446580b1117a040c10780e5011e233c042807b11a6089445788bf11861db476783cb0d461a441e38101226e07c40e288bb1182057413e843b036a06441cc818904861c047a5408f820603940108415038502161fe810480f70e7403d4041808e0114462804111a2231c01082a707160ddc0004041811e234c46285770042218c05485ed0bf2157445f804103ae0214464834b01aa0ac480e86d10e7a14bc45740d5918a011c37f837505bd021606a80b10f060af404f86e10e120d1437f8e7506e2428c8bc808508f5010630580d50042218c08e81451186233c10c81250d4e1a9436a80411f1a2322020c73b0042218c80e84fd0562043c02040a9a0160ac40108863118a035475f88c9203a1b5c354808f11a622f4461821f0249023e46280d50042218c8d6808f0aa22b8419c82b111aa404c46488cd0152234480e86d10e1a2f8c4678371235502a608d88c4811f2b842a880b10f06185c17182c302b222f474f88bf04f2230c460912304ca071c597407b80f60ff403180a880f7230c08f88af00f6088c04788d2823f22bc45f88c3042e01ea08dc0b107dd041608288c482330a4c46340b1918a1e0c08d88d10162138446940b18232008408d88d1221e0d5446788c90162218a08dc5e702363b94467411b89e6048c08c88c90042218c1a580b1812204fc08d811f0161048e46988d10bce0084431811911920d2c772802110c6024446788d10c22135c09183cb024e120427f81cd0e8601e436a833105d23fac4634127804213ac0de4123915e233c308802110c6)))) (q (q (ReplayFast.packedGroup 6 0x2862518044810f158c0434071898213140f1400b81ce0924005849b004212e430e81330142040401b919901ba46b407181ed0efa02ec03881530186164c3e080fe818709b411b407181ce02841248101006e067c372861d0f6e1b742e8806302a600848cc80c300e211a404b42498202008407181ed0936125430e857904ae10e4124824705fe09da12bc4950c3a12e411ec50104390286080802101c607b43be80bb092a187425c80a1047a15e4158824709ca0eb211ec02101ce04040508037033e00cc24d861d097204cc26386c70371028605d8320805b00b405041db804e008c65841c7813e006c33d8073032d05660ac8f2504ae161a083c5ab084501fe4cb800f10e500d6073807f006a041c062c37f0b1101fe01a810706fe0dd41bd863300fe008415382d7038e076c3878fed072603246e88deb1bc203146f341db806a041c1bf837b0042475c0ed41c79bea37c46fb86d90b660ad203fc37f006a041c3198101006e01fc4a44035806a0b5c3e9403586f600d422f845d055a08c42eb823d0526475c0e342939bf645946fc41c78592071c1498df4859337dc149c3ff1429071e0e385b30db20ffc532423d8bae37a46f28deb0b66286a118c00f058100d6157823105ee0c5407880bb007204042348035006e179c79e86630bb2447420682991be219f44a142318bee04020edc63311461c2a0a8c5af0ac6159425984b1010d01be037801a823f015420d40cf804212e404f86de816b1e5489d40959b3a02546d680cf016a35f2067c11f019e00846ce81db02a20abc14985d282a30a9c067910f1b3a057408fc0cf0206317401084b903b6139408f80110bbe0d44321411f8042033c27284b9023e1be41a1411f820600e462e40cf83b6047c0108d9d02a2033a08fcd9d012a36b46d784f70fa902d60818c5d0536112c6d784f715fa047c3588cdb1d6200dc7608d1b073e0fe405a82ee812b040c62e8095017635f204ac0210386009c6d784f3059a327416485010a0613cc01384510536008425c8fc11f3a143435884af096a3ac46c984d11e6216ac34a823d012a08c469d42cd89e6009c6d7845100423c5c3588eb11d823a4c68d42c986a6346a163c153111d0b1610d84a8858714cc1e042c189ca466a11ac159046a0882016c1e50059026e31d845d0aaa026c33d84b9013d0afe2d98de482e70a4c30f84aa807f00fc0b942bd9d820f8c73b42b9830a02e215bc453009d0ad6535813914cd0ac62bc82470439043e0558453202218e43388009021d0aa672185b51c890a8e0488134853f2bb47d7429599c636ea148c5b3080d0a3e05e8065810643cc0328306825738f471c8c7d1c6a38fc00f83c881b303641cb812b0dbd0a2e1bd87788513003c25c85de850b43944c941058a26144410940c1820a100200bcd470d9608c42a085170372005c060820107f50a0e05d804484fb4104022427b802e06f213cc00f0972189200bc1a1002e1902108c0df01ba0112043c0871d0903062e485c302b1015e06082790276015c4888211121909e648589690182085c09d896484eb174c0078af4843b116c10e8442810f10fc04383f107da291457e404f803e013a043c27506fe021a13ac27904ea0dec043427584f212ec2698275004e2eda13cc4bb09a6137413c808707aa1c1c624427989ba134c25d83750dd212f213ac371097909ce21081af03c509ae2d984228273465c7334135827a4682005c00b0a9a04d209bc041027204dc439425d84ba4612093c749024e0c0a12ec175030633fa12dc1750306342a070c6b301c101be359806e807b1acc01e40a98d6602a2058c6b301610216359808480a71acc02942418d66090201fc6b3007d095e359826a84931acc3d942478d661782122c6b30cbd090e3598248847f1acc2e5423d8d661baa11cc6b3075108ce359832e845f1acc1b542218d660d7210fc6b306b1087635982ea84371acc15142138d660a7a0fac6b3051507b6359827483c71acc0f641d18d66078a0c4c6b303110566359815883671acc30c859b054506a6359800f0972399c10d819482773d840d486cb027506a60d482250aa600840d982cf038506ce0cf8553004212e47a481b283533d840e881a9033e089401084b90a7e084c23a81f5088619042608fc71f4e3c7a109c2250aa600843a941f58d6611d433281e283670a3c0e141a9844a1e1209dc553044a00843a5412f8d6604ea04bc545001e44b2049c12f0126039411386350905024e35981ed04720992036c6b301ae01b42c08097016e08fc0f6835d012607d433f4097835606e2049c6b30b0207b41ae859d0d66035c22a835d0736024a036c0d701ca089c35981f5012e01b47b381a90366140c1664205889a13520f8c6b300da006a059c6b3016504a680d84f502510336272901b0fa102e60668fc9231902de35990b5034e004405c80b683af18bc17a860483ab139404c86e683671acc0d980b682ef007c0bb8294839b18747d141cb911e0a9c2a541c78b6629a20dac2a70001053e223814e834b0084076910f2259012e0868000803b02ac00e863f0c8e012c004839083171b340c5403980720b5c080419b8d6a436a0aed17f001e0ca2088c4511d65004e00982c081af17d406b403b8076044200ac5f30029014600784b902ba014430c82568333198c1d341918892) (q (ReplayFast.packedGroup 6 0x385404380310042384c0018e15002a348411c80491b8216d449181d70385012600a8d2104721e2c04940318006385422b8c79003e0124218846308e611d467b8cf309f600c40d082ca809331e400f8e130006385400a8d21009213cc280850300b602c46798045005606e40d0804f08ae16d4165841d00d102c600a80c080b731e400a8d21030213ec05b8d78809331e400a8d21094a10a43df8cf30006012470a404f81263702024c457011d00c600a8d2109ea2fec3cb40159c26005463c803108a6012465881db161e39f433481571ede039c6bc818303ca38440018e148093037400ac031096e114c00f80151962013c6bc818102ae19a43388e7d0c7a0634004805b0106029c024404f81f2005600f803108a62c3c73e86691866013c0ab8f6f1c2233cc0c0800308ea35e470a86bd0e7e07cc6e0801504e605ba043c0871af100c6058822903a602c40188cb1020a35e40a680ef030205d463c8cf3006e038c0ff821f003503be0778e15020a35e40f2890a820b00c407cc18f196103be05882290d9502c60588d4a81bb0a3c63c40b184562a246e040878ad6383a018c229010e38540018e1101ba35e40c1918d0cda3ac405889d3006102c60438e15045202c206ec08701b902c66e0822b0161037670a80031c2203740d08e771cfa19a461980e718f103762298e15000638440738c7901ba054c67940dd9c2a000c7088bd301de3812043c22908a6021c6a580dd01ae07640e9851f03d607cc67980e718f213ec01582b702ca19a40d08e651612384410981bd014e18e206ec0871a9608a46bc81e51e2206840ec81d30a0e10ac28d851f1ce2037410984c90c9503766bc84cb1c21021e0118229096e0784202822d0a163c446e0845302b619bc3908b9904d2383c2d5819101f214b426d860b010d03063e28d2081631b2c6a540a9812a16243558e3b02fa33ea019c36f072d005e01084b903e21e52001c0210386000c00b837f004212e404e845b0a06140401991cd0952011408282c508e61e043be80a90366030418e403383a2056419680dd01c600cc17f81968007116c058801708e612a42bc857d004212e4001853706ee091c5708199022502c60ac801706fe064c04e845b0162040401b843719e633646a3905303ba33420c9c09d008a064c005807a8327005c22d8425034a00843be80bb032612e48e684ab090a443c0ca41a58042466a0cac45b095211c410984f3239a02741db830f0e66025465c8e291c7a05d42d3419382b202c6010877d08b6109405d84b901c60404321833b0066064c8e684a9095604142388503036602c41d682448327008400582c682b3027402240b18f860cfc0d24017802e056401084b906fa070c3498fe0802f056405880210972027422d85c90b86086c0c980171e3e01543dc806f042614e412b4017804205642e485c30436064c058845b002e0cd20c9c4b9037209940d5819304390566058810588b63dac08285428163027424c84a10afa15e401081bd016206ac0ac409d80f615fc22d8227013a145c39a81f704f20a74365409d8afe089c06980210972116c1b38497013a18c411e409d813a116c2bf822701a60d9c24b802109721734349820b032a06a40fd81b909be0fea0a0c13d028221e204ec45b0afe089c0698367004212e404e8503036d03e6229856e813b15fc3188661013902d6191837906410276078823c80a3052423a85970952192c15782432242014203bc473001e06e405a813080230044328861b041e03e403b809d037103e60108323079603e422081c312d21db4887897281f30044137823f038101de008865100ee03e413641c183823e848ba841284db0994220896c84d7196c660425ba33a45bc489423d8a0608f205ec0bd1d25095e2d886670abd09561da8268813f027c23b4219a31a30cc723416d8a0209c409741638432058a070c0e1010502c605884a1217e0112058c04502761bd402a80b10c560fea058cf350161019e033816c8477155c16081e882fb05f449040c7833e02162c4892080a706bc06387c5066a09940e1823b0a0602140298226820f0784844801f02b619a4337866d1cfa1c847588107197609ac65f410783c2041c69482911a49041e7978229020e09a2063c1f3018e09cc7414249a27a062211fc1af047d03ae075805500dd081640888e71f31063e01080e501be063a100c56d1241067e6de8629012905fe272828882f3114c760400b8942002a00bc0171585054e015817e823f162438540ff84b60f7a054c45b015103ce0bc820480cf034c03340b3817a02ca061c455040208d2051c2f70ae9028614a81830e8d025e08f8f1e80b3443c13e80a300b20284061870f082603cc4a8894f0d56402c1bc894d012e0e7471c40f3814614143008413232e016427984d901860974377803706fe0dec1ba86ab008209841e28a6301e62972051c0590a02028c37780a300b2140427384e31f4a0972051c0590a02030c4a8837f0d55025e4a7895307a6010202cc25500b202840078283011302241724059812e139405083430146003c02c80448143003c05040898112152416080968113128c25c80c301fe01540a980c90112067a11bcd8b0ace363a0f6c20b0825067e8cb837f06ea0dec34f83c502720f420a9c09f1da503fe2a584a30f75030e1bf827d0b11) (ReplayFast.packedGroup 6 0x12e4001849d0bd20f2c317824f0f220ed402d402d80e6000c005802d00020112016c00b00e6000c77f81db002a0b6415286b11d621ab473e901b034213cc033802d1c9639dc0888d2b040638b2016c00b00e6000c77f81db002a0a943568e7d0342019c0429053000200b486586ae810b005482981e50002368c73b8d1680e701cc073808480e7002c279806700ae368c0118069002a01cc7ce825d096e069c68b408580160b9c034c29b00361d32005c0850016024c03480448127024c48a80850176003c3be91cd023a003c8cc4093810a024c007877d00360a6c8e684e70972038c0fa806108d20eb44ce409380d2021400184e722d2140c049896a80d3244c00d829b133a0c9c1e5910f00d10216489808504ba050c377408580360a6c0b8899d064e0f2c034c20f18c1002e001800f0972002c0dc84e702da04bc34c813b0c3a139c1178267088225aa033c085187a02a40338cbd030602da033c06700d1021604280671982029400190df197902160338cc10162029422c829b03b63ed2033c07b014a0a6c0ed8525016630f406081e503ce09ac64c8ca501ae030c35b867300ce1b1404240c3816630f486d80a4818302cc61e80a50182066c33840c1814a116414d81db02b502ce05980b781ce3262059c0a503ca02cc5478cbc816732e42b581e500f6002c4ba40b1808e0604362809d193102a676a80a599620dfc660802f1962006c0158cbf089e32940f381550cde1c848b88375196d00a605287950052120a04bc0b30089024e01680c30d5d023e4328881112a0814446403f807e00bc00d84411261021e1568250810b055c10c85f080e73b5400a40698006330202dc7cd136500be02d802b002a01a41bf802f057e37aa034cde906fe00ba02dc37b002901460f38a94805f16dc154402b802a006c015803f06fe00bc0288283010901462b08068805f00bc1bf805b0926249a01fc015003600ac017803f00a2039c71d8e3d05ca111c1bf8e3f031e2f4c1cf8ef903420dec0838d5480a3005400d802b007e014416b837f010e0212028c015003600ac017809506fe0dec1ba812a807f0b6c02280510ac200fa017c02f0ac201cc1bf879b011e024c01fc2ab1e9a089c28081fb007d024e039837f005e1e6c141808f8292021c35580431eca037c0728575066e071a043c2e501ce1aaa039c02f0ac20dd41ca837b23ae250a034c6ab08ba3d4a017c02f00a324841bd837f04de05247a391b323261a7422e805080c70f441538298805f011407380bb018a2482015c01b002a00ac017837f00c633fc6818567010a00ac0318cff06fe340c2b38d0106ea33e4284818f191a4634337872103920dec67e406380c601a42b3817706ea0dfc039818f01ce30f463d8c83231a1424337872106f6072463f407380560212034c06306fe00ac03986ab00d101ce0a980e7190901a61bf806300d205dc642406986fe018c14781191981018e1bf802b1c8e2fd4724837500c638dc0c78509197a4634337866d0e423ac41bd8e41039205443b740639c9236842c486ab144900be00a802f06fe38fa017c015005e00ac71d8cfb0892039c0478c7c805f005429280a900570a0c015857b00c500ae010837508ba12e4031806900e5006e00a802b0022117400d8375005e068c031857b00d20084039c07300c6021c04981be810f15ec3c3823304d101ce04e85ef0a02148c13d40698af616040108067046a06f40d88189044a44f2031c45d0042018c06b8a8100ce1a6c0df40638a5217942f6828b04dd00be01583750022027422e8149005e1f247a9822703e607ec32c803f83f211d40a4803b01ca140c1098693092100be008802b03f211d40a4809d08ba16042bd803b01ca0894741837b035e17ac248401b802a004422e802b0036039403182251d06160423a80f1035e069c0f18455005e167c01f406388ea03c404e845d0f923d4c113910f0c5e10840fd85010a06110410985590b3e057c1bd82a70519006e00a80110056027400d837b0bad006e00880bb00c6081a008c02b01ce06e40158fdf031e1f140d181ad00d205a40c4801b06fe01cc008406980563f7c3e28375126a089c2b0867706fe0dec04383090a1201c412c806880b7016c0f981ad0491021e7248185190900ae141802b06fe047a015c2830dde097401b8101012e00ec0d68433005607641ba837f06f6162415390270d56475c043409785061bbc12e80370202068c183809701f609541bf837b0b120a9c3558087920239040c18d9e80e33e5c7234053801e014a018c6ef000600c2034cd27030a313a033c5010a0608d202dc1f308423a0c23c848f0375013e2ca8d6880930e846d14031990a06046d2402f8f0e05ec325402b80ce097200ac07b037200c4708802f18f2061400f8161002a34840d081a719e6119c01582ca805f011c018800f002a34840dc81a1039a069c679917712423a4c0188e1108ce384c65881db231a244443380f30cd200bc732816306c100c603d8031009200546908045001e3a4c005404980620054690814b00e21efc03d87871da23cc4005832109f62452018c049009e35e402d803100f5016e00180151a4201b435e40318062000c0248e0f009e35e400a8d210002140c2808239239a03a47728f67033a089c0fe8116809f005469081750f8a33ca024c9210006))) (q (q (ReplayFast.packedGroup 6 0x1e7a016c0bb028603fc0638083004b0de48eb401d808a368c05d82e900723634195801d01fe15d401c80370102363404a80bb06fe16240cf8a7307060dd46d4401d81760dfc063401780120752009c5010079002e2de841f0ad1002627280250d92139400980170c421864012800b003a012c2f1838d00020bf402780cf060a043484583d102be0022012c2a7003b1394009817f002e1864272801300161b2400e400b8116002a00ec0170c42186402584e50026010404782611952371c6fd8503004a0a842289107003a1adc6b686730059023e276808b85fa0c14067404b849a005e272850500260844025804505b2038c0dc80cd002d012e272850500060e340dc804b07d50086010808e810f1c14043408980420d7a042c705013d020e010823a80ff1c14075407d8042224a03cc021011101ce382813280df1c14037407180420b0a036c0210f7501ae010830080d300840e54065804203b202ec0210261016e38280be80a700842a4404f8e0a190a026c0210aad012601081e8808f0084064403f8e0a1e1a01ac70509dd00c6382868e805f00842564007800e061400e4009803a002465440238956140c11383f301d213e412081b8800f001c0118c65009a315c04e8c77005e00c462981e120a500c6003802318ca31d40268c571876116401886ad0d6e1ac473e86471d6201b46268123014e0af2018c02318ca31d41508c3a805f01340c78c56804731d4003800318ee008c6358007000631dc86b837b05aa31c42eb8c6f06ea319c2d983ff18da0e0c532840f14ad008e0038c6f0a4a31ac15386f706f631c42d983ff02e6272a003c007008e00bc61d8c6b004631d2017c00700423a4a011c0b90039001e00e8c6b189a001c632802718ea13dc1a9400798ea0dfc00e844d189a12dc63584f7099e1cc43938c77005e105c00e844d189a31ac27b8007096e133c39787310e4e31dc017803108ca319c34480cb126a3be40f58c5300463a1c2fe4031803a31ac27b8488805f159c6374007803a113425b84cf0e621c9c39c867322de31044928bdf08ce001c08d848b0a4e00ba011cc7703c2314c0f981d306f642f463891d70bae018a004c481006a002405c82b922de0b945e9839f0342313402e84b703160482004c02300f200d463a8185015600c420886710012191403e4031889a30cc8088c3a805f0dfc63b402d8306055a007c06b005a003c045402d805a04e401f820f0062003c25c802d1cce1a642eb824f0b3a16642c786190e5206e4000802f07ca1174029809b21a2059c18085a5074a03dc14081c501e900fe04b8031801e12e41fa8e67005b000c033401f854e0c4a00ec01d01ce00fa00ec07b18e6007c6f384f31bfe114c0168dc90eae3b5435b86b122de3ac47ce8ec1095e347c204801d195500b66ff8021005a012425a8ddf0a660fe4655916f006101266ff802d09e631cc41e80478f8a45ba016cdff09e631cc68f84b7005a20f2018c079006100fe02b8d6e806337fc65580311bce00d40878c7280633b546e4402d819637fc639916f05360dfc1ba837b1be638046f783950ed2175c2d9818f195600b45e9839f1df223dc0d08d1f19be00fa016cdd50706295c1538a3080330574000401186460db4190400ba21e0fa2000c00f0002002c034802d002201940184011805a01e400880710796016c007820f0eda21ca008c071079601a402d813f1f7e1c4c326800b00023f5c05780470062083c03883cb0032016c3b683fd002206e46308991094246c414289988063013c01885b5009101a603883cb00d2016c007887b005a01e44cd86150762024409689bc801701c41e5805b049e3dec034800f09e606e44cd807f0016181c03c85a307620d04048899080e3000400d802d053600be00780830f4a022a000c02f00023fb448e400180020054007886703722444005861500f214cc1a080570546245a017c3cb00b6244402b876c800300641d780190372002c0078867122201e4490860f00ae0a6c09e82870d4e193c05781030006000448940198032016c0088e410372002c03c84e70826391c2798071041e1db4488898f005e006c18c801f217638aa00cc1b909ce104c0b8800b0342004403880731a4e069c04280190081021600780e11fbd01ce0088e4709e605e439b83dd0d6a2bf400d40718022015c6d0406987ee06e4005806900e2128404b407180d2000c00784b900e2399c6cf869301a101c6005806b801e439a034c18f0015016e007805b0c3206e4131800b000601a41f2808a80d301e40078995123a21e40a089a5094218bc4e4824f044601c48a5405b8372016c034910f123a088c10b89c9027625fa034d10f1329016e02d80690e062652034c06900d501c63538115008101ae0058079001e010409b810b04fd01a602d85031dca061a02dc00b00f200440078e41039a3e8c0b886011392265448e8879044604d404889bb0b460d02017c07f133602bc09f8e5f1f7d004624081b909ce104c005805b232e004400a8027001e13cc749808321e601ac137824b1f3a057c20c401185360044017892280cf003c25c81ec80b7016c00d848100ce0f3c49040679c7a159c725837f0029016e240870f00b6083c0c190b9040238f202dcda301ce120414d807105ce244a016c1b90017002c0348073005a18640058497001e) (ReplayFast.packedGroup 5 0x1184004800d0642139417c804f00b623da00cc0170e1e003c0018009001a1c6c330863100760064272834311ee036c0438033064d006600b871b0002443c0b58049011201ac12f80078286001a008c0110012474c02186f105f61bb200bc011002e00240068003021a0c9c1b8874e802f00442398003001e005c822909b0d2e0a5c0698022802f000c008810d008a005c004800d08e63ddc19082e90a0614040078077233a3cc41cd802123a211b200bc00900060044086800d06421404129829d1e6201da00ad10f04e9004e004800d1fa90046000910f0372406c13a400f8002443c007823104e9003e00182270089000e001800ba21e09d400040038c3a3b0c00587d3001e1d3c001400f80120034009801080071f4c001861d1d8600fc2bd849509ca003c79886cf00b9003e06c80988017139402784e50c3a0024761800d06420be40188125000600fc798874f00ed000e30e80091d86000c24d872300e60be400b4009801600244ce400d851e063c022400ba21e0062002c00f0016011403d8d81000a344c25b800301fa13cc2808503099e1cbc39c8e7d0ce60a3c64a8f2b1ede08a41108146800b02f400a87c519ae360464a801b003a0b646ba8129000a05746bb858b0019007600d827500c204a200dd10f00f5003e022800b001e050c0938912801f36040078127051e325400d8d13073e0b7200dc0151afe13dc0bc872f1cfa39dc0d0858c801f35fc6c0835b002a02e464a84f7017a344c0bc84b707ba1cc47dc81a10e4e35d40568bd319ad003603a801e80170114006801b005601ec005801d06360c5c01c80950176443c8cb800f004a00b4031837500e100b66d9814f1b1100960f78d9506e60f04031401d80b201ea005c01d00b2002c00e82a7062a02ec8878143010602340338231011216cc1bf80a0803b002c00e8039017601a4084901b068645ec0168315054e0ab417b804d010a02345058298803b00e48eb8145062a035480d8065077201fc1eb843b01a61b1c185400b8072002c012801d007202ec1bc8323005b01e4029401d816a0162005c0950176114c11b800b03de0cac0e78e69003900ae022802b005a0024118402d81761c3c85c910f00fa0a9c023402b80560dec8eb8068805700e4036401b817616ec6d08447003602542b3837b1b3e16cc01580511ad1007605d8dbb053e00e46c7400d808a368c01680bb0072363404a801d1b32015401b8589033e031c07f8081005e0c541b6800d1b5100be6d191d7054e00bc0048046806f368c01680550072025405d83791b6a475c01b83ff01fe02041538d8d012a0dcc3d14037812a368c6da91d707fe)) (q (ReplayFast.packedGroup 3 0x140038fba800b00140008009054e0024000800d06420114003c05500dd0016000809d036a0022001c001054e0022000c007000a0004001910f008a1d04137826500ae18642ce829d012a08242ae8570800b001c0008003221e13cc005891301fe0aec2b890f9042a00140138e610765002e005826f0001002e00382830025001e000800704de0994005859d0425002e30c80070012000c11391cd0bda3dfc01a400785660006005801709ca104c00780010e1e034c1068e71037200a4074825a8003005c00480110032017c000800b014600548ce8007124d005600b805f221e0a640ef400180320dec0008015002e) (ReplayFast.packedGroup 0 0x7b0012003400080030642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26075 : (runProg 6 (evenMask 217) (s26075,get4 s26075 0) p26075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h76 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1382,(R (R Z5724 u38 38) u96 96),Z1382,Z1382⟩,⟨Z2466,(R Z6655 u108 108),Z2466,Z2466⟩,⟨Z3264,Z7731,Z3264,Z3264⟩⟩,⟨⟨Z277,(R (R Z4849 u36 36) u96 96),Z277,Z277⟩,⟨(R Z1628 u24 24),Z5857,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R Z6866 u104 104),Z2647,Z2647⟩,Z3519⟩,⟨⟨Z679,(R (R Z5163 u38 38) u78 78),Z679,Z679⟩,⟨Z1907,Z6278,Z1907,Z1907⟩,⟨(R u88 Z2892 88),(R (R Z7381 u104 104) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3739⟩,⟨⟨(R u18 Z984 18),(R (R Z5350 u22 22) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6516 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3115,(R Z7650 u118 118),Z3115,Z3115⟩,(R (R Z4124 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4572 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1409,(R Z5764 u36 36),Z1409,Z1409⟩,⟨(R u49 Z2516 49),(R Z6687 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3298 127),Z7775,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4877,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5986,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2690,Z6981,Z2690,Z2690⟩,Z3615⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6328,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z7446 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3771⟩,⟨⟨Z1129,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1129,Z1129⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z6547,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R Z7670 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4676,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1492,(R Z5786 u36 36),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6768,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z7827 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5076 u22 22) u78 78) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1798,Z6028,Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z7021 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R u15 Z768 15),(R (R Z5269 u36 36) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),(R Z6432 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3008 106),(R Z7581 u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3830⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5407 u22 22) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2342,(R Z6583 u108 108),Z2342,Z2342⟩,⟨Z3209,(R Z7690 u104 104),Z3209,Z3209⟩,(R (R (R Z4272 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4732,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1516,(R Z5811 u38 38),Z1516,Z1516⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6827 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3460⟩,⟨⟨(R u76 Z599 76),(R (R Z5107 u78 78) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1867 u104 104),Z6099,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2834 127),(R Z7341 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3694⟩,⟨⟨Z934,(R (R (R Z5316 u22 22) u86 86) u96 96),Z934,Z934⟩,⟨(R Z2108 u42 42),Z6472,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R Z7632 u118 118),Z3071,Z3071⟩,Z3874⟩,⟨⟨(R u18 Z1297 18),(R (R Z5553 u38 38) u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2385 106),(R Z6623 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3247 63),(R Z7712 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4480 u38 38),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1390,(R Z5748 u96 96),Z1390,Z1390⟩,⟨Z2478,Z6663,Z2478,Z2478⟩,⟨(R u63 Z3268 63),Z7740,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R Z4860 u36 36),(R (R (R Z298 u66 66) u78 78) u86 86),(R (R (R Z298 u66 66) u78 78) u86 86)⟩,⟨Z1659,Z5869,Z1659,Z1659⟩,⟨(R Z2668 u36 36),Z6878,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3553⟩,⟨⟨Z695,(R (R (R Z5193 u22 22) u84 84) u86 86),Z695,Z695⟩,⟨Z1917,Z6284,Z1917,Z1917⟩,⟨(R u49 Z2920 49),Z7392,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3747⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R (R Z5361 u22 22) u86 86),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2197,(R Z6528 u118 118),Z2197,Z2197⟩,⟨(R Z3121 u108 108),Z7656,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4588 u36 36),Z88,Z88⟩,⟨Z1447,(R Z5774 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6696 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z7798 u104 104) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z357,Z4894,Z357,Z357⟩,⟨Z1750,Z5996,Z1750,Z1750⟩,⟨(R Z2697 u84 84),Z6988,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),(R (R Z5227 u84 84) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z6344 u118 118),Z1977,Z1977⟩,⟨Z2978,(R (R Z7472 u104 104) u118 118),Z2978,Z2978⟩,Z3797⟩,⟨⟨(R u88 Z1158 88),(R (R (R Z5380 u22 22) u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2304,Z6555,Z2304,Z2304⟩,⟨Z3175,(R Z7676 u118 118),Z3175,Z3175⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4692,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1496,(R Z5792 u38 38),Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6776,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R Z7831 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5080 u22 22) u78 78) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1809,Z6062,Z1809,Z1809⟩,⟨(R Z2750 u118 118),(R Z7034 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5275 u36 36) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2039,(R Z6444 u118 118),Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z7588,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3845⟩,⟨⟨Z1238,(R (R Z5413 u22 22) u86 86),Z1238,Z1238⟩,⟨Z2347,Z6592,Z2347,Z2347⟩,⟨Z3216,Z7694,Z3216,Z3216⟩,(R (R (R Z4280 u22 22) u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4774 u36 36) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5815 u38 38),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2606 49),Z6831,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3488⟩,⟨⟨(R u76 Z608 76),(R (R Z5127 u78 78) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1871,Z6246,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z7348 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3701⟩,⟨⟨Z960,(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),Z960,Z960⟩,⟨(R u106 Z2115 106),Z6482,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R Z7636 u104 104),Z3086,Z3086⟩,Z3880⟩,⟨⟨(R Z1311 u10 10),(R (R Z5598 u36 36) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2398 u78 78),(R Z6631 u104 104),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u127 Z3251 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4510,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1395,(R (R Z5755 u36 36) u38 38),Z1395,Z1395⟩,⟨(R Z2503 u108 108),Z6669,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7751 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4865 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5938,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z6970,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3575⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,Z6292,Z1922,Z1922⟩,⟨(R u113 Z2940 113),Z7423,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3760⟩,⟨⟨Z1063,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1063,Z1063⟩,⟨Z2230,Z6536,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7661,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4152 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4608 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1478,(R Z5778 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7808 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5059 u78 78) u84 84) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1765,(R Z6011 u108 108),Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R Z6994 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3635⟩,⟨⟨(R u79 Z754 79),(R (R Z5234 u84 84) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,Z6408,Z2001,Z2001⟩,⟨(R Z2990 u42 42),Z7567,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3811⟩,⟨⟨(R u88 Z1165 88),(R (R (R Z5385 u22 22) u38 38) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2318,(R Z6563 u118 118),Z2318,Z2318⟩,⟨Z3188,(R Z7681 u108 108),Z3188,Z3188⟩,(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4700,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1501,(R Z5803 u38 38),Z1501,Z1501⟩,⟨(R u49 Z2547 49),Z6806,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R (R Z7848 u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5085 u22 22) u78 78) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1815,Z6072,Z1815,Z1815⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7325 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3680⟩,⟨⟨(R u18 Z879 18),(R (R Z5283 u38 38) u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6450,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),Z7604,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3854⟩,⟨⟨Z1274,(R (R (R Z5533 u38 38) u90 90) u96 96),Z1274,Z1274⟩,⟨Z2358,Z6600,Z2358,Z2358⟩,⟨(R Z3225 u118 118),(R Z7698 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4782 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5825,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),Z6835,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨(R u15 Z621 15),(R (R Z5151 u36 36) u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),Z6256,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z7352,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3726⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6494,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3094,(R Z7641 u118 118),Z3094,Z3094⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z1366,(R Z5664 u36 36),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6639 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7723 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4556 u36 36) u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1401,(R (R Z5759 u36 36) u38 38),Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z6676 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z7758,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4870 u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5972,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,(R Z6975 u104 104),Z2681,Z2681⟩,Z3593⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1959,Z6311,Z1959,Z1959⟩,⟨(R u113 Z2952 113),Z7428,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3764⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z5371 u22 22) u86 86) u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2240 u108 108),(R Z6541 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7665 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4620 u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1482,(R Z5782 u36 36),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6719,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R (R Z7823 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5071 u78 78) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1788 u36 36),Z6020,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2712 49),(R (R Z7017 u104 104) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3642⟩,⟨⟨(R u15 Z761 15),(R (R Z5262 u84 84) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z6416,Z2016,Z2016⟩,⟨(R u106 Z2997 106),Z7572,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3817⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z5389 u22 22) u38 38) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2330,Z6568,Z2330,Z2330⟩,⟨Z3197,(R Z7685 u118 118),Z3197,Z3197⟩,(R (R (R Z4260 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4716,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1507,(R Z5807 u38 38),Z1507,Z1507⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6819,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3452⟩,⟨⟨(R u79 Z556 79),(R (R Z5102 u78 78) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1854,(R Z6083 u108 108),Z1854,Z1854⟩,⟨(R u63 Z2814 63),(R Z7336 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3689⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5307 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2096,Z6456,Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z7622,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3863⟩,⟨⟨(R (R Z1286 u73 73) u90 90),(R (R Z5546 u36 36) u90 90),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2376,(R Z6612 u108 108),Z2376,Z2376⟩,⟨(R Z3229 u118 118),(R Z7705 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z4795 u22 22) u86 86),Z247,Z247⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5835,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6841 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩,⟨⟨(R u79 Z658 79),(R (R Z5155 u36 36) u78 78),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1900,(R Z6268 u104 104),Z1900,Z1900⟩,⟨Z2873,(R Z7377 u104 104),Z2873,Z2873⟩,Z3732⟩,⟨⟨(R u18 Z974 18),(R (R Z5340 u22 22) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u106 Z2179 106),Z6500,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3099,(R Z7645 u104 104),Z3099,Z3099⟩,Z4020⟩,⟨⟨Z1375,(R (R Z5714 u36 36) u96 96),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6647 u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z7727,(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4420 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1383,(R Z5730 u96 96),Z1383,Z1383⟩,⟨Z2467,(R Z6656 u108 108),Z2467,Z2467⟩,⟨(R u63 Z3265 63),Z7733,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R (R Z4850 u38 38) u96 96),(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,⟨Z1629,Z5863,Z1629,Z1629⟩,⟨Z2654,(R (R Z6867 u104 104) u118 118),Z2654,Z2654⟩,Z3524⟩,⟨⟨Z691,(R (R Z5164 u38 38) u78 78),Z691,Z691⟩,⟨Z1911,Z6280,Z1911,Z1911⟩,⟨(R u88 Z2903 88),(R Z7382 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3743⟩,⟨⟨(R u18 Z985 18),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2191,Z6520,Z2191,Z2191⟩,⟨(R Z3118 u108 108),Z7651,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R (R Z4126 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4574 u36 36),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1412,(R Z5765 u36 36),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z6688 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u96 96),(R Z7776 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z344 79),Z4881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5988,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2694,Z6983,Z2694,Z2694⟩,Z3616⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6332 u108 108),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2961,Z7460,Z2961,Z2961⟩,Z3774⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5377 u22 22) u36 36) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6548,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R (R Z4190 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4678,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1493,(R Z5787 u36 36),Z1493,Z1493⟩,⟨(R u113 Z2540 113),(R Z6772 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3375,(R (R Z7828 u104 104) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z5077 u22 22) u78 78) u86 86) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1799,Z6040,Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z7026,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5271 u36 36) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2028 u104 104),Z6436,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3013 u90 90),(R Z7583 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3831⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5408 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2343,(R Z6584 u108 108),Z2343,Z2343⟩,⟨Z3210,Z7691,Z3210,Z3210⟩,(R (R (R Z4274 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4752 u22 22) u78 78) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1519,(R Z5812 u38 38),Z1519,Z1519⟩,⟨Z2594,Z6828,Z2594,Z2594⟩,Z3462⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R (R Z5111 u78 78) u90 90),(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1868 u108 108),Z6100,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2837 127),Z7342,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3696⟩,⟨⟨(R Z939 u17 17),(R (R (R Z5317 u22 22) u36 36) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2109,(R Z6474 u108 108),Z2109,Z2109⟩,⟨Z3074,Z7633,Z3074,Z3074⟩,Z3875⟩,⟨⟨(R u18 Z1299 18),(R (R Z5554 u38 38) u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2386 106),(R Z6624 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3248 127),(R (R Z7713 u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4312 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4492,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1392,(R Z5749 u96 96),Z1392,Z1392⟩,⟨Z2479,Z6664,Z2479,Z2479⟩,⟨(R u63 Z3269 63),Z7742,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),(R Z4862 u36 36),(R (R (R Z299 u66 66) u78 78) u86 86),(R (R (R Z299 u66 66) u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5902,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6920,Z2669,Z2669⟩,Z3564⟩,⟨⟨(R Z696 u10 10),(R (R (R (R Z5194 u22 22) u84 84) u86 86) u90 90),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1918,(R Z6287 u118 118),Z1918,Z1918⟩,⟨(R u49 Z2921 49),(R Z7395 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3756⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5362 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2198,Z6530,Z2198,Z2198⟩,⟨(R Z3122 u108 108),Z7657,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4592 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1452,(R Z5775 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6700,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R Z7800 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z366,Z4899,Z366,Z366⟩,⟨(R u106 Z1752 106),Z6000,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2698 u84 84),Z6989,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R (R Z5229 u84 84) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z6348,Z1978,Z1978⟩,⟨(R Z2986 u42 42),(R Z7473 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3799⟩,⟨⟨(R u88 Z1159 88),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2312,Z6556,Z2312,Z2312⟩,⟨Z3177,(R Z7678 u108 108),Z3177,Z3177⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4694,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1497,(R Z5793 u38 38),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6777 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R (R Z7832 u104 104) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z429 u10 10),(R (R (R Z5082 u22 22) u78 78) u86 86),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1812,Z6063,Z1812,Z1812⟩,⟨(R Z2774 u38 38),Z7035,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5277 u38 38) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,Z6446,Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z7590 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3847⟩,⟨⟨Z1241,(R (R Z5414 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2348,(R Z6595 u118 118),Z2348,Z2348⟩,⟨Z3219,(R Z7695 u118 118),Z3219,Z3219⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4775 u38 38) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5816 u38 38),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2608 49),(R Z6832 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3489⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z5139 u38 38) u78 78) u96 96),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,⟨(R u127 Z2847 127),Z7349,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩,⟨⟨Z961,(R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90),Z961,Z961⟩,⟨(R Z2135 u73 73),(R Z6487 u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3087,(R Z7638 u108 108),Z3087,Z3087⟩,Z3881⟩,⟨⟨Z1341,(R Z5606 u96 96),Z1341,Z1341⟩,⟨Z2401,(R Z6632 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7717 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4384 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1396,(R (R Z5756 u36 36) u38 38),Z1396,Z1396⟩,⟨(R Z2504 u104 104),Z6671,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R (R Z7752 u104 104) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4866 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5947 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),Z6971,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3578⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z6300,Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z7424,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3761⟩,⟨⟨Z1064,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1064,Z1064⟩,⟨(R Z2236 u108 108),Z6538,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7662 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4156 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4610 u38 38),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1479,(R Z5779 u36 36),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6708,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7811 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5063 u36 36) u78 78) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1783,(R Z6012 u108 108),Z1783,Z1783⟩,⟨(R u49 Z2705 49),Z6995,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),(R (R Z5236 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,Z6410,Z2002,Z2002⟩,⟨(R Z2991 u42 42),Z7568,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3813⟩,⟨⟨Z1171,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1171,Z1171⟩,⟨Z2319,(R Z6564 u118 118),Z2319,Z2319⟩,⟨Z3194,Z7682,Z3194,Z3194⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4704,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1503,(R Z5804 u38 38),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6807,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3403,(R Z7852 u118 118),Z3403,Z3403⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5086 u22 22) u78 78) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1817,(R Z6076 u104 104),Z1817,Z1817⟩,⟨(R (R Z2778 u22 22) u38 38),Z7331,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3684⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z5284 u38 38) u84 84),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6452,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),Z7611,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3859⟩,⟨⟨(R (R Z1282 u73 73) u90 90),(R (R Z5538 u90 90) u96 96),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2364,(R Z6604 u104 104),Z2364,Z2364⟩,⟨Z3226,Z7699,Z3226,Z3226⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5826,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6836,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),(R (R Z5152 u36 36) u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1896 u38 38),Z6260,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z7355 u104 104),Z2859,Z2859⟩,Z3727⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5336 u22 22) u86 86) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2170 106),Z6495,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3095,Z7642,Z3095,Z3095⟩,Z3992⟩,⟨⟨Z1369,(R Z5668 u36 36),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7724 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4560 u36 36),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1403,(R (R Z5760 u36 36) u38 38),Z1403,Z1403⟩,⟨(R u49 Z2511 49),(R Z6680 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),(R Z7759 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4872 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨Z2684,Z6976,Z2684,Z2684⟩,Z3595⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1968,Z6312,Z1968,Z1968⟩,⟨(R u113 Z2953 113),(R Z7429 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z5372 u22 22) u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,(R Z6543 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7666,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4634,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1483,(R Z5783 u36 36),Z1483,Z1483⟩,⟨(R u113 Z2535 113),Z6720,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,(R (R Z7824 u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z390,(R (R (R Z5073 u22 22) u78 78) u86 86),Z390,Z390⟩,⟨(R Z1789 u36 36),(R Z6023 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2717 49),(R Z7018 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3644⟩,⟨⟨(R u15 Z762 15),(R (R Z5264 u84 84) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z6420,Z2019,Z2019⟩,⟨Z3002,(R Z7573 u108 108),Z3002,Z3002⟩,Z3823⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5393 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2338,Z6572,Z2338,Z2338⟩,⟨Z3200,Z7686,Z3200,Z3200⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,Z4720,Z194,Z194⟩,⟨Z1510,(R Z5808 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2569 113),(R Z6822 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3455⟩,⟨⟨(R u79 Z557 79),(R (R Z5103 u78 78) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1860,(R Z6084 u108 108),Z1860,Z1860⟩,⟨(R u63 Z2815 63),(R Z7338 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3690⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5313 u22 22) u86 86) u90 90),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2099,Z6460,Z2099,Z2099⟩,⟨(R u127 Z3062 127),(R Z7626 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3864⟩,⟨⟨(R Z1287 u73 73),(R (R Z5547 u36 36) u90 90),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u106 Z2379 106),Z6615,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3233 63),Z7706,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4798 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5853,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6863 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3506⟩,⟨⟨(R u79 Z659 79),(R (R Z5156 u36 36) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1901,Z6272,Z1901,Z1901⟩,⟨(R Z2881 u24 24),(R (R Z7378 u104 104) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3733⟩,⟨⟨Z978,(R (R (R Z5341 u22 22) u86 86) u96 96),Z978,Z978⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6504,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3106,Z7646,Z3106,Z3106⟩,Z4032⟩,⟨⟨Z1376,(R (R Z5715 u36 36) u96 96),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6648 u104 104) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7728 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4468,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1388,(R Z5738 u96 96),Z1388,Z1388⟩,⟨Z2471,Z6659,Z2471,Z2471⟩,⟨(R u63 Z3266 63),(R Z7734 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),(R Z4857 u96 96),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨(R Z1630 u24 24),Z5865,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,(R Z6868 u104 104),Z2656,Z2656⟩,Z3525⟩,⟨⟨(R Z692 u10 10),(R Z5170 u78 78),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1912,Z6282,Z1912,Z1912⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7389 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3745⟩,⟨⟨(R u18 Z986 18),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2192,Z6524,Z2192,Z2192⟩,⟨Z3119,Z7652,Z3119,Z3119⟩,(R (R (R Z4128 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4576 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z1430 76),(R Z5766 u36 36),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6691,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3317,(R Z7778 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),Z4890,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5991,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2695 u84 84),(R Z6985 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3617⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1975 u118 118),Z6336,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2965,(R Z7470 u104 104),Z2965,Z2965⟩,Z3793⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5378 u22 22) u36 36) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2300,(R Z6551 u108 108),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7672 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4214 u36 36) u84 84)⟩⟩,⟨⟨⟨Z139,Z4680,Z139,Z139⟩,⟨Z1494,(R Z5790 u38 38),Z1494,Z1494⟩,⟨Z2541,(R Z6774 u108 108),Z2541,Z2541⟩,⟨Z3378,(R Z7829 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z5078 u22 22) u36 36) u78 78) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1800,Z6052,Z1800,Z1800⟩,⟨(R u113 Z2744 113),(R Z7028 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5273 u36 36) u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2029,Z6440,Z2029,Z2029⟩,⟨Z3018,Z7584,Z3018,Z3018⟩,Z3832⟩,⟨⟨Z1235,(R (R Z5410 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨Z3213,(R Z7692 u108 108),Z3213,Z3213⟩,(R (R (R Z4276 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4758 u36 36) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R Z5813 u38 38),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z6829,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z5112 u78 78) u90 90),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6242,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2840 127),Z7343,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩,⟨⟨(R Z940 u17 17),(R (R (R Z5327 u22 22) u86 86) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u106 Z2110 106),(R Z6476 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3083,Z7634,Z3083,Z3083⟩,Z3878⟩,⟨⟨(R u18 Z1303 18),(R (R Z5555 u38 38) u90 90),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2388,Z6627,Z2388,Z2388⟩,⟨(R u127 Z3249 127),(R Z7714 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4316 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1393,(R Z5751 u96 96),Z1393,Z1393⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6667 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R Z7743 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z300,(R Z4863 u36 36),Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5910,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6925 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3566⟩,⟨⟨(R Z697 u10 10),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1919,(R Z6288 u118 118),Z1919,Z1919⟩,⟨(R u49 Z2929 49),Z7396,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3758⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2199,Z6532,Z2199,Z2199⟩,⟨(R Z3123 u108 108),(R Z7658 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4600 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1465,(R Z5776 u36 36),Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R Z6703 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R Z7802 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z368,Z4901,Z368,Z368⟩,⟨(R u106 Z1755 106),(R Z6004 u104 104),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2699 u84 84),Z6991,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3632⟩,⟨⟨(R u79 Z752 79),(R (R Z5231 u84 84) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,Z6404,Z1989,Z1989⟩,⟨Z2987,Z7478,Z2987,Z2987⟩,Z3800⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2313,Z6559,Z2313,Z2313⟩,⟨Z3182,(R Z7679 u108 108),Z3182,Z3182⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4696,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1499,(R Z5794 u38 38),Z1499,Z1499⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6782,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3395,(R Z7833 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5083 u22 22) u78 78) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1813,Z6064,Z1813,Z1813⟩,⟨(R Z2775 u22 22),Z7296,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5279 u38 38) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2050,Z6447,Z2050,Z2050⟩,⟨(R u127 Z3045 127),Z7591,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3848⟩,⟨⟨Z1247,(R Z5531 u90 90),Z1247,Z1247⟩,⟨Z2351,(R Z6596 u118 118),Z2351,Z2351⟩,⟨Z3222,Z7696,Z3222,Z3222⟩,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4778 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5823,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6833,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩,⟨⟨Z618,(R (R Z5146 u78 78) u96 96),Z618,Z618⟩,⟨(R Z1892 u38 38),Z6250,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z7350,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3706⟩,⟨⟨(R Z964 u84 84),(R (R (R (R Z5331 u22 22) u38 38) u86 86) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2167 106),(R Z6488 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3091,Z7639,Z3091,Z3091⟩,Z3882⟩,⟨⟨Z1343,(R Z5615 u36 36),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6635 u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7718 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4388 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4516 u36 36) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1398,(R (R Z5757 u36 36) u38 38),Z1398,Z1398⟩,⟨(R (R Z2505 u104 104) u108 108),Z6672,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),(R Z7753 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4867 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5966,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,Z6972,Z2678,Z2678⟩,Z3589⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1955,Z6304,Z1955,Z1955⟩,⟨(R u113 Z2946 113),Z7425,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3762⟩,⟨⟨Z1065,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1065,Z1065⟩,⟨(R Z2237 u108 108),Z6539,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z7663,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4612 u38 38),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1480,(R Z5780 u36 36),Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R Z6711 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R (R Z7818 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z5067 u78 78) u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1786 u36 36),Z6016,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z7008,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R Z5245 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2003,Z6411,Z2003,Z2003⟩,⟨Z2992,Z7569,Z2992,Z2992⟩,Z3814⟩,⟨⟨Z1181,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1181,Z1181⟩,⟨Z2326,Z6566,Z2326,Z2326⟩,⟨Z3195,(R Z7683 u118 118),Z3195,Z3195⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4706,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1504,(R Z5805 u38 38),Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6817,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3405⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z5087 u22 22) u78 78) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1847,Z6079,Z1847,Z1847⟩,⟨(R (R Z2779 u22 22) u38 38),Z7332,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3686⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5288 u84 84),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6454,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R (R Z7613 u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3860⟩,⟨⟨(R Z1283 u90 90),(R (R Z5543 u36 36) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6608,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3227 u118 118),Z7702,(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5828,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6837 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3498⟩,⟨⟨(R u15 Z630 15),(R (R Z5153 u36 36) u78 78),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨Z2862,Z7359,Z2862,Z2862⟩,Z3729⟩,⟨⟨(R u18 Z972 18),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6496,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3096,Z7643,Z3096,Z3096⟩,(R Z3996 u90 90)⟩,⟨⟨Z1370,(R (R Z5709 u36 36) u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6641 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7725 u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4408 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4568 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1405,(R Z5762 u36 36),Z1405,Z1405⟩,⟨(R u49 Z2514 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7762 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4873 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5982,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2685,(R Z6977 u108 108),Z2685,Z2685⟩,Z3613⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6316,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),Z7436,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3767⟩,⟨⟨(R Z1074 u86 86),(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2248,(R Z6544 u104 104),Z2248,Z2248⟩,⟨(R u127 Z3154 127),(R (R Z7668 u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4636,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1490,(R Z5784 u36 36),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z6724 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R (R Z5074 u22 22) u78 78) u86 86) u90 90),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1796,(R Z6024 u118 118),Z1796,Z1796⟩,⟨(R u49 Z2719 49),(R Z7019 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩,⟨⟨(R u15 Z766 15),(R (R Z5266 u84 84) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2024 u104 104),(R Z6424 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3003 106),Z7577,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3826⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5396 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2339,(R Z6576 u104 104),Z2339,Z2339⟩,⟨Z3201,(R Z7687 u118 118),Z3201,Z3201⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4726,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1512,(R Z5809 u38 38),Z1512,Z1512⟩,⟨(R u113 Z2570 113),(R Z6824 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3456⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R (R Z5104 u78 78) u90 90) u96 96),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6088,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2824 63),Z7339,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3691⟩,⟨⟨Z917,(R (R Z5314 u22 22) u86 86),Z917,Z917⟩,⟨(R Z2104 u42 42),Z6464,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z7629,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3866⟩,⟨⟨(R u18 Z1290 18),(R (R Z5548 u36 36) u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2380 106),Z6616,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3240 63),(R Z7707 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4816 u36 36) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5854,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3510⟩,⟨⟨(R u79 Z660 79),(R (R Z5160 u38 38) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1905,(R Z6274 u108 108),Z1905,Z1905⟩,⟨(R Z2883 u24 24),(R Z7379 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3735⟩,⟨⟨Z979,(R (R (R Z5342 u22 22) u36 36) u86 86),Z979,Z979⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6508 u104 104),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3108,(R Z7647 u108 108),Z3108,Z3108⟩,Z4048⟩,⟨⟨Z1377,(R (R Z5717 u38 38) u96 96),Z1377,Z1377⟩,⟨Z2454,(R Z6651 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3261 127),Z7729,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4436 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4470 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1389,(R Z5745 u96 96),Z1389,Z1389⟩,⟨Z2477,Z6660,Z2477,Z2477⟩,⟨(R u63 Z3267 63),Z7735,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z4859 u36 36) u38 38),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R Z1631 u24 24),Z5868,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2665,(R Z6875 u108 108),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R Z694 u10 10),(R Z5178 u78 78),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1913,Z6283,Z1913,Z1913⟩,⟨Z2912,(R Z7391 u108 108),Z2912,Z2912⟩,Z3746⟩,⟨⟨(R Z995 u24 24),(R (R Z5359 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2193,(R Z6527 u118 118),Z2193,Z2193⟩,⟨(R Z3120 u108 108),(R Z7655 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4136 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4584 u36 36),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5767 u36 36),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6692,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7786,Z3318,Z3318⟩⟩,⟨⟨Z353,Z4891,Z353,Z353⟩,⟨(R u106 Z1749 106),Z5992,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2696 u84 84),Z6986,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3618⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5225 u36 36) u84 84) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6340,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2969,(R Z7471 u104 104),Z2969,Z2969⟩,Z3794⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2303,(R Z6552 u108 108),Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z7673 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4216 u36 36) u84 84)⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨Z1495,(R Z5791 u38 38),Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6775,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R (R Z7830 u104 104) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z5079 u22 22) u38 38) u78 78) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1808,Z6056,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z7030 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R u79 Z793 79),(R (R Z5274 u36 36) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2038,(R Z6443 u118 118),Z2038,Z2038⟩,⟨(R u63 Z3024 63),Z7587,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3842⟩,⟨⟨Z1236,(R (R Z5411 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2345,Z6591,Z2345,Z2345⟩,⟨Z3215,Z7693,Z3215,Z3215⟩,(R (R (R Z4278 u22 22) u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5814 u38 38),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z6830,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3467⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z5114 u78 78) u90 90),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6244,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2841 127),(R Z7346 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3699⟩,⟨⟨(R Z941 u17 17),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 Z2112 106),Z6480,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3085,Z7635,Z3085,Z3085⟩,Z3879⟩,⟨⟨(R u18 Z1306 18),(R (R Z5558 u38 38) u90 90),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2391 106),Z6628,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3250 127),(R Z7715 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4336 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4508,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1394,(R (R Z5753 u36 36) u38 38),Z1394,Z1394⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6668 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),(R (R Z7749 u104 104) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4864 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5914,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6964 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3572⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,Z6290,Z1920,Z1920⟩,⟨(R u49 Z2932 49),Z7422,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3759⟩,⟨⟨(R Z1049 u17 17),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2229,Z6535,Z2229,Z2229⟩,⟨Z3124,Z7659,Z3124,Z3124⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4604 u38 38),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1470,(R Z5777 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R Z6704 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z7807,Z3324,Z3324⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R (R Z5057 u22 22) u78 78) u84 84) u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1761 u66 66),Z6008,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2700,Z6992,Z2700,Z2700⟩,Z3633⟩,⟨⟨(R u79 Z753 79),(R (R Z5232 u84 84) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,Z6406,Z1990,Z1990⟩,⟨(R Z2989 u42 42),(R Z7482 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3810⟩,⟨⟨(R u88 Z1162 88),(R (R (R Z5384 u22 22) u38 38) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2316,Z6560,Z2316,Z2316⟩,⟨Z3184,(R (R Z7680 u108 108) u118 118),Z3184,Z3184⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4698,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1500,(R Z5802 u38 38),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z6786 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R (R Z7846 u108 108) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5084 u22 22) u78 78) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1814,Z6068,Z1814,Z1814⟩,⟨(R (R Z2776 u22 22) u38 38),Z7321,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3670⟩,⟨⟨(R u18 Z878 18),(R (R Z5281 u38 38) u84 84),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6448,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),Z7596,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3849⟩,⟨⟨(R Z1259 u17 17),(R (R (R Z5532 u36 36) u90 90) u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2352,Z6599,Z2352,Z2352⟩,⟨(R Z3224 u118 118),Z7697,(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4780 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),Z5824,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6834 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨(R u15 Z619 15),(R (R Z5149 u36 36) u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1893 u38 38),Z6252,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R Z7351 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3725⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5334 u22 22) u86 86) u90 90),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2168 106),Z6492,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3093,Z7640,Z3093,Z3093⟩,Z3885⟩,⟨⟨Z1364,Z5645,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6636 u104 104) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7720,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4550 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1399,(R (R Z5758 u36 36) u38 38),Z1399,Z1399⟩,⟨(R u49 Z2509 49),(R Z6675 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7754 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4868 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2679,Z6973,Z2679,Z2679⟩,Z3591⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1957,Z6310,Z1957,Z1957⟩,⟨(R u113 Z2947 113),(R Z7427 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩,⟨⟨(R Z1070 u86 86),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2238 u108 108),Z6540,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z7664,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4616 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1481,(R Z5781 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2533 113),(R Z6712 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z7820 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5069 u78 78) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1787 u36 36),Z6018,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R Z7016 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z6412,Z2015,Z2015⟩,⟨(R u106 Z2994 106),(R Z7571 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3816⟩,⟨⟨(R u88 Z1218 88),(R (R (R Z5388 u22 22) u38 38) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2329,Z6567,Z2329,Z2329⟩,⟨Z3196,Z7684,Z3196,Z3196⟩,(R (R (R Z4259 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4708,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1506,(R Z5806 u38 38),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6818,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3451⟩,⟨⟨(R u79 Z555 79),(R (R Z5088 u78 78) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1848,Z6080,Z1848,Z1848⟩,⟨Z2806,Z7333,Z2806,Z2806⟩,Z3688⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5301 u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2083,Z6455,Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7617 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3861⟩,⟨⟨(R (R Z1285 u73 73) u90 90),(R (R Z5545 u36 36) u90 90),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R u106 Z2375 106),(R Z6611 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3228 u118 118),Z7704,(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,(R (R (R Z4790 u22 22) u38 38) u86 86),Z244,Z244⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5833,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6838,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩,⟨⟨(R u15 Z634 15),(R (R Z5154 u36 36) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1899,(R Z6266 u104 104),Z1899,Z1899⟩,⟨Z2871,(R Z7363 u104 104),Z2871,Z2871⟩,Z3730⟩,⟨⟨(R u18 Z973 18),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6497,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3097,Z7644,Z3097,Z3097⟩,(R Z4016 u38 38)⟩,⟨⟨Z1371,(R (R Z5713 u36 36) u96 96),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6644 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z7726 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4412 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4570 u36 36),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1407,(R Z5763 u36 36),Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z7768 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4874 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5984,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2687,Z6979,Z2687,Z2687⟩,Z3614⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1972 u104 104),(R Z6324 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2956 113),Z7441,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3769⟩,⟨⟨Z1075,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1075,Z1075⟩,⟨(R (R Z2263 u36 36) u42 42),Z6545,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z7669 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4648,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1491,(R Z5785 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R (R Z7826 u104 104) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5075 u22 22) u78 78) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1797,Z6027,Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),Z6428,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3005 106),Z7578,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3829⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5403 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2341,Z6580,Z2341,Z2341⟩,⟨Z3203,Z7688,Z3203,Z3203⟩,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4728,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1513,(R Z5810 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2575 113),Z6826,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3458⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R (R Z5106 u38 38) u78 78) u90 90),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6092,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z7340,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3692⟩,⟨⟨Z922,(R (R Z5315 u22 22) u86 86),Z922,Z922⟩,⟨(R Z2107 u42 42),(R Z6468 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,Z7631,Z3068,Z3068⟩,Z3868⟩,⟨⟨(R u18 Z1293 18),(R (R Z5550 u36 36) u90 90),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2382,Z6620,Z2382,Z2382⟩,⟨(R u63 Z3244 63),Z7709,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4839 u36 36),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1627 u24 24),Z5856,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6865 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3517⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z5161 u38 38) u78 78),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨Z1906,(R Z6276 u108 108),Z1906,Z1906⟩,⟨(R Z2884 u24 24),(R Z7380 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3737⟩,⟨⟨Z980,(R (R Z5348 u22 22) u86 86),Z980,Z980⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6512,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3112,Z7649,Z3112,Z3112⟩,(R (R Z4122 u78 78) u84 84)⟩,⟨⟨Z1381,(R (R Z5721 u38 38) u96 96),Z1381,Z1381⟩,⟨Z2465,(R Z6652 u104 104),Z2465,Z2465⟩,⟨(R u127 Z3263 127),(R Z7730 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26075 ok26075)
