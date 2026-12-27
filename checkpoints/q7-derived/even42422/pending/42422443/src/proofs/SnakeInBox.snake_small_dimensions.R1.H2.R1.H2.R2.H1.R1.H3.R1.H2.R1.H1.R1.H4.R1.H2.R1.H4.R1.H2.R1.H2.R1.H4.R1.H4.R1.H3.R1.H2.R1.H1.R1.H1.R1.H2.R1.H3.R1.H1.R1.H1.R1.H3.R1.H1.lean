import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 81367081992212) (lf 57349)) (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 819750793317351470) (lf 1581247) (lf 1581247)) (node (lf 1876165) (lf 114355585286180) (lf 1876165) (lf 1876165))) (node (node (lf 11342520455) (lf 3473761) (lf 882806686598234148) (lf 11342520455)) (node (lf 12349415560) (lf 9150566924451595370512) (lf 12349415560) (lf 12349415560)) (node (lf 99740291233317385788735498) (lf 105565330604086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695729) (lf 122610311200816) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059465) (lf 1335320) (lf 8707664936990316838954) (lf 114908697059465)) (node (lf 62126769446929) (lf 113256140750872) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820755) (lf 138555109113976) (lf 6241820755) (lf 6241820755)) (node (lf 17249018041) (lf 111057654505546) (lf 17249018041) (lf 17249018041))) (node (node (lf 84626873552489231146975240) (lf 1135009371618508858) (lf 8707809059874974351416) (lf 84626873552489231146975240)) (node (lf 136902151184567) (lf 7084333443002902364200) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555817045) (lf 1004406080392364044) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 8707529812508821061644) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204359) (lf 3473723) (lf 8707691946493453205524) (lf 1204359)) (node (lf 6509830169) (lf 9297915697060171284496) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231151776) (lf 113261375242286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044840) (lf 14965669926) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624270987) (lf 3408241) (lf 1062958370958917668) (lf 13624270987)) (node (lf 3288686605) (lf 92362466721816) (lf 3288686605) (lf 3288686605)) (node (lf 131405666967755) (lf 12483035194) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896979) (lf 936846585403932722) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 10940022812) (lf 97863514603568) (lf 10134659219)) (node (lf 31339638579237) (lf 136347495694360) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804037) (lf 1080981565830070358) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 120953259155548) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 786467) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 1134999473396023336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 860280997248581652) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 846753699786440716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 103358119854116) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 954842291477315600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369674949) (lf 12214255668) (lf 15369674949) (lf 15369674949)) (node (lf 9224444023324234301610) (lf 6980100134) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3359103) (lf 101158828245030) (lf 1171471)) (node (lf 7315169293) (lf 1080959575597105176) (lf 7315169293) (lf 7315169293)) (node (lf 62127843434513) (lf 9150539929242110165056) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980533461) (lf 990895278490615868) (lf 16980533461) (lf 16980533461))) (node (node (lf 46732801187861) (lf 1080956277062393896) (lf 1062952873400696880) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1080949679992504348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 122604673613832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980484317) (lf 74770012209160) (lf 16980484317) (lf 16980484317))) (node (node (lf 103914654638229) (lf 1080981569252753494) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575931) (lf 8043645199630836695080) (lf 4362575931) (lf 4362575931)) (node (lf 8657838161) (lf 1004417076045676564) (lf 8657838161) (lf 8657838161)) (node (lf 3195157) (lf 936825693676109836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79187223900077411688054791) (lf 3178833) (lf 93465468026916) (lf 79187223900077411688054791)) (node (lf 57728185999399) (lf 113259361976336) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027382981) (lf 14630469684) (lf 14027382981) (lf 14027382981)) (node (lf 7584210991) (lf 1062972119015325738) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 107759119400998) (lf 13892968591)) (node (lf 7583703087) (lf 1116992771199516696) (lf 7583703087) (lf 7583703087)) (node (lf 102158438002440724053245970) (lf 136353669906516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 107764958167108) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691192343) (lf 864791194952532022) (lf 1062963868517138480) (lf 3691192343)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 1062972116733624328) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 909801896485978120) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 79168327057424) (lf 270359) (lf 270359)) (node (lf 68723570810909) (lf 7896161319033439420456) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 12818186276) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 8707709956493916209164) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548869) (lf 3162419) (lf 8707628896098669903892) (lf 548869)) (node (lf 1237135) (lf 6420223621556246741008) (lf 1237135) (lf 1237135)) (node (lf 1581121) (lf 95663954493486) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 122609640030244) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342585993) (lf 3162467) (lf 882808885621522468) (lf 11342585993)) (node (lf 32438747488267) (lf 9298239956233342550032) (lf 32438747488267) (lf 32438747488267)) (node (lf 981897982089117834) (lf 9150449851752004452406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111225898279995991999184944) (lf 129749620351024) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114909770817673) (lf 117660831105048) (lf 7305757423382114566186) (lf 114909770817673)) (node (lf 63225610018867) (lf 116554675683352) (lf 63225610018867) (lf 63225610018867)) (node (lf 51132995624981) (lf 1117005965339394126) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 1062972121162809418) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 981890282822516800) (lf 8707773033276978577468) (lf 3959644179)) (node (lf 1116998273120780456) (lf 7895990182247599030312) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725718605853) (lf 1004413776973873164) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657838145) (lf 828739301008506892) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3375425) (lf 8117450179329202356244) (lf 1335435)) (node (lf 10805813393) (lf 7084333429808762830864) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 105015977410598) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3506545) (lf 1062963868517138468) (lf 1155085)) (node (lf 7315218469) (lf 927833887449874456) (lf 7315218469) (lf 7315218469)) (node (lf 131405532717255) (lf 113262583201856) (lf 131405532717255) (lf 131405532717255)) (node (lf 13651140118578511626290) (lf 122607492726834) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 891813885987192880) (lf 12013723795)) (node (lf 29140480991253) (lf 92369446043676) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 1117024657037197408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14020102025499227422780) (lf 129749620686943) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51131384569877) (lf 16107462768) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393267) (lf 7896026211044618059816) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 860285395295158292) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178761) (lf 6789167508031340363788) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 115454224154660) (lf 9463472261)) (node (lf 56628540203047) (lf 8855256889685120040976) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834057990151) (lf 1080963973643681844) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389533805) (lf 105014769352746) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301739535) (lf 3506559) (lf 111055640854566) (lf 5301739535)) (node (lf 26941189349415) (lf 116553870114840) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513271053890756624) (lf 9150666030031676768320) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980418773) (lf 1062972120223285308) (lf 16980418773) (lf 16980418773))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 990899676335603760) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 9150404801462079504412) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167513) (lf 801715506838388744) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513899808129212) (lf 74773770305544) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719763613) (lf 119857706958938) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 9298023796645367906344) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 1062926485121531916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 103358119936036) (lf 13355835527)) (node (lf 57727649128485) (lf 9664462864) (lf 57727649128485) (lf 57727649128485)) (node (lf 13960265924) (lf 16912449588) (lf 13960265924) (lf 13960265924)) (node (lf 16175194343) (lf 105015977410608) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 981874338628845584) (lf 115455700910118) (lf 26939175854093)) (node (lf 35737416622097) (lf 963875879145439256) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 131955757547606) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130743) (lf 1062957271447494724) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 1062970465587003440) (lf 14429642899)) (node (lf 66524279136281) (lf 8043735265026314502172) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626206978075) (lf 122604942032908) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056383) (lf 1062924286098276360) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 9663873040) (lf 221199) (lf 221199)) (node (lf 139100906021021) (lf 9298113868637915480104) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 122607492284452) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 8707854071681992327180) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 882786895388868628) (lf 155659)) (node (lf 1826959) (lf 7084306408210998558736) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 8855274920576303972398) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 135255904018630) (lf 12818645028) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 2885787659) (lf 3211625) (lf 990895278289027108) (lf 2885787659)) (node (lf 129205167022219) (lf 819740897712504856) (lf 129205167022219) (lf 129205167022219)) (node (lf 1695823) (lf 136351656640566) (lf 1695823) (lf 1695823)) (node (lf 141303419347153) (lf 1004403883919212594) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936836693155233932) (lf 131954482479128) (lf 8707709972986590625834) (lf 936836693155233932)) (node (lf 102816619585683) (lf 981902372551442456) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704818709) (lf 8855401042256591503444) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 114356189388880) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 13825761358) (lf 8707854098070271393852) (lf 10537361547)) (node (lf 136352328261800) (lf 819747494782468136) (lf 136352328261800) (lf 136352328261800)) (node (lf 68725718556701) (lf 1062954524816015372) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018097) (lf 909804095509135372) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 8707800032884510294036) (lf 7158066364012550996100)) (node (lf 1335331) (lf 7895990169053459496976) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 963865984212058158) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 108864469516326) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720907) (lf 3375481) (lf 120953259130916) (lf 86321394720907)) (node (lf 4094042149) (lf 92365419511832) (lf 4094042149) (lf 4094042149)) (node (lf 8781650092566125297862) (lf 12885688384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990835) (lf 882810542673657912) (lf 1990835) (lf 1990835))) (node (node (lf 14161436819) (lf 864783498371137576) (lf 101162049536048) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 8855220867485170778140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839052823) (lf 14966128703) (lf 5839052823) (lf 5839052823)) (node (lf 16980599021) (lf 630578717843881992) (lf 16980599021) (lf 16980599021))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 7084387486198430908456) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 882810540257738772) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 765688909446594572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 93461709930532) (lf 13221601413)) (node (lf 1384489) (lf 105562780467216) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 954868679756480564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 882810541734133802) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 107212047581200) (lf 6979715110) (lf 9731956875)) (node (lf 131403384971407) (lf 131948911951896) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 13825212494) (lf 16174948497) (lf 16174948497)) (node (lf 136355684057300) (lf 1004413780731969604) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 117108525670533) (lf 113260637044788) (lf 108858631045168) (lf 117108525670533)) (node (lf 1107989974287310998) (lf 105563585773596) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120967253) (lf 882780300131205128) (lf 8120967253) (lf 8120967253)) (node (lf 1007727) (lf 846751500763185160) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730829) (lf 136350381572192) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575925) (lf 119858042454056) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 1062954525352886292) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 7231952416195958210572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3211609) (lf 114354578391076) (lf 22541666230281)) (node (lf 31339370061833) (lf 927820694518611984) (lf 31339370061833) (lf 31339370061833)) (node (lf 13960249480) (lf 116554675683380) (lf 13960249480) (lf 13960249480)) (node (lf 16040943791) (lf 122608700391472) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 1116999919636250640) (lf 846770192460939306) (lf 44531361882121)) (node (lf 3288670225) (lf 13825064984) (lf 3288670225) (lf 3288670225)) (node (lf 120410953375891) (lf 131956025983066) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 1004418178912763974) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 12483584058) (lf 7674692309255023198258) (lf 963870385950048390)) (node (lf 31339638497305) (lf 8043744272225569259548) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139083) (lf 1004396184787566604) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 846751503716155400) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 981863889643962384) (lf 516111) (lf 516111)) (node (lf 1135012671898730652) (lf 9298122875837170237480) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 107764957872164) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 81367081975828) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 81370840170516) (lf 1204357)) (node (lf 4362346525) (lf 7895963147455695224848) (lf 4362346525) (lf 4362346525)) (node (lf 141300197728441) (lf 7896071250339426730030) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642281) (lf 129749620613156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3342697) (lf 945863679390810148) (lf 10403029131)) (node (lf 1053944578863022218) (lf 85768349646872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 9150666024534118629430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731837136) (lf 882803389875388466) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422724115) (lf 89620667072540) (lf 828760191729549360) (lf 3422724115)) (node (lf 1089973376620322978) (lf 119853210615832) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 1135023662652194900) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315707) (lf 115455701016658) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 14362001443) (lf 8707809066472044118084) (lf 14698111123)) (node (lf 67623924949035) (lf 954855485616848936) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441811996) (lf 122605478903828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3162371) (lf 76972793561100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 93461307244580) (lf 2483101701)) (node (lf 1400995) (lf 9297942718657935556624) (lf 1400995) (lf 1400995)) (node (lf 1459212463387459588) (lf 9298239972726016966702) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943787) (lf 122609505796134) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174300680324) (lf 3375485) (lf 846770192460890150) (lf 79174300680324)) (node (lf 7315365937) (lf 95661001654296) (lf 7315365937) (lf 7315365937)) (node (lf 8781650092016033906830) (lf 8855365002464456196160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1004410481660166204) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509587) (lf 92365419511843) (lf 909830483788398640) (lf 46731190509587)) (node (lf 31339772796967) (lf 864776894657495068) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 105012487553032) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067180221) (lf 666607514057605128) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230805) (lf 963886879429279828) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 105564391079976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 846753699786522636) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 891806189405683748) (lf 4764803079)) (node (lf 57727112241189) (lf 864770299735310352) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1116998268757737524) (lf 15503909063) (lf 15503909063)) (node (lf 138554371817700) (lf 1004413778987139114) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 101162049536038) (lf 11745222795)) (node (lf 130854635823246) (lf 12214255640) (lf 130854635823246) (lf 130854635823246)) (node (lf 63228026216531) (lf 117661971955796) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 1004418178778546244) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558232961156) (lf 10939531316) (lf 1062960569982206000) (lf 116558232961156)) (node (lf 31339772813353) (lf 116558702215196) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248956272724) (lf 945830694914506760) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2105595) (lf 6936741458422261956616) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 1135043456478969976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389140541) (lf 138549740404776) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 6375653412) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 7305757406889440149516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098951421958) (lf 3318163) (lf 129749620228132) (lf 9740061028098951421958)) (node (lf 12349415560) (lf 9150539902853831098384) (lf 12349415560) (lf 12349415560)) (node (lf 12175328519692063694914) (lf 131948912312372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 114355585286192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 10939170840) (lf 93465468076074) (lf 82209907429036952849072136)) (node (lf 7583703057) (lf 786456) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 16643981408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8658034793) (lf 1062958370959122502) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677893641) (lf 981886984287633466) (lf 8707709980683172020280) (lf 1677893641)) (node (lf 66524816023593) (lf 9150566931048665137180) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675162) (lf 860285394758287372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 666609713080860684) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 1134986279256260624) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 1116985074618466344) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 122608834625572) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 945837291111481364) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 846758097832951828) (lf 90117)) (node (lf 1269903) (lf 7822122127965194256400) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 837765192095268910) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 122609505796132) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3490145) (lf 891813885987192868) (lf 92918464454789)) (node (lf 1400875) (lf 1080943082923098128) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 7822284278442500816950) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722499121) (lf 12818645040) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520417976457) (lf 1597464) (lf 6936804527508742930474) (lf 88520417976457)) (node (lf 91882494649641645491159056) (lf 1080977167783411736) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933445) (lf 954876377143345230) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 122609103339594) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269787) (lf 12886237248) (lf 1062950674377801784) (lf 1269787)) (node (lf 136901614297257) (lf 95668786282536) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 882810539720867852) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 76968364376076) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335431) (lf 3506491) (lf 7674692292762348781588) (lf 1335431)) (node (lf 4362346513) (lf 783705503489703952) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 116559910174766) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028456) (lf 105015306240038) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476885643) (lf 3441009) (lf 111057654333476) (lf 11476885643)) (node (lf 7315267627) (lf 819747494782369816) (lf 7315267627) (lf 7315267627)) (node (lf 114912858300559) (lf 136351925076026) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 927831143905607708) (lf 1062947375842476080) (lf 10403094675)) (node (lf 31339638579221) (lf 1117024657037197336) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 1117010363385905238) (lf 121510330671253) (lf 121510330671253)) (node (lf 68726792364093) (lf 122610311299164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 1335392) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 7084369471799921393704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944788) (lf 1004396185324437524) (lf 138553297944788) (lf 138553297944788)) (node (lf 3326211) (lf 76972793577484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 107756703236132) (lf 2483200005)) (node (lf 30239724216359) (lf 79171280076816) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295801989) (lf 954863182198259764) (lf 14295801989) (lf 14295801989)) (node (lf 1941613) (lf 14966128678) (lf 1941613) (lf 1941613))) (node (node (lf 1140973579) (lf 3383707) (lf 103358119936038) (lf 1140973579)) (node (lf 7315365901) (lf 100059182432280) (lf 7315365901) (lf 7315365901)) (node (lf 62128917192721) (lf 963875879816708160) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582629) (lf 1004423675799896124) (lf 16980582629) (lf 16980582629))) (node (node (lf 83417800140907063963435012) (lf 1116985077504344104) (lf 891820483057057840) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 1134992876326256668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 74771018940424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980484285) (lf 828737101985251336) (lf 16980484285) (lf 16980484285))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 864783493874843688) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 945837291984273428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 945832893065068556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 1062942977795899428) (lf 9597689991)) (node (lf 57727112241161) (lf 116557896908816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13356277897) (lf 786484) (lf 13356277897) (lf 13356277897)) (node (lf 7449960495) (lf 105015306240048) (lf 7449960495) (lf 7449960495))) (node (node (lf 7600842263877932630150) (lf 954852740864573456) (lf 111057654333478) (lf 7600842263877932630150)) (node (lf 35737416622121) (lf 12482723864) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020455122562727954) (lf 138552693194836) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 107759119622212) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 927841589735833654) (lf 990907372917112880) (lf 3691175955)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 860268902083624972) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 936823494652854280) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 819734300642705424) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 954855486422417448) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 14965669924) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8707745985290935238668) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3195187) (lf 801722100888240148) (lf 90119)) (node (lf 1564823) (lf 756683905725431824) (lf 1564823) (lf 1564823)) (node (lf 35738222010417) (lf 1080959575597154350) (lf 35738222010417) (lf 35738222010417)) (node (lf 6912794663) (lf 120959097602084) (lf 6912794663) (lf 6912794663))) (node (node (lf 756683911430455428) (lf 3309923) (lf 891816085010481188) (lf 756683911430455428)) (node (lf 102816082649227) (lf 9298275985030361579536) (lf 102816082649227) (lf 102816082649227)) (node (lf 1053955576127045770) (lf 116560447045686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111225898279995991998988336) (lf 129755190755376) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 720655664502898824) (lf 119857706909720) (lf 7453331375972059414570) (lf 720655664502898824)) (node (lf 63225878470707) (lf 1080980466318344216) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 9150666037728258162766) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332443) (lf 945870277333106768) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107127827) (lf 105564055797824) (lf 936852083566051388) (lf 6107127827)) (node (lf 136352328261814) (lf 783718700582027304) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057749) (lf 1004418175020449804) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050873) (lf 846753699786424332) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3408193) (lf 8707745989688981749780) (lf 1597579)) (node (lf 12953329821) (lf 95667175669776) (lf 12953329821) (lf 12953329821)) (node (lf 680003) (lf 136351119769646) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 122608163455014) (lf 8255266891) (lf 8255266891))) (node (node (lf 15944059559947) (lf 3539313) (lf 990907372917112868) (lf 15944059559947)) (node (lf 4093992973) (lf 954855485616750616) (lf 4093992973) (lf 4093992973)) (node (lf 113813078204559) (lf 116561118134336) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023667) (lf 1062954527366152242) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 92369915904040) (lf 909828284765110320) (lf 14161207443)) (node (lf 33538930286629) (lf 7822176177757792567324) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 9298276037806919712880) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 129757338239080) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 16644333688) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399583387) (lf 819747497601056808) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297895580) (lf 801722103908155412) (lf 138553297895580) (lf 138553297895580)) (node (lf 3211529) (lf 6936741460621285212172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 120952453382180) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 9150404794865009737744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504854511682) (lf 1116992771199516724) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 860285396771553322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3539327) (lf 114354578391078) (lf 5301723147)) (node (lf 25841409253391) (lf 117653515960344) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948559) (lf 116562057658446) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461781422292) (lf 891820484734795844) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 83418980840616371454885892) (lf 100066497314868) (lf 107759119401008) (lf 83418980840616371454885892)) (node (lf 135802102669463) (lf 7084387479601361141788) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967255) (lf 1004400582565707784) (lf 8120967255) (lf 8120967255)) (node (lf 1056891) (lf 1062924286098178056) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 1080983768276009050) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124061) (lf 113260972589096) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 6936777489418304241676) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 107756703318052) (lf 13355901063)) (node (lf 31338833158153) (lf 131951059927056) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362498449544) (lf 113256140750900) (lf 114362498449544) (lf 114362498449544)) (node (lf 16175194319) (lf 122608163455024) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854089) (lf 89619862126608) (lf 120953259130918) (lf 26939175854089)) (node (lf 62126769446959) (lf 105559559241752) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 136353804124246) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880279) (lf 1062972120760156228) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1116992774085738550) (lf 129749620686896) (lf 12282159239)) (node (lf 35737953542185) (lf 954848889352650780) (lf 35737953542185) (lf 35737953542185)) (node (lf 50033349713947) (lf 105012756004876) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 7674647250169005228040) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 927820693310210064) (lf 778267) (lf 778267)) (node (lf 139101174472861) (lf 963862685677174824) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 105015708942372) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 1062926485121990668) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 891794094777827348) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 92368640737296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288176160) (lf 105564793733166) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528037642343) (lf 6980100132) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3228009) (lf 103361072824356) (lf 5033271307)) (node (lf 837765199679471754) (lf 864776894657298456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 8855392018564662329398) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837136) (lf 860290894866645042) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936836693155233928) (lf 136350381572120) (lf 8707746001783609655338) (lf 936836693155233928)) (node (lf 133602945163411) (lf 117654187327512) (lf 133602945163411) (lf 133602945163411)) (node (lf 51132995510293) (lf 981901273442500692) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 122609505992784) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 14227767331) (lf 1062952873401057340) (lf 12550643867)) (node (lf 1531963) (lf 864783491727261736) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 1062972117002059788) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018049) (lf 936825693676011532) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3522881) (lf 8117513229723985657876) (lf 1089541)) (node (lf 303139) (lf 783705506442493968) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8855401021365870575662) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 122608834625574) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3449251) (lf 1062970465587003428) (lf 86321394720901)) (node (lf 3288637453) (lf 1080956277062172696) (lf 3288637453) (lf 3288637453)) (node (lf 8191291231262545068174) (lf 131954281152576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 122607895380024) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 1062950674377408560) (lf 7748434236364146507923)) (node (lf 11363464596172608782372) (lf 9150368772665060474908) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164807) (lf 1004379691844468744) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599005) (lf 6789032397843495747592) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736230924) (lf 113260637192270) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 102265856147496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 882786897200971796) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 8707628891700623392780) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 828755793682972708) (lf 13221666949)) (node (lf 26940786663461) (lf 7600923328666862616592) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 963875879145439284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 882798991828877354) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 129749620228134) (lf 9731956871)) (node (lf 104465350082702) (lf 136347495333912) (lf 104465350082702) (lf 104465350082702)) (node (lf 131955422773392) (lf 131955220676686) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554707312852) (lf 936856481008582724) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 85771907383428) (lf 116559171977268) (lf 1062958370958917680) (lf 85771907383428)) (node (lf 1107989974220161174) (lf 7822284264148849655836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256153) (lf 1004410478170505224) (lf 6510256153) (lf 6510256153)) (node (lf 1007711) (lf 74773770321928) (lf 1007711) (lf 1007711))) (node (node (lf 6936696433977169445004) (lf 138549404860512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 11275075624) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 1062930883168428052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 828739304229896204) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9739988966106397196292) (lf 3277145) (lf 115454224236580) (lf 9739988966106397196292)) (node (lf 57728186064937) (lf 8855364976076177129488) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 1080980466318344244) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 108858027065392) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398541) (lf 1134996725959720976) (lf 882798990016774186) (lf 44533509398541)) (node (lf 7583703081) (lf 14227767320) (lf 7583703081) (lf 7583703081)) (node (lf 133605092909203) (lf 136354072559706) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 990900776048754758) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 927843788759089210) (lf 8117414167024857743410) (lf 1677910037)) (node (lf 66524279119913) (lf 963856088607408156) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 105012756086796) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 8707709954294892953608) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 79171279847440) (lf 778255) (lf 778255)) (node (lf 1135012671898730652) (lf 981877084186689576) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 107758515421220) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 846758097832935444) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1062930883168043028) (lf 1335429)) (node (lf 6509830173) (lf 756683908678221840) (lf 6509830173) (lf 6509830173)) (node (lf 869299194305118368) (lf 864786792409727022) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044900) (lf 129757338239012) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3244397) (lf 990899676335603748) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1080949679992307736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 105565599039546) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541456) (lf 1004410480989077554) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 846774590507466800) (lf 5570207763)) (node (lf 1089971177395601554) (lf 1080983764853276696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14295916741) (lf 9150666041026793046100) (lf 14295916741) (lf 14295916741)) (node (lf 16846250203) (lf 122609640210514) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 14362894422) (lf 1062957271447568452) (lf 12550627467)) (node (lf 67623924883483) (lf 963862685005807656) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766869) (lf 105013292875796) (lf 139103053766869) (lf 139103053766869)) (node (lf 3187075) (lf 1062926485121433612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 3221536804) (lf 4630585349)) (node (lf 1466531) (lf 819734300642934800) (lf 1466531) (lf 1466531)) (node (lf 1459221259480481796) (lf 9298276001523035996206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 122609640030246) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798154) (lf 3391869) (lf 93465468026918) (lf 85771571798154)) (node (lf 7315267597) (lf 819750793317302296) (lf 7315267597) (lf 7315267597)) (node (lf 1712209) (lf 7896161332227578953792) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 891816086688284732) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 92369916264488) (lf 936852081955274800) (lf 29139004497941)) (node (lf 30239992635415) (lf 10469408796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 74773166325768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050861) (lf 666607514862911496) (lf 17249050861) (lf 17249050861))) (node (node (lf 103914386186381) (lf 116559172075604) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 7600923341861002149928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 882782497342357516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 909820588183601188) (lf 4764852231)) (node (lf 31339370061863) (lf 8855301925681393827856) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430036103) (lf 13825065012) (lf 14430036103) (lf 14430036103)) (node (lf 138554573168868) (lf 1004418177033715754) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 1062950674377408550) (lf 13892706443)) (node (lf 3288719401) (lf 954863182198259736) (lf 3288719401) (lf 3288719401)) (node (lf 50033618214931) (lf 119860995244116) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 990899682979577924) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 131952334995508) (lf 945870276460675120) (lf 954848892909928580)) (node (lf 31339772813337) (lf 117658213859356) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145634328) (lf 990866691188293640) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2105591) (lf 801715503818473480) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 702640708586242064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 927833888658145320) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 14965588004) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 7453331359479384997900) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098951421956) (lf 3375457) (lf 936846584397053988) (lf 9740061028098951421956)) (node (lf 1507497) (lf 963849491537641488) (lf 1507497) (lf 1507497)) (node (lf 12175256455500754599946) (lf 138546787385396) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 115455096930352) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 100066497314840) (lf 1062942977795948586) (lf 82209907429036952849055752)) (node (lf 35737416572945) (lf 16107044888) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206032956583854226) (lf 16912449632) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121032761) (lf 1062972120894373958) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410069) (lf 102265520914490) (lf 8707746009480191049784) (lf 3825410069)) (node (lf 66524816023577) (lf 9150666010240467468316) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029609626) (lf 1004400582834143244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067553) (lf 666609713886167052) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 6198808649475800924176) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 1134999473396383784) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 111057050353700) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 990873288056274964) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 765693303735009300) (lf 155653)) (node (lf 1564827) (lf 8855139796094808195088) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 11677368366) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 115461539381284) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3514795) (lf 101162049536036) (lf 9731907717)) (node (lf 3959808043) (lf 1116971880478933008) (lf 3959808043) (lf 3959808043)) (node (lf 120410416439435) (lf 864791190456238134) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129454063665) (lf 6980100144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697043081) (lf 116559171977240) (lf 8707691958588081111082) (lf 114908697043081)) (node (lf 1466419) (lf 963886874261880856) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 963883576398102606) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 1062960575552520266) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 927847087293972544) (lf 8707746011679214305340) (lf 3959660571)) (node (lf 136902151184553) (lf 7600842277067709333544) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555816989) (lf 1004410478438940684) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 765688905285795852) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597575) (lf 3522875) (lf 8707709960891962720276) (lf 1597575)) (node (lf 6509830161) (lf 6715398548333900709904) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 119858445107246) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 122607492284454) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3457393) (lf 1062960569982205988) (lf 13624500363)) (node (lf 4093992997) (lf 864783491727163416) (lf 4093992997) (lf 4093992997)) (node (lf 131405666967751) (lf 138550948364346) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255332403) (lf 1004423675128807474) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 846777889042399280) (lf 12013707411)) (node (lf 33538661834789) (lf 1135043453861691416) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832803989) (lf 9150666042126304673878) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227553884) (lf 1062970465587028060) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 33537050976269) (lf 786499) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 100066832859176) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510666338460) (lf 105013292957716) (lf 121510666338460) (lf 121510666338460)) (node (lf 3350935) (lf 1062926485121449996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 111055640772644) (lf 4630683653)) (node (lf 30239321546759) (lf 1080943082922737680) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026937276495052932) (lf 963870381587218484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584194667) (lf 129755190755366) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140973575) (lf 3408255) (lf 107756703318054) (lf 1140973575)) (node (lf 11068532865974057385996) (lf 105557411659800) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1513271053890756686) (lf 8855401031261475225664) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980582613) (lf 122608163815484) (lf 16980582613) (lf 16980582613))) (node (node (lf 83418980732527781374738436) (lf 1116999921246863400) (lf 936856480001851440) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 7084369465202851627036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272597) (lf 74773166424072) (lf 6510272597) (lf 6510272597)) (node (lf 16980353213) (lf 846751500763168776) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914654638221) (lf 1117010366271782998) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094124085) (lf 8855301938875533361192) (lf 4094124085) (lf 4094124085)) (node (lf 843877) (lf 1004418175557320724) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 990868890009862156) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 97859890708516) (lf 10134560903)) (node (lf 31339370061861) (lf 117657408552976) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027382921) (lf 16107044916) (lf 14027382921) (lf 14027382921)) (node (lf 7449731119) (lf 122607492284464) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 963859940119330832) (lf 114356189265958) (lf 1187857)) (node (lf 26941189333009) (lf 12885426200) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222074355730) (lf 119861129461846) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 122608700686404) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 954863187500105782) (lf 1062964968028782640) (lf 5838921751)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626206978123) (lf 1004384090159480844) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 990866690986606600) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 837748699420622864) (lf 778273) (lf 778273)) (node (lf 106115557187741) (lf 8855392010868080934952) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 105015306240036) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 8707754992490189996044) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 828743699055116308) (lf 155655)) (node (lf 1826967) (lf 6715371526736136437776) (lf 1826967) (lf 1826967)) (node (lf 96716463925156082222497824) (lf 7822239238048180518958) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911047) (lf 120952655151140) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3342691) (lf 909830483788398628) (lf 1138699)) (node (lf 129205167055019) (lf 756690501989793816) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173196812426) (lf 12214599734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991730552880) (lf 129749620613168) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674566190327676371080) (lf 10939531288) (lf 7674692304856976687146) (lf 7674566190327676371080)) (node (lf 92487031301390908245950482) (lf 1117009263874179096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820741) (lf 8043744303011894837332) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 1004418179583852624) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 1080969474624847936) (lf 8707800054874742849596) (lf 6107389979)) (node (lf 136351858475176) (lf 8855220874082240544808) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 1004423672578670604) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 882782497342259212) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3440961) (lf 8707754996888236507156) (lf 1335443)) (node (lf 12953329809) (lf 7600842263873569800208) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 927837187193028654) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 107764957872166) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3391859) (lf 115455700910116) (lf 1946296333)) (node (lf 7315365931) (lf 963862685005709336) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717199) (lf 117660629778496) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056435) (lf 1062972119552196658) (lf 2056435) (lf 2056435))) (node (node (lf 12013756563) (lf 819747502097350696) (lf 936849882931986480) (lf 12013756563)) (node (lf 31339638464533) (lf 8855193845887406506012) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151175) (lf 122605479125012) (lf 5839151175) (lf 5839151175)) (node (lf 14020088513050138345532) (lf 5460866824533992112136) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85835946946058649289785356) (lf 16644595832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 8855256902879259574312) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 860290892853379092) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 6979633188) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8855274904083629555728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 954865381221548084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 1004400584847409194) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723143) (lf 10939293748) (lf 115454224236582) (lf 5301723143)) (node (lf 91277957943850287122169870) (lf 119852807651352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 117661569302606) (lf 14027448465) (lf 14027448465)) (node (lf 138555110080740) (lf 1004411581708681284) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 83418980840616371656237060) (lf 102265520603188) (lf 1062957271447273520) (lf 83418980840616371656237060)) (node (lf 1107989974287311026) (lf 102265050841116) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6510272537) (lf 846751503112175624) (lf 6510272537) (lf 6510272537)) (node (lf 1056863) (lf 74770012225544) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 1135026963804553306) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 116559507521576) (lf 8389107771) (lf 8389107771)) (node (lf 843843) (lf 81370840555540) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 8707664920497642422284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 891795199122014343) (lf 3277139) (lf 108856349163556) (lf 891795199122014343)) (node (lf 57728185999397) (lf 136349106503696) (lf 57728185999397) (lf 57728185999397)) (node (lf 13289160840) (lf 963886874261880884) (lf 13289160840) (lf 13289160840)) (node (lf 16175194287) (lf 107764957872176) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 1080953530431176720) (lf 129749620686886) (lf 18143082815497)) (node (lf 62125695688721) (lf 1080969471201902616) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 138552827412566) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 936857580520210502) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 6936804531906789441586) (lf 14429642887)) (node (lf 35737953542169) (lf 8855392004271011168284) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961242) (lf 122604942049292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 828737105206640648) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 954842291477086224) (lf 188431) (lf 188431)) (node (lf 105565801365660) (lf 8855401018067335692328) (lf 105565801365660) (lf 105565801365660)) (node (lf 8929278100447367282850) (lf 105015977410596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 81366410887188) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 936830091722620948) (lf 1106053)) (node (lf 2214830105) (lf 7600815242275805528080) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268019740704) (lf 7600923345159537033262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129454243881) (lf 14966128676) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033517067) (lf 3260777) (lf 1062952873400696868) (lf 5033517067)) (node (lf 1053944579064422562) (lf 10469212184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 963870382258569270) (lf 61028331806795) (lf 61028331806795)) (node (lf 140753663541484) (lf 1004406082942500914) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 936836693155217544) (lf 138549404860440) (lf 8707800044979138199594) (lf 936836693155217544)) (node (lf 133603213598867) (lf 1080981565829988376) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785989) (lf 8855419056655101018196) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980598971) (lf 990907373118521426) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 14228414548) (lf 8707800059272789360708) (lf 14698127515)) (node (lf 33539064487979) (lf 11274715176) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726983196) (lf 105013292859412) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17248952513) (lf 945832893064970252) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8707809040083765051412) (lf 872488965)) (node (lf 319523) (lf 8855220860888101011472) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1080959575597514798) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 122609103093798) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3187075) (lf 129749620686884) (lf 702640716170477700)) (node (lf 7315267621) (lf 1116985074618007576) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125297806) (lf 136352327729216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 882810542942093372) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 954855490918711336) (lf 882808885621522480) (lf 1220629)) (node (lf 11363464596172608782356) (lf 819740897712701468) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598973) (lf 6936606350433440595976) (lf 16980598973) (lf 16980598973))) (node (node (lf 86322065875085) (lf 1080977171206242382) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 837761896110571560) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1004410478975811604) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 801717702841729036) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3342667) (lf 846770192460890148) (lf 1105927)) (node (lf 31338833174565) (lf 7822284257551779889168) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430101703) (lf 105559559241780) (lf 14430101703) (lf 14430101703)) (node (lf 131957302051044) (lf 1004410480452206634) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11745239183) (lf 756694357259911184) (lf 846777889042399270) (lf 11745239183)) (node (lf 130854635823274) (lf 138546787024920) (lf 130854635823274) (lf 130854635823274)) (node (lf 1728595) (lf 136353267253326) (lf 1728595) (lf 1728595)) (node (lf 138555109966036) (lf 945863686705791044) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 954848892909928580) (lf 117658683621428) (lf 936859778536783920) (lf 954848892909928580)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 8120868889) (lf 891787499385962504) (lf 8120868889) (lf 8120868889)) (node (lf 909407) (lf 1062924286098194440) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 1117024659922944112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 131952670539816) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 1062972117538930708) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 8707691942095406694412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 120952453464100) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 9150512881256066826256) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979639883) (lf 117654187327540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 122609103093808) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398537) (lf 92369915805720) (lf 936842186350526506) (lf 44533509398537)) (node (lf 4362477585) (lf 14362001432) (lf 4362477585) (lf 4362477585)) (node (lf 8929206034056162730178) (lf 138553095848026) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9150697582724241866934) (lf 1004423676470984774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910025) (lf 954865386523361338) (lf 8707709977384637136946) (lf 1677910025)) (node (lf 66524279119897) (lf 9150548916650155622428) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 76972189679628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 936823496263729160) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 1080943082922508304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150198940) (lf 8855419032465845207080) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 122608700391460) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 882786895388770324) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 7674647256766074994708) (lf 1597573)) (node (lf 2214797329) (lf 8855193839290336739344) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 122606955348006) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3285391) (lf 107759119400996) (lf 13624254603)) (node (lf 3288686629) (lf 1116978477548142616) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929432590) (lf 9298023806540972556346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663525072) (lf 1004411580500721714) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 3422773267) (lf 837759151358033948) (lf 882803388063301680) (lf 3422773267)) (node (lf 1089973376418857106) (lf 1117012562409111576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 981902372954128470) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 1062964968028889170) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 14631067738) (lf 14698111115) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 92365419610152) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733455517) (lf 81370236108820) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195139) (lf 765688905285812236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 97859890626596) (lf 1409392645)) (node (lf 3557105701) (lf 864770297587728400) (lf 3557105701) (lf 3557105701)) (node (lf 11953940565910645915652) (lf 837769590141796404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 122610311200806) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771370446980) (lf 3416479) (lf 1062942977795899430) (lf 85771370446980)) (node (lf 4093943821) (lf 864786790262095896) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192783) (lf 954868680561950784) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980582643) (lf 1004413780195098684) (lf 16980582643) (lf 16980582643))) (node (node (lf 46731190542357) (lf 92365419733032) (lf 990895278289027120) (lf 46731190542357)) (node (lf 65424633258023) (lf 981870486713958428) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 122604673597448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050813) (lf 74769341120520) (lf 17249050813) (lf 17249050813))) (node (node (lf 121506572230797) (lf 1080980469741125716) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 7822284270745919422504) (lf 1548349) (lf 1548349)) (node (lf 6510321745) (lf 1004413777510744084) (lf 6510321745) (lf 6510321745)) (node (lf 3490065) (lf 891789696731316236) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 936842186350477348) (lf 4764917767)) (node (lf 26940786663433) (lf 9150449830861283524624) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023109831) (lf 14227767348) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 103361072824358) (lf 11745222791)) (node (lf 4362477615) (lf 100062001020952) (lf 4362477615) (lf 4362477615)) (node (lf 102158438020456222141603906) (lf 14227865684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 990899676537126980) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747780) (lf 138549404860468) (lf 990906273405468720) (lf 116558702747780)) (node (lf 66524279136309) (lf 119857237147676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248285167640) (lf 74773770788872) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105583) (lf 828737101985349640) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 756683904919994384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 8855364989270316662824) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 105014769303588) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 7674692288364302270476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 97863514603556) (lf 92918464454791)) (node (lf 1384584) (lf 8855401004873196158992) (lf 1384584) (lf 1384584)) (node (lf 12175328513094792527882) (lf 7822257256844736544822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 122609640030256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 102265520603160) (lf 6936777505910978658346) (lf 79724190736521)) (node (lf 62126769446953) (lf 16643981336) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206034056095482002) (lf 136355548954736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 1004418179181199434) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3825475609) (lf 1080966176089964602) (lf 936849884542795832) (lf 3825475609)) (node (lf 66524279021593) (lf 9298275991627431346204) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 860288693293219852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 6567707499954620760076) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 6420169578360718196752) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 9150666016837537234984) (lf 516151) (lf 516151)) (node (lf 1941733) (lf 122609103093796) (lf 1941733) (lf 1941733)) (node (lf 3408175) (lf 81370840072212) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 6789167512429386874900) (lf 286725)) (node (lf 1826971) (lf 9150287701274697891856) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 954858784151732270) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 115455096930340) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3539297) (lf 1062950674377408548) (lf 11342520453)) (node (lf 3154468875) (lf 9150666003643397701648) (lf 3154468875) (lf 3154468875)) (node (lf 1053962173398212802) (lf 8855301946572114755638) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991999184976) (lf 14966128688) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114909770817677) (lf 117658683621400) (lf 7231970447087142141994) (lf 114909770817677)) (node (lf 32439284441139) (lf 981901273039798296) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995625029) (lf 981897974907617358) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 1062960569982378058) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 963875884313002048) (lf 8707755018878469062716) (lf 6107144219)) (node (lf 105565532897448) (lf 7822203205952626606120) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398294557) (lf 1004411577950584844) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 76969035464716) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7748515297854340235284) (lf 1204363)) (node (lf 6510092321) (lf 6862972500923845558288) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 11677728814) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 105015708942374) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 114356189265956) (lf 7453250302387237781643)) (node (lf 2885984269) (lf 11274616856) (lf 2885984269) (lf 2885984269)) (node (lf 114912858267791) (lf 9150666026733141884986) (lf 114912858267791) (lf 114912858267791)) (node (lf 7718199347) (lf 97863514972210) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 89620667432988) (lf 882806686598234160) (lf 14161191059)) (node (lf 33538661834773) (lf 756690502795198492) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295802005) (lf 1117012562409160794) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227553852) (lf 1062972122370768988) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 51129237020685) (lf 1597536) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648923) (lf 7822239234749645635624) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 122605479002132) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424519) (lf 765688905688498188) (lf 3424519) (lf 3424519)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 114354578309156) (lf 4630814725)) (node (lf 30239724199943) (lf 100065222246416) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 100062001020980) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 129757338239014) (lf 7584194661) (lf 7584194661))) (node (node (lf 3154255887) (lf 3473791) (lf 108856349163558) (lf 3154255887)) (node (lf 1433647) (lf 426008) (lf 1433647) (lf 1433647)) (node (lf 1513271052884099088) (lf 1080969471202164800) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16711983317) (lf 1062954528037240892) (lf 16711983317) (lf 16711983317))) (node (node (lf 83418980840616371656237074) (lf 1134999476013858856) (lf 945863679390810160) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885333) (lf 122604673695752) (lf 8120885333) (lf 8120885333)) (node (lf 139104127525053) (lf 936823494652755976) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682637) (lf 1135024764781297750) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 9150449844055423057960) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 990896931314827284) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 76972793659404) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3293521) (lf 101158828245028) (lf 13355786375)) (node (lf 26940786647049) (lf 119856431841296) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027366537) (lf 16643981364) (lf 14027366537) (lf 14027366537)) (node (lf 16175194347) (lf 105015708942384) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 963877532305375248) (lf 1062963868517138470) (lf 9346855575561)) (node (lf 62125695688745) (lf 954868679756480536) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953392339) (lf 14362083414) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 1062957277017636932) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 100066497658934) (lf 120953259130928) (lf 12282159251)) (node (lf 66524279136297) (lf 7896161312436369653788) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398212635) (lf 105012755988492) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 74773770403848) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 864770297587499024) (lf 221207) (lf 221207)) (node (lf 139101174472891) (lf 9150539916047970631720) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 97862910623780) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 8707800028486463782924) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3391797) (lf 846758097833033748) (lf 286727)) (node (lf 1564815) (lf 6862945479326081286160) (lf 1564815) (lf 1564815)) (node (lf 96718788228421268288241712) (lf 8855256906177794457646) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 122610311200804) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812045835) (lf 3178857) (lf 936852081955274788) (lf 1812045835)) (node (lf 129204361715851) (lf 85765396856856) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478159274122) (lf 131953610063926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 129757338239024) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936828446616682632) (lf 131952334995480) (lf 846770195413827626) (lf 936828446616682632)) (node (lf 92487031319406406267060242) (lf 1135023662652096536) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241820693) (lf 963886874932985940) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 990906273606893648) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 8707809062073997606972) (lf 10537361555)) (node (lf 1116998273120780456) (lf 9150368779262130241576) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057693) (lf 122604942589964) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050817) (lf 891789696731217932) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3473729) (lf 936830093333495828) (lf 1597587)) (node (lf 105563922071696) (lf 7822203192758487072784) (lf 105563922071696) (lf 105563922071696)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 122608700391462) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 1062964968028782628) (lf 9887580933094851559428)) (node (lf 7315218445) (lf 981877083783626776) (lf 7315218445) (lf 7315218445)) (node (lf 131405532684431) (lf 119859653066816) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990867) (lf 1004406083345154104) (lf 1990867) (lf 1990867))) (node (node (lf 14161240211) (lf 837761900606865448) (lf 990893079265738800) (lf 14161240211)) (node (lf 33538661720085) (lf 95667980976156) (lf 33538661720085) (lf 33538661720085)) (node (lf 7986667591) (lf 14965792806) (lf 7986667591) (lf 7986667591)) (node (lf 14020102025498287898684) (lf 630578717038575624) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 85837127663781805736280084) (lf 16912769148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 9150404808059149271080) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004406080929234964) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 7674611223571009454092) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 129749620146212) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 9150422809263519252496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 12885426228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 1004406082405629994) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 89619861536784) (lf 120952453464102) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 6442876952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 119860592590926) (lf 132505178595473) (lf 132505178595473)) (node (lf 138555110080724) (lf 909834883244310596) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 117108525670547) (lf 105564055535668) (lf 936857579513495600) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 9297996768450533867548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120885273) (lf 1004406080123928584) (lf 8120885273) (lf 8120885273)) (node (lf 1007735) (lf 801715503818391560) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730837) (lf 131952334995552) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 117659019165736) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 122605479460884) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 6936804511016068513804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3178841) (lf 111055640854564) (lf 1122313)) (node (lf 57727112224777) (lf 138548129792016) (lf 57727112224777) (lf 57727112224777)) (node (lf 13960265864) (lf 981901273039798324) (lf 13960265864) (lf 13960265864)) (node (lf 16040943823) (lf 107758515421232) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175837705) (lf 1116982327450206224) (lf 828755793683021866) (lf 26939175837705)) (node (lf 4362477609) (lf 1116998268757737496) (lf 4362477609) (lf 4362477609)) (node (lf 120410819158163) (lf 14630518874) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781975) (lf 945864779774967878) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 8707691962986127622194) (lf 14429905047)) (node (lf 66524816023605) (lf 9150539909450900865052) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 860280996711710732) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 8707691939896383438856) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 963849490866044944) (lf 778263) (lf 778263)) (node (lf 138551351550138) (lf 9150548923247225389096) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876069) (lf 122608163455012) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 765693303332306964) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 990873288056373268) (lf 1138821)) (node (lf 2214830097) (lf 7822176171160722800656) (lf 2214830097) (lf 2214830097)) (node (lf 106115557171361) (lf 7822284274044454305838) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500754985) (lf 129755190755364) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3309929) (lf 936856480001851428) (lf 9597722763)) (node (lf 1053937981793255562) (lf 954848888546885656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556295) (lf 1116992771199860790) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507124990160) (lf 882810542271004722) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1204243) (lf 756694358065217564) (lf 1062942977796407338) (lf 1204243)) (node (lf 837769598262853778) (lf 1117010363385823256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832804051) (lf 1080980466318442580) (lf 14832804051) (lf 14832804051)) (node (lf 16846315739) (lf 1004423677276291154) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 14227767363) (lf 8117513256112264724548) (lf 12550627475)) (node (lf 32439015923739) (lf 927833887449972776) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492372788973043740) (lf 81370236092436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1157563659344281792) (lf 990868890009763852) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1062930883168501780) (lf 1409359877)) (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 1459221260487139394) (lf 9150666020136072118318) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943819) (lf 114362027737126) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3219847) (lf 93461709930534) (lf 702640716170477700)) (node (lf 4094042125) (lf 1134999473395925016) (lf 4094042125) (lf 4094042125)) (node (lf 8781650092566125265038) (lf 138551351017536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 882808887433527356) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004465171) (lf 963862690173468712) (lf 891816085010481200) (lf 29139004465171)) (node (lf 1499191) (lf 837755296490618908) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 1004384089891045384) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067180253) (lf 8707493781512778776584) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186389) (lf 1135020366734786638) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 8855274917277769089064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 828739301008605196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 882798990016725028) (lf 2617319431)) (node (lf 22542605918217) (lf 7896071233846752313360) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 1080969471201902644) (lf 15503843527) (lf 15503843527)) (node (lf 138554573168874) (lf 891806191083634730) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13892722831) (lf 89619861766160) (lf 891813885987192870) (lf 13892722831)) (node (lf 1071961176664260750) (lf 864791188308672536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 138552290541646) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 119857706909748) (lf 111057654333488) (lf 116558702747794)) (node (lf 35737953558581) (lf 113260167282716) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967193) (lf 936823495659749384) (lf 8120967193) (lf 8120967193)) (node (lf 115457138689183988937637950) (lf 765686706665242632) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 1117024662070427760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362575901) (lf 136350717116456) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 12818104356) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 7231970430594467725324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 6979715108) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 8855391997673941401616) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033081278475) (lf 119853210615860) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 114362027737136) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 107213658325016) (lf 990885382684278826) (lf 82209907429036952849072140)) (node (lf 7583834161) (lf 14630469656) (lf 7583834161) (lf 7583834161)) (node (lf 8043744303020015894674) (lf 16107044960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 122608834904134) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 963872585778118714) (lf 8707800049377184710706) (lf 31337759285257)) (node (lf 35737953443865) (lf 9298122869240100470812) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191345281055680184474) (lf 122604942131212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 1062924286098735112) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 1116971880478343184) (lf 1319067) (lf 1319067)) (node (lf 138551351550108) (lf 1080956277062631464) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315693637) (lf 108858027065380) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 936830091722522644) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 8707664924895688933396) (lf 1138823)) (node (lf 4362346521) (lf 9150341744470226436112) (lf 4362346521) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196222757368004648) (lf 12818186278) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476787339) (lf 3375473) (lf 1062957271447273508) (lf 11476787339)) (node (lf 4094042155) (lf 783718697226534936) (lf 4094042155) (lf 4094042155)) (node (lf 114912858300615) (lf 119859250413626) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 1004413779524010034) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 864780749122306076) (lf 936846584397054000) (lf 5570453523)) (node (lf 33538930286643) (lf 131948912312344) (lf 33538930286643) (lf 33538930286643)) (node (lf 14295916693) (lf 9298140915524447191126) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 1062972121699680338) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 14631329882) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 1080956277062271016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 122605478920212) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 76969035481100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 101158828163108) (lf 2483134469)) (node (lf 6778429477) (lf 9664102416) (lf 6778429477) (lf 6778429477)) (node (lf 11953940565910645915652) (lf 864791188308672564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 12818645030) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771571798148) (lf 3539325) (lf 97859890708518) (lf 85771571798148)) (node (lf 7315365925) (lf 11677319192) (lf 7315365925) (lf 7315365925)) (node (lf 53331750412305) (lf 8855392024062220468288) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712098005) (lf 1004418178241675324) (lf 16712098005) (lf 16712098005))) (node (node (lf 46732801155093) (lf 1080956280485314600) (lf 103361072824368) (lf 46732801155093)) (node (lf 65424633159703) (lf 85768349843484) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 105012487569416) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653501) (lf 765686706262540296) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521223348365) (lf 117658683703382) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 7896071247040891846696) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 936830092729516052) (lf 6510321697) (lf 6510321697)) (node (lf 3522833) (lf 909804095509233676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 990885382684229668) (lf 4765048839)) (node (lf 57727649128487) (lf 9298023783451228373008) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466157489704943750) (lf 14362001460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1062954526829281322) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 10939924496) (lf 1062952873400696870) (lf 13892706439)) (node (lf 3288719377) (lf 1080963973643681816) (lf 3288719377) (lf 3288719377)) (node (lf 102157552558725185994768402) (lf 131955623329876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896983) (lf 1004423676336767044) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 837769597188259894) (lf 114356189265968) (lf 1237015)) (node (lf 35737953558569) (lf 10469769244) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272664) (lf 122604674154504) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105567) (lf 846751500763267080) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 783705503086870544) (lf 270363) (lf 270363)) (node (lf 8389107765) (lf 9150512894450206359592) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 122606955348004) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 846753702739410956) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9731907719) (lf 3440993) (lf 846777889042399268) (lf 9731907719)) (node (lf 12349415560) (lf 9150548910053085855760) (lf 12349415560) (lf 12349415560)) (node (lf 12175328519691862294538) (lf 9150422830154240180278) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 120952655151152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114908697059469) (lf 105564055535640) (lf 7674647268860702900266) (lf 114908697059469)) (node (lf 62125695639569) (lf 16912449560) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 138554572243056) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 1004423676739420234) (lf 16712130745) (lf 16712130745))) (node (node (lf 3825410057) (lf 1116994973108994106) (lf 8707800052675719594040) (lf 3825410057)) (node (lf 106115288719529) (lf 783718697629237288) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 860290892316508172) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 8117234002149041668108) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 702640710196887568) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 9298239969427482083368) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 114362027737124) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 1062930883167944724) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p34246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470218cc23b06310c7611d831c853708e414d445f885e117a245c43109151236218848c89f710cc27d453b8b7214ea29ec5b90a791076200841c8837100420d457d8b6e15f22bcc5b70af115de2db85768af716dc2bd528f88664a3a93dc23924f549661159258a3d316e48f4520f8476483a436c05310d94af6054810aa577012404547c991661f2295cc12702b54ade16980dd01aa022a95ac04508794ace0a59263087920564598814a56319b434a52af84561082956c5ff08894aae326864f0bd94aa606e80d9006110f6212843ca54f405c89e81a51f894a9617882f314b513e621984f8a547101c06a91e0a54306740688212a53f086c44381af0faf20d43eb529d8e2a0ed2942d28521323fd4284909a962715542a8854716250d9e33486670bd90d8e1b3929d154a0d8c551529d86f60da45d1436786fa0d9c1bc8ad6a537202441b4c89884a01140a49263087913e635d84f895df322457752998b721bbc22c854089f304c427c529788da11c424f845e876f100c1db4c8999120ddc1b08bae99132f1c1b28c8895df2b8455a835f15dd4a5609384faa527008404552918a02143484c528f8b6e16e427a430d846e0c32946c2ed183d4a2e15c82c31f0d4a26219812709f14a1e38a83b6a50b4a147fc85071ff54a16289850b215548463c69210883f1e3c20f5283886613e28e9c8970f6321e43d847fba3a61fea940c0c7059d0ee620183b8a4ff100c38a83b8a4fb064c0ec527b8c7e029414c42d9880e0b6293cc4010456106a93bd2771f663eac1518fe09f67468414f8fb2a4ef3e9c7dc82ad1f9149d62f9861ea4e719d433885ec8abb14b42ae4439884a10e2938c47108da129422f4b7596ea02b453f51bd86b631661ae8afc989717cc21e4ad3a01a05e47ae4ac3a37a2b0c5698c3f06f6312a569c36106d23162561d1bd15a62b0c1b18ac4a4df1d8c936c7590e0533c66788cff0b0633da935c041087d49a620186ad0d620ed2933c6cf0d5e14a221fc5f7087d20fe43c883e8f8b21e43e252658bfa1d0c366526390821f1e41387c6a4c305040d7525f8f1e1d2292ec66107fe0bb406382cc914322ec45e88a0a4b70354088525987d6495e3c7842088271dec1fc822707b2104a92ac6610c921a2a929c77d082149462d787850986170a927c22d0841493621285f70875492e915878b0ee9492621785bb0b72117a404c8b5101104563248cfa821f04540fd810ea48f035c0865245826213f21a1c3fd0685490e3d58838a483151491fc54d15e5485e1fc9216a47b00ec21d523b885e01a4070845ea473027424452378b72196c018818f0425298626184bd14c148d6414923391861fea918cff104ae4002917c87d0f9f22f43e7522da3a6215a915c7110e1e17b2914c22d01aa044a913d0712196095c7b140bf8c6e19e205dc0bb002e02fa912c09d0915108e20087930702108a911c40108454886389859f0e9112d62dd80e10969487e04e848ca43b1c5c2768578a43716bc11392170b8648664188883910a220a90bc2270829485602791db0061484e386818d074148463338774a41f1aec098831aa41b03540eec22d0215076e0ed81f703b9482e1bb8365190148262fa8240a40f182c02f8450a40b01d4901c7e30f5722dc3d55201809e054a8ffc12523fb013c8fdc1cb02a547e607280b8a3ef1e6c41b51f5a3de072c8ed80fd016947ce0328063002a47bc8f8c3ab0425226e457889aa3df071408180b4909f213c45a8836a3db07340aa51eb8d721c7c18e51e98de605bc29f51e781f222ec45e87b88fcb1f943e1c89d0f8547963358698a3c707ec0fc82d90ed60d428f0c66d05b10576389857882af057400c81569e6f478415a82b31e6d478679782bb1e95477e04d80b4a3bb10c48ee469da3b6054a34bc6970eba1a728eec63f014a122a8edc1230242084a448c61f0fd722443f551d181d600e401b8ff123b6474225ac67709690b5e20382d6a3b700cc43651d98b7619dc25c51b3847646ca8ebc65b04251fce2dd84b48f4b1e943f951d58fe2212e43c884aa3a7230c44f4843916a213a3cdc79b1085001e00380010c0e09328e7c843112322d4447486d885a473a422c80b10a11e863d0886c801300240008605089d1e7e3cf889090171e7c42247ed8fda22dc40551d1807600e483551cf8c02149c22242d3880e0b4a8e6c8b50fd5472e303861ea39322043ddc8a70f75196e0b4816d0061195e32d85d70cad05ae0b581670061471e2db80d701a600c427785790aee18ec2454421880210828e2c713032a15e28e1c0c705d203e28e0c3e5045610820f8c1f103d21c241d1872b237f206c46188b88dab0fe4209408380fa020c01846cf8daa176436751bda37a46fc1ba835d15ad46fe8de8c8906b62bba8dec36f06ae0db457051bba3723e9c16090faa3730ad4159829d1f6546de7c39079055e414258bc5530aa2151458b51b58d0a1a0c8c151b3824a1ac418d51b183f208040ec51af95fa33e42a68ceaa35b07ec10181d8a3571d843ac8193076d46a68d486830cfe44fa8d4d1410d0a464a8d3c2eb060228da8d2c0510889468e027815aa067140c28690329e73109428884389e5b468c796803500723de2796d1a31e7200fc79651a3806e00f40218f2ea3430b0c15c82ad1f4d467e15682b9057e41428cec2270821) (ReplayFast.packedGroup 6 0x484a9c9c125062d4e460b78540a71f162c8e3538da54a1ca29c5c3432713206444641f1850a07c297dc77b25f54e1e95482d8a70b038416c537b850a49749bd83a2a7071b841a144b5896a49ec96753818042054a9bfc19904254df603780f8a6f720743fe51c78c920be4261877b24a24b144408751238d4de62f9843aa6ef080c2bd537589ce47a2967c0e1259d4dce3da8840a6e3187c9b7c79f10714db602892aca67b100c99e536b80964a040185369a502022a9b3c20302254b8611392e0a6cb04940ac53638bae1794368536182d60e329afc45508d14d7606480f6a6b719b49acc78d0d354c6698c843ca6af197c0649252a6ab458415f9070a6a71e549275351831e0644041534f816648da9a6c18f032200c29a5c22d24ad4d260c9927ea68f063c0a781d6a6671984063887b110248cc3dd88a524ba4ccc07b53458eb61d8c3a45343850a43c29a0c6eb0ee94cfe332849aa67b1c641db86b58d6a1dd299dc22b26731e5421053378cca0b3299ac22b24f94cce157868aa663187c997c79f0fc54cb631e829aa657139c2bc87630a7d4ca6063866124a54c9e35586d0a64b163c3bd85c2a64718d414a4faf85663eba990c7950d354c7e44e882aa63b0a141d152c58f0a4b14928531b85a60b643388298a6331fa44205317a4661eda98ac16b06a14c4e067849ca623163c969530f8e3e15f2969c21b09860be4056925125a622040f487bb01ed4c362be857b09ce16aa985c4c306024b8296fc65f25bd4c267c98faf053a3f02983c2e9018e4c1636a92e901ed22fe96b868a8faf1f5c45f53038112043a980c0d702254bfe0c6870d07454bf615490b6a5f74b142e152f983be0e8a97bd2e90da94bd60ca857aa5c7080c08652d384364b8a463c709118e1984142889f2466206c96982cc83e31c2439581f1117248cc16652f3833e1c7c2bd52f188aa12ca977c455096e1dac2a052ed84324bae3c386d4a5d31ef441852e781aa0b5a972c7890da94b8e928922f03614b863c486d5243348642e152df8192126a96ec06301154b6e04e80bca5b31c4c2bd52d7906622aa96ac7cb10614b4e0f483a2a5a3170c44188a8a59f19dc16b52cd8cca0b3a91ed23d0d194b2e07d87d38f761f4a964c7a110794b1e383856ca58b1cac952c89d10f94a8692891c901f14a5e1319076a51720fc3ed528180c60194109525583ea2222929c0f70d1648f63df88aaa43719ac25b5211816a482600f808aa3eb11542a051f3819203e28f7c649015a3f228f1c4d10d2d471e452868aa38719b416a519d82621aec18e4fb3802a00840ad4f3981a2471a625c431252d2bbe00f91f29197013c8fa48c9856e3eca463c77924a923161fc921a91870bbc95248c18b6e4a8245ec03b189522ee3889210916f0afc94548b587fe4a021b1c36315dd22ce1fc9252887f109421f48af884a48f2456c1fd23c5229e1199208910b01248f7441587f21052166c3ff05991206214848090f3088c8e145c38b5e170a225c427089511462138450868b0ff41a2424f846a093a125c2350495093611a824c859f0ffc167447d885211f21a0c3fd06810e7e1fd839e848308cc120430f846e0c3a42ec3f9233910461fc8410881f0fe4207440d87f2103221dc425087520d60228f38886f109421b44e188561382226c4270899113e213844e88a7109c22944dd88561372272c42b09c9137e21584de893716d424d47d9906a1f62419c8351065209641a8824903320d440c4805906a20123dfc8350f7d07d644281f48fab22143ea4827910a21723dec8850f791f2e44287ca8027209c00947e9904e1fa23dac8270f691ece41387b290cf21e443348a5914e229242dc8a710b5200645388008ff3229c3fc406191660182354c8bd0d51227645e88ba903b22f440e480f917a203a3fbc8bd0fed1f7e46187de8f47230c3d14875918621d242bc8c310ad206e461881a9023230c4084877913a21da439c89d10e52196457886490a722bc4294807915e201a438c8b710e1218e45b88628ba722d42e94799916a1e62434c8b510d11d5e4638756911b232c3ab488b918a1d5a444c8c90ead1f7e46087568d5322b435445d39112174a3eec88d0ba51f6e44585d283eb1f740fa47d98fbe07d23d3c7db03e91e8e3ec81f480c31e9c03040138f46004a3cec79d00251e663cc80128a47014c2918444873b0fec1ce43a187f60e821d1c3fb074515b62d8856c893316d424c449d8b6a127223dc42908f511fe214847e88f310a423c44e38856138a819c51120654ab621692aca53b100c94e415d8b6e057220fc401083d469621691a4a50f100c943529588664a52928c22524a14b0e3c49216a58308b492d5239886248e2922c6bb2489487e218921ea3d708ec8f5521387f6484a912c4312449481e2139206a43b16dc90e51e1880e47828e2c59f23890b5620382d4897316ec25c429384720a4a14bc239052d0a5611c8294a57f10c48d245758b6e15d2222c42d0889123e218848e891310c424444878862121a259c5bb096512c62dd84b0896f16ec25b434d880a0d321a8c40506a10d4e202835289eb10cc27a43bb88060eea1dac40307690ece20183b2853308e414c431784760c5a18dc23b063513f621984fc89ef10cc27b45438b72150a2a0c5b90a8114fe2dc853e869f10141a751c18806)) (q (ReplayFast.packedGroup 6 0x19fc30e548b8c0a5212a44c2b505523922a43c07523a61872a42c6850c39520e249844ea90305ec0a452e585ba4b92a3fc88f0c3951f616f82f5183951ee302861c94e71a6c088868501e629ca422c84508f951e61768301157951de2938158a8eb011c01d8d38a8e71abc2f65471839602f2a37c03b087a490c03a5451808e5142a36c2770076210441c87b30f3e01dc1b49274a8bf00d4a2f546b8bbe1962a34c7b128c1519ea3385f50be637c2a33cee10bf638423d3c8150f4d305e18082ed182d519633d861ca8c718cc912540d8bfa1d043654b91a81a2e42a30c05900ed517e0778074a8bb1944a2dc5e50d9951663579457824e147c9415455a81e37b2a29c01500420562a28d3190481513e0238e279c4e0902a26c2a91c95512e04d829aa89332cc16e8c28a88f152421e54458c7e029414d54438d021872997d32f0c39510637b943fa35e339c9e38af4a87b03cc5354a858bea09b41968a84a87705e4a1154398f321f8412051af8a5646bca1bc54b0a9e2be2a1ac4510b961382a19c7a110914cc62fa8a85a662229a53dc54f0aae29ea53fca7f13ee153454254318b6a033c0fa542f82f201daa11c1190652508aa16c633243d50ae00f80b6a853181422554278ade487aa10c0950c5a11fa722c6011c89502635786ca9c8b14848d24e3f8c66194271bc805111938c626781129c5b100c20394249c53100c20393229baf072c1f642e385c6375a711c5251b3707340ab4d6b804e0562171d4051c460b8c1928e290652366c201840107da0fbc0e587431ad52d0e202840107150b8e17182511c7e17d45a18e2d008e229c713c7e7107e10ea70fc1cd234534fe35787410da52d0e71f8e2705c61dcc202840708022d0c7228e311a7e02241c58e1f0d721a0462b8c0b05d22912718cb431c8a38fc2fa8e2705c6094420284010072229c3f1879f2842187c31186050cfe38dc7184b4396860b8c13e85ff28212d0e71f85f51c4e0b8c1288405080213fc2938d9b2812010c45387e70fc61f143cf814907161bdc30f860502f238c42318d3e966f2ce459b83c31685509604d8292a84705243f288a6a8431bdc1c5541f8c0a0164228541d808605243f28240a8371d843b78702a833181493a54178d4e047c27054158096501e28f8ad5824e0562566cacf159a160c56a4e2784f60b8e17194051c450b8e6eb84050802501c1714d6b9c8a0b046b542e3880a389c2008c3f1722101c1718c009c4f101420083871c4d504e3009411809a1112a07c74307dd50262018405022e046418b8e22a52b1abc94a4e27a8121004713940da81a0d7c1b28ac4a81b2a841b08b92a81710142008386a813375ca028e23080a1004a03c321280d38de2308e36a80f0e1c71342e385c6387aa02c403080a500e3588318a73f19849cf521b899e486aa00c3d511654ffe1fd87090fbd4ff63c3822306024c129fdc23905a91ae63c886948d6b1ae435a53f98d821b24939537d8d024df423653f78c6a194299fc0cf267d4fd63ad876b0d294e362c187070ef6086c99283e127194fce02b803b00ee490c21c53f1833e1c7c2bc53ef81a2034c01852e9a5d210529f6c6f106a54fae3bd85830b854d7611284bf26b90d16370816506894fa611693dd870a4f729f3c2d926361d748e053e5902a207a9f1d0951ee6099c8a053e1903a222a7bbd16b1eee099c85a426b84d641da9efc5fb08794f763c992229edb3db4139826521693db683c826d22d53d0e7a18f6d210a099c8984f6d84ea09bc8334f439eba3db41348f42a7b7196c2a05215813608e490a53d9a7b20b0415d9076a7b33f1c15a8f98a7af4f5c7db82b51f114f5e16082bb20cd4f567ea82b3210d4f4e85a916b05663faa08ac11519ed4f4628b857ca79f153c2aa8d0ea79b192439753cb82de150a9e4c70725f54f1e2ab91ae825f04bc0958212a1670aec85953c589ce14ea9e1caff0b1e2a529e0c015003e02f2208c21f07aa1df41b68410a77f100c0c98212a77b064c1dc4d0b8eb21a6a395c7850c921c1c2c1872a9a1334246948a87097e342a684d3bd0986130468453bd950a12f453a53bb8cee038425b53b9854e37829dbd0691f720a9c878538382ca4e0a9dac3c125ff0a1497f53b382e2084a972c28507821c340c692e507462074415537181361fd23fcd37108751fd631a8296859b19841e08285058a1fd43fc9233105e0b340f192eaa46b48d4166534987d24d229d8c22725c94eb69d68a6ca75f064c94353ad99f2130c67e539d8a4e1b429bdc6b10da149860c3858724c14d5e386937aa3934c948e480f6a5971e1411293568fa3012405a47cd89ce14fa075d2cb035903a60c283fb042e03ac0d680e901de1e9c3e4818081d71f443e687c90f4603ac0c0539ba736066418b51efa3de33f49ce8cb4a75717f436653a580ae093a9c2c67727094e8e169820906a54e6e907939b06314e769d183e519f24e742bf85830b1633cc9d28ce0a75318f414c53a7847a41e29d1cca3273a15fc3908cf90986160c2c58cf319c2065417c86570c92231c8b08c2b09a64b3c93d93a30aed4e960ca84210eb215e49d1c4e7235d47be8f78a6ca74306bc0f38180a3df33f439080bb0cae0be48f78b62a73f0bb4345539da38e33e29cdc6b90af14e66169828b02d54e5e18892a8a72b216c4405213860e) (q (ReplayFast.packedGroup 6 0x3b6e2dc8af49d2f089c3c487070b060f54a00931f0e5135de6c785f31d2e3c1494d8edb1aee10f2971c337071935de6b488390f3e363c2fe8d771ada0a7415886071ae2360430e86350e864b8a94dc4ff0a0613dc6c54f059e0a363a74bcd651b1e144494d86f7008a17cc21e88390f3e3c1474b52e38cf6194a94dcd6525364b8c633529b9aca01142f98511087a21043e38d6525364e2c971d2e31b0249943588d7b065235a29c5c5b90292155c98cc54f18e94b8e6b2832f1ad14a6e2dc85b7022e046c08c8d8b1af61aec27e44f78b7216dc27b528f8d5e4a3a8f6c1d30b4913de09384f6a39710cc9224f059ad209a46bb4ee18e8e073c2d34c3f8c3a30fc03a4edb808e35a276ac5b70b763ac631984869d5716dc3a385a29d2f17cc8e58d6c9d271c7c0cf83b89cbf132c25b4e4b8f221c0a70bc4371c174dbc30e4e058df6098430f4dff84ea510a6f8c1f725c529ee53d8a7e9bcb017c1264ddd84b2093a331c24d049e198c36e938a9ba3024ca484dc7903a0e826d8c4e1001a11426d6d43309b935fe26a857f1afd36a63a38d789b431c4c2ba4d7f8aea35f62b18cda9af318d432c4d6f8c6a19526b1c633091531f62ab8cdc987b18fc246408f811e1e62606c1950af9300e1d2831c95af47a418d4abb8126189c23e48078c0a016422747ef8c0a520a3f6c60727491f8e302861e8fbb1bcc9e543f188be019c238430d900e1fba185c02701790a2602393de84930c7ca02824905120c2c18687dd07e20c941948dac87e317ec02384ff07e24c6455d43f18bf6011c27f83f08fbb17ec02384ff1b523a4c19783f1a63230f2186cc031afd0c2e1448249063e501418585fb008e100c200830d1c5a1f74a0783f08fbb1f742fd804729360b8a3eec5fb008e13fc98c430d89fe0b8c6bc8d631afa04641948255048252043f3430b863e0a242fd8047049250143ee8d791ac60464194830b0fca0c323eec31f1bda1f747168ddd1cbd1f76716948887e30fc46e883291d550fc61f882a91b410fc6194944c861b100c2028401048209441f786c507110c2e27f8403080a10040a581a306150a26124831f280a360c1448e2d1ca237b41548ee686170fc4362838a85133a5c1718db105120ce4758832900863ad41858c3d0bf23b9ca2582a51ca10c2e75a8e971b620464194804309fe1f843f387e310d21f143cf814b029206a476d940b04a2046427f82e30a2e3b5435384e10a9e519c8e58ee085130b8ca4e804306520464171830b0619092618f87dd04920a22186cad70fc209042e385c5061a1fb41254ad7a39a20246ff430b9c5a5252144cd83280a3a5c6d88329080e0a246038e2d1ca2524c17142899b62143c56b8eda84931f7418f9405181a358c28894051af20a246b78119065217ec023842505c6100c202840718863134603830b048609043f087e904910a2608c83290a220b8c2018405080e310c6268289180d3036606850d181a144456b8dc6981b38b46068da11c5a392c19484070802314460382dd1c910a261448c7c981b100c2008de5181a0aa41f787431ba1303604a82e3080e0aa46f88329023230346038c7d8bf6011c21282350486091ca1c4c0d880610142038c7d050a30326f8c4030802503c7554de59bca37b41548f049bdb100c200940e9bcb0aa469c8ddd853a3a2a6cac049017934e63a18d389b23047c6c84ad78806100456b4d918d4e138a3eec31f280a1f747498eb51b5a011c2fd832915761f9c41f843d0a2236b26b3c7411a7f17f43694abb85c609041298e688fbb0c7c55d8c0284930b8c11a8403080e092412387dd0f321894046829a98070a9415f8d6f1c52364255dc31f280a2aeca028e97064a0b8c20184071a7e39441ca9493180534fea2582bf1dcd34e62fe86330cb130fe176824c987b0b8c1208253054a38b47244abb880630f461f8da9064a31341ca8aba987f100c200832f189a0f046284c3d854a144455d4c018bfa34fa55dce2d1b410c7ea028de51ace2aec18f8d951bda0c9c1718403080e38b46ee839518010c7ea028df11ace0c7c6f58df1187a37c4171840508020e1c1c582510dee519c708860724ea225c41f8436987b013c27f85030a1a3814705812723d93006a548c029577359c20184011c5a0fbc6ee87431c2e0a8c6f0431f9ace2aec6f28c011bda0c7c1718339080a100461f840b1bc1300620184010a1a382c56bc1d107d91b2e2eb85e50d952aee6f282e30672359c55d85f71c2e2b5c1918c011b292b5ea258ddd0806100456b839528a92b5e201840518792aee6f282e30672359c2028abb1b2a30046218de51576359c6ca8c0105c60ce428f8e05023e2b5a600c40308020c7c6eb8dec95af147c70286a7061a4a6c21b4abb9bca359c60082e3067237840bd8405080e100456b8abb05d2278a600cde505c60ce41aa8405180204146f08d3904f2096c0bb8aa29bff092c2e5830c980337846ff8de505c60ce43b98761080a300470b86990d06323a600cde506460b8c19c8405080e512c6ee82c9180152a61648de0a517181c94554818f8a5202a53c837239a0932a52c019004e02e2a51c01f0171528600c949f804e02daa4ec2531cd9526e120949984a609547335497a632229aa4ace5129270b24736544b8806101c31a944aa923158c23f548380b2520aa47c605291b) (ReplayFast.packedGroup 6 0xfc6cc82b31b4d33362b18d90992b1e7c30d4c3185823662601c041087a20dc4218c30807f032c27f85270a3e00fc6018c95199933b630192491de933361538e0e992b032c27f85270a3e00fc6018c95054e37f264acc95054e37d264ac62d0be6010421e883710863744704829d1cf931ee092831c98071d9c1038e551cb2396c72e85f30082158c21e88371072210c434879f1ba2364461885c91c9a39843588125063a0ee49328ddf0dee387412c9274807f147c29384ff0b7216dc01f8c0318f63b647688b6b1dbd31ee63d82c11c1d31ee212926b106e210c6188c77858237f2618c6271ba20b047044c038b7216dc7848f271e3e2dae2b18ce519de2cf62a68af68b2f46cc756403f8a3e149c27f80a9019607fc10385b7007e37d47078e091bfa17cc020843d0ac620dc41e886910ee36446f486b1024a0c741d281d91bde06ac2cb83df167900fe06584ff0a4e147c01f85f5057a266475c8ec31d7e3af42b1843d106e473442188691ba236442e485d11d2a138c8d9800d066e377471549998bfa14263a18d7889af1ac460140cb81963a1c6c742478b6e16ec91c40cb8a12091c7918c7718f64a6c2dd85b724723c0c2d08b6b1dca14946e780450a2e3c6c27f84d71a6216e42d68c3119ca33b44cc8ccd106e15ac0654c7b8b7616dc28482471e4648e478184d70a4a373c0bc8d5f16d63b9402285171e36109427f854d0a5a519c77b8f2b00ce49242fb86270c0610f44d08cef106e13642e94c778a12135c63b86c5235e520263bc2471db63c8a391c7410b51091e28484ff0b6e16ec618883710d2091c3918c770a3e013c78d852d1dee510c0a94c7789ae091c2a6854f186221043e3857f16d614242dc85b71b9e14a421992451d52142426b85b7192a04ec63386c518ee162463d4c9582322dac77280450a1213fc64a472389ae091c2a68c31107a21dc42087c70afe2dac772850909fe16e42db81a30b2616643918dcf0a52011421992451d52046464ac14b06523852391c5090b6e147c0e58f1b1d8a158c3918f03285a3caa123cc31106e21a4421850909fe16dc123851f009e3c6c721815303963254a168f030ac6137c26e80110ba211fa721c5090a3e3c6c27f8117024a524264acf2b0afe1d9c3af85b91d8a1d243918cec98632dac772850909fe10e40238e14848f135c6e781791abe1e6c12384651dee481c72142478b6e15fc5b585090a5216e435784fd004e373c21992451d52046411b8ee5008a10943b88211041a1db42dd8f130b7a341468e846907e2390c1a985df192a123c78184770f32091c16c8c3096d7142428d8f1b09ae149c6e781791abe118c77b852d0a423c8c2dc84671e2616f4673450996d63b94300886d088a014428451ed8b722d9e2ab93ce8a13363c2848ec5251e3c6c26b85b903fe081c6e781d3034a14145b34d0f9c8a07fc10385b710da47b2284d4931e462dac772850910da373a284cb6b1dca4a3c78d84d70b7214240bc8d5f08c63bdc233852d1e2616f468754938b6e52263a285a296d74a3c78d850329112d9e5b3854d16d5113e02f860b089d5226a448cdca9233aa435384e081971c1c3bd854d044221a4215811b02e6138406586a10fb2221c446849527d5522626b854d0b723362a40c5b92901520e4298abaa9034f1c673546b80ce4922a33c5fd0ee21d7c78d85290a5a1d0477b80672492177c23294578d361942a2ac5d528d5512e2de849319a150e66318b3b0b0a31829e5c7410b6e14942d145238bfe148a9d2c0a91d5707fc10385b70b4a3aac0e94edb8b6e16a2759c5b70b76029431f848e952f1d142d34835807a046c215850b24c649aa26bc4d70e422a5c2db85a30b5213fc0d185210a4a145c7728dcf1e36011441a811b24c5135e26b8edb28722bfa26bcedb0b6e2bdc57984d7251e3c6a58ec4bd15f5032e06580cd0f312a5e54b8eb2960f0e941f74acd8b6e2b3254bce152796373c7918edb03fe081c2db85bb152e075456383291d52513478d8b070a962c642b192391e052c1e79193cb1b9e2b1c1948ea9289a3c6c2848b1d152e0fa43588319160e512c9d2838316192a5e9e58dcf1e462b1c1948ea9289a3c6c284944b0b6e2a5aa26c5b90b6e472aa25cedb28731b148d753cb963a3c8c76d85b70b7650e40ab84ff1c2a1d0c28f85271e563c6c77285f90a5a011c21e8ef7106e4f2c4349443804e008409292491d52177c6c8848f0ac63c0a743ce871c2950e670a8b1d0396363c3a182c11e55503e09294018d620c729d2c23d15553a1e1598e86963b3c8c76d87670ebe16e40ff82070b6e3b143a48ac7274a50040ec804f285a385478183251d521ac4092945702b23c6c36285631632152c58e5401a74a1d7c583820d03fe1db40ab86c50a4e3b949e5812506a64f86210838aa797390c0ab84ff02a6012c70a8d5f04ae4fca9d2cec51e4607fc1038dcf03ae06a454a4eb39e463acc57c858315fd3ace2db8af6960f3acc5634a97960e2c242c28a969d673854759820d0eda0cb41908dcf1d520d448d95337819e4cda68fc5b90b6e33942c18cec96ef069c5ad4b7196e216e42db8d1f0b0a2dda5b8c5b90b6e160c2c78b70a4c7498c0a248718ab621c441c52178f12485c91ac0cf0cca48d29c5c5b914ca16e42dd929b097e333294dc5b919cd3c1638693e12425)))) (q (q (ReplayFast.packedGroup 6 0x38ac00f94709c2b47343d44dcb84b209bc6a04d898bca176432c499d9a6200fc06585b71b4e26747048d69285a21b49e58dfd1bea383c2f98507086e20dc4348ccd1bd2503c35891b31b121d9c0ff820726e20ee43a181cb24ca108c1fb4d8d81360a5a6c4c77104220b624cecd310196372c4ce899f10da4f2c76f80471b4e3c5c2fa85fd0a0610f441b91cd1b121d0c740829d1af239726c4d3cb08921d9c1038ec3064a3a94a0791b307720cdc31a809b052e389c71e499f9a6200fc70a8d8c933b372c06585f51a6200fc2db8da31aee50b46c4899d19da3b440238507087a20dc8e68e431c6a3af412c83251d3e0a948d98e59066e18d404d899f052d390e2db942d0bfa1d0c73a829d1af239626c4c0cb0bea369c76c8047087620dc8e6804f0196390c0e58d889c87369c3b382071d7e0c94751940f23660ee419b8635013638ec14b86071c4f09644cfc2c70495267601f8da31aee3a1c2b180cb1a6216ec74d810508ca134c33d85630a0217d43b882110b6e0b647138e43008e10f44ce899f184a2f44533883701020b7c4348e91199a3992721cc031c5e3b34721861c9d37032c2db827d1c4e2f42743c03f1b4635dc6e58d31019617d4106875f0b7207fc3b685bb08d211c421783f100ce178c3018e9106a63aac7438e9b008e10841c3825107161bdc3fc4e9b9d720c9474d4eab8bbe17f43b8875f0e86515a748c04f0ece081c092940f0062026c8fd83b89d0f3a1c190832b1d293a1e75783251d2139563d9884c9b9734c46e585fd10da39c4158829d1d72142472a4dcb8196372c713c26904b238826bec5071af9372e02385f51c4d37066e09319159d37062a585571595369e28f84f69aef35dc6c24da390da34c601f80cb1aca36647438dd50bea37046da8047087620e43cf85fd1a62368c14e8da69b8317f42db942d1b7a01447228dc11b953aa62fa8269290934c62fa8d8f0c6a34c4a3286549b83111428d8dc11b893a3e2db85bb013a123a743ce611b3137062b185b90b6e339467785bd0a5a37042308db89cc30ad46d34d899a1e02f26b8cd711d663622721c52d111e1e6c9034e159aee148c6c24ddd86360eea6e8d44d1cf9033678485631e3d00fe01f8ed50199364628b928e819b3644066803f1d66373e1578dde9b534dbc93a4d9fa6de10ea6c8c0cd1c35056e013815a9a5b181c7234d0f804e054a066c03f1d660334618c2c1054e3982066ced5007f30c4159803f019a30c468782c11d1d343e29282b31a1e0af47354d0f8b6e3b8266bc12502a5333e1598e70986330c470d803f019a16dc6f182b71bde073c3a385a8992b124c2274c318576378a5b4cc9510712a5e2318df894e7012c94981588fb7181c02b826304991c8e02b8e468db3073c2db8525152d198e31a82988c57181c6ed40cd807e36f4066862b1b82124c6e080a901961dc4108875f03fe16ec5398da68c5711f46da8041019617cc21d883b113621043da8093015216dc2dd862b0b4a168c75581a30e423754057862716d2192a315c47d0b7218ac37b85171b8a14b4a408af48c5736d402080cb0be610ec41c879f1b1e49d430d82f31b4d11f62db85212912343a066c0a9042207fc6dc80cd1b6a118c69b84611b82043407889e92716153453440cd807e03349d28c311ba903360658dbd008217cc01f84ff087a0334390847d0e82375223ec83b113617cc31386d90c95033601f80a903fe081c2db80cd03a616a2066cdbd0082032c2f984ff087a20e43cf88410f6a20dc421883f007e198c6cf8235012610a46c78d2d0b5a16dc31587db08fa1c2c39185a90c3e18740d1877f0cbe02bc26080cc8db31a046d340cd90721e7c41b91cd0c3e1b644448827093a0334067824c8e4709646cc462b8082032c2f984ff087a21043da84350cc636e404985b70c4e18b431584751b4616a46ea83bd0afe16e42dd81a3015e334466b8da9044a4bec2ea84bb07e1198e049857f0152032c0ff82070b6e16ec39181a303a60ef46c88db50be6010433184ff0b4210f46778ccf19ea20dc42088430f6a11fc05786270c5612fc11292fa8cc736e40ff820701521c8c0e98d911b6a032c3318d3700ce49242ea85e11b631d143694663808217cc6cf8235012610a46c78d2d0b5a098c02b843b106e20e494791cd10861e643cf8dc5049e11fc0b1811f0c3e1874a36862b0efe198a6c8c5b70a425222391c5b70e4636d429085a48e47032c04985b70be6010421d8837108611fc31387231ba9363e3038d9e9aff2d8c2c28cf899db181c71a4c778ba217246d84c038c0e38ba2b3c5670aca49525b4c0e50cf6134a26dc053255911263038e3c807f032c01f8b6910da31dc6018edf0082032c2f9928f1e2e024c21485b90b6e16ec6bf8cd919b6332c4c9843d09b2136c23a88370f32174c02a844919d935fe94785031e2d300e63b87671b2217cc6bf850d1805357e2db85871abd300e94780a91806363c78f4d7f8a0e35fa6c8d28f01521d9c0ff82070b6e3b642b18d7f19de162c2c68cf516ba07643a18eeb058237d263bd28f01523bf477f8ed10a0e31dc7848d8f83fe081c2db8cdb19ba160c2c28ce316b21d0c0ec4b69a51e02a40ff82070b6e372c6de81d51b8a158c6c7850116d1363e6de8dcb251e37142b187671afe16dc6afc58d19dd34c61348da6807f) (ReplayFast.packedGroup 6 0x144421e4d2d8ade1232577c09b00c62bbc691d31b05253436379939099cb16746724ced8dba0d0a674c5c3272a1272672c4e718e131de0138019020e071c05b4c71832a15e2636c20103f20752247c637091d09de034821284d709c413b826a980708a4069821296a7181c1264b21a9320b8a484c5bb01ae084a483c907121217b24e2c9c50a9a274254eca9d027e2dba573cb2116a6314409d8ae696a7050409e8ac496432a4c59c813f16a52c5e58b8b21162e15246914335860e0cd25bbc63f014a167c2464b758cde17b25b9c7650fe523163c488c496e319243bc868a96230bdc9764aaf8192130432f849c9553026c14c470b8b6e4dfa27bc50509ed1a860c386a08df3089425f93ea8d43086c0d8462b8926334a30ac5b90b6e1614672456b8b722d6a283c52d282d125e6d4843c889316e42db82478d5e13f20a5c2ff01f1017635886cc80b7016c6f4832f1d29016e19483271bdd002e2158447012216e42db82471c6a141c717846908da17cc22484ff001610cc9228e2500b610f442087c70f6a147c6988d910d5e38f427e801900ba046401084971ada024c0d380af028a03940a544978b6e002c2dc8433248a389422484ff0856141c71785f300b610f428f8d310d5e13f401081190122111c234846d1b220174013801910821f1c082814b028a068c05a414b8be6153c04582510ff1017671e84ff087a21043e388370f361144006805d092e35b4a5081a302960ca46ed449789fe16e40ff82070152069c0ea814516e62dc42ab86c516e9017671e85b903fe081c0828d6d03aa2dda02dc0471bb5002e22484ff0a0e38bc2f9842b012238ec296800b10d61e84405883d08a2003e000843c801710ac71d852d089213fc1238e35001635b401f811b09c2137c350870b0ad610ac1238e350122141c71785f3007e00f421d88370f36112c24b845100b6017441c879f088e11b42348d2f0b7216ec00784d319d202245e782f31c41003e2dc8ce7012216b433d84d10c36299437c822524a9002e21584470a0e11a423681050a5a112427f8e2f0be6091c71a8d2f084e02442dc85ad0b7610dc41b88390f36210c3cf8451089631dc007800b00ba016c24b85d308fe1a84385856b09a62994673867b044a186c0fa86f9111111262838e2f048e38d421585b90b6e11246b6862b1c7a14349478e3b0a5a158c6864449885616e401f84490c2a14b466c462b8a0e38bc2f9842b088e11b423480910b6e16ec08284d30b4a19ec0d181cd1a621124022843d108220e43e3879f0c3647b46c88145023638ea283c62b1ada141c7228e3c8a0f18ac6b680510a0e1c8e30084448a0f091c71a842b0a0e149c6a0842b0b7216dc69881790a3638ec2968563162118ae1238e35085607fc10380a9007e04d423e8e3d03aa141c0d3862a848f3acc70e82471ada0a84710462b9a8205e454a45078b76119ca258e388893141422484ff09ef4a3c2888ed8889311f4224447590961f9a224c4ff251e143c2828f168857376c710862b1c7610ac2248d41007209bc2fa809108ea34c427b899d0a0e149c71788bd108220e43d9879f0c3a37fc17c872300e9141e23a84491a8209bc27b899d0ee21d7c34a827d1c8e1a045f2447588923504137862b1c7610ac2fa8233012216e42db85bb02f2388413e82b3155e2aa45588aad1ada152c26c861f111e174c31284750a0d18ae2248d41007209bc2dc85b708664914712928f1b4e13fca1d8d308a0f3a3c71a44f79a6213fc27b8e3b007e35b42db85cf1c5e141c74d8e3c8b9f13fc2e6c601234911267198ddb08c638bc2248d310a2217cc022843d10721e7c2328e3901223aa47104449826a26746ed8e47056a3882048c6030c0e18140488d4128d638ca048c09104de18aa048c4490c0e024471285cd065218aa2e6c6030c0e181471980911c4a112401f8d311ada18ac1928e268123300c22486b101220cbc31540918c0e1814a268e3b1806046c0bc80370b9a173c3018e33249239946368e2b00aa00843d48d6d0f320c7404883a51c3931b6303944d1c76046c0bc80370b9a173c30192491cca38ac02a80210f521e6418e83a51c3a02541238cec980718143038603007e34c44ce8d6d0c5634b471982bf1c4d185e13782408c2b4a3c71d44498c0a181c30185b90b6e112471d86af09fa00849248e3288933a4430286070b72112430a86171a62149c638854d18d9185e0bc86171a812b3636283f68c2b112456686150c551f063d587c08c2b181c6a08e910b8a00e413782410fce1f143d88077001a1852566c6050c0e185e2318e328c2b368c021814888933a442e285cb18063a9422485251b1e046c0228c89087a20dc42088690f8e13840a5854f034616dc63386c50b5111267528c0309aa3a442e285cb0b9211242948135133a18ac69680471d0e390c30a8617106e20ec633886911361b143258acd18c6160c2a684dc9d4b300c74886070b8a172c2e485b71d4a1124755899d0c5634b40238e8718e231bc72186150b063abe41d889b0c953aae2e285cb1d553a967528eab82360114644843d106e21a4270854d18e13a962db803f1a6235b474dc1cd0b493a4630384ff251e3a4471d850318053a4627f8607251e38ec2828501007e11247228d6c9d0f011ca4b4e65a492015403b4e438b8a10ea713c04f2492)) (q (ReplayFast.packedGroup 6 0x363403f9285071a512c04c8909274b05bca1f52858092105c06b932900fe17641c093a50c021b0c363846908aa4f4c06b87730eca1dc448483bb02e20fd409781d12509530602493d287e34b0402480d50cee105c2ed85d50ee61dc430083ab243611a4109809b0cb60fc2a56d4851a823cfc60e80d52982044411494ad0721530604280d50cee176c3b98771020653041c793d3042605ac04d921aa983040c03f80850bb617543b986010d8611a41fb83f1016248daa42d3cd290a29aaa5fc0d901715246a4494912976026c1f287d0a97b52fc15d8f8d297a3e0aa5fd09f209e52f612f8f02a97742a415d8f92a96f0a8c82b546789d600c260ecc1d05ee0b841798b809e7f09f479f4d1ba03e2c8c68d85531a514b2e0cf83ba9e7f519c6a085d70baa52dc79f8679183a105c26693189e7f52dca338d410bb6175c2ea87730eca1dc433b80d52926105c906922517aa3cfc55483ab25960f9c1f28213002a0144027927108da14d40b7857d071a16a43639285a50a337aa5cc55717f9524e5ea82ef19653cfe79f82751e93524c85a4c1d983a2f1416e8b8c9e7b3cf412f8f48a96f519c6a085db0bae17543b987650ee20bcc9e684cd0cf20354a598417241a48941d5921b2596084c55480150166014402783e724e211b429a816f0afa0e342d486c7250a2f32a5ad24300f552ce17994b185ee2ee2a57ce15213d52b636183f6a957014405e549f8c922f62a33d49f28ce29aaa4fc27d05e2519c5ea549d8d8e2acc09f8be4a8cf4f34a4e949f070a0b8417c92fb28cd52a67fe86811ffd527e17082f905ee4bec514549d85e60be4509549b80ae493aa4cceab0d02525e83182a11f355256340949385464182a48d0a929120aec5548f92a72303649c8548f97ca0bc453b47eb8c0e1f6c3f5861c9e7f3d2c1518f3ea91b0aec1518f84997329ac17a8cb9097e331aa44d0a905464172a42c2f117a9407e80f8b1f0aa22c2a80fc5570aaa345a7becb9f175a2acc5f28bb7027e0c1c7be82bb203d0eae10183ab05a547be8f78d2aa903067c0ca83f4a8ff51fc50e82db146951fe16f82f1171951f64fa82df1581302e52282df18154e661d3831ca72f4e5c1049398a72f1dcc3b8876b04264e5c1a94a5ba8fa296c16e8a34a8db155c4fa4c1d85de0b6c60e526ba4d6230c50e5467946e277ca32c5571465508e4f08a432477155c63350378cee1dcc3b8845f2476007ca1150318aae2962817d02f0d0a1a0c81b502fa0621a0481754578eba1dac381544b8ee61dac9b0803106a604b4484544388ca1502577c7730ee201240458aef256d50ee0328352a8570054a155431874a2aa2a16c1bb01694ad602792b4a633175c2ea9318a84701ac98d91f105a54f663f8884b240d4f369ec868327994f6685a868521514f4e04c81bb01794f3e85a904f0d0a181c854846508ce428484f805f16a61fc48e6884b111e481c2a79274a79b1a0485353cb8a9e481a9e4d0870d0242121d5c3ab01464c6a9d2c7730ee20c6c18c83a70252084a965d2cb251d4e560e78156a723026c169538b87ce0c729bfc6070c394cce11580baa6531dcc3b881cb0d394a3e94793258412042a98cd22902264c4606b8678a617474c03a5307845a488a982c6070ff14bee33b84d2a2ef134c1839176a597175c2ea92cb0cf2035c976c4cd02254b2e2eb921b1552026c1f280bca56b072c956d49f02a54a6e0e880ba9e2f097c0778e149a83350478b82b921254a5625091dca51f175c2ea8773238a042c48480d50cf1493e01d924ea4d70bd41788bc4a49f01d4924d243115d49163248cb6a43703541694f17a16a35062eb87731e2e486c34082b905463bdc82a809b052e19dc8ee827d211a3cac6a0908f0c56422a90dcf17212a3bdc14f9063013609f40248089017147ee04d80b8a3db133433c51c583ee080c085510d82520c6a79cc3b9277a066c05e4f178eba3ce43408f169e73443479c868517a9443612f904e9e7342a484a85d70bde3bdc14f90630136413c14b8607058e180484f8f2b1e961f6c70a91cd05f251fa70ac03b00ae1f6c70a80749e570414791c04901713c6e11481d29e2f2f5417782f11966493c5354f1389424892781c6070c3a223c44b91cd107e001c21d4eff97fe0f645e24efd9c1610ea77bcef705720adc7cd4ef79f160aec84a4ef58452042a61fc057106e210441c91cd0f661e7c61f4ee584063ce23fcc5f30ff1342e3b28d0a9dc3037416c4edf85da4ca276dc2f926653b6611193049197009c4654e878be63a1a76ac5f129193b46020843a9d9b160c9e44ec58086508a755d3d927a53a963bc93cc9d23130496542cd85d60b32463c3cd118d3a3e11193069c3b0b7c70e4b1796262c5a350c5850d41185e2fa86169ccb17cc95a4e5f8be2523a723c3ff2861390e1f193109c7b08949854e278bf6389a600c51718012c461eb8b1089ef13fc27b47ed84c61fb271dc66b1cbd38e610d93249c6b109493548bd884a22f242ec78910b938ce28f92949c5f035c90d4e2b8b6e4712713c047087538960fb820302213886158829d221924c616e82db1261387616d88d49bff08ec11c8ddb87de36a61fb81930775369e2f988ae9b47014496d4d8f9e8609941398f489adb2f2c25f8bd29a8317742ed85d50092019c05e80b908be040c07e92369a5f) (q (ReplayFast.packedGroup 6 0x363488880bb017247040e58027063a302c7a490089eab0c0c13e82e105f2176c5154f498652440265cc009056a0a748bf86771e923d5402480b9013632e2947c7650eba3f361f487489eab09f41814cb989a632e488a4f4985f2379617b8a50941f182c6f24303801217bc5078f55279208b47a4928f08ca0ad41598fe51f4a182c02f825306060b8412684670fe247347558fe3109620fc447861f008e10f42a3920686070acc15a91b91f4a094c1168f49251e11947f2805f0c161d7421083bd0976102407285d706060b1c14a83e707ca0e945fb8bff165a2e7c7e6821b065206ca181c30304994cce0969398a63304bc27d4f55941e002415a829d27924c6412982671eaa4ccc2eb8d8d21794c665ea93c900120ac450782e117064c64999d3a101624cca98cc75d045a10842eb93190976486c554809b26660f9c5948bd914422f4a9e4c00929664f24177823d18ad4f26a598bd4a743012405e809b256d4e5ea40857aa66703549f34a0f8012283c9998253056a0acc7d2533397aa180493582c70bde0ad415982f91d563f8c34280471f4a3f9c70a86071e6e11947f2805f16a61fc48e6884b107e223c90392a5887a151c93a522f842e163c71c81b310fe21f407787c90f9e4e828dfd397173d2ede15882b505663f82507c009141e2edc11e8a44976f0bcc507d33311864ad45078b9f056a0a7405d83bd0bae0fac1f28bff15522edc8048709293a0ca41cf8bfd10361ddc45c8726941f4ccc46192b50bae4e5c15a829d05f2283c05d4a218b1e38e49528ea4941f0ef41f583e514422aa4507877920121c241948727237e0e7a0d9c58f1c7248bc0d94a4585e229129cbc2f914154cce461875d255e02ea942c2f305f227ea92dc001087534966948b230a9a349252fca3b05f24f221f8d25b14bd0026004827b07e146d6a56903785ee0be452e4f7d8546414a6a0c19701052eb60e883f68bb70124a5f804923f60b4a1f8cbad00121d742ed83f1260e49ac99982c70eba1dac755928504e62acc5fb85570e062ff21f8cc1d058e230c2f78eab266609cca3f860707e211947be805f16a647344478eab296218721f8c0d5279a044445683f08bb72eb40048d410eba176c0249223260e482444245db9a8200245d680490bb6175c4618c1d020a03f408193cd206e486c1d58aa9272e0fc4841c27304b6413281bc2c70092176c2f785d50ee61dc484390850546414c04d83ab207e084c12f86070cb640dc841861d00be223c8e68b52975b00248da82811759511e61b82df150d28eea238a3b13c20d744f14a3b86d20dd451d54479496319c1ad89f6975b1d745d6930724d60b1c2f78f371d564ccc138947f0fb6181c8e6888f0c02187417c8681295d4f3e50f82f917f92eb61408baca6674f5c8434bad91864a3c60e88ad175946d6004875d236a488c983933293fb27f44ef813b14454f269e48c6718920da456853c9a7920dd41ae8adea79332641ad8b22a7670be41798a16942b287450a9311897a286a8dac00905023cfa8bfca5b05ee0be41708a28a2fb46d48bf868122f93cfea599492975b524c17b82f327922e8c552835b17250fc65598bc506c22eb2186d48d292d002679f83f101120022181c30d06053d262eb85d52582297e9888110947b017c5a940099e7e0fc412885d70bde17549d9846500123aac7be860528fe017c51e86790922113c426879b0f4a223c12682e128f528f602f8eab0c0a17bc163824d0fe24734425888f240e187ca3d854f0a960be44f940099a823cfc9d983f108ce021c23282510bae17bc2ea92b5147a530c52f8c391e9218149e7947b111e225c3cd883f298a19e4a3e849108960024a2353cf9e92181417094a9292a0114288904f087a017ca534c39a96e427a52fd0590546428251ecd411e7e0fc495a825114be296c1708a3c94bf4bec9d94a3d85ee0be4a548a3d13ce04fc9e78a550c921b2452f4a8998720b7c54451efa3de2a1aa16c09928594ece79f83f11a82175c2f793cd290a0e14a4893b31d56532ca5e82c705be51f4543855715054ece2eb8d411e7e5214a4883f1070a0dfc0438081279a531c9d994cb8882407c9d653b38bae175433c84170ee61dc42348455095e02e401380992765532604e80b8a98f175ca6194c5a97e0b4aa61caa907ca477aa42d3cd0bde296c16394851d561804a5e54ad950e0bd466454859e7e4f3452d867707e2021c65c80b901365222577d19d06a50fc679f83f108ca2bbca42838d29333434a1f5485820a3aac2328f7d0c0a17bc37b84670d8e521430d8be5112e097c41f8f831da2410aa42c2f30d02427c7cd80410ff13df67c782bb21412bbe79f83f108ca35047be8aeea8ff413c15d8f8295df49ac163838d1a1a2bbc942944b05e229f44fa854f150d512e5598bfd0a9e2fb2942ceab05f20bcc34093cf13b93df693588c3082e17642eb87730ee21dac1c086c714e62bbc1d592810116005c00c831b250a0f949f38299041252642a08f7d05e229f453b854913e94a1675586c7250a512c50e8b9f165a52740568f78a8970bc412f8a4514ee28140a08fec97cb2acc5f2855317ed4a1617c82f32952282c4ee813b13f549aea3f82f905c20bcc50448c3a4d6230c17b82f914210fc66a08f3f0bb6175c2ea8773279a5214a56841707e219e406b81110092) (ReplayFast.packedGroup 6 0x13a4223853f093a33a40af820110be216c2bf87d90eae48742b48b1a83c723c43ee866d0cee1d943ae865d0ed60be43c281e3206e34244fb8a751496508c1108a7f0aa629e427494e70a7e111c10081f9084216fc2e1857f243a2a049f585851516496450345bf877a21ec43e881b10ae227424c84730afa2a04909872b149e0f9c54541e385f20bdc7ba878505f223c41aa87dd0cee1d7432e876b0aae27844f189eb097a15442a589ed13de13a4a73853f088e057c10081f908420ef443f891103c6086c2df849d13b6216492c889d1d4a27e2488c5c30afe48744f893eb0b0a27e492c89da90ff1d943ae865d10fe21ec40a885719da1264183847313ca15f436091c113e227e49c689da91e323c433694b7236a23c4a5b866d11ee155ca4248f785ee0be47ba48f18cda234447889f505e22aca478c66d0aae4f3a468c66d279e155c5b647dd8fba234400394ed24e610b4217808908d92346336800711ee49cc478866d11a123c64eb82f911e1234646885571221234617c855711a123de47b89d505f223ba47bc8f70aae243a47bc2f90aae233a3eec66d000e1f74a76927311ee275c179894491ef19b447b47dd800e19b49e787dd138649cc47bc55711ed270e33688c30eba08e416981fb11cf0e3491147dd8cda1dac3ee91bf24e623dc2a688e705f2270a8dfc23904764e8a47bc91105e623da522d1bf05e62912502d28514094f3e9e794a68fbb1dac0b7948f0fba10bc939823b06a5523e33886750ed653c41a953b3a766523a930c3d324c1546602780bcaa2f1d0432c55159d261692a89c5e10bca19e2a88c19b052d543e1048112aa1b0824088550b89d214fa2c8c1f7084106be2c881aeaa1308040ae55078a76146c23651d78ee61dc408580b3037602c48eb44a5894a1502a82c4550a75540e3178652aa0318e46c654ff8c5e1952a7ec37f260d40d622a94e696eb19cc5ba502ba06a140c81554fb89da31c2a7cc383147953de219842f0a7553d60448280a9e705bc1a991e929e308ec21986bb0bd953be22f846ca9db08e490d54eb8d5e1b42a74c7450d9d539e274853aa9cb001c32a54898bda363e27491e884e3363c1388f428faf1f5ca4454cda99a0b7c60d54e381c6084aa70d4e105e20b6c51b54e1971e0b7c50f5481a90215f2a6fc36d18cd4e862a093a10a75537604f8296a9b7155c68054d98afa08042a15115827e2caa3ebc2b5222906be39487d7035d445688a829d2151535e16d8aa6a9a3535c16d94d0a9af306c1778b8a94231c241cf40079422001c2fe8696a9ab155c5eb54d3a9a60bbc16d8abca9a72a7c16e8aa4a9a30b745e151b9a3720bbc16d8c1ea3732e3c16e8bc6a1cb0dd41bd8b929ea709a41298f52868b1c1c1a250a7a372429a508ca1109a2001a853d0a704a643928dcc26904be411a5bfc27504ba099c826430da3720c32508cb7f1422001c33694cf94a20b7451554cd94b230ee16e8a329843277c16e89e696ff2844003866d14530bd416f8c129447167c97a4a11944628445148a6d145227a4514855714d128a616f8007145219b43358b7e970316c47824b7f984e12fc6104a2985be001c5148b338cda2afa514ca2905be001c3368c2694530b7c51180070aae2dfc5998a291422319a5bfc66d04564f746154a29843a0b7c33680ad036628a43618c2a966719b45088b32836704ec0d94a298cda30ec508c75d0ed60e143814a0996fe282417782db145128265bf8a0905ba28425bfc2f105ea0b7c5c04a23800e19b451182f105b628aa511c66d299906ce1f081b29417282c17882db1445282e50582df16fd533650994cb85be2e0aa63c55713b9531617994c385c22a7aa5fc3dd14414c6e9c8931a96db0bcc17c89dc940b28145964b41a97e2db45a054bf827604f46394b6d827e2db2a5ec4bf17b947be957925904560ef48f74f0587fa3c1294fd29f0b855276a4e8557288d52e617082f9144552de1bf827aa96752e45fb4a0585e228129e7c2f3279d52c62a68beea95f0164a0f8e559caa01d2a53cbfd05e22a1a522ca45237d3ea6a538f89053a3ea2a53c2b30542414aa4eca8305be30d2598ca0505be2cc2a4bc2a11f19525616d8c28a927019c259549185c20be451b4a2585c20be4512548da7b2283a9c4d2590cad0d161fe86e127120d12a42caed05ea27d2a3fc22912114f261c5827aa74305a427d4f758aae279a7a3cf7504ea09a47a3539984020d4a3d5c16119d91e763d5879c9eeb429c1338f74a4331e2490c885ca65308042bd40078bfa001a952c38b05010c0e1d58212800f177400383031fd3022413e4fe58c0a4cc2688c54d1a2132e6880947a976f476c0b8484b809e4ca22f7c12d042500263058452800f0c0c0048cb904f60ad4159825110962edc75591b904fa021c2eb85ef0baa1dcc3b8875d1f4a181c30e888f112e473441f8007058e0b7c33c917f052a0a5ca3e84172382036c605869d140a04ec7c04007976e0acc15a8a0f000e3f942318fe3087a13fc28685111fd24e547c05101911e47345074a3d82de0d42425c2b505660b847aa8eab04a217bc13e8fa508ca119c3038fe51fc628f402f80470fe24734425883f111e4a942284feb88aa50fa7aacfeb0d0a3f9a7a4c83f087a15249034cb9860600242ec85d70eba32e47aa827d00920ac415a829d0bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x332a79ecb7f1ea63cf25e7cbcf0a9a2a9a942c90f138215344e7493791ea24dc2a6893aa4e32a9c8728bd69913046c2858c88a45f17dc2f990b4a33717d42fc85fb233548a6303920584b24cc270ac2631c29462e12b918aa3e3013c28c92b89ee347bc7b38f711e8147be8f79297207547be137825721a1475e7b3826d1e810c2e00c830a9ee309bc12c8f4c9ea3475c7b88f4504b23d428ebd1d72126098c82051d784ae09bc86e4b8585ba2e128dacf691e820aa47ab51a7a2c20aa487a519fa1f244fc1529076a317015c879c039240a090205fc4a9017d3066457803b29691aee35d8c18a06f52ec15a8fe7056652ea81ad07105823f02315c67f0c553dd68048f74a06341dc87c82a922d5407e87982a920d540268cf90fb054a41e27c0c2ab234243ea7bad0f122820aa48344cdb8b0a336a789d18305824212410c82110024cda782cfe122220a9c84a4e218796326a6e3c01b005202f26b6c22719d3087c4864b678ee61dc498c4b138f0e1052584c7870d15293e5b38b13149e2c22664d29d2a224a1a65fc1f904120432216c42f085a11b25bdc19916f520962fe805c903332fc67643fb87f61b741ae8307111a20644128cc799da079e0f383a094af152c52b4cc58aae32c2127c05f049d32fe6e38812982f155c57d4a77878e0f245aa4a558f8e2262174cc17197e0ba46174a2f94aa29dc1758a2e986f155c5784c35a9424802619c4551a19306e2a782ec983304c427d4a7d898632ca004c05f001128c63bd8ce885db0bb453e8a309467306c51942ed98320bb41748cc4983730d41808c1a983330641808c32946728cc5414a7d94ae0bac53e4c35998e0ba461a4a87950e35b466482e9186d35b68d3928c950f35b45434ac1958251e44f382eb13bd306e1768c1a95832bb44fa82e9158128ce51982eb14b135b68d38a5c9a831dac81a8b749a5734341c54d25a33a503c2944ca78eca1daca6c4c998bfa1942630c19b1a8130861838c8c8b7f349461085bf163d30862ab854f1a41307e306845e97df4634340918a96f72dec2be4bdf8d620c6a5bec0d709651e063c08783198d2dee2bd84ef0b5501b6069806c96f313ac29f4b6f8c720a6a5b6c1f926492d3e011801f002a05ac0364b33a9ee4f6a1dfc3bf07a60f545a74b1b83f2543a582d2710c1a11b2581ccb3196212f46544abd8bee493a54ec63709152a6604c809704252a2e6b68a12942f4f9c05d43038ee61dc4168830291a3234416f8a169503496405d4a7f8ee61dc442d94dd23e129e609683a7062d29d631c8296928b028c1094569836a02f2074c0e90ad22514a6b8abe949f152c58249078a96241a525ca9902822b3a51bc1f726cd217e29486af0d9915a62b4885f05b62f5c4a2cfe91289281e333865893ef10cca334569928a15a40748fe913dd27c6710908f053e41724f7c55729a127ae10183ba93cb08e411d8989259625ba42fc0e910be30aa4f1c1f92a1925164a289e305be27a24f1c0e9128a277c17c8b331581275e61082df05ea2af24a2c0e913ae15a44a280e913ae15a40748c2a93af270c4eb89c328ca0bd460d85571385275e16f82dd2061270e4e18a3705ea307a4e1c2df05ba29724a2c2df14d924460af835291ef035c04492ec8ad3217c2ab88f70eba4c1c2b4875d05b653f45e948f785be29a2478c58318c1234651782f1170d21fe7f782a31ffd217e07487dc90b718e414a47dd8aae309a074c0e90fb906ce17a8a6a81d303a40d982f719612166032817090970ad41598f80836706cc3eec0e90cda33da2cdc64918d106ce3ae81b3260e15a40d980e90b3517a609e8b988b371d74a7e82f317a506ce07482f914d103a607481b30b3516fe2a58b148b3719b457d41e3a7ae4f520d9c55701d219b467e40e983c62bf417b80e903c632d2074c1e305e603a433b81b3097612f4914808917bd06ce3ae80e9260e08b421081e318ce03543ee866d0ce2001c2cd838d0112483442594ff036649641f38aa90b7e04ec3608a9c8b7f52a4276c2b5053a40220d9c67101d21d7498387dd03c6166c1c680892452483478980a9045a108463380d50bd617a40d984ed23ae4f1a276c3bd04421d945be85530c923b345b78b7909da52020d9c2210366536a2cdc75d05e653f42a9854d17ce363c5f741e385ee155c57281e301d21d7498385699fd20e32274c59d29f5078e17b82f301d21f743388675000e1dac2ab81e329e6152c57441e38eba53f42a8854b1556363c55640e98cda19dc3ae81e309d215a4a5694a71a12488c20e94b704562dec54380ad164632640b083bd044a52b42d78a5f18ce04ec0d980e91a560f9c653456989d2078c3ee866d0eba1dac2ab89f505ea2bb491181f90a96407ca858b1489d3078c3ee875d0ed60be42749037244607e44fb855314f2542c53f44e985f20bdc0f187dd0cee1d943ae865d09d2155c4f389e313d6488c20e84bd03ee08ac4ed89e1077a1b743c285af297e27e41f389e51e0a15444f889ed09da166c2bc44e991ee52dc46841e38fba16bc33686770eba0d5447881e309d252b46848a8719322c8c0b08c670ad22dec1ee813b01d248bc6538d2b07ce10840fb86b1250d15a620491ee89d3078c336946d0f02078c47887dd0b5e19b433b865d0ed608942ab8adf16060ff436e84bf0192152c80f8b1529ce) (ReplayFast.packedGroup 6 0x16b42d7845d1376139ca8d4431886610c4217956088bb2dd422e956b0e2e17b424187f3041e3a343ba53778a864c9c25785b10b5e12eca088d128a8754d499384bb0a8611549bb4543a64e12bc2d79485040612b42a187632aa615e2a42c4bb264e12bc2d78455096e5214aa9c4e719b9552e38b85ed090615eaa08c5172a354e862b7951aa64f16bc2d98ce69e3b067c38f83b690c33c742858ee8895f16cc2d78ce710c2082425793270b6216bc69386e723e94c9e430820909fe12ec37b84552a964c9c8fa4b7388d2504423744af90c212bc2a193a109763a3425884830dde16bc5b9954b8c0211a29d0c4af097621842a195671d1b1d8c29995688a87083c10485ad09761dd422a85430ae612c2257c86104121dac257854090c312ec4308e8d27421abca8dc4552acd4e863b584ff08aa4e82746c4bb1d193ca621885fd2ab1218625d88611d1b115425b4e198d5a1abc355820b0a7d2dce21886af134617b2430c4bb16e6180443084a908d12dce25d8b730d5e1daca7b866f0ce655dc2f648618c02218470c8ecf1dc619fcaa94e199c3254fc7808dfb0cfe546a70cc843106e2144431954b1c4e384a430c5fd1e0e3ca470c88611d192dce3b595670a7e12a45b9557789fe006c22284bb26bd55d625d94bb8eba1d6ca5d445d8bc2178c22e956aaae7288c0ab55718b6616bc22a8ce6aadf06640184d0f802e343aab6c5b50b5e3342ab5cb75096212dc24182092a4617b25b9c20104122dcc2be5569840612ac2be55678a7a14ec104876b096d491e1149246aacb12c4259876b2ac708242a15377896212cc3b29376a61f067c9875561994e12c238bc7170e3617b2aafc0d7096d055600d802d02a9056e00b815aaabb1e3434c447b8b6a16c423d4d058b6a16cc2d78d04aab716d42d7845519a1556631985ec909f0104a9d884f0875555e2da85b1012a18b42404d078b6a16c42d985af1a3a115468355558bbe1952aa9c5b50b5e54fc262886310a15546335954f8f221a4a44ac873112955368f88dd2aa5f210ca9748618b6a16c42d78685098a21844338843112e11e42e48ea8aa9716d42d7867f098911ee423879b10a620dc23d8003087554ee2da85b12a75552604e8030aa8f026c01855458b6616bc0bc85050ab654e4434886eaa8750cca9c5541812e02743f9553f8b6a16c43138478a85316d42d99428aa7b21cc2ad553b812611eaa9cc5b10b66046c26f5537824e00c2a9ac5b10b5e33baa99c0590899546e2da85af2a3554c63c7841caa5f189c23f5219844e486247bc22d11ed54b635e86c316e954ae20286e90ee954a60528c3caa4f001c34d5525803600a405c55238dde1502a90c43309d64aa29d4c3ad2751547e33691e12a3b547416a46b78d6a0c62359c6b70d661dd2a8ec0d90531546e713950f0989544610a821713d1543e432883a8d5b1ab435587748363085c1f180ad0361543638a83baa43f487c38e863f0771542e1ec86d4a9f7053c0a892a8a59b033c96654f98cca090c45a46e38dca1b8c2f654f18ea21c9aa73c6bd2555536e32f84c10d154ba611192e8a9b31bcc57754d78dce52ee22a91f5041212da17dc22300e20bec974d2e901f152d61808b12a9631e4c983470f8e261c3c3b186c50d864e8422c922aa95b121425c51bb8cd6133c9ac4a2f8a36111203dc6e70a8101e603d800100f10ba61748a2ea34346848dd826d04c240ea97bc60f0ee94366129826521b138de11192ea848f091c29447e584461b52167c5b507fe199471b82ce84834ba407b4143808609043f2814289eb1abc27a40fba5ee03ea9fec4c127f9468689891a120cd458e8a491630a16405a40cc6310ca507860f081df1031079e4168829102a206c0f38342a9531d943ac869495df05bc57791e8a94f4cdc99f8827100548d691a93b0917f002c065440f8f0e22fc207414d8f221a6a0a3c14d000a051a0d5c1a70356403a697c0371a5d52862fb8ed0a5cb089c97248c785c2231a8dbc30d236d4a36347928ca45f17ec91751f1839a47c2a47c6eb2a151e063bf8780a75f1ba4a7c47ab86d21eaa9bec6eb29cd4c4e33293128c2f00e430b44e98e2e13a2511c713144528f63798a3ca4e30fa49d74b058cfe4df22b3c5b10acd10b62168b04a377434412a9076a34309648604d7f982e33f24e2d1331f6e0b048334379a4e20de44e28cb486f30de41be8ae4982f305c67b4cf39afe33ca4e2c37715f9244e0828696920f241c4e28912920f241c486854f137d241e2ab89069e0b468478251b7a36e4e8c8dd82a71f914c9612c90d2a34346849928f8b05523eaa992c2c12649508e853942297d72fe45f5854f15612c2e5858d16a5ab4b5420654858eca1dac2a19481840215e2a27c5fb289d51e665583d716b1519e7c182ab207151967e382591f3d4b46968913ea5db4bb45ea5423a0e2457c12c90caa5a341a412c90c29a2313440874cad95ca15346564b0b9a222c2c58ac545162934462a98d109ee31e14968868a9e7b3cf47b853dba7b62ad42a58aaca7b7155ca5852d7a5ae2c4a9ebc54d17d94f562a48beaa78f2a9c5dc836117494e8e8db82a923754d9e98c8f76a64b0abc1619054a6333da41379078a5db2f4c25e8bcaa5d74bac96bd2d716113e7615e82a51f394a5e7c38ff1034e41d2946c5ff29fd3d4e66f8cdd097a)) (q (ReplayFast.packedGroup 6 0x34e415a904c861f097c13484cf1a720c3c15c9040868b049c33e430f84d2097c23190a3061e13fc288850d1fda4e54825430f88c6428c23290a7099e34e491784371076226c41c88630f3e097c13482e304e640fc005868304a2019c21782f105760a8c18784c91f0640e42e885cb0b7a012404d82390c96186c82580310e421bdc0e888cb0d9e4d841fa8517032e0e94099430f88c6428c23290a7099e34e491784371076226c41c8863106e21a4404825f04d20b8c00582730d0610c4033842f05e20aec15184c9098e3e0c81c85c10b7a012404d8239209600c4442874503a2045c8ef92db07ea03f48228393074a04bc3138495207a4124325830f09c20d142714d399a72097c134904e9a7342d412990ec96f71ba41a944cf88c6133c85185030a1a2dec12f8253215a30048584b7b96f609a48748c0121d52dee8248c01209526665bd85a8899f09442328067085e429c85d8d3904b6097c81f958d0092266483082c921c60bbc95b808b2b221d1c0e8865725b625249e994551826133c22f84190b52549c38b930cab2342c42de8c26a1c734e485d825f2b1a2664830829f212526660248067085e08e49b8809b1f0200c44cc90e3032e564416c9287000e0c54939559185b24784ac7c0072a05563669c825f21763e6415b909304be0a844cc90609a7342ec23190a3209a17cc21b883910c634e48208465214e413434285fd05e20a7c26490390b7a18d4a8b904aa1c70354a524d3988c6428c85d904d0be610dc41c886308ca429c34290e320721d0c2fe806705e20a8426384c91f0612442de80491a72412c0e894550cb24f4c2d4845f0c624c32871c463214642ec232904d0be610dc41c8863214e1a1417884c90b7a412c3a390dd8bfa35e285dc463214611948538067085e09a41298e271072218c14e90bb04720bcc17882b3056213247d190dd0b7a012404d90eb0062074418550e18a4a4e523ccc6350f31428e851904304be4272851c26904a64382822d04504d2094c8715045a146097c822558b84be3e62a44c42f08b2522252bca5714b156260fd82d8a8db011421d4a83a8da2a0a279c42f08b205a427955878be63c0a279c53f09e617b2ac2c0412b0717cc3038efca10b531c50d503fa1b240fc12f9084a6b31a5c07493590cb1436613490d8ab031d6c3b5869a8f33198c14a809f05b101860308798aaff17eca2852b3808a144c959557d8cd6307a9f2c6e70e054e0e06a82d8899f035c33584cf0fe549de373853e8adb21d40f4856c9f0318d455446898e4a228434448c9877a49dc4648f80916f0ef445b82b11ded22de45b9079057a3f22909c4cd2abd0f261e4830724264f949c14e058c0e38126d6cdad283d55de28b9576aaf7474c30f45718c7615c4246553daa7a2122251c0a109461222abcc6010da551a6a3487e6aaef1abcabac56f09f552d610c94b510621ef41808223019202b407b556f8b1a231207dc22307ae02b407d47a782c21e9c3d5556b86c20bac96b4e8d8bae3a32933c9e101122a825a5d2670d992cde29094e894ef149c0ab43bf966e0efc53b8b4aaad315bc71953418b724d02ab3c30109824baaab2c5fd0ca955860b786f306a555660cc84ef0aed554e2908722aa9314e422f5537a126073c7fe54f18452075aa38c04b2a6d1f661fe81610fb14ff657c8b1d963a2bc29b9c0c927f94b8e1c88350a4bf0b7c06380f6a3331e5420e502b8e2a497a793c795260d1a6626886989dcf1e3c11683e708413b0e33693209d6b134434d4e818baa17843694e6d87be471a72ec6f725c5058e1e48162928b0a4c04f894481f30bfc12180c70cc222d498b80f89ca30e0437487029207240c48080309c1f383ca6f8afc9c1f0dbc1bd8ac69baf2b94640835b189d2ede5db82129b07179c2ee865899db4dcc05742c385863e22652c3d907823292596c239236d2c5e033934d0a6a084a52ac2d9183922e658b8af319b2153c67046518bce177432848b384720b5a458c79107061c0a2f7c40502ce17bc374834e90234d340e9480d86ce1a523bbce6d0eee3b9c4068e2d0576360a406c7771dce39b41518e508eef39b43bb8e29053e39423bbceb50eee39b471482a11ca11dde20184011b06375c12446fda3b619f602581588a1340ac28885052331103e10f822313e506ae0d58f7b03523ee21a0cb5919c6163c66e43339c1e0ccc1a085fd1d020ac42848ec2873f026c79543419cba0a7474043358136013ca3843339e4e0ad474041ef8efa0bdc32494f1081d079e2ff8e3e83c32acc596813b173d058e1ae83070e121ddc408880d11720ccc3938163103e0aa41cf41638e121ddc183835d102222e439386430e521b7445886fd0be2203419a83330086079c0f088b3102a0d043d58ced04b2181c0f7816307f6197433e8a5515d6331c58f4a558a1e163c0a28a550c39331e3ca869483c30d7418381e09023204440d8cc6a4fb49c40c9927d03ae013c9b2551b8dce14eaa42c6c70d7e17b2a08c4070cea1dd29d0c3670d3506760ce956ea6ef0124aa4535f8dce1e4c3814e8d8bca1b4a2a1c367029912be3a1865889071c5c794857a88bb1e6c2254431aada10c4aba9326886708b420d443189764c9c21886af08661154ab24431a64e12ec218860126bd10ce25d93770a864e84993443189764c9c9bb8431095e) (q (ReplayFast.packedGroup 6 0x1462442c6c50cad1f46317863525cd1a0e5588bf90aaa2f8a33ec48f0aa6154457e448f9556155c5f342e9a70a2a746cd41b38bae516a0b3d3a908321dd2071c0672575000e23281670fae40dc18794a50006038a0b3c0e302ce000e06a80e3190e019c001938505b21dac60f8671000e13ca0b3c16700ce4aec0b38eab0d0a06ca0f0cbdd097e2fda0d9c0e308ca1a5c122938517ee52f450e416788ca022400194a5206e038c247938503660e14232869701123424231800302ce09441638bef1d562a0c0f080f305d106ce23280890006059c34b81b285d30ad47f18f031f4906ce0d98cb282cf4f34a528aec81c7123c64384650d2e019c12280030032009c0b393cd05c20be457682b10d062214174808922fe277c3e88401070a038c53d42e985d20bb61708b8a85d30ba417094c5171e15342a98b8919262e1a174c5572985059e12284650d2e0ba45fb84650d2e09141748ab327ae123c12284650d2e0ba40b3800302d20bb45fe8c1b17c90bb637b838c85d3123c232869701120ba456083851afd038e217845501c648da174c48f05d20e14232869701125272174c4650d2e022433e800305da28cc0b485570aa62a1c60d82e88cfb022424784650d2e19f41c28a5a8cfb14ac23288ca82cf123c00184650d2e17040b3808906fe0e0c4de416780060914232869702cd1706ab0813123d1059e55981670cfa04c48f485c08cfb0d4cab086e92895123e13d8c5714aa123c2328067048a000c51e801901161a5c1b1917d0cf9315e52a848f190e119434b8067085e0914001827b0032009c62b93150c1e117c9c28c1c9b37477416a4c578d2e0d8c8be944a91971a5c2df425b84b6232c1b0835b18ad34862a98d209a370cb468ac5112afd2956232827b28ae123c34b8a5508ca123c13d80030032019c045869701aa3072649c4eb1891321e0168002989305a493b4c398e061e2c3694c2f8d5e13ea60dc6e716f12fbe8cd922f213e17c484e4beb8d7a1b0c2f6448f84f6123a576c2b505663d52247caed00ce123a58bc7931ca12bb6983875b0f26022407284650d2e09140018adf279a45f428c81690a7e049c817832d02f6499a56fc0890cfb52cc33e49bd950e306c56048cb95a20d5c5764863a70a4772341d1a917dd17069eb8bf68a334f6c5f544f197a65354553448f80060064045425b98922b7c1b68c8683c3000c2328697048a118c0f0848f04b613c4768425b891e096c21d80450a3217047ff8503024e42ba2e0c04509fe009c28185c1024e3fb478186af058e0b247f782b9052e3fcc2eb8db08cfb022455945c19ff2366c7ca45198a06143485581271ff5123e84f82bb1f1a123c84d850f2522049c7fa448f9bea1ddc01382b92112221446581d11fea1f4428280fd025e42620f0c24508ca118c24781e10a320aec84f4519886e13c615d8839209e1e7c9bf448fa12e411c23bc4370c0e382a0f0c003004e00642328697048a118c12d8437213e410c7c686070c3a225c43382a320ae078484d85bd23f213220f0ccdf0a4a118c00c8ff508c60ae40f0908884b70c7c00c883910761e7c44d861d0c46172404886070dee413c7c1864b05460ae439090392082232c3678fed04b607860e891df0112078212dc52909d616fa001c24504b611dc2f9848f0d0a13c415a82bb0a3210dc122825b08ee123c27882bb0be60ad4342850d00063e5c825830f1e060b2482f400388ee1444281848f09e2091412d85f30d0a0ad415d8519249a000c2e08f831f2a3de430395771c6618747c885612a5e223a2e0c4770a2213fc27882b5061e0a8c70f8fee8a3320e43cf82a30c3a181c7c1830f207113c612d848f0d0a11dc2f9824509e2413c303861d112e20fc7688f9b061e418c1648f0289e3096c247868508ee17cc1228e2710721e7c159829d0c3a181c7d2830f2179123e12d84770be6091423284f12152439c303848f0c3a0acc28c8f54891f119444b883f091e146618787d689e317cc12284650d020ad482386070c3a225c41f82a320ba0c3c7688f9289c7183c373845e899f17cc21b448f8be63b447f3447784b6119434b824508c611dc8ca8685091e444c1878fe301e62f540448a6a891f118c23b829d213d11de23182b5057630e42318f8d061f08e4033842f0092551a12dceab04b6019c217804908ee00c411c830e88ef026c187c2b5053a445a12dd0b500ce10bc1518eab20c2012412d424588ca019c21784cf0d2e429c69c8683061e138c129824508ee0124042943d1f3111de69c82a31d56418412dc09b047200c2122c027022e006423190a30a32011423290a7099e34e4917830f09c6094c12d903f0b8210dc41c8863108208d434184250d2e0944033808b01ca132426385bd092242c433e8b0b1a3605a493b813109e2558468a8c9304860914617801301aa11dc16c848f208919f612885170cfa05a48f48809a4ee0e3233ece11019634e42df845f183e1bfc38085df0eea0a8c15c8eab20c2424c1d68aa88a33118c8518465214e133c69c922f061e138c12985c1086e20e4431883710d2384406586830d2e09440338ffd0096022c07284c90b7a42c428c90ad0cfa049483e94170a561494585467d9ffa0ae4a9b81528a33012c21781270a324ae44de8b0b04524fbc58b45c189fe140c28890ad068a3ff2271c30f099e) (ReplayFast.packedGroup 6 0x8ec9fd876504720b4c10183bb23860cf44c6896f055a253a19ec23b27f61d9411c82d304060eec0fd91c327ba0cf491d88f8867b08ec19e89d5055a25fa19ec23b0aae243c47e82ad860e0be488f4165872e08942d78949214608e4156816506020e4c9d8839927f60b4c3b5865d018246fc19e8962872725241cb82ad02ca0c0411d8239223e0e5487a4165872610241cd8f6b214e0324112823927f60b4c3b5865d0eca080c10491bf12d205941b0890e82cb1e241fc885d243220c42bf8827093a126c22384730a8215ec4e089cb0dc205942b342ad92920e5c156823b04724fec8e182d30eca27ac4be439ba14608e48e189b4855b0894851823b06020ab497093b1073225cc39789b10b0a160c4919271136d0e6641888270f7a0c048f98aaf00de111c23742ada1460ef4459897304720e6474882ad057e41721ccc23905560af482e43979292428c4d9895b12763dac4e7865f0b6a08ec11c94ed27f60b4c47590b10ed61d743b280c1040607ec8df83bb12ce25ec1fe833d131610849ee83bd121a27444ac821d0efe0fec18390ff07361e9a19ec3fd047608e418087870446447c87a90cb072e0e6419d833d24a93dae11c91c292b7252411c91c312b53d3ea8683ec92b7252485194ed217a256c85888ed097e26d24adc23b12924fec3b2823905a6080c1dd876b237e53b4128801b256e489c4ad82ff11b6236446b83071e9e41ea4adc23b11da25f44b4890f1ed6256a85ec94929da094411c801b139e23ac17f90b1256e489a4c3c98b11fe15344c350bb81924ba27b5c30700e23daa858c949214642ec85888eaa177252485184c3098226ca858c4bd11c142be11384bd1ee142b62f585dd0da542ae4c783cd12dd429e4c683c112f922ce11d823907660ed4101876511651a36111868c85f70ddc17d50a381c219dc459509d8bce177432a82392a4a46da584c65f097a2c2284dc1791d89425e11c90971f5642667c582a120a93eae14e82b31f55425e11c93b6a10b1f3c415840ca1071de43248726a07f087403881808e5f067c81f472d8e5e1d2c3964df187ca3a4a431c8632435287e00e8df101664d3250cca1f1432152c50d507d876e0ecc31e8d8c9c63035c718505f803a18043c886972742043c35f936c9d5f007493b87910d361abc34b85fd06cd2ec61e883c51761172630e84370b923aba826c68f0d221ab2825c6070bea096430f50498bf617cc83b5043808a410a823c2591d891b963728610a08b011408d9043a4c610f20d5c1ab254d40fe11d82390e3e0eea81ec57d0aee1c4c2d5502fa976479276fc22509863b7a814c0ad050a3e9a813c6e906a1182e01d860a8f3b1e7403b4f9d9f3a519a7d4c4c305f21a2a7cac78f260d2c161f28ff4934f3ea44d349ada1de419c154913286fb0dc41be8c66934f43bc83382a71f6d266e32490fa920740cc8148505232d1a3632f9566805f1404813402b870a09ea00ed02f00390096582868c803b266c0178025005600744818f95134e155c4d6502f805e0094015801d134e15344814ffd80e203e27a7c26704a63d3a7fdc2070ee93fe62928158869b1ba41a64ff583260eca272c5b30b6213927f7c793083922c637488b09fdb47dc21e460ba49201da127c60b049d03ee17a80fa9fc7190c9d1442f885e46820f8c3cd03e13e9611284c31ee13b0e1f28ec282970874038814a8fa708ac9ee46a18fa61a8220fc22b07d6107a7d1c795256116463c783e70b224a1a7cdc20103f2075a7cac6e729ed3d569ae9317266d3c0e07091d89d8746ac9574e51870210721a7c3810dd20d3c0fc84229b3717542f0880c9837306c50d4d0985e20bbc5284c878e261b1427d4ba38eea15cc3594adf845a108a263d50f098d2b06849825f20811ace35984fa95370e3498349efaac20e1a14dc63d075a0a6a217d0d9210640fa122c25f20c1038e07182532b15038e7d182691f05000e00180e313de1e44232869b0bfa18bc21782450cb219a4317893317d527be4f78c1d13de2a6c001926b14bb1d0c9a549ef81c62a6c3c5800300ce10bc9c284e30d7a17f4398874313de4d2c210808b03f607fc00d941114b927be00180e300ce4e1446180d513de0b6252dc36d06b62e8a4f7c62f28ae307c2fe8aed070d250e217845928e649da47ac55314350bb631786310ee9038e07182ed048a2b7c52d40e394b64a8c23288f51582038c003932113de534a47ac245091f250c49d855711e9038e52d92a308ca038c4f182451582123c558842f0a3215545f1948f06ce4c84a68448f9582296c951846501c6278c122842f190e1464247948f06ce4c84a694c878aae2b061228bd694b70bb41228465158203a49908a5b210a321c2ab8c1a990f0bd45524c578b162f6260dc2f51785296e50f94e11d86296a5fcca9929c5038e07180fd171e2fe45fed4d12372155ca694bf981d20bb4122846526422b025f3d34b26a6195a176cbe7170e0bb25c7c0e905b10bb612294c505c20bb42ab8b8e97cf09145eb824505f242125c4d589084113ce2798c1e970f03a49c14aed88b21bcca794ac1a9662aca54dc65700052a1e35786d295070bd45dc4a5da4e617b431a82d694b70bc417a8bc694ab29741778a1e891f15442474a3d96822a6c0a08ad094674d341148213022202c40b549bd8f161c0a465c5bf05e6)))) (q (q (ReplayFast.packedGroup 6 0x252e00e8d40923700745a74915803a2dd2485c01d27f1241e00e93ee920b007490a48f9803a49ca466c01d26d51ffe00e92aa86cf00741b347a7803a492a36bc01d245505ae00e816a8cb7007477245ed803a196a041c01d010500c600e803086d700742f64287a922511a122c245053a3eba122d05d05423e4a0b9cdc118cd033e71280a68047008c2174061a1f2096485b402384a208ec011838d2ac217ac2ee85e70bc6241a011c01b0306008c3a28165047600b43628159019e090c3d3806120ea143c4b289bb120a55842a689b880c308ec12c912100c2459a067c23b217e40ec867900100c30ca428789528047060c2f5802d0bba08e400d86cd0dfe008c12290b720760184800815303960a9c7cf4061a07643442fa823b217e08e485b85dd0bd63cf445a86d302ca08c40218119065223344ae88f912b205cc2a6895506d6111c22a846312a2431406792cd08761ffc1438061106d0dae29d93c50a2e255c2c190ce848b0b6c0b2402382ca08e4011825305920912011c2511e7a006c011808b030600b436b815303960dac19ec5dd0bce08e419e46d782ca090c1288f3d0036008c04581830bba179c11c890b0dae105c211894b12da1e9c09d891b07ca0dac329895f12d20a144cd47a79fe2096480c46d784a23cf400d802301160d540c183bd04760e1c36b9561130e1034415889d122a1e9c4e94915847655840c183bd12c60fdc382908306d64a12485c355030608ec47c88fb122a2434ab08381130e3a5c485872f07dd10e6020843884c30b8c70882611bd526363738e4a87f708147fd436b87f612ec1b58d830d2d260611d8b7a92fb012c7fc496b8b723862467c2e529f10c0e18188ce92c737fc0c1495b8f263942307c60f2a91103e113840e929f38740b24931926205924a4c09b2751251e2188dbe925b10c473c492b88623b4a48fc4311aad24662188f10922f10c4787491188623a82487c4311c0123fe2188f0a91df10c477648ed803a0b1c0b292a891ab086c94f48cf8c7229fa45acb7f23dd159e10c926087f70dac2688d8304720e568d3907086d7059411d927106d60a144b8436b84a2008c11c801b06d6414485b825701163d5a1b5c18307d608ec93891bb072a159c0c183bd02ca25ec4c589b306d64cdc3fe9233103a20a41fd840d0e964be22b3d1bb03060fac4c18183077a05949d8882924664cdc4c8439583060ef40b28959129e48d44a8418382ca08e42b388b5050a43c40b2839503060b7492c8982831b06349ab48b5847608e40c1929d12e122ce06b87f28ff73e9c1528f868acf0e540c192590ace08ec11c8183253a1fec1e8894c8ff70f042b3c23b0472060c94e896f078a253a24dc7851dbd0e5e2d7816507fe08ec3c493b1106220a40fa85670fbd0e5611d823903064a741cb8dc7212d0cee330878524ba1fec7d442cb82ca0b7416f88dc830705941658285030608e46c1833b22210b2e165839502ca08e44b782dd1b063dd219dc239030605941429055056a126a19cc33b0b1e0ce224dc6431ee90cee4928583124d0ce62c489c885970b2c11d82390766064c6e342cba12e060e0c18395047608e41ec83e321563fd448f4183872a08ec11c898f03060f041eb89811fea24a20c1c165072a263c16e82390306251c165824312da126c9a18980859705941ca898f05ba430a0c1c1650bd608ec2ee823912ba060c4c0828521fa0c1c4b6834d0d99060e0b28395131e0b7411c90f106720d541ca898f02ca0b7411d82390766064c4948219081a20c439789cd0b62126c4b68183072a263c494821912ba05941ff802d003624540a98161027607d41659002867305941ca898f05ba08ec11c8339050a260439783b30936064c4e6818312da24a42d8821912ba0d5c19d883108190ce61ca898f047608e485c90fd22060ce44b6834d13b20dec48a433b82ca0ffc11d823906ae45b486a910306760b2c0fa485d8e0a1c1c3848ce512f10cfe414923310620ffc0638223116a0cfc0fa434d84760e0c1a647a78a9a271a36bcd6d1316088447f45678dae24421fdc6d5276233a21cdc23b069d0e561fd85dd0bce0e549a9865307350fee1fd85dd0bce0e549a9865302ca08e449f82db1ee9126e11d8239076a0ecc3b1939887f717742f3839526a6194c9f4839b121e27542ab89ce8737059411c82e11ee90e561ca85eb0bba3fbc3664395872a17ac2ee83850d990e6609d8ff2872b05942ee85e7047238741ca86531ee90e561cc839502ca08ec014823900362c141da83b3016a1d8c1008f9d06a60e6c4a3824312d90e6e0b2839b07c6090c48d439b847608e41f183cd125e2c1448b43998052006c99d80b5212d05964a48239243605921cbc397078a0f7448e4397929a0f2c48c4395872a25341e6895c872b0f7c1e2898085a71e1432f923d26b90ab629788e482cb05944a490a31ed6134a0b2c949072e0594a7690b1073612fc7b588ec82cb0e5c4ad894902ca08ec11c94ed27f6470c16988d50cba1d94476820303f60eec15693dd0727233c2ab88ee855b236c11c88dd044e0bdc1e090f520e20aa4975416592b6252411d823927f6470c169876b0eca080c8df83bb02ca24fc497892d055a24aa19ec653236d05964a4839702ca4fec3b591bf04720b4c0fd833d12c24f7447d855712d50cf64a4839702ca) (ReplayFast.packedGroup 6 0x1e8e2db86830e1a1d5e68f854d0e972bfc2c18af68e5f16142c78cf4846308c4634470d8b7216dc27a86f98d8a1b862dc943e8d071a0c2db85bb247206a47848dfd0b6e16ec91c82b51ce91a0e0d486830b7216dc5b546db82762bda341c6831e3d1a862db94388d07382415a8e7c8cfb197c1138b7488a316dc22885818b02163466d458196ba16045ac46158bca176432a41a98cae16dc2dd92390afe1dc43b382110b7207fc10385fd0e8619540eb85e50c6a0c2c1dc84fd1a620b5c30a8ebd1cb206a433e46158c2a1d9c10383b90c12158c2c28e5b0cfb2d341428b2e8c2b1d9c10383b90b6e2d7464f8c2503520a1472746098b6e33bc5af856303523afa2eec7f10f62273a2b2c5ff0ca9156e02b8059085514c600a94a285970164165445196be357c66e439b8c2a15aa130cb2104c10e5e47c89b88727005c904434d80924da219fc4d120bd0ce633e8682859f0d547938362859714b40bc811b0ab621bc3cd8869286905260a481690a790ab60cf871f1d260edc31f8243a41e4c3a118c8f118c5062e41788a50ef2130c324939e831302b48e441758f2a062205ac0b5213a19ac0ba80b50cd6132c0a641898cd6132c34d4175899605d20c3c22501ed05d60c185eb0bba4994aae86cc816b237c05a8991097e268a063c4e70a7902d60c48175018e02d44d18921044a060c1de816503160b7c056925f0f7622044178e392762263c4b7871513c902d60c48175018e060c0b280b512f6249c056872f07ce085c92f89c913a61ee40c3833903631f3c0d840b58052031c00d80b502ca06240ba8183077a08e41128231123a0b7c39783e7124a24a47f18ecc846308940b2818b015a497c3dd88811c7225c40c1872f07ce27320c5c22503060ef40b280ad0d42497a0c4c175018e060c46988eb11b61cbc474858503120f9c479938d11ad06260c183bd05964b8446e4175872605d40638183077a059446988e111d6086c0c28285294e4cdc23988030ffa220c4138e47103a4c4c98e874b0e0a1c342e188e90afe1634298857511c6139c4724175818e05940ba89b3124e0a1410b80ad266e4c5c92f41758052031c00d80b502ea059411c9029124505d60b282851eaa02b449040c7830605d41f589af030605d41f2839302ca0ef411d82ad018e26cc4bd8959050a4cdc3fe881d14220c1c4b39561073626fc486854f13a1031e0c183e502ca08ec0638973129a062c4bb956112be08c40c486dd12fe00ac4978243047a40ea118c85d12ea154c47e418b83060f9406389730bd600b401485e70a56062c0c487050e0e25e424592f5181a1674941418b8db61b844bf839b12bd06260b286650ef608942d783ff0fbe2234444887b0f6e201441386f926ba47cc01a818a818f26440b280c710060a1499b40c782ca1994384877b044a16bc06383ff11061ef441386f926ba47cc99f9313006a01640c482310a5e2234402818a8463481c2288609059d0626214809303060ef40b28231109a211c009885303125084410931c855b060c1de816507fe08ec47088eb11b6235c2da86650ef61c24142933710061ff44008827103a1d5c9898a11060e2364ab082ac82eb0e4c0c183bd02ca05d447088eb11ba16d4332878927624b8441888290afe209c99f931308e60cfc479858b0b06238c47481950e5e15dc46d84e7055a4ffa19fc18302ca0fa451188db25ca23a20bac18302ca0d3442a817513a626cc1f4897b050a529c99b84730ffa288c40e93b5139105d64c8816503060ef43c48e8f276220c43de8879006a20a4919882725c2199499f9313266e4b3404981750aca062e42887e482eb01642148183077a4ec441988290f1208942d78165018e0ffc118888d0a5e481c42688470026214ca10818b0f460e5c19f817511f521560c183bd02ca26144c783e912de0a14a53933708e61ff4511881d25fe26221a6c8cf069a21544b0823b2ac2261a42ac183077a05949d892e1106220a42c187bd104e48cc43c89910fcb059499f9313266e4b34a1088550f4a22d4127434d83060ef40b2898b13661df474787e5106220a43de8827246621e498992cd006a22d411d89672ac226fc49d824f069a1fc44e887b10a9e5182467c183077a05944a7898b13661df43f2883110521ef49198879119e01bc13e893a929f05940c183bd0ef6260c9d892e11d1e20c441485830f7a209c9198879006a2644428d33f26264cdc96688cf2842215442887b3101651842a6920687270b2c0b2894f00560b7c1c988ea89df13bc0a7852884ef01ac13b4b7585ee4baa5a7c0ad05ea3b62582c95d03a918fe052863f052d29fe0c983e929e1037e06f803094674f0408549eb8986089495049d989824c42375c2690bea00e402c80f52616522a0a4c53b1a1a1bac18d4001800200340a44569813215a24ead3d9049d188e01d941f00b221343cd87b3111e01dc2aa94188c43188c2e28620939f00dca1749cb8c1a4bda2a1d1d5141d007600e8542938f007451949c1803a2faa4ddc01d1b3526e600e9386936f0074a3849b5803a5212241c01d090526c600e937693370074aa54717803a1c5a406c01d1019067600e819c90230074408496d803a4e824b4c01d29f5259600e934e92bb00749a6470f803a1c3a4abc01d29cd1b8e00e86e292ab0074a964953803a31824a8c01d26a1)) (q (ReplayFast.packedGroup 6 0x1e7c2248df9092e51ac2ea84d8892f08fc69e855b139d05160a28de908a3125c22888bf019609642fa805b019a0ccc3a286d9028a148430086d30d621ee46a54497892e03341998d9100b61b641cd80cb117e11442cb8d7704b20acc3b845978bea165c30d8d3302f234bc92187ae8c3709641608d610a1205e49f945978b2e36122d6d2030f5d165e1608eea88a311442cb8497199e36122cbc05b019a0ccc06588bf04b217d404887450db236440a28b370a42180423186f70da6187c358888f1d4616b43cd844888a310d445f80cb04b217d404884970736010c02d80cd06661d146c884f7087a20dc41c879b0f3e412c30e86f70cf6165c412805d0baa51ac22882c11b1611246c34597892e016c0a28d7b05820a9c7568e4d07ff17f41ff44978eda016a1cdc75700b7051406683330b2e0e6c02d832f1a6200fc292897d024a055c0e68d7a80b7016c1cd8ec9056a39aa02dc39b019a0ccc3a0899d00b60cbc35884971a7e148475c44978736011c06683330e8217f445f80cb04b217d404887a3028a3a5475f870d00ba142c37b84968737165c0658091117e1e8c0a280cd066637a470483050a0a186c2908df5008a17cc21e883710721e6c3cf84491bf251ac2ea839b1c361d0426cc05d0dee13621cdc597117e1e8c70480cb019a0ccc30d85211bea17cc18280450a0a10f441b879b089237e42328e031076226c6f7839b0cfe0f7c325461b8b2e05146f486b1060a1e8c45f80cb019a0ccc6b3847d1c3617c47048505012237d43db8045087a51ac41c85d508ca1e7c9bd8e030dee19fc30d47b79c1237e470d8df5089217dc0228fec8b2f051406683330b2e353c69e8d4b065e34dc29281251c3e00fc6994597819622fc1318145019a0ccc3db85971bd20c1435881351ace1ee42f88e1a8b2f1edc06588bf04c602440a285f50f7204d4386899d0f76187c44791cd0fda0cdc15f85968f7716e452747b98196156c04885b91a62273c527957a8f6f032c45f82630ab6033419984ff0a4a148469889cf0f66210445e8df5065e3ae23d7c03900ae095c03b47a3819a36441994767987e22f22dbc027053105160a28327064a0c1606683330b6e34c401f85251d3635a20a2c3050ece016c3b383290232033419985b7019636443a288bf1c12141436f87a31a7a08fc01b805702f2273c3d787b30f8621040a288bd034637d429085a68f4737e406683331b223824282874501222a5ca358df50baa178402285f3087a1b3441c86f70f3e187c12880031bc51dc60658d471ce2015c2f98d2f2486273a23ec0cd08fa0cca3b6c0cd06661d142db81d10b511d9e38687578eae34c23afc01527011d5e06686d906651c366d780cd066614942db803f1d36360236fc52d089250cca0b46db8bf60cb4a2846a986b63212332c5fb06425142329c04b02a518260d392b28b7701dc3e081448b5b36e41948e9c89b30bac30f44519e3e3bec224c52d240d0ffe31a87430ca50e6e31386291bfa3acc6ef42eb84be09646f1423f9b96098c69e4211807e362a106c65f097a1e1496f922d1f51081e021920483ff0bac97541a9843e2be2066c6db18c616dc2dc81a92396083436d8cef0b7608fc91c80cd0eae0ad46e885631ce906a610685b9035215fc0ff820704220e6ca2c844903aa478ca52439b841a16dc36d8cef073608fe11f83ff1d6630c46e78e1a87ff033416087568737084410685b70db633bc2dd9239019a1d5c15f839b0ac63afc75181cb065237121cdcebd1d3e072c1948dbc847f364c6b48d8b0552158c6b842118db6114438686c519f216e4a20420d8db615fc0ff82070b6e16ec75885fd042208fc26c8ca1078a08342f286af0cb21d0c36081d709b60e6a106c20d07fe323226cc767040e49c46bc83ba841b08343b6835287ff32841e283071bd23a5411e874324ca2f4c01583ee847f084436d8767041a081c3b6870d16be1d0c1ee8e95076e32841a98c20842316dc2dd8eb10db633bc2dc91cb042246cc3ab823d17a606a42dc88b1287d08462db85b9239608442db85bb1d621b6c3868b5f0e860f746d786091d79084635885b70b72472c2fe85bb1d621b6c677857f03fe081c0eb874324ca33ec32c8d790c4a1d5c11e823f17a616dc36d8cef0e0e1bdc2dc8305134a26842dd8cd119ce06a43b882110b5a1db472580cb117e024416b8c2707fe1994825888f070a174c65886df09b21df4354888a8eaf37f42b18e088df3383c65a8ae506ea313a36dc5b90b6e50fc39786c50ead15ae6578583196d0f265ec858317a10e6e2db8ebd1d7235f475f41a98352068c38686db0352068c2db839b0b0a2cf20d4c1a90b6e15ac1e486f90eae195c09a8cb1022a33ec1ec8ec9039600fc6c946f98df21b6c2dc872fa4822bd42a98cd88db72be42dc8ce70a923374350c6c5287d0f2635085b719de16e4673875f03fe496432b811519f6318c1ef8ec907ca3284370922306aa0e041e48c8c8d4316dc92c87568ad72a545af854d0ad506a62bf81ff040e06a40ea872f07361a842a68a948d4315fc10381ff035207542db872f0b0a34c436d86a08e5f34c42bf820703fe06a40ea8b5f0d4204ec57c470d8b6e16263418cfb19de16245af46838e5e2d942c18b5c83531a0c0d48d991cc23752341c1a90d06513438687a3022a318c75683291c35) (q (ReplayFast.packedGroup 6 0x1a147d086070c3a223c44b879b107e32547ec84631c4e3f5a34cc04923f510ce249840b970a2eea041c27b11a610cc60e84d1010609ce3c894570d35099634d86690cce255c32c408391a6020c13288ce8107020ca7a8698810722fc34c8433183a0a7c15880831176102c830827309a21e440c19527003a49a45d88b92917f0a7c158808320c21a6445d8273117d236634e80b88107060c041863511b209e434c88d9010618d407485fd0cb21e3475a48d98106235e31a95648d3309ec46942799c9617f4371425b8bfa1962041c2b9117622dc7b695010106234c21988cf183a1e4434c4083916e026ca8088bb0106235c219827901360a4c6c68183009201f44a9825b20f9235e45b809b1e4609e212dc2911585020e35c80831fde45fa041c6b9056222dc45d843303060a04081810501fa020c9e685ef04b5234e504919924d5233e45f88bb91760ac414f82b9056e414c84393711f1122fe21988be919b049401848bfa3724394a694265917609941399092917741fc14e82b50566440c8bc93711f9d22d603194929117180428d8a869113222444589e10282276a445c13d027e27fa444c9ed148204ec50148818452064c0ea432d865a41c2148c311052200c243cd037206a4582437cf97216641d242ec19d0af121568388fc1057a44ea27ec02109f921460fe820f022120ce83a90f7055245a2410c7f5134d200e0f189c48faf314c565836118890b6e17782db18290e563eb8394848b4c24054824520e20a9c87a48018b5a0c6a3fed19d25e6472a3f2c63b13691f0e2dc93c08cb7167432d47c18f224ac23d1cda907691c46114856689eb0e948ce424fa3521872125c12b01363cac234412b88ca46342319185061e464c0248ec70256409471181210f4646448ef850d0b7a053c8d486971a2d04ae86f8511212a17ec022843d10721e7c41b879b04b2181c30e812b231e11248c391a908ca4632095c12b282a4092095c24f232604ac1c6833704961f948c2424ba1be181c84a82590bea010c288843d106e20e48e6879f049504ae12791930dee1c0409584f50c021c44288918489eb145c84a85f500861abc36990df04b213d4288918508c6461c82587c30f8113d65cc8aab065204ec8ba8b2b24421aea095c6ff0e021bdc84a91930bea010c8c8850f0e2204ac28d84f482571abc09586d28e231bdc84a91930bea010c30084f5a30a10f441c879f2096437a095c6af03061b0c3a48c870e261c4400c8027025613d44a18b328fcb01343e7c601145d093e84a82510f9e4614127813122ea0ca468a47cf8d5e42548c985f500860944300851b08c61b448c386f707061f02127d0950086464c86f914104a2144474393df065220dc159829d22ea47347f09111241e0c3c19b824f230d092e125861d05c245023e1c337111e473412790de8f83181484a93310c3e0ca444791750f36483c8c7844921bd1eee2928e1e8f7314fc0b481588f6f012c17547a78146084a3d1c10301fa00fc1094775870a466213bc6f302de2bbc2e08031120e066c109400b801609da3b8c00b26d10d36005834c8edb002c4e547678016413235bc00b0d6d1d5e0058bf885db002c176470d80162e8a359c00b0d65059e00581668dfb002c4e346e180162eda36cc00b12891ad600594108d5b002c37e45ef801617ba34ec00b1531186e00586ac8bbb002ca9545b98016300a2d6c00b0d69159e00593be8ab7002c482412f801604ba2a2c00b119913de005933c88fb002c940442b801622ea199c00b0f4d0bae005869c84d7002c8ed423f80161dd2109c00b042508661aa826b04e2475a066c21907a642142b340cb95d6151457440918122032c5f1854d17c1032e2a993d481232aac5568545156100fe00581b50d39002e005803f0122002c69880cd1c460cca048cd6900160334048899f1b25024606683330016359415f86d91b01016e25f8a6a8017032c00582eb117d002e23e804500164de4065400b90721e7c02d800b08fa032c04885f30c3a1a146f1405b80b6513c23e400b819a0ccc6c8800a842310d4234400b842211f411f855b0a5a10d400580cd06663c3408280bb039a34c427b842a842308fc2ad852d042210ae06580cd0666364445f85b91c1108fe065842b0b5a08fc2ee45ad819610ac00584650b5a16e470145dd9bf216e623e805b04b255fa11fc47d019a0ccc281823e842311f421a80cd0666140c27b8d91042116b623e80cd0666140c6c88f0c8b2f154c63a455b80b616e462f44d989862f6a23ec5b908fa37d4066833309b236147118db500b6032c45f80910ab5148e8e78c9489b30334199847d0a4614946da84d90dc1156e6e082068a4700fc2dc88b909b311f40658091117e016c37b82071be90c1664a84932906211a11fcd911de1002e00586e11a7a016c37b80cb117e08fc0489331040e011c69b8d531a7a03341998e450a4634cc1608d60847f032c11f88be80171b8437b805b019a0ccc06580910016364411f855b1c120c140bc850509b1156e01c933089b303341998d910196016c56484d90a4237d470483050be6322226cc05b019622fc2d68616892f2b3c2a28aca88a31ecc4e7439b8bba1f6a0a2c25f0ecd016e02d80cd066636443a2839b08a211f40a280cb117e02447048df50a1601142f9843d106e210441c879b0f66) (ReplayFast.packedGroup 6 0xa7c15c906283bb424c1649054828b45fc0448c1c81e707740a280f3049e0b7613e88be81e703cc5f3814501e6060c16e833f028a11c216ec1dd26e227c40958433053e418434280f3028a28dc32b927f11ba415c2ff865529fe18cc4598b0305ba0f046084433828a03cc095818308662374844833f8bfe0cfc9ac864d036510ce0ee937113e204ac8498685289105160ee937101e6022408280fd000627c45f393710256307471d9463028a102c14f90590926416a205d08d0926422a1ccc5f31df9077609582db0fea027c07981dd021e042c268822d04fa307216dd099053e0adc7c241dd97ce0224001812b183a22fc717814503ba0a7c15b8f851f263e3c31f84931f210776095908f1f16422c150849320aa18fc846414585b6102a079c12b01e60a7c15b839911c63e140ee827d01e60adc09583990866238c7cc829f1f0a077479782750c6a0a543fa80a3030649ac33d93390f2a4cec34781f909ee3e0c0a2824b1f1a17fc1b586e52a461462125c0570c0e09d401d85f30dd5051630384611f1a00ec2f9814509fe14440ad8f7883bb18d414a87f50146009c0418393070a0774074824b0f2a13dc9d544338732020c21988cf11c910ce219839901e60adc0958f991f263cbc13a80f504fa49ac99d89fb07ba282a219c39901e604ac041843311be233e1c280e92642150e540865688670adc14f8f850fea18d40138295072607741c280e92642195a1ccc0f3056e0a7c0958a09073209f48bf867b14120944233846513ae150c9b890612072415c21990588a8745fc33d8a0904a23e647c18f8d1f1e10ce2f9805f28f6223c3cd91cd240e2d4c2a682dd29990e66504827d22fe19ec504825101e60a7c095808713ae0e649b894c920c2417481c905b0866415c23190590172017c2498c95012e21343cd84b30f4a223c5a9862105be155c5384433a2fe19ec50482512b0e0b7ca6743999412275c8bf867b04a203cc15b829f02563e647c28f931f0618fc3fa8f91013e0e647c684631f1e12cc02f8493192a21343d28b5305be0b7452943998c0e3e4c2f995870c3a0b7c44b883f10ce10dc2a984c881e704ac041909301e64dc482a8433049e423c34288e5070a0e640748f45264203d451a8285149a02ec9a48656886704ac079937120aa424c504917f0cf610cc13e82c984a2119c23290892082422c2f982c9197110ce8bf867b141204ac079937120aa424c84783991e8a03d4a67439984a20124a649041211a0b24ac3908908c6422c2a18c9481e704ac8498f8b054241543fa8635002e028c14a84330cf6233c079839911d209f21ccc12b054241543fa83931e8a3d440778a1281e74cec0958083211e4c84079876501d20edc1c28ac119ae282c4fd839913b9233e219867b02563e2c15090550fea027c8498a09119e23a47a280ef299d23a6128846711d1233e504867b02560a8482a863f2126423c07988cf04fa094423188e9a082561484448cf8256423c846908b0966124c52982dd145912c62f98e0b1da110ce0958f8b05424154041917f049717f431a82950fea009c93593f703bb0e141bf80e9096104ae219808302560774467824b04f9093e12788e284970ad414e82b108ce0224471824b2221238e05d933b2711233e219808303ba0dfc1c280e905623eac15a82b31fc21fd40138635052a096c258c4010f1e20042c841dd825610cc15a829d056212c40ee88cf222254046c68cc70bae1794935822d269610843c986cc919f093c47241dd85660ad41588fab1fc23f7c79a87f5013e233c0ee926a919f0ac415980390bea09a433d8fa10c0e015c375c7eb0c3a0b7c98544b18962041446f44b185660ad41588fab1fc21fd41c9824f89a24d2c32b412b849e09f437580830866093c1c280e908020ad415881830092022404088bb0c7e4dc404d91df02560a4c0188ec30456257425881290ead22ee024829d056227c488790b92992181c88588cf1d511bae12782b305623eac7ee8fdf0c7e3f6c45d827c849f10cc15a82b10dd6238c47280e526a64d2c47493711ee646348c993e321be00e42fa860700ae4c2c12748e9856a0a74158865722212396935933b0175238e15a82b10006237c081935301fa10843ae84b711c618fc9b89189231a461c69c849323522f72471c2b5053a0ac488889f1221e4424a31868504d2442c470c49317b9237e024926b26764842375c2b3056a0ac40c18fab1fc23f747ef87f5003e027c46d839324d63cd499c93210dd607e4074866b0cd23f64757845e91b708b40884433886622fc46f827d117e094414e82b100920414232846722fe275c33d91fb221e42e488491070bea51ec02388da91bf10cc45f82b305623f7c13e85f5086622fc12882b30562119423380891fb23f5c8bf8fa113ae1814023867b0c3a236e44788970f363d2245fca0909a23072219c8bf086609f446d48dd886a11c246dc29d0562282460e80e50cf61a5c9b8910f1eb209a42fa80392172234e02b8607290d10ce45f829d056201242198251011245fc33d869726e253244f8910f2172442c2fa86070c3a233e44788970f3620fc64a910908c6389c8834433853a0ac45048c1d0006244c717937128c627c48879109221609a421948bf85660ac47ee8fdf117e043c13e8a08917f0ac41598fab0c7e3f6c45dc5f504d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdaa34cc13300aa1a643c687432561237e9a086ef06d523762c78b3a90ff21fc467caf3117731f4670487f917615542a88af88d3304cc43f87950d3219b42fe8cc691772bf42a98cf89113179414c487f84fa04cc33682c702ca015404390dd0d2e4ac435c84650eb60fbc1458b33287d1bd66568cb08197032c37a484b897e32a237accbb247e32f2065c0cb0aa6152466146ed95ca331465a46999af24ac22dfc22113cd0eae268847085470a8c803439f89c611b21cdc12f2505094e37886ed06d504ce13d8253296e015420c838501d209f420382d505b203640b3820907560b1c0b2808711da0e6c1f292590d6e0a6436785df0bca25a437a952102650e6e1cd8fe904a652dc02a8419070a03a413e840705aa0b6406c81670d320bbc163808711da3aac10483ab02ca16fc1cf83e70d6e0a6409985df0bca548437a439f85de0e1407482d9010e23b402a82d504120eac12882c702ca0fd41d281332a420e7a2dfc39b1fd2094ca5b8055070a03a4770827d080e0b5416c80d902ce1a641638eab041205944db85bf07ce0a642ef85e510961bd22dfc253070a03a477082c702ca09f416c80d9136e0e6c7f482510d323aac104887f073f16fc17c868514f60e7c4ed89f3297e27e243fceab109714f423290370d0a35fa34cc0e90d320b523f8c1b70dc11fae0ce857a85df0bbc0ab85da89db13b443f42539fd2094a3edc2c702ca19d433889b48dd71e2c16381650dfe1ad44e0463b8c7608fa2edc84b1ef20aec7ff44f38dfe1c0411f44b18c6a0daa228c02702e1102e83082a11f310e7e93382f915a10e6e02a87430cad0c5622a84d281c3038426942ef91120be45a08a3d15e507f60fe820f02250b763b087730d290b6ea2b86b88573471478d425384a60bd417c8cb2856f0bb41b542b19452533a12ec56309bd08460b582128107080c0fd81d680ab015404192a323c207ec99c82111e7a09f4340424b9a1a092c17a82f117862f1c2a58bbe8497295450c82ef14ad017e0e381bd0425015602f808303064e4402a80510172035490d931b05b20a3400380e90cea26d4222405580be020c9c8821100aa0b6c16e80bb0172068c02782b104963d14820825d056d092e04182db0422015416382b9213e3d2c827824b21690b7616d80830422015416380e505ba0ae47a290892082015c12e8abc85bb427c7a5904f1c2a42d216dc21100be020c16d80bb0cae496413e88c285b703543e8840a856f2fbc7a290890a2205e469790431082003422842b180aa3ffc15c8ff284a73794535421180be012404181832722094c06a807f263600c40cb821084a7017c2ed80828423060c98d82d90eca001c1db831511f1017e041805500be0adc7cc821104a63cbc13a82b7058e0ac47c684611f1e01644368f7907363e0a158c2b7058e092c7c142538422015402f82b71f323bdc16d863501060b1c23384651f1a3e3c2f98f8301c6283c8e6888f056251ea108c05505b6020c1088ef70c6a094c238421180aa017c15b8ef705b618d404182531f1a084402a805f056e020c00182511f323e4c34282c708c63e34ac38f8280bf01548208ac101063e2c77b82db0c6a424c16382dd073e422c507805f291a1fc48e687b1107e223c258945f1e8912c623390890be60104a0c854708790e7e230846521123c5c7a242dda126181c84786850962094c84442b18cf65592129c5ff0caa4d6c32c4055856a0ac414e825322220acc7f0809b01060b1c8c98269270a437c16e80d505b2001c07486390dee01548e6888f209501563b581830fb62d4c5078f7300aa461c02484f300610b7612982b50562437c0419193053a44441598fe1058e04ac8c282dd1ee6092e12582f91c290b7615a82b104a60acc7f0829d2222020c16390df073e0ac415a91930bea09a414e911105663f848c686850fd61a647b9429f82e2084a129c29f04a60b7431a80832546478405d91fb040607ec02781d70bfa545a340ca831425094e15882b31f42094c04182dd058e3f7c2fa86810c0e19ec30e87eb111e3cd48e68a0f08ca3f62340c2b105663f7c7d0825305ba020c14f86350cf60b1c9ad86590bfe561c7eb4543808e0e6227bc5ff0cb110ce30283988817539416c433f8e76186a17bc4b909a50b7646b829f8106470c14f42c980a202e214fc083053e1f44a7292e6853f0ac47d5854301064b3c26988c304fa0ac445d8faa83bb512417b82e1182504ae02891fa81e70e4c3fa4083825603cc77b808305920a7c15c90631e9642d4a8081dd198e09f413a82dd05c22e0a16ec27517a90b26041812b01e63bdc8498f45212a1a0413a82a320aa54040ee8cc7049d077604182dd010604ac0798ef70d2e0774164829f0572418c7a590b5215218fca808275116609f497642c9810604ac07993cd0d2e424c7a28275049f09f45ea41dd81e61a5c13e926a810704ac0798ef7010601240ee82c9020a237c1c2824f053e0ae48318d8d23be175c2f292590d990b260ee812b01e63bdc34b93cd05920224081800308421d74aaf833f053e0ae483190a9214218fc8528d3911c10cfe001812b01e64f3434b9095211e0a8c82a863f08162b045ee42c9825603cc77b8049049e0a7c15c91fb20c5093e09580f31dee425415191fb20a9077609580f31dee01240a289130d2e282433d91fb03ba) (ReplayFast.packedGroup 6 0x178414380f308460dd4401805505be0ad4882829d210d0ad615a8f7c85bf477c04d83e50525077e0ee80ba81e704cc06e81450802077414382f3010e00ac02a837f082e0e7c211816305c20f9417880f3236e176c0d994dd0f6d03ce02a92b523be13b2015c0550e8600aa071c13300de037402a83bd0bc20a1c21182f1073e058417083070f56205c40987cb101e20740c0833103be1e62015c1dd016a04cc06e86570cf60bd437b87910fba119c0158a0901c609e4911842f0c6a08ac05d840b05be1a62071c2f50266195c3c887dd01ba07740158a090802119c37b867b00aa105c1a680f308161a6407182df8c42225c41f840b0be603740ee82df086d00ae32b82f50f221f74347945503ba02d402a802b04f60fbc20187198e3213ca17ac65705ea1a4407482710802097a1a6c049285a0d32138c1dd01ba09c217cc6070c0a435a17ac1dd01ba195c074932104e10a862fe945c83bb0a848f181dc854301543a182a10cae13443c887dc854304cc044805501d20bd439f82f9054203a402a82f50266022439f82f90e72100411f822d11962392340c69d01790be606e8c1d117e1a6a17ac2f505f23c9c32b42f98266022406e8bfc85eb03a417a865705431344990425f8c364eaa071c40b01c609a412f82a120710bd6099808907210ac61c282b082670bd406e82f90d021e4409980b513761a5413e8f3d11ce0b7c46848e78cce26d217ac0dd05f21a0409980e9198e09c64e188f305e904ce09985fd01ba0be413e8a0911f61a043ca840111ce35e432c868f0c6213cc2ee922304e208ac05d89a71416532c506835b13b90b7e47a82df1716154c54f48f591ea2772228c01f08a123ee34080dd05f209f450480e92642100402a876724c91a6634c829d05663eb21d6c3ad0529102e205829d05663ec2479c55713ad0bd6a6682f518750be634082f923c523ae2ab8cb485f31a04688868109a20be434088eb24b2239a475c68105f201540dd80dd26e21d0c68580550fba0fbc3c8882507751f763ee869a85f31a048f186811a221a0417c8dc706161344116811311f6241a473c79526421f76a938a0685f3015413e868107ee24c43c6864f0c9a0be44b686bd26b10be606e88be85c30b8452682df18210b8617c82e1144d1e6614e839c873f28941cf468181ba077434082f905c228aa340ca6b05be30a2179ca8905f20b8451c41dd81ba0774179949517a90bce06e82e105e62e0a0eec0dd03ba4fa434080dd182e0b843ee8abe8d0330ac1708cfc8bc351f417c82e113bd108ea5c8c0a85e30bc4605947d02762cc21cfca4905be303a178c2f905c227f2177c37f0501068615d869d03410b5611481d48577041c07f821283bb03740ee41438bea050a099c74300a90386129823e81bb037407091c301ba0c3402a87432b1e0b52070c0dd2386015409980dd01c2486c17792b50576291405d92590cae13b409f93b30fb60b52177c0dd01d20b52070c0dd026603848e188c2849717842ea86cc81c3486c06ec13301ba092c3cc80e1073e03a47708b8701d2331c02a808b002e012402585db05de0f9492c81b305310bbe15d868114090aee47582f105e627d2070c05502660374070824b07ca0bbc15d867107260a6215dc0550266092c06e80e104560f9415d879905de108c3c992b100063b84045804d115a11a2177c13304960374070822b00060b1c0b2840701aa01fc042895d04264f9c16c80270ed6001c0b888f90d5e14ea15dc40703762aa41a686392705044607182bb1a710386070813301ba000c125879900aa0444473879325620bbc3ed88f30d8a0fd2479c2c702ca0a3437289b491cf04440708799049604cc211411181c21e6406e824b0266101c06a822d02221edc26885db11c20bcc5b08afb02763192470caa7165204ec5ca46758e5e3372070c0dd0136365206ec24b0f3203841cf80e9198e092c070839f0266092c06e920d0f323aac79b82750cea4f3a070c799049604cc06e920d01c2108c3c992b1115b4e1426946858d8a0bba284c0ad1425108e0748cc714be0e340f140e184960374906879902661a5c7558f37206e09d434240dd84960374070839f88460e0445640e18a120e7c125879901d2331c0708b8e8ceb23ac2ab88e0873f142404d82c908e1037602a8949049604cc20393850a1219d40fd80dd05a204ac4738793073e08fa473c8e5017601541f281b315511a1634280f5143923963c788e68ceb142404d8a170495142602a809b04961e6409982c702ca035495182d927ce4c6c79e800701d219d433883e711f202f44768051136a2f94357949f0a122f32340c13b1489092e099879911e64ac43c888e50d022414001824b0f32478c4794905871e0d8c0f14681920a04cc6848680920b2394479879925621e3402a80d51dea0fda472c8f30f324ac404d87910d2e04cc79591e31e7a239247ec38728ad23ee028847091d31e2c2ee479980aa18d486e88e907ce547c6b780070f31232e37988ca91d304cc02a90dd0e7223cc327863511d20e44217935b11d204cc26888e491e704cc79f48ed86164802475c9dd05f22aca474c66d058e059420387910dc608fa472cc1b17720bd4a638a5491c7000c23448e194360be45fb4149a41e052234cd49720ad04ce099869923851aa662a86a915d51c662fe86310e32)) (q (ReplayFast.packedGroup 6 0x10463b2874884ef101413b43bf85da17f43988658876f3d3c1fb438f84a618421b1c6c90d820d9a0fec88107dd077e3be8727263e104200ec36309a22c6c1db91e3003a07f451b87c30c9e1e340ef81830d3625b4335847126da11bca478c1e86c70edc08291e3003a193c3c681df030625b41b186c126d90d8e7f481df26a600748f1864d0c9e24a403f838f0f1a0edc082869b030625b43358469183e1af45768362871f24a42a1436386c60e3c3cc401d876e478c469801d09a207f458d8a371a160edc0ef93530306478c003867b01ca467c1dc8935077e08a405880b30b725154718803108de560422f84710bfe2de42224935a0d23d7c2fa80390bf6430a00ec01d12530edc8f188d3a5464dc200ec543076e0414685804903be4d4c00e8f39077d00762a187cb00fe0edc082958101fa040c02481df26a6060c8f18fe9016224bc4ae8d890426007446983630f31150e0ef8007233e077c00390690bea0edc082913b23c619ec86192d10c0e1874447879b0a8638bc89b9463192a44e22a1c1df000e19ec2318542876f24a42688e2503be0aac0c191e326b6108c68593230d620eda494d1e31b12077c268958113c64d4c0c1801d12523fa497145a7a61e169a0cec19d0aed10e60208ced087124c60c18a1f03ad0f061e083d7169924be05880b31239065e1dc819710020ed248ec40502d600c4109812d06a524164cc831a8c5b008c49a45879b120072189c5fd1bda0c4a2c0cecd178115065de8361174d0a7614e8bc287572fc455b854d17f50c4e33c84f2853f11f414f41dfa3c60c4c0ef84d11b12360c00ec5fd00390c4e3a191e2859f16046778cdd0b0e2d7a10cc2191e85077e16781df075613448f185ff080a3fa40879581146e2c6c028835325c608ec3ca822d12da084c18989068757077c1d542cf9fd20b3c3ca8a9a859f3fa41c782cf03be001c33d80e51eba44c483385f5007217ec860440b8be62da421b43998dde1842151c16905450d367db9131224e10bcac290c083bf150408281df01fa040c02491e31fd2001c33d807f0732118c2ff8e2f28c618b46c186590bca199c4b693210ec2084c2058905059e10bc89690c12262419c89591290bea0d32316d1e30a820e642318e2f28c6040c08281df01fa1e349ad869b26e21dcc10993a51fd2001c167838d12390e662a0807f020a077c07e81030c5a1dcc109839902de55f423443999fd20b3c003867b071a0e62316c54100fe041407e804923c63fa4003867b26421a6c3b0878d1b06102c167838f0733430489890670732449a2a0d1e3125e1a3c4f18fe90cce1dac042862d08c617fc32c854112620e3421785188c5b02148f1892f0d1e278c3368fe90cd61dac3168d8312764b8c1a988db120e04c48f4943e927724bc7f4875d153624a2316cfe9000e24c4167838d1f6e419c8938f27085e0a9c316944e9263278c8f18fe925c60d4c46d823b120e0c4c211492f9fd21344ac089e326424b8c494cfe9071e249e21784f0924b51947c34255a0e2451480a912d1a3641c486582552259248e2018212923b43bc89690c12256124c89449138d8a1112486c00725fa40ea1ccc0470c0e09641cc490587ee02c405988d382d60e3a2fdc26311a50ad61d282b50db1131e263924c84af17ec12b949a91cb116c018462d97722f5c1b788e4892718b404a8493108a325247dc3f72281176e00385da91eb18f414a48f3830600c2472cbb917a62f2c90b8b8291a30af47ea48cb857e0b047e748c9858245ea45fd12520ce0afc8994855800e35cc74582c11bc10f2e4648f04877f0f2c1df45db8bb6453241fc00723691fee42d8cc68fbb329464d83cd196d0f2e1eb83e3079632722a1d0690a8644d23e5c0071c920a946f04799800e419c15290ee8e7f001c83882a521e91ce61e883dd07be2d5238fc00710a90aae003871f0e720af415590508e73001c3fd43ad9c520eb238fc007276d1a668928fb7057a419a070c64d0c9e1b5c0704685800e22dc8348fb90582450233cc7390c6219622f0c6e702e1176e003901e89db001c4d644238f1a193c4b6440b8dfa0fda1f9caff15c6058c56c43ad800e39249dc8d72873f17cc2f8914c86d3241c77a434f808a3fc21a6c52328f50c366338ac70aae318a17accdd118a32aa179c17b02fe3cea178c25306a50b861ad8c9685bf0da41ba8c46856b08a41f942b18a320ce4151c4eb0a790a76552854d177d0a1e200809b2a02059a0f1cbb50e122fea0efd4c1146d077636c91b6828b072c4764133813a12e2088c2ed0ca903ce145867881d326dc124812e81c702c44b240dd8c7a0eb202ac3e7071500ae38f92ca800f04cc06e805503ba02d401580e301d249ac504800305ba1e4466389bb0ed6001c473836728ae1abc20b853b069a044404840e981c600ac0ee80dd01d21ae4158945681d303a409980dd028a03cc07187d30056077434240f381c604cc06e8145070a1f4c0ee85e100560154074842307ea015418681e3074a0d6c1a7839e81d304cc07180dd028a1f4c0ef40e38056077406e80e901c649ac6638a0881c703a401580f301c609c63c6869481c703cc09980870056077406e8055028a1784143925907ce108c178837501c60dfc4018055256a0b7c151902081e703a401580f3198e09c2079c133010e00ac0ee80dd028a) (q (ReplayFast.packedGroup 6 0x724019847d00ce22d44f980f3165a278c4288085019e1e2c36286bd137a1b0c1c3835326ca0a444f691b6852322041b589f10cea13e43b684d90e6640ca079c851258208b43c988db2962108406891b70536270c4f6876d07e1033e59688b513c6389442880cf1166242422b84550cde08a44f888fd136a13641a985ab0cea055c27c9032819f2cb445a89e3124e0d4c15a860d183e1704a0080cf00620a4407942b593c622d41a98851270646dc15a868493e7019c23e80330392214445a89d6924f0e1c1af842f25da44b245ac76b1166138a23ec00708f909de13b823b2ac111f60198e2510a218ac116847d0b2d18ae1c889268b2f50fc2788023085e0e441c6822d010a09da019c007006501862a48596806700cc231804d0116072445a80610c5527c65e78bd28c5721e475582ff132208f483c906d0c5641ba4f3c4f1071a10ba030c03308c601340e4808b116a17fc6b780608cc71f2481f405ba36e1a1469181c10acd00ce4f38663039211a4033808b0066012c02d49ed8c7a18e4279405b97de259c7558879139610ec17f8991136620dc11e86c510863e1c83c906f1576045433f805a93cf072419c846893cb0d9434c425984b2400419490be93bf502c27949dd8e820a824edc9e915f6130c57c49d9880a1ba4176499198ca28fc2618c6290431c044c8466388d207244a1839300ce195c19c878b0c2a20842008b170636164433189d70ed6138c3f981fb05560c4c91149d78222195a410c9d30dd2138c1c3835f270a20824e9c657137a0e1c202811086730c34a1f84f1047a115483b833920e127467cf8fbd1f6a1b7c7e149cd83f612e223ac475240d122654e848b09121c6c27949a5808e26924e5c9670a2225924e4d3fd16060ddc97649c7938e2c5458f49c78a9234824e1c23f27060a6a260ca6919a2130467b49bfa2d6406c83c820721a526ee33f89b9a64a41e24a7c90711b5113e8fb844e8a8318fc8db43658a82253c641836515e525c65c18bb917aa2a9c4b88ba486bf0d7c9e349b7816a1b941b549b399ba298c2618cde8f871e2c3e1499fa196453c88f86df22b513664cf914a83c328540f08a1513b213624d6c915096d0b6647c82d8807b3eec01e9010934b01047c342ff97aa284c2618bd285cb0b9417f8c2886734eb454583390c32334c25f8cf693432d845ab84bd16bd04462fe873b0221267e862825920d526766708bcd0c32337a4c5c5d52aa9124e8a890d122be43e4249915692870064949433994d61864536427988c652620e4c01d0726072413c83390f2a331c9588a748673007419c827908ca02d44c5879112861a5468688e7131f19d43978ce70a922be24c5c39104f224161bc88028e33406483b8329224109e60e4863506721a3c00e8465072602d47148663131609e437287188ee3317c631854d158d07268db898b0f22007419c84cb08ce0e4c05a8d63131e263413c870324de179432686e9085e0724911841d03ee08ac04883f50776483c48291b30a510726155801d13160ce43c8898f0e061ba4347926f0ede02d413c864d08ce3a346ed83f7241e46cc3b881c90a51263e4c782aa93231bfc17689b4931f262c19c868f06251dc64008a7900321dc24c5c927071a0ce423294988c1344bc8338fb7224e44c480685f50d320e9488c8119065218224c4c1f903a50a4611c82909067001c419498787ae2d3a169c4bd05a52616285904492e3087c4b84811830620424c1c0072061239e33488e689df1674277497f800e40224bec0071ee9183e0038b70858b001c162406b80d6183a4bdd4ed016925e62b785150bae123401385d909f525de0438081011202d40184413800e104a4bac64f0c9a007405a836a92e71304a5a46898ef21a220b3c40102cd25c6330956a83df0f640f7496f87d249f21f8c01d07e1256632f90ae86030c0471b4949899640ba440caed1a19161e7f89005054e3dea19cc01d07263c8c00e839306724c843368a750d2e0aac3a1869706721e54ac0840105da096a030c24512b22a2ca3282a700c10ce600e8339016a1a5c440801d067202d42c3869686730e4419c434d869a12fc61b8cd4869b27a42ab8a6c8673560400e8393016a0d340268273011601942178338869b560434b801d016a0d34200879526420bb4334842f09e227042c3434d803a19ec4a4866d141210bc1a68bb9154e0db45ca49498cf61a6c3c883791291169e8e085a6840f181c1034959a0da40ec4ac906e92cf41ac8a682c11f7525960038ff120360b047bd49618092528c045495f99ba332c25f8a6292b3124c8284957a02241ac194911c86bf482c1af40cf8062241c06746a986ea33021b7c36f06da2c321f9c3f315f9116e354845b159e0d5c56e445b86c20db462343398a320ce4599853f08b627da4a9c12d042515062a08aaa86bf2b941af8ad8929f0ddc1af8ada929b009c0cd8ddc9293238c1a645ed8bda14fa341c22115c90d062bf86832ab20d024a2c529025e091a359c12f0d65250e3c8894286830d042c5858d16c9250e47e869492771b9c4de47ff8c9e1e343ff86d726810b763c682dd27ea26ec21589c0926b0deca6f49298212040410948df91be08fa469c7911375220635e84228f871b8c398823e8e2302c405980308c230fdc38883ee8b7305b4071454387ee4492268c4571335) (ReplayFast.packedGroup 6 0x18641bc8e6680b727742fe852910be04bc3a188f2806702d44a1805b080200cc0258653011608ac03280630a8a159c0db927908421d6c3c9838d01f350041a9403380b6079c019894317be09b407c85908877255c38c843b106e20e43cd88690f3e214443187f92832181c863486384b241b481d8507240e1abc295928281f31bdc001846717de250c5ef803d08ca0724037863d12ae1c6421d88390f3e21445798bcd01f20dc4401485192ae14448098ff104b2506207cc6ff0f26100425d8af3179a298c66f8c8b043a03e4611867509a6546c33b870d1e0518f64e58c5c8b230e34367878f0b22488c0fd8d23236d131e2d4824688fb26fc2cd8b9e84db250c0f38bdf08fa1c6402d803306b21e4c26393e504da200a263c00303ce00cc4a18bdf06b21b1c35f805b0802119405a81c909a6245427986e506d618f48db447d8006079c25d81c900de2e5451f8c4118ca2b1c10e80f9115a30121acc38d100611f438c86fb098e2ad41ac8ae0898f0df41ad8bae88fb319c37d8eaa86e70e3423e880309e20dcc8de8c9080cf0cbc263403383ce016c200800308ca119c0e4861910a2019c01984d280cf1004318862f1d1a13cc03348518f26100405a82e70bbe18bc31988212446273426946198bfa0e344ee80671695141e83690730a0e419223eceab172a319c30c8c64889f185436841e780061194686805b162e50fa02dc1e7089e250c329804b0116018c032805a889f000c0f3847d08ca119c227845d0c130d7c401445d9a1a12a2227c00303ce117423e846712861afc2278851063646dca94927b1e3a2b342ce835f0c11214623e800308ca15ce686857284db27c41368ff120ca05ec1918ac68b2f46dc1d286848ae710bc4f8444f80060724269849108ca119c2b9835f089d15ce00181e708ba1194a2b81c909a612e410490268ae30a5c8db44c78652446a23ec1e708ba0e1c00184651a1a119c23e83870dd21014244870109420b94279848d0ae615c429484a888fb000c23381e708ca11740e483871a1a11f4254c9cb0ce911f61c384050d7e1b1c05a84d3236e3c0c48a84b913da537222ec391120909e63748d0d048e26d435f92f30dca0c743b2932906a5079e13c8d6304f2000c24886330c86119423384bb039211740f3847d080e00ca0f3c00308ce1194248845d04f218cc0e481e704c200ca0f3c00308ce119424881e708bb0e441bc9127226244a44d29049087646bc302845d106d09e613c86430006119425d81c909a63c0c23ecbb917aa2a9c5ca8b83081e19841b692d684f307242178391070e1ba44e942458a1a144480b40418be650640208d9e83cf0e1c37481c913a500ce45a8c988007000c0e4824510f20ffc38f4003800e000c231827910c611f401985972abe515c1bc403388fa218c00182790066072425492c11f2a18fc0f391b6895307244e4447d800609e401981c9062227121a0c88b0af10c46319856480cf1d0ca98400391c6019c0198003270a1502001c0030066019c23484ab11b602d422b84a908020c443c9847c8623019c7f5846880cf0d0400182792962019c234400391020724001827910c62204188885113c6039424884c7204e0d7a263d1271f6e44cc89880410cfe131a188c8631102035c4f192ef287d000e001831090a300cc31988631102035c4f192ef10a20724a1f85fd1c7e22d62fe87430d7a060c48a87c2910309e401981c9139247744d34863839209e421782fe8c77449c288900c889f449c83391292182113c7134637a0ce4034194911889831ba420289d685cf1b1464c429189821b4a13cc03305220b9c13c44c1aa26186a172c6370c7509e613c81c906824e14172427984f20d049c280330392130402688630a8113062608a73052209e41c0834112861e4c2008033039211a4254880105fe26444d984d90e320a6e288829a89830d0405a827900661f94260846311011f9631b8673136913061a080b504f200cc23484a908ae1f944ef42e78802278c712822d1212236c06884c085cb0bfc1728a6b05ce28aa13cc00704f1165e06b88da898347746b191b68683072419cc341098109e61c6806704f211a2033c0670b2e072419c4881896e013496e4311a7763072174c04d2aa50a46174838707220c444f18981039200cc02688630c02118c22286c50d7e0a4448a955e90c7180448981e6862301343748033039202d404580632876180435882d90a8218041c980b508c618cc0f38d6312aa26da01ec03d008a01047bd42e9870e0e4417489e31302021423480670dd200cc440886306a60c4445a803086230c44a2291b6916b02948db48818dd210140e489d685d300cc0e4839305d111f630d8f2885d30e441c386e9080a0ba44eb85408683298453584bf19a50cb662d8c65097a318a15acb9d172e12f45cf41dd865a4052079ce8d1931033e47483868067001c01989e308fa214407982b5258208b43c98421019e0f9c0ee429b84b23fc2067c47d019e118c01982b525820134428822d11b603443c9842101e6278c03d81c9236e08e414d86d9129e0f94755899913e224944dc82c1022a0d0443742b5819e11f415a83f1809a1b1439142b581e600cc23e80cf08c62df4148c9e3039221e48db868513920fbc40183a516f60e1a079c0cf08fa07242ff804d1226195a067c8e308d2)))) (q (q (ReplayFast.packedGroup 6 0x2164f48a690a9a299203fc347074e084a01ec201131100b60c181cb02a9008e48690d28007001c0118003005a118c0e481050c022dca016c02308c60a6c01e8b170802000c0e48103009200b4136851b2a3500b600181c902060a6c01e87930842012401193d30882118ca588401162e03f4082801d016249648e081d11a461afc28d951b053e00b44d684892ab2195c419849313e20e544dd8cf08047000c0e4810508d20a6c01e94b102061e4c210807f0802092458b80fd003a01249e98213004617bc0719259215a0212071c0bd04da026c04e8535207a16941ac4085800603f420081030842092405480b101c61c440e880e9012213648198674804711a43c9842129622c5c20081990dfe1afc36282870046021405e826d07ea11644da871d12990216071871103a213bc4a2403d800e0a6c0e4807f0006041400e86f7010a118c01e94572836557c21792ed22be432c896824920e240540ee8206810b072403f8003015200f40428249280a398c7338405085e0c7c1908b90849303f408182e6810b021401e8003085e0a6c0e48105003a0124a2b8255017a55049764085807a000c14d81c901fa040c03f8105009210bc00e846904aa4bb422a809124de02c421780a90492007437b80850d8a258c32b847d00620d7c13c8636807b0a6c0e4800301fa040c03f810500920dc41c386e9003a0dcc13b83870dd202f44e9809b007a260a1b9c92f0047008c4994371870e1ba400e86c5010a0fdc0c1891d0136274c4be408584ee1ba4042892e84db02f42288680807b0244136803c86cb07140dd821286b30b3c419429b93ce001c14d42e784d61edc0e581830e210a6e14d8023091d0a6e0e4807f0006041402480fd080a1bf418581c900fe000c0248405020600c49d2869c84f304a44a9426d9376508a12cc01d0cad07264b08002833709ac0ac41998fb64e0a084caa306ae2a92046c9ed1369016e1b88a5a807b271c585403397d2154c55b4003800e000c0198017003e009c014839301a20424232803d011a194c0ac895d00b60664a58835f0a3e399ca8d86e0833300cc0138017011a056401e839300061194a1f851f0a761d6c983862a811b00f401983930006009c25d81c9011a06645ef819b2962515c304938307fd066e3678f9506f21a643a183588333023401e800308ca119c0e48d0d117249bca2b845d11d203ca046c05b007a00cc1c9800308ce009c0e4819917be0234a58835f0c6e1dc20ccc05b007a00cc1c9800308ce072404694b10dce4f941af876113ae200a046c26d06e5016e00184650ae600f6001803308ca0e4c08480e5003e119c0688029004e023400b803d0ca605641b281a312ba13fca058d0d04260d1ca2c89d10872450c862911d0dbe451a01ec0330726000c23281c900b6066c1c685ef04b21bdc001803308ce2fbc013839308ca066c5ef803d0331096602d81c9000600cc013839308ce11940cd838d0f2617bc20084cd02120344362825910b20a7c4608191098d096636284ff17de1bfc37b802717be00f4014852b278a01ec1308201014e3aac4f689b50c0609e44ab8437106e1e6c14d82590ff10a6e8369207207509e6632859b137d066e56f949880b7000c019839308ca042423381c907220e1c68686e900b609e40cd83470ee219d438c8957053602420cdc405004e24a41a9819b280109e61c88701070e1ba468684050052009c36284c711820d1c173843b236e02944f6827888770e1c27f8d0d0a2e10ea173c2ed05cd10ee3b8871912ae27c42f9843704b220dc434850680b70e1c001803308ca343420283930212007c0688029002e07244ae8811160a084c3a2834700b603cc00184670951016e00181a308ca343427f805a84c30b94243405b80660e4c00180e508ce02343b8895713e210e4492403380b6012c0018033021204040e4807f08ca09841b2843b06be10047ca826b067a00c221dc00300660404084805b00fe119413083650096399c13580310472269a1b2c04b071a0e1c2008793084209ac3db87f102b21b9c9e28e332a350986019800308ca01fc02d804b021204042028d0d04d600c4042c023126d016e00184670c320d9402d8033010a52c430440858c320d94130805b0066000c0428386833310ec31e408588021c0437f81090202021403f8465099a12245968031166604bc33a85a7160a458c16781990aed169e200812f08421d1474685a7053246da30cc36504c2000c232845c898334b42f2957487ff0e1c321861886cb098402d8033039213042f794b106ca0d7c31d436593ca0d941ff89a68bdf1bfc1c3840113ad098602d803300fe02142f78003165a00c464984650202042432886c50d7e27c43858529025e502c130470b965a13fc08481010a2e1c2c3e88319025a04a420189288fa32fbc01e8957087a20dc434823d0a0d1c2e202816b0e16084c0c785a88ca32cb46318ac7006215346498c5e8bdf016c001803302020424042807f0d8e1b1425d81c90c860b9c32895030c621f4401889df0bde52c430cc42f12e1016e001846700b6000c0e4803308ca1b3c2c8838d1f2a0de431d899d2261164668688b884db27742fe885f0e864d2c1c883790d31016e00181c9006604240808467010a01fc232949900b60d640f3cbdf0d62022e096812912460c6202dc38d00b6) (ReplayFast.packedGroup 6 0x22e41e28313100211943a186c1080717f405a898b09a653fc6b78f29055612e404b8f2a878b0c4c4008465016a1a4434780e10716100492c80bb0ece49943a08b890b4e0e3e39f82aa81c3193c326838f01c10c4e32b898f0d1e0cfca1f838504a202d427f86f10626100c3bb8875078a001c7344875800e55fc6f041c38bca1abcab081c303f24f823e5c7cb1cd1218e192900a889f17f422745bf844a16fa42cd4a510a1019e807806720d1200613e833e8ceb19d440041c78176013c0e3433f80060cfa372c68f0dca25d219fc33f10b21af439887430dfe1c042fe86f7016a11b426c8401080e0b8c3bb940528ea28247418e691cc63784192922889b30bb426c485f91ce053242ccd890bfa1b4c19f80b528161bc6a2a88208d6b17f46c486cc8d3755f434d433f800611c419f83908c7b1bc435a433f867e000c23683150c790cfe20086910d1e000c236833f04bd21568a2851120291b8e4e086e30d6921460278158905b41c489d832f20292096233828084cf099c13a80ef1f311fce627921918c51fc66318c5d0b1631a2050c0a11359131e3f884c7034e1fca408c8a70bea4cba3f9c3291f951fc6848832922e51f6e290940c8b0f001c2c347d1800e259a070c40501c100fe102803e8313001c0c442cb8a0a0b2a377c01d0ca90b664bd82d8882b1bbc20a428f87ca4cd20efc77d03bd036606c828e8f6f1494a7443ad875a21523d3c5e311a50b4631c82d08f3308ec46644b1847212c23cbc0b5003a26a22e4c0b5003a24fa0d0c5f30b91041e08381a081c31e340704781845224c201fc1f7007d120e2fe848283e3001c0f8442388461a5a3b8c65f185907664ae81d88edf1d6c95743c587a20f141ef8c9c8ec305440a780308e7f18d466493228e73080429e471d94fa2942385c73f227504b618d8319025a49fa168c2d129b914263ad85088cc7119c13e441588b214ea17dc56314cd07b63c3841505f620b40f6866283230644053470386321bf6202834905d91b869de95148a93152456246dfa666075234cc1791e611a0619c8e7685ef118417b467d81be12da33ac403062d056e0ad92b90bd9074e35681d28ca7037c4d884b281130224001441988321e5a21cc1bf0871090e12183188ca31fcc19c41c983920cbc192901c8c7b3cf428c463ba59e54a47814369a38a0da478d4327864e019c832462ba402048e61a812102460aea178c82503660bc41c5461b9e7a024230cc471094e11b2304c27d07210da60a7815106d10fee7a3922687630d1c1a483b107f6084a2f7c3271fed169e8d9920f0a51037e06d80de8a7f08747fe41c38a1214fa0dcc1c30372084a2d2c0171ad50ec610983b104ed16060b583528ae747ac63842d78eb60b5a29bd1e911710ee60ca857685af1d8c3b588de832f065c18c95130d6d065e1dc81970406544c16b45098ec61dac3b788de8117022c18d44d98eda0daa263d0911fe6069c7c541c7837e23620dec1c7037a1d5a254c7170af9124e5e98c5717990f061e08e2116a1123e53480ad16bd0626112818888fb027c3d3445d8a122ca21a0c341158d04ce04b8132887707ec4b481d4867f0cfc398876d12e910e60a781b5001600c213fc27f006510de5789313157d0ffe658855715c90f6e1ef83d1196d0eae36086c906d50bce1798ad2874f2d640568a6287273c4c7e943738a6e0e6a1a0cc5915b10c7e0568fb886131e6489242d784f20c6a147c28f05ad0b9e30d939c8587007405d42b59ed23d041608f30853b19245924255853a09544689086853f4914659429d84aa232c16141e3a9b648b455741df800e542a0bec21f162504260648a3080b7160c9f589eb10f607a443a92c6806708642788219063e00cc5d08b9d1542154c2a68b99173626349f286e7173e1e4ca838649172611541ec82b50cfa2e5a019c033043226344f8403384320c7c019810900b62ac45598aa5156e0f44209882b105e22744528ea50b7a0b9a02dc05b02fa0db414e8bc517862f24619855307be19245dd8bbd097a4dd42c041098f262c5c9f283db154d00ce10c81090d8e02445f293e50f2600cc1c98ab08067086408486c701224f943c98be50bfa49bc0ef81e30c9200ca084c21902120a7c1d38ab0853f0424003926f0432077c2a6829f17ca2f1477f8bff17da3a5c5fa8ce50a850a7e10c83730dce274c12481e3800e44ca0efc00717ee2f0c5fd864907a2087c58981df10561d440f18707113a4b5c5f98ea50976067c2bf834108e1042610c8aa70f264f9410c80910cae0eac27f8b17053e15345f6864902123dbc0bc902123665164293916f230245eca0b92c911790a7e3c993e5043202443818657126e1b8c31283ab09fe2c5c2048939127a0a7c5fb864902123dbc84381790bea40848d9852722de45ec18488bd2516436a084c6572305016e02d810887b70d6c5d5854d17510e9e5598393954a07bc55b4373853a07bc1d54371899a22ca0f7c007258620ac44e83d903de16f475243598e8a222a18fc9bd0d8a1b9c04842e787be0b9c307429f853e2f0a173c75121050a7e58b8baa85370354a6e427784f20c72136c007117d09567e7907f058245e2124d49f17a9077658984150f0234a2017d0331206143c01741c9a2e20ca48114199828204fc54a40e98e72313c59d83db18d1038e10f92d50301)) (q (ReplayFast.packedGroup 6 0x236e33692fa875b2a340a08aa085c7151c7624205800e081437b88da840b08146d28de1280a398c194804305c648a47414205840a0eb246dc8d91686399a46cc35511a7101c13f442380ae00ec2f98607084523467e480f122c10b4635882d08b77146ca7540f5806e05e42dd40ef81de03d47f348cd893e4892465c1791ebd11de2f984768c1b016430648c980ae098c92748bf9c8a11c245ac45908d9059e0b383f691671ac46d844c192f21454222801700321302091c1cd02461eea107cc4915ad03660bc8984805300a406c409f841e027a456c05328ed1dce11c8772838f08140e3439980320e622adc2050ab519d63b586749123132caa848898706000a3b4c3e720550bf606d94ac85e307dc17841ed803a235a0eec2fd03d9056e96181dc80b7130c02d415582aa056a329c0490ca510e6027843885cf180417341d983060762381c5e50e0518ae102862a864f0ef419343bf8ec61da43ac83be891b470405d448780a6147495c40a1891a0284243488181aa0b6243ac5ff0622245445941f18ef207c23c3c8750f0e1df467f487599661de465b486fa84e15bc2f284a309f631dc097485fa43a266a408c25100051f2e6538c0d09721d8cab144058c0e2042200c01d0802021c203801d010e09fa200c27d003a02d432786c50f1a119c231896d26fa50fa170c04f01710b7e16f82e0876f412c8e987ae840b001c716840523661f2c71682050802072c1db4819800e21bc7e282c122d1203613188910fd913e60a484f890130ca47da480192aa134a2d6c05129910eee0c983ba85a31484abc409f813e0b42255c4ab08d10f261e48bd28777079c1dd408b8b5a022a2f4c5e9222a2c9a2f4c13b0bd107c6330864903e103661b588f901b119d63ad83490ce906f629881bd01750b5e16b853a8f3300dc29694ae85431d0c15046a98bfa2064a8184f305410dee236849f08e10dbe579837b06de1aa21bdcc6706f631421b4c18306d11dce47c8b6e830f14dc1c540a781ee061c05346df96661a0e1cc88e48c731c7465845e18d7a20322dcc0b500320084a528b048a3314642dbd4a5063915c638a8fcc8a331b7c0ed44eb92360e2a0c6ca41180e31bc639818d1899101e13d800286670a6414985df0c72101c1994411830616e48d841118ed61dcc088841085a34ea4168823e86e70dcc10942eb88ca09fa075c217015a03aa00ac401002a0baa1d8c08904fd022e1d8808a86a7483c9f8939a867b159c1a940f38e8603ca125c5dd0bc108460018032829f18ccab2407d80fa000a086d3030006043a01fc015045a00fc001810d02162db406880d30f32053c09389f12ac220220a7c003045a042c00e8153120e0fac19e410d828a00fe116814f021a00541168401029e09ac0ac803f05d5053e00a822d01a2034c3cc84210f260e34ab08518821b000c08940dd8112043201fc183000600541168401007e053c1c689070f26042c3408420802b0844116879308421a0c027804b080247145b68909241a005412584e301ba46da125c04b00a611b2108c4eb0ae21a0c108804f045a012c2008b6d241a1b6434283e704960e32275c683009e46da125c1570096013c0878053002a147c12591e909d515c6341804b009e483400b93e90b6e06cc2b845b7845a10049a583e70b6d1a0e00e8a5d0cad084692c815104224fa43674211809e0544025801d24b208b4200865704221e4c8e085b78de246da108c38d04220f94a6c88b88423496400e86570d0900fe0a78151045a1004483810b007e02c41084317a36e165c2db8316844f42044648fd08353089c0d48cb0844f089c34147ff99622be41b68c628ebb0d841b68c4088231d7420847778ce619bc4da476781124c02289c5132afd1ade11f83490d6d1a6e34d8f668de32db408580d50db11b960698a328d3705e480c4681839618aa306c07523a61f8a2f7c0bd0bdb026c4be40bf817e4bca06ec0dd060608fa05fc60d017d028e1a380a3042516fe2ab81148b4f34043248cfc86a709dc1a944eb899a53ba211d30b0c3d103e63187f125c2313a1d9d56127da117a1d7c3b70765028e05183af111209da1cbcc6911ba318a19fcf6d2266460c1349086862731541eb8b3e85e30814101827917bd08769f8927b05321c6c2ba41c9839241ec2f7908e814f103c053821d14b10ade8a6957f20f1082e8fd897c838753641c640a7881e16fc5754087816a200418982b7000e17f404380a70dce1c040e1846908aa03cc35e870f0d0213620e1c6e72886082c4eb40a78bfa0a849bd86d10e861cec0e14087856e22142fe8007056e0c4c19f8801010e020415087430d82029c234845908aa12c4151c3390e15029e360873b0e8617f405a84651a1a0a8c0a4838b00620e5c95784210e7e02ec0fb81f903f64a6479480a6856f0adc17880b50bfa21fc132c79104c9100e824906b0bea452a178c2b7062602d4201885f0bfa0e2c0b78d8f08460bc2201c0b5067e0c4c15b958108d2116420083850f2a0bb41d586b4878b42fca0b90cc8733009c27585ec856f0c4c40080b508ca1a443478399056e34ac05a831310021194348868f07320adc20087ff04bd05266868148856f01ec37385fd12d6082c15b4313931e1a84189833f10020204a1f84690cae1e4434d431390020c4c1e284650d7a1b943a18402878b) (q (ReplayFast.packedGroup 6 0x3cb444b81a71c1a356c7798f2104de05e443781410409225e2da8d351b6e37346cb826f015a15123e1c7c90f86243a407c8990f92203c44b88c190da3b2a44bc897113321b4495489790da3b8ca14884710a654ec76788971dd220340a74897858237ca272d4290ef6357208fc6a7023e1392449c5f308791eb63d68e64911b11846db486f8b6616bc0bc953d0ef5219e230878e90bb47c47794823800e35123f7c09d01361fba410cd351b7611ec3bd481f8076011469a4817902e337240ec5b50b5e34142738d02902f16c42d985af19ce139c67740098b6a16cc004481384ea39ba407c4610f5113066fd8e0d0982381a406c5b50b5e132c6684805800e3a123f7ce532aae3b3a3e4c0071ae91f0e159892c8f5b47dca1447a9800e39ba3c7c00712591dee2da85b32a651db62d78cb08ebb263c4c6887e86f30d541bc835f0dd2392a2cdc59b18c9075e0c983e503ad090611182408eaf1e2c387823e8e9f193c32685f88e734694236470d80ea044a372c6e515b60d5c56446f195e60db462e41d38452254408281d28dcb0db41b08c428dbb3cec80d923104911b660cd804b009e042a366c0070c923dc22a2c80700b239520b4c6e70cee47d422a8f0302d21514a8d42058c2e00e4a344123840a048a35bc20510dd1ace102947e833708140cd4373840a0dca0dec205037911f6102847c867b081419e42d7840a0b5a208c20508211a0610286808d5b081435b40a3840a028a045c205011501fe102807e8d530814378408d840a023226cc20509b1074e10281d28873081421c4197840a065a0dcc2050371017e102805e85cf08141734277840a09da13cc20504f11a9610289ec873708141cd4365840a0d92172c20505c9098610282608913081424446a3840a275a34ec2050d65191e10289448c53081441045fb840a237a2fcc2050f85041e102810684bf081412f42bb840a0aea279c20509e5002e102800a8bcb08143b645df840a1d5a176c20505d91516102870c8857081436c43fd840a1ab21d0c2050d3904be102812e868708142a24315840a2302135c20504d508fe102823e8427081410942d98f9a139ca4042a7840a007405a842b07550a8614d913d00ce44d42899068850b547416c4221800e41dc15f916a83030fac05d88ed018e0f9c00381810d861af44408429284a2e0c5d988e1050a40120c0c0c702bb10a427840c78f1e001c128837f070a031c072822d24b210841de83e702ba240457d8ad915fa2b1c571877f0dba0c1c0c08af9011223dc3728af105421cd43a294030a96197c8918f5b15ea2e043238c1915ee4474273844310b906065638ad915c60c1c54a800702ae0664a01900a82bb1e3c063822d08420f9c1de925902ba05841fe822d070a0d5410a831518ce2d8c6518cf90276061418385af054e0d0c3a783a1103e208c3e487d503ea06040d680c100de4af210ac221042a2d7a18ac355099208542ab8c63194204ec18382a70f5505761c2837f02ba3242063c38506fe031c6488ad902bb155c64640c7a4b2031c56389e9070a2bec0038a95017602b41ee85df15f2130c9698fc10afe161457b943f09ce0c5439c815c8bbf001c0ab81991ef5031e1c280070bbe29b4633925916c602ec056813b1ef6055c6338b6307ba29b40568cfd000e33e49d692d31f8215342bf8cf309a633ac22a84e72a12031a2efc5df070a0c322efc37f0aae001c92c80bb16be123c1ee813b1ef63ee41f38ca127260c1c7da416382c633e2198c19902ae0a6a153c307078e061440b88130faa203c40e81ad06620a9c1ce45db958e0d5c56c452b8eba375a1f9c3f3158d058e67d8c8d1942058c63144c98aae2d7a0ccc1a309922bcc0cc8ac6899304ec09e8c5c852308141484495840a1aa2222c697067110a612880031e790d7609287ba8537001c8074293888a100432c424f8c0e203203ac00701fa03fc79e807520e241e483b867f01fa093a03ac0070a5608cc06880d501fa0d7479e829b0c4a18fc149828301fe24b406b801d01ca01d46a18f691ece3d8c7b082bf0cfe10a47af83a51eb609f47a68b8d17ba181c9bf9337092a223c44b8893100a174c433889b0d4a1a8c264864b0ef62232295c5f90bea45aa03ac35d000e176c295807504bb015c869407581fe001c1ae85db0a56458401c80fd1e7a039403a825d0f5114ae06a80d10526001c07e80ff01ca0afc2ef913b074a447c865918b11920ca48a2852b2029177e33f8f3d049f007412745db81a2035407e835d1e7a0a4c003916b057e44fc1d285db00ae43422edc0e521e62af438c914b0a57072c53b425d90d21e6c01c835d053617942eb85df0c4a035431f8239000e034c06b80e504de01d43d687b31136210444c85fb00a2241c08b85db22b21fbc8a9845f0a56097482590d284bb175c37b8e450b764d8c8b4916509fe09722edc26f053617942eb86250bb517ee713914d0bb719fc32586210b931c8437b86cc86bb03f441f80ff072a260c471897d000e00740728f3d004608d4303805706ba41e48288abd0cfe17c476a86290bb625042e485fb111e01442e98907006e3fc48ff812720ca1a9c839435d80ae181c07280390bea01d48c587a90f66473444c87ed0c3e0cdc37b835d071a13b2011c0070045238e07e827c91bb1c8c238420f8636483c010820f0859) (ReplayFast.packedGroup 6 0x20dc0078013004a246448f8009117a251c28681270f76245a012c00900ee04e4012803d001e37342f98072804b00f4007881f09ca1e6c41b81230be6009421e4123807a048a09cc03d001e207c272879b106e13fc28b843d0be6048e6e68d5d02723c8203bc1a5002500f64028009000a00f447f9415128d00f600794290f3620dc0048005002600f46e18e07051201662868e231e2900f600794290f3620dc004803d09fe147c1448d96807b002401e801300922b546cb403d8d5e003ca14879b106e0024144850d068a372403b8d67007a004caa68f248013003c28887ad1c26003c28887ad051220dc3cd80091c81003e007801312563b8ca14884710a61fbc02c8f2b1aa1016600780131dc650a40028ed7024647c46d9884d0f66016440989ce8247003c0028ed700263b740918d51027236cc0d2c04f280d048e0078ee32852004c42388530fde3cac4954077802636ec35b8dc880e7004c35b91f1104100f62da85b30bee54fc23d8843089a20dc92d400f80260144002800f08ce1f3c47f400f8c020014009886d234a13fc28d8dc310de3562002c005002600f427f85010a0a003c0d2811f00e621b40918edc807b001401e886b101601dc01e886b101606bc23384e4835f00f4435880b285224620d2c86b101600144368077a8523b8a01ec0050b6a16c42d99539023e137c26e800d022e172c229884d0f4a00f403b8db3128e36ac6e684671a6a03ce5ef83370fda367203bc5271d3246cc00d940e807b004c428800f802617346d940058b6a16c42d98503001e137c26e80050079003e2da85b310d61e84405883d089611342e2800e80e7004c488835d122d00f600685c71fda1132012c5110a1a3722009c5b50b5e33442d7878f0f92004c266848e802755b401e878f002610d421887550b6207940f9874d0b6616bc03981db18da0ef46778ce7000e065435981d514d208ac3b686d5106220bc3de88a50996115467b80250d1501ceab6878f00ee1d0403940778b6216bc677956d0f1e132c2bf80130f921d543a985af0b3e01dc0038cf719f6192478386890be6213a03bc59f0b3a55b43c784cb0afe16bc24f856f022a00f4009843508621d543a9874d0b5e374c77c88610f5a345c68c868711421c92039c4cb0cad00f607986af00ee4a24a9a80730f1e16d42d78cd1034a00f496c8201035e1abc944876b094906be10185b50b5e334422a84b8807b16bca9a8073034a4bcc650807719ba04d43a981eb03ca1d3467d803d01e61abc03b81a50b5e16d466892892a6a01cc3c792f50eca06e40d784b8837303cc35780772ab64a220d2c5af0b6a334407986af00ee4a243c781a5035e03cc3578077251216d42d78cd12a6a06942d581cf19f615fc03981b90a6a05bc78184b92366309c3358f1d19ee07c465041af8412129c03d86ce834b54d403b80732ae503ce03b953500e604d42d7932719ba03cc0d287330afa08042d785b519a2115429e41a5826a01cca9a85af00ee337407985b519a24c9c2d584550f9503ce98785af19421d4c0f581e50e9a36841dc8cfb007b00f45af4077aa6a01cc2d985af0a4a147c2ba85770ec608043e68ce680e716d42d78cd10f1e127c250932700ee004c21a85af00e638cc17e89a310fe1b9c599804b06f501ce3c7849f00e64c9c03b85b10b5e14eca8d853d0ec608042bc80f31a2501de039878f0b6216bc28f93272ada127c29d853d0ec608042bc8cee80e716cc2d78ce70f1e55b424f95690a4a546c43f403d879e06ba00dc5b10b6616bc292851f27e247a468e40138f92004c40787c3264e006c01e84cb00ee01ca079cd270aaa2c6203bc5b10b5e33bc67b859f19f6195c3248ee880e7004c993803d08aa1f0c3e4880f003636cc2d78edd18da14f42878816807b1f0c01e880d09a500f640780130b5e16d46d98089160205e46a8401b9b6616d42d78cd108621d4c0f281f30e9a16bc26684551d9629a40038b5f034e069476e8eb70e8a16ac67d84ff0e5221bc8f340138f86203c009801b08c215fc6368601264e14f403d85ba8037203c3e180130c0216cc2d780730a42554c230801b00ee00f40798ce705ae546c36540f38e821d145bb83ca807b16c42d985af01e61d14511803d0a7a3472079c5a3032a3a042544077aaa600642908c2f0b3e222a039c0071cfd004e2338461002601cc27f85210a3601dc69a8d551ab2550c272407780ee21bc055d5451ddd01de30085b10b6616bc6db8dcd1b92370c3bd8dad10921a7c43988770ab217242ca40738f92118423385b51e5a01cc69a8db71b9a365c3bd805904de17d4302884d0f3615143d9888f01ca01dc30f8555074d01ce23087c9015603cc1198073057a3aea039c77b109a1ecc02c8179139e01cc133826f1d0908ce2308e131bee1dec02c8179109a1ecc03b82631bb103ce23086010b6616bc0798df710de0b2c3bd81790a1e381c4248e0d10e61d142af86f7281103ce23080f3109a1dec1598e7281e711843d980f302f21ebc72040f38f6609bc16080f31df205e4a3040f3901a03ca09cc50f10dd02ae2338d3b05663512009c7c908c2119c44c85211e5a225c0d280131a9a1d142d54013834a15fcaa280131dde0d6475d401382f25514213886f0ef6016409c884d108e1ecc4298073015654ec00982330981226623084670f92))))) (q (q (q (ReplayFast.packedGroup 6 0xca480d40df87161bcca1f4005800a1f62065c00503e902de00287de81331cf439a823e812f200c8339127039618dcabf401f813201cc0128011016a496405b80df002e007c04b809b03b62c1439e8735047e03cc37f85dd27ca032a079d3632b120a5204bc027003e005c8db897d038a027404b873d0e6a0e843918a230d3a08fc017824b119d037e00880df236e3c8c13e40df816e0a649b186a504f5032e40c880312ca143c37280ca816f01cc0129271269215c44b7859701361e2c9b19589052d026603980250b4a09ec04c936301560a6414b958912dd02ae8db81cb12f9026600880b50f161b0c37f84f30ae20ccc39a897c80ef001c9aa407380e61d14008827d0092082a02fc97708ca04ca012c05f004a01dc33b91b70b2e216a012c07700be19dc938802480ef017c05585d90c0202dc03b80df0396026206fc077038a004405a86730cde0eac4aa925901be0d945b3812f0736288c0b7816d13624a9206fc011016a19cc33783ab095a288ca528c2e816f19dca809349002216da04cce2b002202d433b9501269219cc33783ab12aa19ac003925900ee0ef40e8802f013102ae00880b50cee54049a486730cde0eac4aa866b24b224543578e2b00ee0ef40e881cb0156173401740ab8d621abc003809986de06340c3863680ef19dc034405f84f601dc947805f0022019c8db887911b6216a03bc05f00e71d1434240678976111202fc355000e004492c805f0afe167c2d087451c463914a528c2f00ce01a6a80897c80cf19b446d8339228a456c80a850b05e9017e3b2876b002202d492c928f00be19c448586eb071609f402493910b02467429b405f80be0044a8084d300220ce41ca405f8ed6496433482a70d2e00341c5827d08ca164202cc059069e41aa02cc0470086404201ec067064e218c7f8402da69216943fa402590b646da009c00706110046008801301fe02c4082822924b20094362802d039609ac0c180590e2100b601286c10d8a00f40168011002603fc05880b30452496453f827700be0e2c034836503064d142c04069a4b20094362805f0716004c01680b10166004400e8f9b02d60d2c39e87350bc6179c4bd91ed047d017e0088013020a00cc0828280807b004400980ff04520074012802d0162041492c8743029e1b140c1934714461c4402f803d00b310e402c405f88c20166275827e807b08a49a3801d0d4600f43798246807b04141c5827e804b00440098105003a0094351844f00631bfc13f40258452004400980ff0db200b4059810524b21c8c0128239000e09f4018835f070e13b2018c5eb047655841cd802f0c590096016822912de004400980ff016202cc012816b04260d940c7934528021602012c0110026041492c8024805b49640088013020a07440598183016203fc02f816b004b09fc00dc27d070d004e009801b0b42073c0128ef501aa1a1400e81ed0c2a1cdc3708c7b071d0096009801b039e060c2d08011000604040e9401b81123bd48d683e904521aa43a191b68027004c16a80892389004e0448745057100460868013002203f406980b32aa621b43c0874300e9004e00880fd08e1004611480890225003e30290c6801b00243c886c3003a02d42f04009801a0024139400d801a1e4437f82ed0bfa007405a86bd06ce17e2006c7910dfe0bb412d4009803a02d4004800d08ce4db436294550c5200ca006c01d010e0844004c663003a021c13d4005800a003c7094005801e00346ae8009000a14440bc801a801f0034004800f02f2208a007c009000a144402285b30b5e21c4449400580120014009800f1d9623bc02884670e46355428d80aa801f219c3d44009800a00240078947111a36ca007c009001e004c0df886d0049003e0048013001e026c68781cb10da37cc72982a51d6d003e0078013009e004401880251c8a180429392bf1a0e00b47d9819c8063147c95c4025925618ac0094011801e004c02785b50b5e072c0da81cd030610e4a03819b00223b5c4958edd094e140468140118026180495f85771a0d003e00288c08013002400780130a3e049c0088025037e468a008c0130a3e1abc9448011016a049c719804f000a025c06f8031103a01a4286885c804b004c28f86af251200440278025013206d405b40258026147c3579289009e0014109837302da14d40aa855b1bee072c72b82a51d750046093804f257200b40da81bf0e22241c0b68212801f16d42d78cd1000a55c46db4009800a00244a38db708ca00246e680091a6a370c28185b10b6622f441b91cd10d2137c08f811701e636aa004c00f0012004c02785b50b6216cc78c85031c460a242b48837108621a426f84dd023e004408b85d11d4e47f49008481281e15cc90f8f00803716cc2d788710511003e7098009801200363c7800508ca001c7394009802616c42d980091ab2140c69d8289106e21a426f811f022e003c6a440098be600ec004843d106e21a400680130b6216cc70384df023e045c6f3800f90a2503c00d8bde801b17cc01d843d10721e7c41e8877106e21a400980a908621d542d881e503e61d342d985af04de001c73d84df09ba003408b85cb28de47f490087bb0c3a068c9298593057e3b02004c0130a060162002c5b3000a003c01e84e50f3620dc0048d591e3222f4311826f1c0d002601e84e50f36) (ReplayFast.packedGroup 6 0x22e2ea85d71369020e0418b51152a01a45b08b5f000e022c5a3836102fa20c444182150f0a2d8c490854d0aa62d6c5ac86e70d8e1b1405f85c3097626844a594d6817f15fc2c482d909ce105438b408396c652c45008b630f262a549118fef03ee07e41de80bf16b21b1404140bf96be154c54a408380d22d845af8b65238e15342bf80830b11022e5af8a95042a01a45b08b630a9a154c5ad8b591a1a47a49ba8c330d8a111c26a8b5d16ae26845b285890e0e197c9f58a310ada21ea041d32b16b501a65b1879116be248454a854d0aa62d6c5ac86e711ce08fc1df86b880cb1f6c3a08d88801b00340048069017d018ea15806500c501a603487910012020c12887c11162037c1c2801d016a0b7435c87a70cce26d42338bad0115037e00482da80d300243e080690d71022e00e94a510b2022a05fc6b9003a02d447380be8107020c006801d016a199c33489b5000602fe23686010e71022e5ef808a81730914287901081474ce41c840758586118417584cb08ca003400e8531010e01d460f8cc70c1101d603a8608811752a400386952a021e8c6ed87dd054101d63ca91c104fa070a006c01d001a013c95684cb003a1e44006804f001202d40df81b5001601d4104819b11ce020e3c8808280eb007495885de801b0034039c0090f2200be00e80b511ce1a52006c00d003a5292006c07508c200243c8801d0586119426584e300e60034740845f0d2a52a4958827d1e7a00bc47e91e902de536461781bd25e500be00e933b25364e5c617802f1799020e004869480eb0074298407385ca2332033c0ef11a1018e031836480c338d442087c7106a41cc0a3832309ea419202ac0070569008e010934b00461b0c044860880470084358805500461c5418e802711024cb44be4023811200849a5806100aa00843a48089004622fc0874023804607dc0fc82bb00aa008434240618f16182202ac02303f207dc01086b104761cec39881ed025a0d2426c805505760aaa02ac10d020611ba011c021003a1ac444080550e761cc40f68023032e1bf437740558d622204010897d00aa082403a85970855015605181e6804708ec48a80d70115008600c86c50042500c1f3838b11a50086008802100321b143a2873d0e861ac401183e727163494013812900ce52aca7e810f08c210a415840238042008c01980190d8a0e42011c27d00431d0c04480610e8a006403385971a49006600c874326c60044010808900c20c5c203802306fe000a011c59707d90086010876b003209fc13e8023068e4b8c358801904fe09f4011938b0b8222e2011d40307ce0e22010c0190e7a1cd404c802104fe0d2402a86ac8043000c04c8021069209ea010c7430112018400c9363062d006600c873d0e861cd435886c300461774a0183a500420224030859680471d0c39e86c30d621cd400c86f700e6001c0418021066e100c41f8983049e008a041c74328ae022444480610b2e500a010c31b0042483c8869277047611b42f2836b041e312c32040198d621d1439e87430e6a180403380830636006439140838112007435886d10476177447c808323d2186c04bc6d10dd20e0c61c40838262467427c80bf09f501ce35883a509ae009c3b940678d62019c18e80190e461ac40338319233a47a4350406780c20e948db4061802202ea02fc01d016a0d9a012c061092d004e163816511f1004692c8013000600cc1c383910d8a017c03392590026000c0198391004a004405a82dd0e2a20042794067a4b2004c001803307221e2c012807324421b141c3806724e21aec8f4802c80cf01cc009801124b2000c0198391004a02d416e88c300ce01dc89d4067a4b2004c001803307221e2c012807300221bfc033823f010612d447a897c810702d416e842903c1019e92c8013000600cc1c88025002202d44aa806680e7004c92c800300660e44362838707d2017ea6c802d88520242012c7430e621cec3a08013002202d492c802503b646c402f83870722276436286eb138200b4a0793ec80bf004c10840258026000c01980130bfa1cec92c8387072227640048654803f3fc480d82bf0535004e00f85fd0e861d0400880b50026076c8d882ab0c6a00948d9812504a622b40438350804b007c31a87430e621cec00880b524e21cfc14c8025047e242c2d240258c6a17f43b586ab0509004e003801f0bfa1d0c00880b5004a004c02794c900e614c4a5281c7017208240b8805f0a721dac28484b90c9a134c15140738026007c008804f038e02e402f834b04f5017e35184010b49004e0128007003e17f43a187310e8200440418073002653fc351814f11d2025c02f86510e15017ea5284d300be09fa04bc6f3069200f40b9401380e6009400f85fd0e861cc492c94ff002613cc13d4073804a4d2400f87430022496400494a50026007c32687410e863e6c2fe8011016a094c07c401387162b0c0094025803e17f4398873b002202d492c93711f0218d437192710d6212c431e93c8803f007c362943f004a01cc04c868512fa007c3628011016a49641cc809704da2b0c686830f04fd025e00f8073002202d41cc8025013225f434286c524b20e2c686830f04f901ce003801f0d8a1b0427f807304a2004492c875b268a15c406f80fd0de62b0c18c880309da04ac04b40fd8d42007a079d12320f2)) (q (ReplayFast.packedGroup 6 0x1c961883111061e2400e89e904460284a1f887f01f2048c2e184bb069a252422a801708d1048e2bf874b26ea139c9f883f281f3028443f890106c60284a1f878d12021a543c6864f0c9a1cc42fd40a195f22b9400392c31062220c050872f0d8a240457c8ae5000e4b0c418888301421cbc4738aff01f215fc9e1874b09d2065448088e70f221a54a2a848281f31e44415889d1062220c5728af90f1200744f482230b8612ec349864307b21cb2050cae515f21e2400e89e90446240407c80a10b8612ec25f8af10cd6535a07cc6e70f221c3c35e86c306ce08fa050c90115fe1d2c2c58af30d8e139c20a874b01424f0a014c9e9005203249c28af0805327a433d8afd0f06240400392e900de50fc43f808309a611c46868d8f0de61104221845900521a0a032c08900c901a609984d2809b048c0264053922a484a026c047002e515c300954f00ca0224231804d016a2dcc19c899100a619f40fd89db01f201a41ad8b17148e32342618c8e81f30ba443680fd027616e402d40e1833203f2034c9910ffe0db438e406590da001c1798281085e2a9a018c007081d005e00b846708c2025433d868f0f2e00c4034803300ca03841c640698cc6005a032c017012a1a44018868f04bd00c600b80950cf61e5c348868f08ce03e427b803105d9005e00b806910da0194092800700221d0c0d5805a824b01a435a401780d2005c07280bb00221ad2034c01701ca02d42ff82650bfe22148d286571ade049200bc017000e17fc32b8d6f002201a405d81258e860aaa034c5ff0caa179c6b786150cae00640448875021e28dc8d285270e861cec9fe832d007a0bcc93f8702802f007400380190bfe190c51f801714de19641ef8a690c5e01a4209882b113a05c200bc12504a200742ff935b0802004400b84db14c6469402d81410b0d049609285ff0cb218bc0a686b4824b007450985ff000e004402d80bb147e08f41ee90690cf204943a3906f20ea4a5c24390730aea0bea0b8c5bd0e59005e2ff87f503da35bc31a80170526284a0b2c3ef00220fb20a1cdd70a56176a094c15700223a32092c633095d0466008805a81431c5c672407782f2406a02ec007044244fa029c4b30fca12da023c007003301dc0b880530c0202840238125105a008402e86f70032146c8ad84ff22be41c42fa811902523d8c231914f0aba22543f1412980a618040508047024a20b4010805d0dee457c8388119076e432a092c047202a014c00c851b22b6046c27f915f20e217d408c94232839046603b8047202a05e4094401980ee000c050807700a61804023901507f604648ae850f1732006441641198142014c30088b3234a1c7a050d07122be014c3008047202a447c08c8329014204947b183fb02f2185c0a187e70f62469403c80ad1f81049688f80a12826014a050c07709fe000c838915f008e40547b183fb213501de8af8053008e405412890cb20e209f40218463229e01dc88f8329114e081c3f0879b240e153c171407780ee014c3008047202a41c402190cb22be4dec00c86f7105a48a200cc6b100321b4a03bc27d00a609440448463016a014c28d915b229e14b40239015023614848ae84ff22be1804865899f0892275435888490f360cdc3d0888f09c2137c2e385610ac61f8c8aa86f72a52028417881b32806008493f405388e2011c42a9145202a41c4029911f06522044abf4053808e41c48a28855202a01148af889310721e7c42087e90d62432c214904b114e1bdc416926500420e5443c81b32861011e436804700ee0e5443c83352275011e029914520e2508cabf8047024a447c192913b0e860552092c04700a641c48a2942322be0a2441c879f0bea049433a90cb26fe19ec351404780a641c48a2804722be17d48968165219505c600183fa80a741c402991450a1a140c8ae915b02e2014c8a2850322b61434600915c80a713fc029872282e355a48aa91610c4e38cc2b08e27106e210c23f809323e23f020b2ce0526de224a0aac25910da021a0a3c15715ce03f209cc0e90a8504c603a846c825b06dc0e082128253000c7b1412783fa076a086c2c120dd036e058816b06c9033e0088156812b1594312865711ae118494684670622033c26982f70922036c1648663000e0044214845d1e623e9c7df8fc71f7a025408640cf8246159432b8631251a198c52e80cf0721048e233827e823f118422f875f0a51045e00886568227080c21d410d908a201a081c62710ca214c44d84c508f2160c32541018456075a07ec007201903e63a782dc81df1bfc04c86bd0d8623e206fd403007902fe114934703061c440ed815103b1022e90e847108de1104268408398665102038c7210cf6195c324805b000e0f8c47d4069803a4c84528405b952a132402d80691652022479e406996be2a5402d808916c615345ad86e70aa62d64041835500d2248400393e90d8a2d443639507017e11544d088c480b72d8c5af8a950a9a2d6c373855316b2020c1aa806916c224840038a010986016c594838516a21b1446286c7017d016e5af806916c228045b18a950a9a2d6c373855316b22484003807100b62d5c06489eb0116037a02dca9500e22d7c0348b6109862d8c2a68b5b0dce154c5ac82151242001c6199505168e1354273853f16ba2cbc02d86770eae2d9206fc6c5017d) (q (ReplayFast.packedGroup 6 0x1ac08393c10202117c2998da0820f022400e81230e861d0430a898b0306041c8e28482820f0374266801d0d46022404a846d00d6048c39887430e820444279934b0c2a008c1c581070de613f41d941078112007406e809508da048c39887430e82044427984cd2696262c008844f071647a408f41018616041a06ec08908e20074188846f02461d043a1811106e21d0c9a5801d0d4601ac3a081110e6213cc0f68023076a0044436810107160f048f483b305364f040b981c901ba2682091c01d0929045e33081fe820b1b9c9368ce481570a7459140a3a63209d41348f4a807f00fc051812308ce021c0e585ed007e3cac091403f84fa00fa051c03f0246041413e403f8246072c0c181b5009e028c05582bb02d610a401f838681570b84051c09b0246028c00680aa814706fc05181328157045c0554123839606fc0e68123268e060c0da81410686004409981550d2d05060df81cd0396048c9a388ad08e104ce008809b0cae02aa091c123009e2b540ac8c49131d048e0278ad5030e22e40e5804f0ede1ee2051c1cb01450026004800d0d2d02861bb80a0822700740a1408b84c6108a03ec1f90115018e03e8062820318042dd40eb86b600a206ec135098d035e00382f4816f17cc70b40b1800e03aa050c21f03b90236204815a811708242084015845a0052041c239011901c60c48e3903d206c443e405381ae022422a92f125de11ac6d18cbe8053028457d802915fe0404038802915fe040457280830116014c141810115ca2be40148aff01422bec00393b11c7a4b8441589e9163a1fdc11480d701ba02a432482c48117014c141810115ca0fe457c80a115f600a457f8779000e15fc3a5858b15e6022c248865f097a477497a83b925e61c142738ae315ea0f0c9d888311052209c40d80b7074614bc0f4849c811700a457f80a115f6192408980a115e2022c4ed89e900522bfc57c810115ca2bec3bc800727620c044158751113a1c9a045caf900522bfc2c58af30e9606542bf8901011213340454053820206a45728af901422bec0148aff1202001c058816f024608a4099857f0e96162c089819515e64ec40ea882f02a2229432d8b0901ba2bc402992ea8267048c114816f016204040d48ae515f2028457d800712b22bc406b80dd1ee2014e3308052824702844f4816f02022b9457c8afb00522bfc003811327621a340c5805315e1044e0148aff0202020c57240dd89760372058c0a115f600a457f8649020206a457280a115f6001c0588af127fa197c0a092ea816302a408081a915ca2be40148aff01422bec48092cf157e126c4f48229016602c406b83d9059a077c571882b0ace22740b5872b15ee3a4c01581d106a5040657c802915fe028457d80070c92048c4f48171157e053408080a91d224b3c5784101829a2be40148aff01422bec09189e91c86016c115864902022b8c1e68709258a1d2c9c78af309d215fc0ca8133158e05c455f89db0cae24040ea811302a2084c0be816b15b24b3c8bb417d92022be409189e901422bec0148aff02022b8c1e6938f15e6192438492c50afe390c02d8171157e044c0a6874b032211cc242820d15e1053657c802915fe028457d812313d2390c02d864902022b8c1e68709258a15fc3a58ac70456195c003927b25ea1d640a693a7154d04060b88abf15f200a457f80a115f6048c4f48e4300b624040c6828b02fa15fc2c58101051e2bcc298876082fb2be40148aff01422bec091817d13d1063657c802915fe028457d812313d2390c02d8df10e9605f67368ac682e32be40148aff01422bec09189e91c86016c4ed8649000e198419d88c71f4a0a0c5718df10e95048e0148aff01422bec324865715f2001c116812327d205c40ba805b158e0f7c8a083e5296e0fca0bac3e3144105c657c80a109761d9c58e416f80522bfc050864915f5053601494b727ba47041f9410f8e1a043a0a0c02915fe020e1ea8ac680a74b3c55f402980a6020c5638af915fa1be40a0838b00521544579402995f2020c572800715fa152c57a86f302de028457d83d1276220c441389010d9234348fa844729124ff421b8671270600a20a0c083000e1be45728ac707a2004489280210e8618dc476880281c3016c0ab80e0810702842148aa7028605044f4805315fa2bec00380c7083e016c05d80ad15f20b4c7db8af101060d020a1c0c71f290506008805b13d2014c57e8429154e028400380c7017602b437d8fb680a700440508901000e016c0298ae302822be43628ac715e616347738ae507a64b8439784bb27fa2554a6b414180b61b145638157033205041ee829a8283016c362819902ae2bcc3a289e900b602ec0568f7f0b1a2be2029c01101422bec57c87851202016c0c286c50d7a1b0c563819915e60f1c2c688d513b64ff402984550e5d0496198805a81430284092814107d6007405d83e70e8646dc1388fa310b5050656380a12676016c1ee80a12676007402d89e9000e02ec18f412582460284092933b15fe2b1c02d83e1000e2be49e1913d0b5200748cc80f90eea0dfc7d182ad07e5049657c8aff014200744f4814115e2032425f818900b608ac1f28125287e53641f94125824a02820a0c175014104ce63d8518824b4f74091c429154d03e600b80868143028437c83791162050a050caf915ca) (ReplayFast.packedGroup 6 0x54a2040c01d016a006c16e406b80b201ac23b8433218d01ae02c90c520d610145ef8956808f19fcac1403d802a011a006c00311b2006c33d8081007a1bdc3c8889127ca392c139800d09c6119c4c78227072613fc17c840a807b2364015846508ce19ec003887f09fe000c89391312252094430280b68077006c7554039816a1fac97a942a80571a5c00dc01b002e09ea011c4332b06431a00dc0170421005600d80390d8a0054014804d0046154c3ff4023803600e4008805b0d8a013401d8007002a12ec070956f00461bfc631808b019a049467787350e8a0fb404c8087252a00aa01cc093003a001c01d803d002a06a40468829103620c441384bb099a006c0358039011250fc186887f07a202bc4d18cd108da111c9898c2712164e0a057c6c9005223142ab857f19aa26ac32f846d116a111c1d586d72626126424e8c2b08e607a4485864105060a346928ca32ac20e741838c90812700746bf408b87a20c4a01ece0f007700546588029002a23ac00d855300631b14026401b800e005400d803b00621ffc00a801d007a0d5425d80290352313c1ed86f9053e154c7668cad19560414657403d802a32da018c01b00520db4634801b002a1ffc01483d900360db449a803b06aa12ec970854d002a12ec4788031020a317a01dc01500361ffc01d801b0976005407492e100520db41cb403b802a006c3ff8015003a32cc02d8015097605d465b401b807a00541ed801500d600e404480e5003644cc8938f5d027200ec2fb81a30452035c088810b1f6e210406a82af0f6a43bc057863f012644aa00dc03d002a01ac04580bd07de064c05f807d003608ec3cb89af0c9203ca00dc0b301fe005404480db003502fe00a81a900d6022425d801d16da2cb477a86b301aa031c06a8029017e15fc06885530099031e6588cf7022a03ea05fc015035212ec00e9219053e32cc0838f70817b00a40358089003a450408a8553017a013401f8368811700a401e801500d60fdc02d813b053623b4342407d807e23b201ec015097600a4631807d072e08c43f885570afe319c2a6803d18bd01f63f98c4f07b231a201ec0150dce1f34273807d27e20fba00ac01501120a04214808b09e10056214808b09e208b40448015241a042c045806b003a031c0d994dd236d005601e8015000e1a0407f8429011608b4035801d03020c34278837f03ce02fc079403d802a00a4003868101120bca00ac0ff045a106c01e803f002900f607f822d007a09e400384210eb6495c20d842900d6022400e8bdf0d620dfc1a386dd067a238201ec007011600f4186408ba7d210a4045804d0052154c5e9408b8d8a10a49f486f700d600e4044801d01ca001c124808a822352844578f32820f198460940d7805202247ae91250396035a045d16b1ed2434c045914c81f7045c3b892ea817f007403fc0290b7e169a032c0290276016a01cc00700ca022401c807f0a361b14a1f91e904fa0e3203fc86d0c0201ac04491a500db034c014403980ca1804266806b011200e48d28b6d0d0a00743678111241a0354308403980ca21b423084cd00d6022407285210a3601b405e803901463da48b5901b22ca1e648a940398112007407281150052166c34d85570be2169c35f951b00fe3fc479d9013007209bc306407f8e021bfc04481791eca3d041948f5b017e0fdc08383ef160e08a407f807f07520eea05fc41707024fa421480fb04860f2205ec29b119600a2036c06b077a1a142218461011225fc290886d013602f405f8f9b00d904463808290820f049c1fb40a381463dda07dc26105ca122c228831480ef01dc7b440f98f364f2a07bc0f716722a3c1b08b3481ef03dc5498357152103de1b6835b168903ae525813d027e2cfa06bc17901f9034e4b2817900a9031626980d280a7133402940c3870a4d7a043d2f325ea0fb2026c08719be0134061887f01f21d72043c04d018619ec4d9404d90fe022400e80c309763d4c026924701662372026c08727d200740618f53011212ec4ca9479018a013423840c5a7d2049437f83f712aa0262061c087132a03ac07b8cdf020e016c66e817519c6030c089806b0052035c45d857f059e1e2c4c787130dce24ec3a4823f07060fb41a9895525e6067c8ee83ae818703dc66f810700b633740ba8ce301d6021c0038a6301760e9c08880c31956031c7db40c399c2337410d8785010e09444c9899716220f5c4c380fb0aae20c40f480c3018a47443ce87d5035a04dc62e411180b605d467187850f160444655947926e63a3c6658c2302d21cba088c087000e0e147db4107820e32ac07b8cdf01d6337400881ef19c5041e43f822b27ba021a07bc0eb010e03dc0888cdd00521f4c0834111995600745318087000e006400884cb19c6332c3be90bb00de09f207bc01d14c603ac003805b01760e9c10b8111195651e420688310f7a03dc0648ccb09960062088c087000e33740148fb7070a041e2ab8ce081d71bc4655810719c22c5c64580eb18b9041e014837518b903e607c89b31122257a043c4291799005e00b80868203155c01440dd826211c205cc24501724522069c339008d01c62c7807081a308a410180d101a61d840ea4087810e01ae03583b0812b17a41d6406b83da048c01187430e620ed43a080110112007406e84cd012a262c351814f08da)))) (q (q (ReplayFast.packedGroup 6 0x45ac013846322a618140179133005641e2017d01b000645ac013846322a6094483c90d3008600c4079802f114e3f942a384748063009c2318149287e22245ef9403019a165a017d01b20f2010c869800322d6009c231915304a203cc89188a71fca411c07c87e0804f406c8a68511004d00ae02186fb1509009e80d800304a2009c8998d1b20f1009e00182512036011421a916b20f20adc8698893065e03cc41c91410f3e008482586f7036600242cb831706fe0592011c60701ce03b4078803500ae08d4744839f229a10943fc88af2b06182c3bf8837239a1fb41268161273e228c454881501961eac08e808e801b009c014800d0036008c43680d2801b00bc0288791001a00ac02c808109761974335866701aa11b42238429015e2f2c5e9849317b20894084402f801a0572016c12d0179008e0118027801a000a011c0dd004e003401183910176008c004933a804f01cc2e640238066003601680270046006c4bb809b001a00244be4027804e00b40938022805b00ac0168825005a008c004801b01b625f2016c0dd0045003e303800e804b20dc41c88690f3e4dfc1e2402384fa00ac233802b08ca001c0128251003619ec3e889a500450096012803b0012006c02e4025801a0a02002c00519620ffc65a80290aa600bc0264005996232cc3c28089004a089400380290dda32b42a9802d009a00c42e189eb110e07a400240318dce1b14658857f0ad60b64273871b082a0352016c02900de05e46588cad0dce00a42a9804d0d8a32dc6598089004a001c14f802d00621efc00281e9008e029c22380a908da546c03d84430a2a14740fc816d01c1011e3738cb10f0a006c044800703c632a422a950508da1474816403199621e140448025044a001c44388ab27d6536c6578ca908aa4f12016c0891962009402d8071196e004c3764005805200b4609812b1966022465882250dda32b42a986e7009a00140648ca908aa4f1431d40058f7e0224002814b19024ebc5dc402d996200a4659812b0aa6013437686610d8a32dc016889f0c1d00b66588089196632b40188857155e32a422a802c8063111c016c029196619840958089196208943768cad0aa61b9c02693c50d8a32dc2b586cc804b212c023810a8027017c13f802d0026006c3b48b1700d200c43c5800700c61d2406380df0049018e0168385000e1bfc009801b0ed201a401886c5002203bc04c885b085202547f8901b05524012016c069002600c400d802d0e6a001c34285cf017100b602f827d0026006c3c5874900421b1403183872ac200b2031c05f0d8a24ec10c809080bf004c01886c50022055c1f880070171004e00986c500221d1409240138d7a1b0c031805f002603143a280310d8a00440358025065a01d42a980b5167e03ac63c8c6b181201fc5ce80a10a7e31544ad8c4680ff02d4061809718aa116c4b9407580d61b0c35e8063018a017c19680130afe004454780b315a22b3c55c811124a21e1476d406b87ba0462031c7450e6613cc031878b0839018e399878b047e1b9c3a285dd00c613cc3a08031002201ac07b87d707ae1522035c0bb04a901a636280ce80c70f44399878b09e61774362801107ba03dc0a3405980361a52028c01b0f4d007e003801e809309bc10240419f0e41dc835804120d900be3c8801b005d011e265802a8073000c32183e500723e8c3fd91b680730fac3e9807e803b004405d4009800e02ec0e8803f002e005400e867b00564fd403a80091f460a1c06680b901ba000c128837f00d6260a004c01d005601d40048048803b005405d81bb03a200fc0e28051003a11b423880930c32115c22a8647022a1b1c13e815c803b00f405d8011002a014401c803f03a214a40238465002e007420c8049022e3494001830d06fe00a407981630aae169a024d4990715007605d803f03a200540288529002200e4023846509760124054835502461bfc03484b90006007406083850f0e1bd41208084808f124420180590172005c00c8469020a11543fe842912ae1c64079843d008e19fc41d90c90206433a01cc0bb007e074429481c501160dec01c812f00c612aa045c09d091206cc912406389de128c0974051802a02ec0e8803f0172013201cc06301a1005600a8467005602ec0e281d1003200fc231806301f6044c083401584fa02ec00881bb03a2005c00a85cd085203a400c8461023e0394124806922d21d9404583c8802b005ca5480bb00a200440e880db023e005421483c91065005600a8038803b007436f412b802a18e2093c0151e4501a600a8068824700743bb411f802a16b2077c01d01dd045e00a848c822b007442f4113802a16e2053c015014d044600a9510821f00743b0410b802a1c72083c01d0ca5041600a899081ff005424740fb802a0ce2042c015010903a600a82fe81cb005416440e1803a2c1206dc0150255035e00a91fa81ab00744da40d1803a26c2066c0152949031e00e870e818b007448a40bf802a28ea05dc015017502f600a822e816f00544fa40b5802a290a059c01513c102be00a8a12814b00544fc4093802a134a044c01514a1014e00a8a66807b0054062401d816a005600e822900290076044827d0852007200ac3b1002e022400a810e803b007401e92ed00a627c2046c17f0051021e052808681174f442bd4087843a) (ReplayFast.packedGroup 5 0x343ca8c801b0026200c0148375006a009a00bc00b000e03f47f883210656402c010829a8017005c005801d12c900d61be8bd7006a52dc37c403598ce0d6c0088355017e2b0c5a4953107ce04ec1ee82df18fe130c0c2817f016100be000800308ce119412880a905820102006c00d015500b600680b6804f003467e4023804602ec27f8429002e00040058eab12ca00cc3e884cf106e21a401385170a0e0b044048e86804f1f444b2881900b600a494b813b0a25008e00b80010016148405d805b252e0b04017400b80fa001600b802b236e1a140118011038200142d294530d9e04a49d487010dfe13cc14b809f27ce09ac1fe827d115a27bc2164005802e1a1401181c1000e00048db8eab116e00ac09a83550a4e147c005847d02be00a4013806f0072038c0024027801a149c236803d08ae1154041943e8017001c3e889a509fe224c41b88690d0a073c40c81c1036e46dc087800b0076141a011c017000e1a148db8eab0056009c02a81570096505427f85270a4a054c687821d0fa204849d489a5112620dc434802303f6105c0164023802e206434291b7000e0c0c2798023235e3ed4a0b8fc2804f005c75580350ed61d6c37f82e70d0a1edc01f91b700de00dc23e87d11b4e20dc43488190a1a46dc015800702ae147c10e803b004d00d601f806f002e1a1401a841702ae2b34304403f802e1a148db8eab0056001c09088ad21c2343c0ab87d1103213fc28f8da7043a20dc434803b20e641946668c3d20dd00ee10e800700020b047da8fc3199a30f47df40378dfe105c3044035802e46dc342847d060602640b34033802e1a142cb802102ca00e41fa40318d3200a2017c00d1f8a119c7e380190b7a33dc00d867f0001009e7c3802380b603fc2c280ad00a50056465829a80030004013914c8003008c7b48001002a140ca0a9164802b00548999079000245ac19f8e8706560c848a09123028a00aa00ad07900463da4000941522d6459486985030512005401588371072448c434879f282e50dc82540238046009e43680008047434c8a680271f9201bc051907922d6008c12b402b8b2e503a013c06f000209fc00ac03f009e05142f74001a2d6009c9b3901b004e3da401b8001073e4534a368837239a00ac869827d260a39743f64001a036009c7b490790146000419780f322821ac401086010da6222c27f91650236005412e80f4802b41e480d8001065e4504079802105a245a401581a7002a3f22000c02f004e41e4051916b20363da401b8049114e454c3f387c50f62273c03c80010a1e45a4722846100cd00be01380768057009c80d8f69226605dc0144027a036)) (q (ReplayFast.packedGroup 4 0x2592002c21104a2200c3e886db12ca001c00082c10cca00ac7da400380221f440038001000a2594288800d058200c4001803304a23ed4194957e801b0014006800300d9003600887d1000e00047c389a5001600144b285111d56224c41c879f106e004c00785f7084a09440d0867f0032005c0068b0f0d9e034c37b802e801b145c0064017a36e001c00086b1160e00cc2cb82ef0631003600390731d56000433f80190c8a21a40058005236e419428382370d4e11942e980d30c06184c041800c8027003c00887d1000e000432485f7000a25947558511009a145c009805501a600c401682c1015a03648394013800e2694288889310721e7c32485f7000600cc12880252b0618842a7903b1d8a42fa007c00700221f444d28001000a3aac007864900da000c12895831f3e0b0481d400f8016001c00080110fa23aac00289a51032143421f88390f3e20f443b806d0a1a00040018251034219fc00c8465001e49d437b80130d9e068c011401382021662008c8d3002200a400280d28023001c000800308c609447558467003200440098541058e0074160906d002e40ea00ecfbd1f3e005e8808e5e8027001c0868fbe8023001c00c801105823ef47cf85231cbd004600c8f8720da0c1481d400b80260c34005801100c9002e008800b002e) (q (ReplayFast.packedGroup 2 0x400587d1236e000c40180051f0e0034007896502f6018405680a50c9200b2007c007000a3e1c00887d10002003471a883710d2000c8db802b21c2419440c800f282a41cc666808720dd003e401808d00a9003600887d10a1a14440068818800b000c00887d1000e000416080050a1a14447e2800da1c2) (ReplayFast.packedGroup 1 0xd8003000a25f404d8127000a000c4be80d7009e007c0038001005200540bc82bf1e81001646980090007006c3428011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34246 : (runProg 6 (evenMask 217) (s34246,get4 s34246 0) p34246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h22 h38 h44 h76 h82 h83 h86 h88 h90 h100 h102 h108 h112 h116 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R Z7054 u83 83) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R (R Z4759 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6207 u82 82),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u100 Z177 100),Z3761,(R Z7228 u82 82),(R u100 Z177 100)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4896,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1897,(R (R Z5599 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2872,(R Z6388 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z386,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7421,Z386⟩,⟨Z1202,(R (R Z5032 u76 76) u112 112),Z1202,Z1202⟩,⟨(R u44 Z2137 44),(R (R Z5816 u38 38) u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3110 122),(R Z6619 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z586,Z4510,Z7676,Z586⟩,⟨Z1427,Z5211,Z1427,Z1427⟩,⟨Z2349,Z6060,Z2349,Z2349⟩,⟨(R u63 Z3270 63),Z6899,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7116,(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4783,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),(R (R Z5473 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2672 u36 36),(R (R Z6240 u83 83) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R Z7263 u82 82),(R u65 Z233 65)⟩,⟨(R u22 Z1079 22),(R (R Z4923 u76 76) u90 90),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2006,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2006,Z2006⟩,⟨(R u49 Z2926 49),Z6423,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4154 u38 38) u102 102),(R (R Z7498 u88 88) u116 116),(R u65 Z434 65)⟩,⟨Z1290,(R (R Z5052 u76 76) u112 112),Z1290,Z1290⟩,⟨(R u122 Z2179 122),(R Z5857 u112 112),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3177,(R Z6691 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z669,(R (R (R Z4605 u38 38) u102 102) u112 112),Z669,Z669⟩,⟨Z1470,(R Z5234 u90 90),Z1470,Z1470⟩,⟨Z2393,Z6110,Z2393,Z2393⟩,⟨Z3324,(R Z6921 u83 83),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R (R Z7177 u82 82) u83 83),(R u1 Z42 1)⟩,⟨Z888,(R Z4819 u90 90),Z888,Z888⟩,⟨(R u100 Z1752 100),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2750,(R (R Z6283 u83 83) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3880,(R (R Z7308 u83 83) u88 88),Z300⟩,⟨(R u22 Z1095 22),(R Z4963 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2040,Z5736,Z2040,Z2040⟩,⟨(R u122 Z2997 122),Z6519,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z478,Z4243,(R Z7520 u88 88),Z478⟩,⟨Z1363,(R Z5112 u90 90),Z1363,Z1363⟩,⟨(R Z2240 u108 108),(R Z5968 u83 83),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3220 122),(R (R Z6750 u82 82) u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z709,Z4682,Z709,Z709⟩,⟨(R u22 Z1502 22),Z5263,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u44 Z2471 44),Z6144,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3413,(R Z6952 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z113,Z3689,(R (R Z7199 u82 82) u116 116),Z113⟩,⟨Z979,(R (R Z4868 u38 38) u102 102),Z979,Z979⟩,⟨(R u100 Z1845 100),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2815 63),Z6344,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R (R Z7359 u83 83) u116 116),(R u79 Z346 79)⟩,⟨(R u22 Z1186 22),(R Z4989 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2107,(R (R Z5800 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u63 Z3037 63),(R Z6558 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4426,(R Z7550 u88 88),(R u15 Z518 15)⟩,⟨Z1400,(R (R Z5162 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z6798 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4737 u76 76) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1519,Z5292,Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,Z6990,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3553,Z7080,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z4769,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1606,(R (R Z5427 u90 90) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2608 49),(R Z6212 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3765,(R Z7238 u82 82),(R u100 Z186 100)⟩,⟨Z1037,Z4902,Z1037,Z1037⟩,⟨(R Z1919 u102 102),Z5606,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2881,(R Z6393 u88 88),Z2881,Z2881⟩⟩,⟨⟨Z397,(R Z4100 u76 76),Z7435,Z397⟩,⟨Z1239,(R (R Z5038 u76 76) u112 112),Z1239,Z1239⟩,⟨Z2143,(R Z5833 u112 112),Z2143,Z2143⟩,⟨(R u63 Z3128 63),Z6624,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4534,Z7710,(R u15 Z630 15)⟩,⟨(R Z1442 u90 90),Z5216,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2358,Z6072,Z2358,Z2358⟩,⟨(R u63 Z3274 63),(R Z6905 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7133,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4802,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5478 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6250 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3831,(R Z7276 u82 82),Z247⟩,⟨(R u22 Z1083 22),(R Z4929 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2015,(R (R Z5717 u38 38) u102 102),Z2015,Z2015⟩,⟨(R Z2935 u58 58),(R Z6440 u116 116),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R Z7503 u88 88),(R u65 Z446 65)⟩,⟨Z1296,(R (R Z5064 u38 38) u102 102),Z1296,Z1296⟩,⟨(R Z2184 u108 108),(R Z5869 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3200 u58 58),(R Z6703 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z690,(R (R Z4610 u38 38) u102 102),Z690,Z690⟩,⟨Z1480,Z5241,Z1480,Z1480⟩,⟨(R (R Z2398 u102 102) u112 112),Z6118,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R (R Z7182 u82 82) u83 83),(R u65 Z62 65)⟩,⟨Z935,Z4835,Z935,Z935⟩,⟨Z1783,(R Z5518 u90 90),Z1783,Z1783⟩,⟨(R u22 Z2768 22),(R Z6294 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R (R Z7312 u83 83) u88 88),(R u15 Z309 15)⟩,⟨Z1130,(R (R Z4972 u76 76) u90 90),Z1130,Z1130⟩,⟨(R (R Z2056 u36 36) u38 38),Z5750,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u122 Z3008 122),Z6528,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z483,(R (R Z4334 u38 38) u102 102),(R Z7527 u88 88),Z483⟩,⟨Z1371,Z5125,Z1371,Z1371⟩,⟨(R u44 Z2246 44),Z5979,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3227,(R (R Z6761 u82 82) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z713,(R Z4694 u112 112),Z713,Z713⟩,⟨Z1507,Z5267,Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z6957 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R (R Z7204 u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z983,(R (R (R Z4872 u38 38) u102 102) u112 112),Z983,Z983⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6358 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z356,Z4030,(R (R Z7385 u83 83) u116 116),Z356⟩,⟨Z1190,(R Z5006 u76 76),Z1190,Z1190⟩,⟨Z2112,(R (R Z5804 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u127 Z3051 127),Z6563,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4458,(R Z7562 u88 88),(R u79 Z551 79)⟩,⟨Z1404,Z5173,Z1404,Z1404⟩,⟨Z2305,(R Z6036 u82 82),Z2305,Z2305⟩,⟨(R u127 Z3256 127),(R Z6804 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1536,Z5297,Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z6184 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z7032,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7085 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z4773,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,Z5451,Z1629,Z1629⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6222 u82 82) u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R Z7244 u82 82),(R u1 Z200 1)⟩,⟨Z1069,(R Z4908 u76 76),Z1069,Z1069⟩,⟨Z1977,(R (R Z5623 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2899,Z6404,Z2899,Z2899⟩⟩,⟨⟨(R Z403 u88 88),(R Z4112 u76 76),Z7442,(R Z403 u88 88)⟩,⟨Z1273,(R Z5042 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2151 44),Z5840,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3152 127),(R Z6643 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4590 u38 38) u102 102),Z7728,(R u79 Z646 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5222 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2367,Z6094,Z2367,Z2367⟩,⟨(R u127 Z3295 127),(R Z6909 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7156,(R u65 Z34 65)⟩,⟨Z811,Z4807,Z811,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5495 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6258 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z275,Z3858,(R (R Z7287 u82 82) u116 116),Z275⟩,⟨(R u22 Z1087 22),(R (R Z4933 u76 76) u112 112),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2024,(R (R (R Z5721 u38 38) u102 102) u112 112),Z2024,Z2024⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6454,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R (R Z7509 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1309,Z5099,Z1309,Z1309⟩,⟨(R u44 Z2198 44),(R Z5942 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u122 Z3208 122),(R Z6717 u88 88),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨Z1492,Z5247,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6130,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z6943 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R (R Z7188 u82 82) u88 88),(R u65 Z68 65)⟩,⟨Z970,(R (R Z4850 u38 38) u102 102),Z970,Z970⟩,⟨(R Z1789 u36 36),(R Z5535 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2800 u102 102),Z6310,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3976 u76 76),(R (R (R Z7317 u83 83) u88 88) u116 116),(R u79 Z328 79)⟩,⟨Z1171,(R (R Z4976 u76 76) u90 90),Z1171,Z1171⟩,⟨(R u100 Z2075 100),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u122 (R Z3015 u90 90) 122),Z6540,(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨Z503,(R Z4390 u90 90),(R (R Z7536 u88 88) u116 116),Z503⟩,⟨(R Z1392 u83 83),(R (R Z5139 u38 38) u102 102),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u44 Z2254 44),Z5991,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3238 63),(R Z6768 u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z717,(R Z4714 u112 112),Z717,Z717⟩,⟨(R u22 Z1511 22),(R (R Z5280 u38 38) u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2518 49),Z6162,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3726,(R (R Z7208 u82 82) u88 88),Z158⟩,⟨Z987,(R Z4879 u112 112),Z987,Z987⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z5568 u90 90) u112 112),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6364 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,Z4044,(R Z7400 u88 88),Z366⟩,⟨(R u22 Z1194 22),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2122,(R (R Z5808 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6580,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4478 u38 38) u102 102),Z7581,(R Z562 u76 76)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨Z2329,Z6044,Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R Z6836 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4746 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1549 u90 90),Z5302,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6194 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R (R Z7039 u82 82) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7092 u88 88) u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4778,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1645,Z5458,Z1645,Z1645⟩,⟨Z2665,(R Z6227 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R Z7251 u82 82),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z4917 u76 76) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1998,Z5650,Z1998,Z1998⟩,⟨(R Z2909 u88 88),Z6411,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4134 u90 90),(R Z7489 u88 88),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R (R Z5047 u76 76) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,(R Z5849 u112 112),Z2169,Z2169⟩,⟨(R u127 Z3163 127),(R Z6663 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4597 u38 38) u102 102),Z7757,(R u79 Z657 79)⟩,⟨Z1465,(R Z5228 u90 90),Z1465,Z1465⟩,⟨(R Z2374 u38 38),(R Z6104 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3317,(R (R Z6914 u82 82) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R (R Z7173 u82 82) u83 83),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4812,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5507,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),(R Z6268 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3873,(R Z7296 u83 83),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1091 22),(R (R Z4952 u76 76) u90 90),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2029,Z5729,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z6496,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z466,(R Z4237 u112 112),(R Z7514 u88 88),Z466⟩,⟨Z1343,(R Z5104 u90 90),Z1343,Z1343⟩,⟨Z2235,(R Z5962 u82 82),Z2235,Z2235⟩,⟨Z3212,(R Z6731 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z704,Z4650,Z704,Z704⟩,⟨Z1497,(R (R Z5259 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,(R Z6948 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R Z7193 u82 82),(R u1 Z92 1)⟩,⟨Z974,(R Z4855 u112 112),Z974,Z974⟩,⟨(R u100 Z1799 100),(R Z5540 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6320,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R (R Z7340 u83 83) u116 116),(R u79 Z340 79)⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2095,(R (R Z5796 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u63 Z3019 63),Z6548,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4406 u90 90) u112 112),(R Z7544 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1396,(R (R Z5158 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6007,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3248 127),Z6782,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z4730,Z721,Z721⟩,⟨(R u22 Z1515 22),(R (R Z5284 u38 38) u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2527 113),(R (R Z6171 u82 82) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6983,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3756,(R (R Z7213 u82 82) u88 88),(R Z166 u36 36)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),Z4887,(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R Z1892 u38 38),(R (R Z5581 u90 90) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z6375 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z378,(R (R Z4066 u76 76) u90 90),(R (R Z7408 u88 88) u116 116),Z378⟩,⟨(R u22 Z1198 22),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2133,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2133,Z2133⟩,⟨(R u44 Z3088 44),Z6595,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4494,Z7641,(R u44 Z580 44)⟩,⟨Z1412,Z5185,Z1412,Z1412⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u63 Z3266 63),(R Z6884 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4750 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5308 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6200 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,(R Z7047 u82 82),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R Z7057 u83 83),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4761,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6208 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z179,Z3762,(R Z7229 u82 82),Z179⟩,⟨Z1023,(R Z4898 u112 112),Z1023,Z1023⟩,⟨Z1911,Z5601,Z1911,Z1911⟩,⟨Z2875,(R (R Z6390 u88 88) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z390,(R (R (R Z4088 u38 38) u76 76) u102 102),Z7423,Z390⟩,⟨Z1207,(R Z5033 u76 76),Z1207,Z1207⟩,⟨(R u44 Z2138 44),(R Z5819 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6620 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z618,(R (R Z4518 u38 38) u102 102),(R Z7685 u116 116),Z618⟩,⟨Z1429,(R (R Z5213 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2351,Z6062,Z2351,Z2351⟩,⟨(R u63 Z3271 63),(R (R Z6901 u82 82) u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,Z7121,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z4799 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),(R (R Z5474 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2673 u36 36),(R Z6242 u83 83),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R (R Z7269 u82 82) u116 116),(R u65 Z237 65)⟩,⟨(R u22 Z1080 22),(R Z4924 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2007,(R (R Z5678 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4158,(R Z7499 u88 88),(R u65 Z437 65)⟩,⟨Z1291,(R Z5054 u76 76),Z1291,Z1291⟩,⟨Z2180,(R Z5858 u112 112),Z2180,Z2180⟩,⟨Z3197,(R Z6692 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z671,(R (R (R Z4606 u38 38) u102 102) u112 112),Z671,Z671⟩,⟨Z1471,Z5236,Z1471,Z1471⟩,⟨(R (R Z2395 u102 102) u112 112),Z6112,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3327,(R (R Z6929 u83 83) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R (R Z7178 u82 82) u83 83),(R u1 Z43 1)⟩,⟨Z922,(R (R Z4822 u90 90) u112 112),Z922,Z922⟩,⟨(R u100 Z1753 100),(R Z5514 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2753,(R (R Z6284 u83 83) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z302 15),Z3881,(R (R Z7309 u83 83) u88 88),(R u15 Z302 15)⟩,⟨(R u22 Z1096 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2050,(R Z5739 u112 112),Z2050,Z2050⟩,⟨(R u122 Z3002 122),Z6520,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z480,Z4246,(R Z7522 u88 88),Z480⟩,⟨Z1364,(R Z5114 u90 90),Z1364,Z1364⟩,⟨Z2241,(R Z5973 u88 88),Z2241,Z2241⟩,⟨(R u122 Z3221 122),(R Z6752 u82 82),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨Z1504,(R Z5264 u112 112),Z1504,Z1504⟩,⟨Z2478,Z6147,Z2478,Z2478⟩,⟨Z3417,(R Z6953 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R Z7200 u82 82),(R u65 Z115 65)⟩,⟨Z980,(R (R Z4869 u38 38) u102 102),Z980,Z980⟩,⟨(R u100 Z1848 100),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2821 63),(R Z6350 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z349,Z4022,(R (R Z7374 u83 83) u116 116),Z349⟩,⟨Z1187,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1187,Z1187⟩,⟨Z2108,(R (R Z5801 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u127 Z3045 127),(R Z6559 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4438,(R Z7553 u88 88),(R u15 Z524 15)⟩,⟨Z1401,(R (R Z5163 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2300,Z6030,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z6799 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4738 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1520 22),(R Z5294 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2533 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z6999,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3555,(R Z7082 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z4770 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1617,(R Z5428 u90 90),Z1617,Z1617⟩,⟨(R u49 Z2610 49),(R Z6218 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3773,(R Z7239 u82 82),(R Z188 u76 76)⟩,⟨Z1063,Z4903,Z1063,Z1063⟩,⟨(R Z1920 u102 102),(R (R Z5618 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2883,(R Z6394 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z400 u88 88),(R Z4102 u76 76),Z7436,(R Z400 u88 88)⟩,⟨Z1248,(R Z5039 u76 76),Z1248,Z1248⟩,⟨Z2145,Z5835,Z2145,Z2145⟩,⟨(R u63 Z3136 63),Z6631,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4538 u112 112),(R Z7715 u116 116),(R u15 Z631 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5218 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2360,Z6080,Z2360,Z2360⟩,⟨(R u127 Z3291 127),(R Z6906 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7135,(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R (R Z4804 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5479 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6252 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z249,Z3832,(R Z7279 u82 82),Z249⟩,⟨(R u22 Z1084 22),(R Z4930 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2016,(R (R Z5718 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6442,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u90 90),(R Z7504 u88 88),(R u65 Z447 65)⟩,⟨Z1299,Z5066,Z1299,Z1299⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨Z3201,(R Z6704 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z691,(R (R Z4614 u38 38) u102 102),Z691,Z691⟩,⟨Z1481,(R Z5243 u112 112),Z1481,Z1481⟩,⟨(R (R Z2400 u102 102) u112 112),Z6119,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3352,Z6935,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7184 u82 82) u83 83),(R u65 Z63 65)⟩,⟨Z939,Z4836,Z939,Z939⟩,⟨(R Z1786 u36 36),(R Z5519 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),Z6298,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R (R Z7313 u83 83) u88 88),(R u15 Z315 15)⟩,⟨Z1141,(R (R Z4973 u76 76) u90 90),Z1141,Z1141⟩,⟨(R u100 Z2062 100),(R (R Z5789 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u122 Z3012 122),Z6535,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z484,(R Z4370 u90 90),(R (R Z7528 u88 88) u116 116),Z484⟩,⟨Z1377,Z5127,Z1377,Z1377⟩,⟨(R u44 Z2248 44),Z5980,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3232 63),(R Z6762 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,Z4698,Z714,Z714⟩,⟨(R u22 Z1508 22),(R (R Z5277 u38 38) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z6960,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R (R Z7205 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z984,(R (R Z4873 u38 38) u102 102),Z984,Z984⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5562 u90 90) u112 112),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u127 Z2840 127),(R Z6360 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z359,(R Z4034 u112 112),(R (R Z7392 u83 83) u116 116),Z359⟩,⟨Z1191,(R (R Z5008 u76 76) u112 112),Z1191,Z1191⟩,⟨Z2113,(R (R Z5805 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u127 Z3056 127),Z6564,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4462,(R (R Z7564 u88 88) u116 116),(R u79 Z555 79)⟩,⟨Z1405,(R Z5174 u112 112),Z1405,Z1405⟩,⟨Z2313,(R Z6038 u83 83),Z2313,Z2313⟩,⟨(R u127 Z3257 127),Z6811,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4743 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1542,(R Z5299 u112 112),Z1542,Z1542⟩,⟨(R u113 Z2538 113),(R Z6186 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R Z7034 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7086 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R (R Z4775 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1630,(R (R Z5455 u38 38) u102 102),Z1630,Z1630⟩,⟨Z2652,(R (R Z6223 u82 82) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z201 1),Z3795,(R (R Z7245 u82 82) u116 116),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z4910 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5635,Z1978,Z1978⟩,⟨(R Z2906 u116 116),Z6406,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4114 u76 76),Z7451,(R Z404 u88 88)⟩,⟨Z1277,(R (R Z5043 u76 76) u112 112),Z1277,Z1277⟩,⟨Z2154,(R Z5843 u112 112),Z2154,Z2154⟩,⟨(R u127 Z3153 127),(R Z6644 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4593 u38 38) u102 102),(R Z7730 u116 116),(R u79 Z647 79)⟩,⟨Z1447,(R Z5224 u90 90),Z1447,Z1447⟩,⟨(R Z2370 u38 38),Z6096,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3297 127),(R Z6910 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7159,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4809 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5496,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6260 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3861,(R Z7288 u82 82),Z284⟩,⟨(R u22 Z1088 22),(R Z4934 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2025,(R (R Z5722 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u113 Z2952 113),(R Z6484 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R (R Z4218 u38 38) u102 102),(R Z7510 u88 88),Z455⟩,⟨(R Z1310 u58 58),Z5100,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2229,Z5956,Z2229,Z2229⟩,⟨(R u122 Z3209 122),Z6719,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z697,(R Z4634 u112 112),Z697,Z697⟩,⟨Z1494,(R (R Z5249 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z6944,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z7190 u82 82),(R u65 Z70 65)⟩,⟨Z971,Z4851,Z971,Z971⟩,⟨Z1791,(R Z5536 u90 90),Z1791,Z1791⟩,⟨(R Z2801 u86 86),Z6311,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R (R Z7318 u83 83) u88 88),(R u79 Z331 79)⟩,⟨(R (R Z1176 u83 83) u88 88),(R (R Z4977 u76 76) u90 90),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5793 u38 38) u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6543,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4394 u90 90),(R Z7537 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1393 u83 83),Z5141,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u44 Z2255 44),Z5992,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3239 63),(R (R Z6776 u83 83) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z718,(R Z4718 u112 112),Z718,Z718⟩,⟨Z1512,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6163,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z6979 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3729,(R (R Z7209 u82 82) u88 88),(R Z163 u36 36)⟩,⟨Z988,Z4880,Z988,Z988⟩,⟨Z1871,(R Z5569 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6367 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z369,Z4046,(R Z7401 u88 88),Z369⟩,⟨(R u22 Z1195 22),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2125,(R (R Z5809 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6587,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4482,Z7584,(R u44 Z569 44)⟩,⟨Z1409,(R Z5179 u112 112),Z1409,Z1409⟩,⟨Z2338,(R Z6046 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3261 127),Z6837,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4747 u76 76) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1550 u86 86),(R Z5303 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6195 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3506,(R Z7042 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7093 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R Z4780 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),(R Z5460 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2668 u36 36),(R Z6228 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7253 u82 82),(R u65 Z226 65)⟩,⟨Z1075,(R Z4918 u76 76),Z1075,Z1075⟩,⟨Z2001,(R (R Z5654 u38 38) u102 102),Z2001,Z2001⟩,⟨(R (R Z2910 u88 88) u116 116),Z6412,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R Z7490 u88 88),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z5048 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u122 Z2170 122),Z5850,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3164 127),(R Z6664 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4600 u38 38) u102 102),(R Z7766 u116 116),(R u79 Z658 79)⟩,⟨Z1467,(R Z5229 u90 90),Z1467,Z1467⟩,⟨Z2380,(R Z6106 u83 83),Z2380,Z2380⟩,⟨Z3318,(R Z6915 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R (R (R Z7174 u82 82) u83 83) u88 88),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4813 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5508,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z6272 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3874,(R (R Z7304 u83 83) u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1092 22),(R Z4953 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2030,Z5732,Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z6499,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,(R Z4238 u112 112),(R Z7515 u88 88),Z471⟩,⟨Z1355,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z5963 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3214 122),(R Z6734 u88 88),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z705,(R Z4658 u112 112),Z705,Z705⟩,⟨Z1499,Z5260,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z6949 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R Z7194 u82 82),(R u1 Z101 1)⟩,⟨Z975,Z4856,Z975,Z975⟩,⟨(R u100 Z1800 100),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6328,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z4002,(R Z7341 u83 83),(R u79 Z341 79)⟩,⟨(R u22 Z1183 22),(R Z4984 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2096,(R (R Z5797 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z6554,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4410 u90 90),(R Z7546 u88 88),(R Z510 u90 90)⟩,⟨Z1397,(R (R Z5159 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6015,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3249 127),(R Z6793 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4733 u76 76),Z722,Z722⟩,⟨Z1516,(R Z5288 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6984,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3758,(R Z7220 u82 82),(R Z167 u36 36)⟩,⟨(R (R (R (R Z1018 u82 82) u83 83) u88 88) u116 116),(R Z4890 u112 112),(R (R (R (R Z1018 u82 82) u83 83) u88 88) u116 116),(R (R (R (R Z1018 u82 82) u83 83) u88 88) u116 116)⟩,⟨(R Z1893 u38 38),(R (R Z5583 u90 90) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,(R Z6379 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z379,(R Z4070 u76 76),(R Z7409 u88 88),Z379⟩,⟨Z1199,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1199,Z1199⟩,⟨Z2134,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2134,Z2134⟩,⟨(R u44 Z3091 44),Z6596,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4498 u112 112),Z7650,(R u44 Z581 44)⟩,⟨Z1413,Z5190,Z1413,Z1413⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨(R u63 Z3267 63),(R Z6887 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4751,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5309 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6203 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R Z7049 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R Z7068 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4765,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6210 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3763,(R (R Z7235 u82 82) u116 116),(R u100 Z180 100)⟩,⟨(R u22 Z1025 22),(R Z4899 u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1912,(R Z5604 u112 112),Z1912,Z1912⟩,⟨Z2878,(R (R Z6391 u88 88) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z392,(R Z4094 u76 76),Z7432,Z392⟩,⟨Z1235,(R Z5036 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2140 44),(R Z5824 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3124,Z6622,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4522,Z7695,(R u15 Z621 15)⟩,⟨Z1438,Z5214,Z1438,Z1438⟩,⟨Z2352,Z6064,Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R Z6902 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7126,(R u65 Z27 65)⟩,⟨(R u15 Z767 15),Z4800,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5476 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R Z6244 u83 83),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R Z7270 u82 82),(R u65 Z239 65)⟩,⟨(R u22 Z1081 22),(R Z4926 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2009,(R (R Z5679 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u49 Z2930 49),Z6436,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R Z7501 u88 88),(R u65 Z440 65)⟩,⟨Z1293,(R Z5056 u76 76),Z1293,Z1293⟩,⟨(R u122 Z2181 122),Z5860,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3198 u58 58),Z6695,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z688,(R (R (R Z4607 u38 38) u102 102) u112 112),Z688,Z688⟩,⟨Z1478,(R (R Z5238 u38 38) u102 102),Z1478,Z1478⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6114 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3328,(R Z6930 u83 83),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R (R Z7180 u82 82) u83 83),(R u1 Z44 1)⟩,⟨Z925,(R Z4823 u90 90),Z925,Z925⟩,⟨(R Z1763 u102 102),(R Z5515 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u22 Z2757 22),(R Z6286 u83 83),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,(R (R Z7310 u83 83) u88 88),(R u15 Z305 15)⟩,⟨(R u22 Z1100 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5740,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u122 Z3003 122),(R Z6524 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z481,Z4248,(R Z7524 u88 88),Z481⟩,⟨Z1366,Z5116,Z1366,Z1366⟩,⟨(R u44 Z2243 44),(R Z5975 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u122 Z3222 122),(R Z6753 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z711,Z4686,Z711,Z711⟩,⟨(R u22 Z1505 22),Z5265,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2509 49),Z6148,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z6955 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R (R Z7202 u82 82) u88 88),(R u65 Z116 65)⟩,⟨Z981,(R (R Z4870 u38 38) u102 102),Z981,Z981⟩,⟨(R u100 Z1851 100),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2826 63),(R Z6352 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z4026,(R (R Z7380 u83 83) u116 116),Z353⟩,⟨Z1188,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1188,Z1188⟩,⟨Z2109,(R (R Z5802 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u127 Z3049 127),(R Z6560 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4442,(R Z7555 u88 88),(R u15 Z531 15)⟩,⟨Z1402,(R (R Z5164 u38 38) u102 102),Z1402,Z1402⟩,⟨Z2303,Z6032,Z2303,Z2303⟩,⟨(R u127 Z3254 127),(R Z6802 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4739 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1529,Z5295,Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z6182 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,Z7007,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R Z7083 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4771,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1627,Z5436,Z1627,Z1627⟩,⟨(R u113 Z2632 113),(R Z6219 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z194,Z3774,(R Z7240 u82 82),Z194⟩,⟨Z1064,(R Z4904 u76 76),Z1064,Z1064⟩,⟨(R Z1922 u102 102),(R (R (R Z5621 u38 38) u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2884,(R Z6395 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z401,(R (R Z4106 u76 76) u112 112),Z7437,Z401⟩,⟨Z1259,(R Z5040 u76 76),Z1259,Z1259⟩,⟨(R u44 Z2147 44),Z5838,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),Z6632,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4542,Z7716,(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5219,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2361,Z6088,Z2361,Z2361⟩,⟨(R u127 Z3292 127),(R Z6907 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7143,(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4805,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5484 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6254 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3835,(R (R Z7280 u82 82) u116 116),(R u22 Z261 22)⟩,⟨(R u22 Z1085 22),(R Z4931 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2019,(R (R Z5719 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6444,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4202,(R Z7505 u88 88),(R u65 Z449 65)⟩,⟨Z1302,Z5070,Z1302,Z1302⟩,⟨(R u44 Z2191 44),Z5882,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3202 u58 58),Z6713,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z692,(R (R Z4616 u38 38) u102 102),Z692,Z692⟩,⟨Z1482,Z5244,Z1482,Z1482⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3353,Z6936,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u65 Z65 65)⟩,⟨Z940,Z4846,Z940,Z940⟩,⟨(R Z1787 u36 36),(R Z5525 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,Z6300,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z318 15),(R Z3919 u90 90),(R (R Z7314 u83 83) u88 88),(R u15 Z318 15)⟩,⟨Z1153,(R (R Z4974 u76 76) u90 90),Z1153,Z1153⟩,⟨(R u100 Z2063 100),(R (R Z5790 u38 38) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6536,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨Z485,(R Z4374 u90 90),(R Z7529 u88 88),Z485⟩,⟨(R Z1389 u83 83),(R (R Z5129 u38 38) u102 102),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u44 Z2249 44),Z5987,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3235 63),(R (R Z6765 u83 83) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,Z4706,Z715,Z715⟩,⟨(R u22 Z1509 22),(R (R Z5278 u38 38) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2516 49),(R Z6159 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3451,Z6969,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3703,(R (R Z7206 u82 82) u88 88),(R Z139 u83 83)⟩,⟨Z985,(R (R Z4874 u38 38) u102 102),Z985,Z985⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5566 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6362 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z4038,(R (R Z7395 u83 83) u116 116),Z364⟩,⟨Z1192,(R Z5009 u76 76),Z1192,Z1192⟩,⟨Z2115,(R (R Z5806 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u127 Z3057 127),Z6575,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4466,Z7567,(R u79 Z556 79)⟩,⟨Z1406,Z5175,Z1406,Z1406⟩,⟨Z2318,(R Z6040 u83 83),Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z6826 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4744 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5300,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R Z6190 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,(R (R Z7037 u82 82) u83 83),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7088 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4776,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1631,Z5456,Z1631,Z1631⟩,⟨Z2654,(R (R Z6224 u82 82) u116 116),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z213 1),Z3797,(R Z7246 u82 82),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,(R Z5639 u112 112),Z1980,Z1980⟩,⟨(R (R Z2907 u88 88) u116 116),Z6408,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4118 u76 76),Z7472,(R Z405 u88 88)⟩,⟨Z1280,(R Z5044 u76 76),Z1280,Z1280⟩,⟨Z2167,Z5844,Z2167,Z2167⟩,⟨(R u127 Z3154 127),Z6659,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4594 u38 38) u102 102),Z7752,(R u79 Z648 79)⟩,⟨Z1452,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1452,Z1452⟩,⟨Z2371,(R Z6102 u82 82),Z2371,Z2371⟩,⟨(R u127 Z3299 127),(R Z6911 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7161,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4810,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,(R Z5503 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z6264 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3866,(R (R Z7290 u82 82) u116 116),(R Z294 u86 86)⟩,⟨(R u22 Z1089 22),(R Z4935 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2027,(R (R Z5723 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2953 113),Z6494,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z4226,(R Z7512 u88 88),Z459⟩,⟨(R Z1311 u58 58),(R Z5102 u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨(R u122 Z3210 122),Z6720,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z702,Z4638,Z702,Z702⟩,⟨Z1495,(R Z5254 u112 112),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6132,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R Z6946 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R Z7191 u82 82),Z88⟩,⟨Z972,Z4852,Z972,Z972⟩,⟨(R u100 Z1796 100),(R (R Z5538 u90 90) u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6312,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3982,(R Z7332 u83 83),(R u79 Z334 79)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z4978 u76 76) u90 90),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2083,(R (R Z5794 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u122 (R Z3017 u90 90) 122),Z6546,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4398 u90 90),(R Z7539 u88 88),(R Z507 u76 76)⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u44 Z2258 44),Z5995,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3244 63),(R Z6777 u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,Z4722,Z719,Z719⟩,⟨Z1513,(R (R Z5282 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z6164,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z6980,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R (R Z7211 u82 82) u88 88),(R Z164 u36 36)⟩,⟨Z989,Z4881,Z989,Z989⟩,⟨Z1885,(R (R Z5573 u90 90) u112 112),Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z6372 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z372,(R Z4054 u76 76),(R Z7404 u88 88),Z372⟩,⟨(R u22 Z1196 22),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2130,(R (R Z5810 u38 38) u102 102),Z2130,Z2130⟩,⟨Z3068,Z6588,Z3068,Z3068⟩⟩,⟨⟨(R u44 Z574 44),Z4486,Z7586,(R u44 Z574 44)⟩,⟨Z1410,Z5181,Z1410,Z1410⟩,⟨Z2342,(R Z6047 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R Z6866 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4748 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5304,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R Z6196 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3527,(R Z7043 u82 82),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7100,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4781,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),Z5461,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6236 u83 83),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R (R Z7254 u82 82) u116 116),(R u65 Z227 65)⟩,⟨(R u22 Z1077 22),(R Z4919 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2002,Z5662,Z2002,Z2002⟩,⟨(R (R Z2911 u88 88) u116 116),Z6416,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z4142,(R Z7491 u88 88),(R u1 Z423 1)⟩,⟨(R Z1286 u90 90),(R Z5049 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,(R Z5853 u112 112),Z2171,Z2171⟩,⟨(R u127 Z3165 127),Z6667,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4602 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1468,(R (R Z5231 u90 90) u112 112),Z1468,Z1468⟩,⟨Z2381,(R Z6107 u83 83),Z2381,Z2381⟩,⟨Z3319,(R Z6917 u83 83),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R (R Z7175 u82 82) u83 83),(R u1 Z40 1)⟩,⟨(R u22 Z875 22),(R Z4815 u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1736 u36 36),(R Z5509 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6280 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3875,(R Z7305 u83 83),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1093 22),(R Z4955 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2038,(R Z5734 u112 112),Z2038,Z2038⟩,⟨(R u122 Z2992 122),Z6504,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z472,(R Z4239 u112 112),(R Z7518 u88 88),Z472⟩,⟨Z1356,(R Z5110 u90 90),Z1356,Z1356⟩,⟨(R Z2237 u108 108),(R Z5964 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3216 122),(R (R Z6748 u82 82) u83 83),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z706,Z4662,Z706,Z706⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u44 Z2465 44),Z6140,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3397,(R Z6950 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R Z7195 u82 82),(R u1 Z103 1)⟩,⟨Z976,Z4857,Z976,Z976⟩,⟨Z1808,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1808,Z1808⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z4006,(R (R Z7350 u83 83) u116 116),(R u79 Z343 79)⟩,⟨(R u22 Z1184 22),(R (R Z4987 u76 76) u112 112),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2104,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6555,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4418 u90 90),(R Z7548 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1398,(R (R Z5160 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6019 u116 116),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3250 127),(R Z6794 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R Z4734 u76 76),Z723,Z723⟩,⟨(R u22 Z1517 22),Z5289,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2529 113),(R Z6174 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z6985,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3759,(R (R Z7224 u82 82) u116 116),Z173⟩,⟨(R (R (R (R Z1019 u82 82) u83 83) u88 88) u116 116),Z4891,(R (R (R (R Z1019 u82 82) u83 83) u88 88) u116 116),(R (R (R (R Z1019 u82 82) u83 83) u88 88) u116 116)⟩,⟨(R Z1894 u38 38),Z5591,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,(R Z6380 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z380,(R Z4074 u76 76),Z7412,Z380⟩,⟨Z1200,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1200,Z1200⟩,⟨Z2135,(R (R Z5814 u38 38) u102 102),Z2135,Z2135⟩,⟨(R Z3093 u58 58),Z6608,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u44 Z584 44),Z4502,(R Z7670 u116 116),(R u44 Z584 44)⟩,⟨Z1414,Z5192,Z1414,Z1414⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨(R u63 Z3268 63),Z6888,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4753,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5310,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6204 u82 82),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3538,(R (R Z7050 u82 82) u116 116),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z7070,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4766,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5424 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6211 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3764,(R Z7236 u82 82),(R u100 Z183 100)⟩,⟨(R u22 Z1026 22),Z4901,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z1918 u102 102),Z5605,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2880,(R (R Z6392 u88 88) u116 116),Z2880,Z2880⟩⟩,⟨⟨Z394,(R Z4098 u76 76),Z7434,Z394⟩,⟨Z1236,(R Z5037 u76 76),Z1236,Z1236⟩,⟨Z2141,(R Z5828 u112 112),Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z6623,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4530,Z7703,(R u15 Z622 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5215,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2355,Z6068,Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7131,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),Z4801,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6246 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z244,Z3830,(R (R Z7275 u82 82) u116 116),Z244⟩,⟨(R u22 Z1082 22),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2010,Z5705,Z2010,Z2010⟩,⟨(R u49 Z2932 49),(R Z6439 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4174 u112 112),(R Z7502 u88 88),(R u65 Z441 65)⟩,⟨Z1294,(R Z5059 u90 90),Z1294,Z1294⟩,⟨(R u122 Z2182 122),(R Z5864 u112 112),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3199 u58 58),Z6696,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z689,(R (R (R Z4608 u38 38) u102 102) u112 112),Z689,Z689⟩,⟨Z1479,Z5240,Z1479,Z1479⟩,⟨(R Z2397 u112 112),(R Z6116 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3343,(R Z6932 u88 88),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R (R Z7181 u82 82) u83 83),(R u1 Z45 1)⟩,⟨Z934,(R (R Z4829 u38 38) u102 102),Z934,Z934⟩,⟨Z1765,(R (R Z5517 u90 90) u112 112),Z1765,Z1765⟩,⟨(R u22 Z2766 22),(R Z6288 u83 83),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,(R (R Z7311 u83 83) u88 88),(R u15 Z308 15)⟩,⟨Z1129,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1129,Z1129⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5747 u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u122 Z3005 122),Z6526,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z482,Z4250,(R Z7525 u88 88),Z482⟩,⟨Z1370,(R (R Z5118 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u44 Z2245 44),(R Z5976 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3223,(R Z6757 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z712,Z4690,Z712,Z712⟩,⟨Z1506,Z5266,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6154,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R (R Z6956 u88 88) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3694,(R (R Z7203 u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z982,(R (R Z4871 u38 38) u102 102),Z982,Z982⟩,⟨(R u100 Z1857 100),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z2834 127),(R Z6354 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z4028,(R Z7381 u83 83),Z354⟩,⟨Z1189,(R Z5005 u76 76),Z1189,Z1189⟩,⟨Z2110,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2110,Z2110⟩,⟨(R u127 Z3050 127),Z6562,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4454 u112 112),(R (R Z7561 u88 88) u116 116),(R u79 Z550 79)⟩,⟨Z1403,Z5172,Z1403,Z1403⟩,⟨Z2304,(R Z6034 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3255 127),(R (R Z6803 u88 88) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4740 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1530,Z5296,Z1530,Z1530⟩,⟨(R u113 Z2536 113),(R Z6183 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z7020,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R Z7084 u88 88),(R u1 Z10 1)⟩,⟨(R u79 Z754 79),Z4772,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1628,Z5440,Z1628,Z1628⟩,⟨(R u113 Z2634 113),(R Z6220 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3793,(R Z7241 u82 82),(R u1 Z199 1)⟩,⟨Z1065,(R (R Z4907 u76 76) u90 90),Z1065,Z1065⟩,⟨Z1923,(R (R Z5622 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2888,(R Z6396 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z402 u88 88),(R Z4110 u76 76),(R Z7441 u116 116),(R Z402 u88 88)⟩,⟨Z1261,(R Z5041 u76 76),Z1261,Z1261⟩,⟨(R u44 Z2149 44),(R Z5839 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3151 127),Z6639,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4550,Z7721,(R u79 Z645 79)⟩,⟨(R Z1445 u76 76),Z5220,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2364,(R Z6092 u116 116),Z2364,Z2364⟩,⟨(R u127 Z3294 127),(R Z6908 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7155 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4806,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5491,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6256 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z7281 u82 82),(R Z269 u38 38)⟩,⟨(R u22 Z1086 22),(R Z4932 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2022,(R (R Z5720 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6452,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4206,(R Z7508 u88 88),(R u65 Z450 65)⟩,⟨Z1305,(R (R Z5093 u38 38) u102 102),Z1305,Z1305⟩,⟨(R u44 Z2197 44),(R Z5890 u83 83),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3203 u58 58),(R Z6714 u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z694,(R (R Z4618 u38 38) u102 102),Z694,Z694⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R (R Z7186 u82 82) u83 83),(R u65 Z66 65)⟩,⟨Z941,Z4847,Z941,Z941⟩,⟨(R Z1788 u36 36),(R (R (R Z5533 u38 38) u90 90) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,Z6308,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),(R Z3974 u76 76),(R (R Z7316 u83 83) u88 88),(R u15 Z320 15)⟩,⟨Z1154,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1154,Z1154⟩,⟨Z2066,(R (R Z5791 u38 38) u102 102),Z2066,Z2066⟩,⟨(R u122 (R Z3014 u90 90) 122),Z6539,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨Z492,(R Z4378 u90 90),(R Z7532 u88 88),Z492⟩,⟨Z1390,Z5137,Z1390,Z1390⟩,⟨(R u44 Z2252 44),Z5988,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3237 63),(R Z6766 u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z716,(R Z4710 u112 112),Z716,Z716⟩,⟨Z1510,(R (R Z5279 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2517 49),(R Z6160 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3452,Z6971,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3725,(R (R Z7207 u82 82) u88 88),Z141⟩,⟨Z986,(R (R Z4875 u38 38) u102 102),Z986,Z986⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5567 u90 90),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6363 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z365,Z4042,(R Z7399 u88 88),Z365⟩,⟨(R u22 Z1193 22),(R Z5010 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2116,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2116,Z2116⟩,⟨(R u127 Z3061 127),Z6579,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4470,Z7576,(R u79 Z557 79)⟩,⟨Z1407,Z5176,Z1407,Z1407⟩,⟨Z2326,Z6042,Z2326,Z2326⟩,⟨(R u127 Z3259 127),Z6827,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4745 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5301,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2541,(R Z6192 u82 82),Z2541,Z2541⟩,⟨Z3501,(R Z7038 u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7091 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4777,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1644,Z5457,Z1644,Z1644⟩,⟨Z2656,(R Z6226 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7250 u82 82),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R Z4914 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1989,(R Z5648 u112 112),Z1989,Z1989⟩,⟨(R (R Z2908 u88 88) u116 116),Z6410,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z406,Z4122,(R Z7486 u116 116),Z406⟩,⟨(R Z1282 u90 90),(R Z5045 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u122 Z2168 122),(R Z5847 u112 112),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3162 127),Z6660,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4595 u38 38) u102 102),Z7755,(R u79 Z656 79)⟩,⟨Z1464,(R Z5227 u90 90),Z1464,Z1464⟩,⟨(R Z2373 u38 38),(R Z6103 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3316 u112 112),(R Z6913 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z7170 u116 116),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5506,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R Z6266 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R (R Z7293 u83 83) u88 88),(R Z295 u102 102)⟩,⟨(R u22 Z1090 22),(R Z4936 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2028,(R (R Z5724 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z6495,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z465,Z4230,(R Z7513 u88 88),Z465⟩,⟨Z1341,(R Z5103 u90 90),Z1341,Z1341⟩,⟨Z2231,Z5960,Z2231,Z2231⟩,⟨Z3211,Z6729,Z3211,Z3211⟩⟩,⟨⟨Z703,Z4646,Z703,Z703⟩,⟨Z1496,Z5255,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,(R Z6947 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7192 u82 82),(R u1 Z91 1)⟩,⟨Z973,Z4853,Z973,Z973⟩,⟨(R u100 Z1797 100),(R Z5539 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6315,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3994 u90 90),(R Z7334 u83 83),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z4980 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2084,(R (R Z5795 u38 38) u102 102),Z2084,Z2084⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4402 u90 90),(R (R Z7543 u88 88) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1395,(R (R Z5157 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u44 Z2261 44),Z6003,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3247 63),(R Z6779 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z4724,Z720,Z720⟩,⟨(R u22 Z1514 22),(R (R Z5283 u38 38) u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2526 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z6982,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z165 u36 36)⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨Z1886,(R (R Z5577 u90 90) u112 112),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z6374 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,(R Z4056 u76 76),(R Z7407 u88 88),Z377⟩,⟨(R u22 Z1197 22),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2131,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2131,Z2131⟩,⟨Z3071,(R Z6592 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z579,Z4490,Z7616,Z579⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨Z2343,(R Z6048 u88 88),Z2343,Z2343⟩,⟨(R u63 Z3265 63),(R Z6881 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4749 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5307 u112 112),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),(R Z6199 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R Z7046 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7105,(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4782,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1655,Z5462,Z1655,Z1655⟩,⟨(R Z2671 u36 36),(R (R Z6238 u83 83) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7255 u82 82),(R u65 Z232 65)⟩,⟨(R u22 Z1078 22),(R Z4922 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2004,(R (R Z5675 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2912,Z6420,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z4146,(R Z7494 u88 88),(R u1 Z426 1)⟩,⟨Z1289,(R (R Z5051 u76 76) u112 112),Z1289,Z1289⟩,⟨(R u122 Z2172 122),Z5856,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3166 127),Z6668,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4604 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1469,(R Z5232 u90 90),Z1469,Z1469⟩,⟨Z2384,(R Z6108 u83 83),Z2384,Z2384⟩,⟨Z3320,(R (R Z6918 u83 83) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R (R Z7176 u82 82) u83 83),(R u1 Z41 1)⟩,⟨(R u22 Z882 22),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1737 u38 38),(R Z5510 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3879,(R (R Z7307 u83 83) u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1094 22),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2039,Z5735,Z2039,Z2039⟩,⟨(R u122 Z2994 122),Z6512,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z475,Z4242,(R (R Z7519 u88 88) u116 116),Z475⟩,⟨Z1361,(R (R Z5111 u90 90) u112 112),Z1361,Z1361⟩,⟨(R Z2238 u108 108),(R Z5966 u83 83),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3218,(R Z6749 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z708,(R Z4678 u112 112),Z708,Z708⟩,⟨Z1501,Z5262,Z1501,Z1501⟩,⟨(R u44 Z2467 44),Z6143,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3399,(R Z6951 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7198 u82 82),(R u1 Z104 1)⟩,⟨Z977,Z4858,Z977,Z977⟩,⟨Z1817,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6342,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4014 u38 38) u102 102),(R Z7351 u83 83),(R u79 Z344 79)⟩,⟨(R u22 Z1185 22),(R Z4988 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2105,(R (R Z5799 u38 38) u102 102),Z2105,Z2105⟩,⟨(R u63 Z3030 63),Z6556,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z512,Z4422,(R (R Z7549 u88 88) u116 116),Z512⟩,⟨Z1399,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1399,Z1399⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6020 u116 116),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3251 127),(R Z6795 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4736 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1518 22),Z5290,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2530 113),(R Z6176 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z6989 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3760,(R Z7227 u82 82),(R u100 Z174 100)⟩,⟨(R (R (R Z1021 u83 83) u88 88) u116 116),Z4892,(R (R (R Z1021 u83 83) u88 88) u116 116),(R (R (R Z1021 u83 83) u88 88) u116 116)⟩,⟨(R Z1896 u38 38),Z5596,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R Z6387 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z383,(R Z4078 u76 76),Z7416,Z383⟩,⟨Z1201,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1201,Z1201⟩,⟨Z2136,(R (R Z5815 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u122 Z3101 122),Z6616,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u44 Z585 44),Z4506,Z7671,(R u44 Z585 44)⟩,⟨Z1425,(R Z5208 u90 90),Z1425,Z1425⟩,⟨Z2348,Z6058,Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z6897,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4754 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5311,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6206 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3539,(R Z7051 u82 82),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34246 ok34246)
