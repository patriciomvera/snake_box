import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s31234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8117513249515194957880) (lf 57349)) (node (lf 129204361715851) (lf 136347495235608) (lf 129204361715851) (lf 129204361715851)) (node (lf 130855776895118) (lf 1008908577555349562) (lf 130855776895118) (lf 130855776895118)) (node (lf 140753663541484) (lf 945846087204503564) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 109960357789828) (lf 107212853018652) (lf 990907373722501202) (lf 109960357789828)) (node (lf 64325255864341) (lf 918820090991149084) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033349713947) (lf 981897974504915022) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 1098993765584617484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516339626131) (lf 102265520652346) (lf 99516339626131) (lf 99516339626131)) (node (lf 136351858475188) (lf 918833285130780712) (lf 136351858475188) (lf 136351858475188)) (node (lf 12986944728738600517664) (lf 891817741525762098) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067577) (lf 747687702660694052) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 1117012567442522202) (lf 1237135) (lf 1237135)) (node (lf 13490512007) (lf 9150395804158429397038) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 8707601867903835865096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424567) (lf 8707691956389057855526) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3219847) (lf 972888576092618820) (lf 1597579)) (node (lf 1433647) (lf 1008906378532012056) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 1135017065582231616) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 891806189405683724) (lf 2007157) (lf 2007157))) (node (node (lf 5167521805) (lf 1116999920441557020) (lf 5167521805) (lf 5167521805)) (node (lf 1098979476296319140) (lf 7527091322972686172188) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020867820241050) (lf 860285394489851912) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056315) (lf 747678906567671828) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 112163272884288) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362559541) (lf 1116992771199516712) (lf 4362559541) (lf 4362559541)) (node (lf 1892581) (lf 134153237332036) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281824) (lf 801730898189238308) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 15100813469) (lf 7379400270195359711248) (lf 15100813469) (lf 15100813469)) (node (lf 118760746303624) (lf 918833285130879028) (lf 118760746303624) (lf 118760746303624)) (node (lf 9224444023324234301610) (lf 8117396129536604045320) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 828755794488393770) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 89619861864464) (lf 1062970465587003460) (lf 11074183301)) (node (lf 1966224) (lf 136347495432216) (lf 1966224) (lf 1966224)) (node (lf 16577667283) (lf 1117024657037197376) (lf 16577667283) (lf 16577667283)) (node (lf 139104664576181) (lf 945857082320945164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1224996691971784716) (lf 138549404860456) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 1116978477548437532) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 105015708942348) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566557) (lf 828743702276407316) (lf 8389566557) (lf 8389566557))) (node (node (lf 14698111123) (lf 927851487487967304) (lf 14698111123) (lf 14698111123)) (node (lf 1024029) (lf 136347495432232) (lf 1024029) (lf 1024029)) (node (lf 1876069) (lf 16375513183) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 90166933356580) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682161262724) (lf 1116971880478670864) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8043708269824413548682) (lf 981883680853753908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007368016167116) (lf 9127657480) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408207) (lf 134151828045866) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 13086556184) (lf 120960372670546) (lf 1122313)) (node (lf 8929061900174174208146) (lf 1117005965339246616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426865737) (lf 9150593976835685220424) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 13288128524) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 107214463991860) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1008892084881096732) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 12819136548) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 120956211920916) (lf 1056879) (lf 1056879))) (node (node (lf 990879889489084564) (lf 1117004868713644108) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 1135019264605519912) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 9002956954059747770404) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 918820090991050776) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 1116992771199598646) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194287) (lf 828743699054886924) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 972878680487919672) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 8707836081472738623544) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 98960341893144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470404363979179180050) (lf 900822185693216826) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 7852679219) (lf 1098968476816801804) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812045835) (lf 89620667170844) (lf 9003002018643323879512) (lf 1812045835)) (node (lf 64324987297813) (lf 1008892084880736284) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 1008926169741606996) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 1098997064119549964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966516703378) (lf 927843788759089210) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 1008905279020367912) (lf 1531963) (lf 1531963)) (node (lf 141302345474265) (lf 891817741928415288) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034801) (lf 7969741127546529169444) (lf 8658034801) (lf 8658034801))) (node (node (lf 1318945) (lf 1135030262339436640) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1008901980485746734) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742795) (lf 8117315064743311228936) (lf 7315742795) (lf 7315742795)) (node (lf 3277113) (lf 91266444984358) (lf 3277113) (lf 3277113)))) (node (node (node (lf 872488965) (lf 3506557) (lf 852036) (lf 872488965)) (node (lf 11745452175) (lf 102258876825624) (lf 11745452175) (lf 11745452175)) (node (lf 64327672078421) (lf 1080976068271767616) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 93465468026892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 100066497314856) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296204436) (lf 7527109337371195686940) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332555817045) (lf 909832137216704520) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 9002758786880050085908) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252196339615170568) (lf 13086916672) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 483381) (lf 918836583665713192) (lf 483381) (lf 483381)) (node (lf 1876131) (lf 108864469794886) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 101166076067876) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 79169132494864) (lf 319523) (lf 319523)) (node (lf 14497161352) (lf 1080962874132135988) (lf 14497161352) (lf 14497161352)) (node (lf 68727060930637) (lf 891787497708224520) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 8707691958588081111082) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 918823943845543952) (lf 118760544075846) (lf 4764803079)) (node (lf 92487031319406406334308386) (lf 981894675969933336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16577667223) (lf 8265060189303468556360) (lf 16577667223) (lf 16577667223)) (node (lf 139104664461493) (lf 1062950674377408524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715081) (lf 95668450885678) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 8855337961075482624028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556749) (lf 12818645004) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067180253) (lf 9932668948) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 1080973874818842696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 109956800512040) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 747672307484426248) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 891802893152731172) (lf 3293461) (lf 3293461))) (node (node (lf 30239321546759) (lf 981863889644453904) (lf 30239321546759) (lf 30239321546759)) (node (lf 1679437) (lf 8265123228703135580212) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 945830695518486536) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227987) (lf 101167015591986) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 13086752792) (lf 120960775323736) (lf 40133852274697)) (node (lf 31339638579221) (lf 138546787287064) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287234073) (lf 9298276015816687157320) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880247) (lf 13556596748) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 878304194132918326) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 8855446047466539712540) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053652125) (lf 990896932388569124) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 7969939277134040809492) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 113262784577614) (lf 270363) (lf 270363)) (node (lf 97926681115943860034904130) (lf 123151745450024) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 8117233999950018412552) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 9003001990056021557284) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241161) (lf 1134992876326060056) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839371466) (lf 9150512902146787754038) (lf 15839371466) (lf 15839371466)) (node (lf 16040911023) (lf 9932275724) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 1098979471933341752) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1062950674377801784) (lf 1335429)) (node (lf 7315218469) (lf 1008905279020367896) (lf 7315218469) (lf 7315218469)) (node (lf 14698569875) (lf 8855355991966666555450) (lf 14698569875) (lf 14698569875)) (node (lf 16443662547) (lf 891803990382395404) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 918820090991108124) (lf 1098999263142936668) (lf 11476787339)) (node (lf 99517816152213) (lf 6862999529118679597084) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733373595) (lf 1135030259721961556) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641107641) (lf 134148204068876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3691192343) (lf 1008908582051905594) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 837769590141796392) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214430691488) (lf 105015709335608) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 8657969217) (lf 6789167521225479897124) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830173) (lf 1135043458626453624) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 93467615510536) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 118758396592166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 990907372917112900) (lf 1409392645)) (node (lf 131403384971431) (lf 1135009369000722456) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 1117005965339246656) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 891810587452260364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956871) (lf 10939269160) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294605) (lf 972882532000006152) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315739) (lf 93468420816916) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 123158389325888) (lf 6107144219) (lf 6107144219)) (node (lf 532533) (lf 1135009369000722472) (lf 532533) (lf 532533)) (node (lf 1892515) (lf 14093639762) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 8707691955289546227748) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 1116971880478474256) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 8265042163909842763828) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 990866690986770440) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457353) (lf 891806191687614506) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 981874338628845584) (lf 972886378143219782) (lf 11208302727)) (node (lf 100617462112403) (lf 1135017065582231576) (lf 100617462112403) (lf 100617462112403)) (node (lf 118761350283414) (lf 927851480038883400) (lf 118761350283414) (lf 118761350283414)) (node (lf 1117027414004498612) (lf 557068) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570207763) (lf 107214061338670) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 918820091528314908) (lf 35737953558581) (lf 35737953558581)) (node (lf 105181121531399715726983244) (lf 891817739512496148) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445872513900345131228) (lf 81370840334356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 927853684363739212) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1117002666804314152) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 891787497707765768) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8707773020082839044132) (lf 3490073) (lf 3490073))) (node (node (lf 100617059360903) (lf 9298140877041540218896) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 9298276004821570879540) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 990866691792273416) (lf 7584211023) (lf 7584211023)) (node (lf 3277145) (lf 115460666966066) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869319544422404) (lf 113262784528408) (lf 14764802140) (lf 79791760605869319544422404)) (node (lf 29140480991253) (lf 1117024657037197336) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 1080976068271833164) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 14093533196) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 927848737836482614) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 837765192095219752) (lf 35737953443865) (lf 35737953443865)) (node (lf 9298167940976811278492) (lf 12819152934) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056439) (lf 8117540251321749930004) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 1135020366734786638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 1008926169741606952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365720617126) (lf 6272631650169745866760) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506473) (lf 7305676356389798494246) (lf 3506473) (lf 3506473))) (node (node (lf 57728185999369) (lf 4295295000) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 1135007169977679926) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 81370839941132) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195235) (lf 8707773031077955321912) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 945864778902454340) (lf 1335431)) (node (lf 303117) (lf 900819985864507416) (lf 303117) (lf 303117)) (node (lf 48933972369429) (lf 918844280247222336) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 91266444738572) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 927848736091652124) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 810733700471226396) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855771) (lf 108864469721158) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812229816) (lf 7748371182666264117268) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237127) (lf 1135014320964337722) (lf 1237127) (lf 1237127)) (node (lf 1126004372998078634) (lf 927841584031383592) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942181) (lf 778308) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 7969759141945038684196) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 79169132363792) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745161) (lf 837768492375031860) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 828737102790721544) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 9002956955159259398182) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 878287698908119056) (lf 118754235842628) (lf 4630683653)) (node (lf 1966254) (lf 5637668888) (lf 1966254) (lf 1966254)) (node (lf 64327135043605) (lf 138546787287104) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 101159633616908) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745222791) (lf 13086916648) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 927827290380304412) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 1098983321566609416) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 828743699860488212) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 138549404860480) (lf 10537361547) (lf 10537361547)) (node (lf 1024065) (lf 5637668904) (lf 1024065) (lf 1024065)) (node (lf 1990851) (lf 1564776) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 11006410788) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414891845003001860) (lf 7379535378184181071888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416455883) (lf 8265060178308352278580) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 7969885227341442498568) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375437) (lf 118758665027626) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 1134996725959720976) (lf 129755928952906) (lf 11208417415)) (node (lf 133603213631667) (lf 1080976068271767576) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 1080973869248577608) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 6979878924) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 9150503880653881835548) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218715) (lf 860288694903832612) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 111060607123476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572230805) (lf 981896879892283468) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 981896874993221672) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 74773770108936) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 129753378816036) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583015338118) (lf 819740897712504856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 927841584031465526) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 738671705165299724) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 134152364916786) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110510650499205) (lf 131954482479128) (lf 16375513192) (lf 110510650499205)) (node (lf 3825639445) (lf 819740897712603164) (lf 3825639445) (lf 3825639445)) (node (lf 136354476007624) (lf 9298140910026889052236) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528306077753) (lf 15838576652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840616371656237074) (lf 1080971125167358006) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 94300641405253634983526424) (lf 819754091852234792) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778331) (lf 891817740988891178) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 9003001981259928535060) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 131954482479188) (lf 1564833) (lf 1564833)) (node (lf 12027736542807803314182) (lf 1135030259721961512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129453998121) (lf 90169080578056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195187) (lf 828753595465138214) (lf 3195187) (lf 3195187))) (node (node (lf 1400875) (lf 5637472280) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 900822184887844922) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 828752495148040204) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211625) (lf 12348883000) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 945857083797553208) (lf 155653)) (node (lf 837765199679471754) (lf 138546786926616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130855776862350) (lf 1080966172667019322) (lf 130855776862350) (lf 130855776862350)) (node (lf 1990771) (lf 972867685371379724) (lf 1990771) (lf 1990771))) (node (node (lf 109960827576454) (lf 878301993364799516) (lf 8707854110164899299410) (lf 109960827576454)) (node (lf 3557072917) (lf 927827290380107804) (lf 3557072917) (lf 3557072917)) (node (lf 104576584825608357357961290) (lf 1008919572671791182) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445145505848) (lf 990910671452045324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339626117) (lf 107214866481210) (lf 99516339626117) (lf 99516339626117)) (node (lf 136351858475188) (lf 927840484519739432) (lf 136351858475188) (lf 136351858475188)) (node (lf 106390194929471084095537184) (lf 12819251250) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 7305658340891777351716) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 1135026965952036954) (lf 1564823) (lf 1564823)) (node (lf 15503843527) (lf 95663149285422) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 6272640657369000624136) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473719) (lf 9002839861568947552294) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3375485) (lf 14093533252) (lf 1597587)) (node (lf 11142328850567594852366) (lf 1080963973643681816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 46734814781461) (lf 927853678659469376) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 11408850956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5167620109) (lf 1135014318951071772) (lf 5167620109) (lf 5167620109)) (node (lf 1098979476296319124) (lf 9150404801462079504412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126020867820175514) (lf 860288693024784392) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8389615707) (lf 7305658332095684329492) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846089) (lf 113260637044800) (lf 48932092846089) (lf 48932092846089)) (node (lf 532539) (lf 1135007169977434152) (lf 532539) (lf 532539)) (node (lf 1925349) (lf 13289119814) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 97867541135396) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 7526974222785304559632) (lf 15100813457) (lf 15100813457)) (node (lf 13490503816) (lf 927840484519837748) (lf 13490503816) (lf 13490503816)) (node (lf 1941613) (lf 828737105206640648) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 101166478721066) (lf 3260741) (lf 3260741)))) (node (node (node (lf 90169886703749) (lf 107212047908880) (lf 1098999263142838340) (lf 90169886703749)) (node (lf 1466419) (lf 138546787123224) (lf 1466419) (lf 1466419)) (node (lf 14564352151) (lf 1135039055815114816) (lf 14564352151) (lf 14564352151)) (node (lf 139104933028069) (lf 972878680487821324) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 138551552344104) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 1134992876326354972) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057741) (lf 12818350092) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419804) (lf 8707691946493453205524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 109964249694280) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126495391772) (lf 138546787123240) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 7315726437) (lf 129755190755432) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 1062939679261229092) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682161262724) (lf 1134986279256588304) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634004080183119200394) (lf 1008905279020630068) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416036) (lf 129751499767816) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490127) (lf 8707836073776157229098) (lf 3490127) (lf 3490127)))) (node (node (node (lf 22541666164743) (lf 107214463729688) (lf 14093713490) (lf 22541666164743)) (node (lf 8929061901273685835922) (lf 123151745450008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972287513) (lf 9298167929425630068808) (lf 48933972287513) (lf 48933972287513)) (node (lf 2040055) (lf 108858631045132) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 1008913530995081268) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 1080949679992766492) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218701) (lf 11006631972) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007727) (lf 9932963860) (lf 1007727) (lf 1007727))) (node (node (lf 120957017759898) (lf 1117004870861127756) (lf 120957017759898) (lf 120957017759898)) (node (lf 1663171) (lf 113255335444520) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 666607516205088776) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 972867686445547556) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 85767544340504) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629963) (lf 1135007169977516086) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 81368424022028) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 990893079265837112) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 9002983986652628320312) (lf 1106053)) (node (lf 8633913991695749628042) (lf 900818886352863256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512450370236071954) (lf 8265042167208377647162) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 7718199347) (lf 765703198936973324) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885787659) (lf 107212853215260) (lf 1062968266563846232) (lf 2885787659)) (node (lf 101716973740197) (lf 1080949679992406044) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139091) (lf 1135026961187029076) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775325369) (lf 120953259130892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966046916740) (lf 927848738104918074) (lf 98966046916740) (lf 98966046916740)) (node (lf 3959840811) (lf 1080962874132037672) (lf 3959840811) (lf 3959840811)) (node (lf 123709890961569) (lf 12819300408) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034785) (lf 8117315080136474017828) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 1080959575597416494) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 8707610875103090622472) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 1098969576328691750) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 15838576708) (lf 1409359877)) (node (lf 16040452267) (lf 900822184887795736) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 1117004865827602496) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 1098971775351734284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301739535) (lf 107214597963816) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 7600896313666168111132) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 12818907144) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 6789167512429386874900) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210760) (lf 119857706909760) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 483357) (lf 102260219002920) (lf 483357) (lf 483357)) (node (lf 1925351) (lf 13557555274) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7969822192339821985828) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 900799095143464976) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 1116991671687970868) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 9127362568) (lf 8389533805) (lf 8389533805)) (node (lf 3211591) (lf 9002839863767970807850) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 13288407110) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 1008916274136809496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14161600663) (lf 8855355999663247949896) (lf 14161600663) (lf 14161600663)) (node (lf 1135043461982863588) (lf 1098979471933243404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 87970662170760) (lf 107214061174830) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 9150485866255372320796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995575837) (lf 129755190755340) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719085) (lf 945837291111743508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1117002671837872200) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 981894675969933352) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 765686706262343688) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 8707755005684329529380) (lf 3326229) (lf 3326229))) (node (node (lf 88858040197222780681601030) (lf 1008885487811330064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 9298140896832749518900) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399366860) (lf 9002956938666584981512) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3277139) (lf 8707691962986127622194) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 109964249595928) (lf 14496366680) (lf 40134926016521)) (node (lf 64325255864371) (lf 1080987063388209176) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769369) (lf 927853679062138956) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023655) (lf 945866977925742604) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 107214598045750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 9298167905236374257692) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232520908) (lf 105014367158308) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 981897981551394894) (lf 270359) (lf 270359)) (node (lf 97926090784102505085681668) (lf 131948912214056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 666607518621007880) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1062939679261524004) (lf 3326247) (lf 3326247))) (node (node (lf 31338833158153) (lf 98959536488472) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137707210) (lf 1008906378532257846) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040714415) (lf 945837291111350284) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 108863999754296) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1098979471933636664) (lf 1597573)) (node (lf 352269) (lf 1080962874132037656) (lf 352269) (lf 352269)) (node (lf 1089990970752647314) (lf 9150503897146556252218) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 11140382732) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 918823944650850332) (lf 9003074078436385194076) (lf 13624270987)) (node (lf 134702322573477) (lf 810733699129049116) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003542139035) (lf 1117024657037197396) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956054201) (lf 6567779561946705330196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 100059853537320) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589652128) (lf 108864469516356) (lf 140752589652128) (lf 140752589652128)) (node (lf 8657838145) (lf 765702101170208804) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214797329) (lf 702640708586242064) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745221) (lf 9150404814656219037748) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 765686710423339016) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 120957419880486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 13086916643) (lf 115455700910148) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 109955995140120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 123151745450048) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389300) (lf 11945787404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 13086752808) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 990896930509520904) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 6789203541226405904404) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127827) (lf 131952334995520) (lf 6107127827) (lf 6107127827)) (node (lf 4362510365) (lf 109955995140136) (lf 4362510365) (lf 4362510365)) (node (lf 1990891) (lf 14497079384) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 9002839860469435924516) (lf 3260681) (lf 3260681))) (node (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 8855337974269622157364) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091627) (lf 74773770567688) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490121) (lf 8707755008982864412714) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 115462277578826) (lf 13355786375)) (node (lf 133602945179827) (lf 112155823800344) (lf 133602945179827) (lf 133602945179827)) (node (lf 135254427451542) (lf 9150512912042392404040) (lf 135254427451542) (lf 135254427451542)) (node (lf 1135041812513980596) (lf 115454224400396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422740499) (lf 1008913530592428078) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813353) (lf 8043699236229295472668) (lf 31339772813353) (lf 31339772813353)) (node (lf 105180088500219139439820828) (lf 9932890132) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1153060609606975724) (lf 1062930883168206868) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6241361941) (lf 927853686511222860) (lf 6241361941) (lf 6241361941)) (node (lf 1564847) (lf 1135017065582231592) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 9126903816) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 118758262374436) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 9298167898639304491024) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 7527109351664846848054) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 9003001974662858768392) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 120958225186866) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014209030) (lf 13086916632) (lf 129757136912476) (lf 79791760605869320014209030)) (node (lf 64324987412517) (lf 1135039055815114776) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950553) (lf 1117004865827668044) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393833) (lf 14496235532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 107214598209590) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023593) (lf 95661806960680) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135028616763637916) (lf 860285396771553322) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056431) (lf 972858890352525332) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1135020368882270286) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1117012562409111592) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6789140484234552836104) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 93469628776486) (lf 3359023) (lf 3359023))) (node (node (lf 10920724715757726105608) (lf 109955994943512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12322920488879339945998) (lf 9150593966940080570422) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 1062930883167813644) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 115461069619256) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 972886377069330500) (lf 1597575)) (node (lf 892965) (lf 918834384642424856) (lf 892965) (lf 892965)) (node (lf 51132995625029) (lf 109956800512064) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 1062940778772611084) (lf 16846315699) (lf 16846315699))) (node (node (lf 909820593553129611) (lf 107212853379100) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 134702591025301) (lf 9150395794262824747036) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 860268901815189512) (lf 138003407790235) (lf 138003407790235)) (node (lf 1121531563521802424) (lf 7969732111551181389844) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1499287) (lf 109962102112320) (lf 1499287) (lf 1499287)) (node (lf 1126004372998078618) (lf 100061195714600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 115461539381316) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 765702103586127908) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830161) (lf 918813493921251344) (lf 6509830161) (lf 6509830161)) (node (lf 12101532535098123534344) (lf 9150422829054728552500) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846250187) (lf 101164197019656) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 972868785957175334) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 89619861667856) (lf 1062968266563715140) (lf 4630814725)) (node (lf 16107552912) (lf 119852807749656) (lf 16107552912) (lf 16107552912)) (node (lf 102762974726248130400632900) (lf 1080987063388209216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187076642734132) (lf 891813885987192844) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892968591) (lf 119859854393384) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 85767544635420) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 105013292728332) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 101165002326036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 138551552344128) (lf 12550643867) (lf 12550643867)) (node (lf 8389140509) (lf 119852807749672) (lf 8389140509) (lf 8389140509)) (node (lf 1990819) (lf 852063) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 945846087204765732) (lf 3375377) (lf 3375377))) (node (node (lf 98967120789636) (lf 9297996761853464100880) (lf 98967120789636) (lf 98967120789636)) (node (lf 129206509478091) (lf 9150503893848021368884) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057823949) (lf 115457848393736) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391821) (lf 120957688315946) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 134153975529546) (lf 13355901063)) (node (lf 6863008549520194945170) (lf 1117004865827602456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287332425) (lf 1117002666804412488) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147495) (lf 129749620391948) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 98966985769012) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 9298077833243826683932) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 105014366863396) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204256988) (lf 8707773011286746021908) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682645) (lf 981896882039767116) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 1008918473160097832) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1062924286097981448) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 134151425392676) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 837755296490422296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 100061195796534) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 747678904554258444) (lf 16175194347) (lf 16175194347)) (node (lf 3244381) (lf 909828284765208632) (lf 3244381) (lf 3244381)))) (node (node (node (lf 79174032212100) (lf 136352529055768) (lf 134156257230956) (lf 79174032212100)) (node (lf 7852204085) (lf 837755296490520604) (lf 7852204085) (lf 7852204085)) (node (lf 1794139) (lf 9150593979034708475980) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 16375513100) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83418980840614172431630340) (lf 1116999922186387510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297269) (lf 837768490630152232) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 12819185706) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1098959680724336660) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 136352529055828) (lf 1269911) (lf 1269911)) (node (lf 13893181639) (lf 1117024657037197352) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 7969732104954111623176) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 101166210285606) (lf 3309875) (lf 3309875))) (node (node (lf 3959808043) (lf 119852807553048) (lf 3959808043) (lf 3959808043)) (node (lf 131405532684431) (lf 918836583665762362) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200706664) (lf 90164517175308) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3309929) (lf 129754720993336) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 9002956965054864048184) (lf 286725)) (node (lf 1053944579064422562) (lf 819754091852234776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071970524325265550) (lf 1116994970222854202) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8255348851) (lf 90166933094412) (lf 8255348851) (lf 8255348851))) (node (node (lf 109960827576452) (lf 837759151358033948) (lf 9003002015344788996178) (lf 109960827576452)) (node (lf 7852171301) (lf 85767544438812) (lf 7852171301) (lf 7852171301)) (node (lf 104576584825608357357961242) (lf 1117005965339295822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 118754235842572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 810733704834072708) (lf 900827140340645946) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644513974) (lf 98961684070440) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450695200) (lf 1062954527366152242) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 91270471270436) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 1080987068958376032) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 7527172397661583638574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 91268592222216) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506487) (lf 11140628518) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 14496235588) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 1116992771199516696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158293) (lf 112155823800384) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 945849385739436044) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 81000833945388945089052676) (lf 107214061027368) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 837755296893321244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 105012487815176) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8389615675) (lf 91269397528596) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054144109948558278664) (lf 113262784528448) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4362559517) (lf 102258876825640) (lf 4362559517) (lf 4362559517)) (node (lf 1990885) (lf 13288333382) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 9002812838871671652388) (lf 3187075) (lf 3187075))) (node (node (lf 123156108116112) (lf 810727101253877776) (lf 123156108116112) (lf 123156108116112)) (node (lf 118760746303624) (lf 98961684168756) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584194667) (lf 8707691939896383438856) (lf 7584194667) (lf 7584194667)) (node (lf 3293509) (lf 7969822195638356869162) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 900809545336029200) (lf 129749620686916) (lf 1105927)) (node (lf 63225610002451) (lf 918844280247222296) (lf 63225610002451) (lf 63225610002451)) (node (lf 16577667271) (lf 7600977402648716738632) (lf 16577667271) (lf 16577667271)) (node (lf 139104933028021) (lf 990893079265738764) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1224996691971768328) (lf 878301994572759086) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7010591510958326464662) (lf 7527172387765978988572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555702301) (lf 1564684) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 9002839851673342902292) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 981894683016511560) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 918844280247222312) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 666607512983797768) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 1098968476817063972) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 1080962874132299828) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 134149546344456) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3539279) (lf 1062942977796407338) (lf 3539279) (lf 3539279)))) (node (node (node (lf 22541666164741) (lf 107214597963800) (lf 129756465823826) (lf 22541666164741)) (node (lf 1482805) (lf 131948912214040) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 9150666034429723279432) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130743) (lf 1062958370958917644) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1116991674574110772) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 1134992876326518812) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890863261) (lf 945860936114782244) (lf 123709890863261) (lf 123709890863261)) (node (lf 974959) (lf 129752305074196) (lf 974959) (lf 974959))) (node (node (lf 120956816408724) (lf 1135019267223158860) (lf 120956816408724) (lf 120956816408724)) (node (lf 1728707) (lf 1117005965339246632) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 8707836070477622345764) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174537) (lf 1008892084880637976) (lf 31338833174537) (lf 31338833174537)) (node (lf 129757137707210) (lf 7527172402059630149686) (lf 129757137707210) (lf 129757137707210)) (node (lf 16040943791) (lf 891794094777597964) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 101162049634360) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 990893080071340088) (lf 1138821)) (node (lf 352293) (lf 918833285130780696) (lf 352293) (lf 352293)) (node (lf 102158438020455122562727954) (lf 9298059835337991585850) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 828753594659684364) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033271307) (lf 900809546141335580) (lf 1098997064119681112) (lf 5033271307)) (node (lf 101716973740181) (lf 1116978477548240924) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439131) (lf 1080987063388209236) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283609) (lf 1098999263142838284) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 98966516703364) (lf 107214866645050) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124557991190806554) (lf 1116991671687872552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140752589652184) (lf 945860937456959544) (lf 140752589652184) (lf 140752589652184)) (node (lf 8658034753) (lf 8707610890496253411364) (lf 8658034753) (lf 8658034753))) (node (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 6863008549512073887796) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266859) (lf 6789167505832317108232) (lf 8255266859) (lf 8255266859)) (node (lf 3326269) (lf 108862791794726) (lf 3326269) (lf 3326269)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 16375513156) (lf 2483101701)) (node (lf 11745419407) (lf 102260219002904) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610181) (lf 1135019264605519936) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 828760191729549324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 102265520603176) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 8264979100320919928860) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 9127583752) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 765693305077186580) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107194376) (lf 119859854393408) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1024059) (lf 1008908577555300392) (lf 1024059) (lf 1024059)) (node (lf 1990887) (lf 13556768842) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8117396144929766834212) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 918813493921382416) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 1135006070465888308) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194637) (lf 945830694041976840) (lf 7584194637) (lf 7584194637)) (node (lf 3293511) (lf 11409063978) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 129755660517446) (lf 9597689991)) (node (lf 92487031319405306755432466) (lf 1080973869248479256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16577519767) (lf 9150503904843137646664) (lf 16577519767) (lf 16577519767)) (node (lf 9298276040563618513076) (lf 108856349327372) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1812111379) (lf 900827139535339566) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 9298059818845317169180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 860277698713649172) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 972858889278619668) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378261) (lf 1135017068199903304) (lf 1946378261) (lf 1946378261)) (node (lf 516143) (lf 1008916274136809512) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 828737101985054728) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 111061680865316) (lf 3375385) (lf 3375385))) (node (node (lf 88859811084653856798556166) (lf 1134986279256752144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 9150593965840568942644) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 972852293282758664) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 9002839868166017318962) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926082057) (lf 112161125400600) (lf 129756868477016) (lf 40134926082057)) (node (lf 3557187621) (lf 1117015860944044056) (lf 3557187621) (lf 3557187621)) (node (lf 66526426767385) (lf 981896874993287244) (lf 66526426767385) (lf 66526426767385)) (node (lf 16577781943) (lf 972888576092618764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 900827140072210486) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9150666010240467468316) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008927827197264028) (lf 1062954526426628132) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105583) (lf 945837292588253204) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 1008919579315667022) (lf 270351) (lf 270351)) (node (lf 97926681079912863791333380) (lf 136347495596072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8707529810309797806088) (lf 16577781927) (lf 16577781927)) (node (lf 3424553) (lf 1098968476817358884) (lf 3424553) (lf 3424553))) (node (node (lf 57728185999397) (lf 100059182333976) (lf 57728185999397) (lf 57728185999397)) (node (lf 15839494349) (lf 1080963973643927606) (lf 15839494349) (lf 15839494349)) (node (lf 8855513644349823500462) (lf 972858889278226444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 111063023042616) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 9003074058645175894072) (lf 1138823)) (node (lf 892971) (lf 1116991671687872536) (lf 892971) (lf 892971)) (node (lf 48933972369477) (lf 9298077849736501100602) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 972868784883023884) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 918820090991370268) (lf 1099008059235991656) (lf 11476885643)) (node (lf 134702322573461) (lf 7379508363183486566428) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 1135039055815114836) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284696) (lf 6789140490831622602772) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237139) (lf 1080966176089964602) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 900819985864507432) (lf 138001260044443) (lf 138001260044443)) (node (lf 140752589619360) (lf 111063492804676) (lf 140752589619360) (lf 140752589619360)) (node (lf 17249050873) (lf 93469494558756) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346521) (lf 79167521751056) (lf 4362346521) (lf 4362346521)) (node (lf 48933166948361) (lf 837768491032854580) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 11140923430) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 107212047581200) (lf 1098993765584617540) (lf 4630618117)) (node (lf 16174669969) (lf 112155286831128) (lf 16174669969) (lf 16174669969)) (node (lf 51132995510293) (lf 131948912214080) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582258228) (lf 945853783786012684) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892722831) (lf 109964249595944) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 900805692213428252) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 105012488110088) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 97866467393556) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 131954482479168) (lf 6107389979) (lf 6107389979)) (node (lf 8389140533) (lf 112155286831144) (lf 8389140533) (lf 8389140533)) (node (lf 1925315) (lf 14496292952) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 891802890871013412) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 9150395787665754980368) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9298059832039456702516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507057873101) (lf 1098953083654275080) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162443) (lf 909820590197129258) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 1116982327450206224) (lf 120959835799626) (lf 11208351879)) (node (lf 133603213615283) (lf 981896874993221656) (lf 133603213615283) (lf 133603213615283)) (node (lf 135254427353238) (lf 981894675970031688) (lf 135254427353238) (lf 135254427353238)) (node (lf 1135043461982748852) (lf 118753161936908) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570256915) (lf 1116999921649516590) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813337) (lf 8265060165114212745244) (lf 31339772813337) (lf 31339772813337)) (node (lf 105181121531399715324264476) (lf 860280998322323492) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153060609606975708) (lf 1098959680724041748) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6241361933) (lf 112161125466188) (lf 6241361933) (lf 6241361933)) (node (lf 11806492703664705568800) (lf 927853678659469352) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 972852292208394248) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 120957285662756) (lf 3359007) (lf 3359007))) (node (node (lf 819750800901554310) (lf 85764591550488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468997) (lf 900819985864589366) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 1062924286098735112) (lf 7449960527) (lf 7449960527)) (node (lf 3391835) (lf 11946229810) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869320014209028) (lf 119859854393368) (lf 134155183489116) (lf 79791760605869320014209028)) (node (lf 64324987412501) (lf 783712100156768284) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 1135019264605585484) (lf 16711885001) (lf 16711885001)) (node (lf 70926621122665) (lf 14764703756) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46732801155093) (lf 981891933365026870) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023577) (lf 900815587817930792) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232406172) (lf 860288695306485802) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056383) (lf 8707836061681529323540) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 119859854393428) (lf 1319063) (lf 1319063)) (node (lf 12027736546106405347394) (lf 1080987063388209192) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 66528037642313) (lf 738665110243147784) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 765703203097755686) (lf 3506479) (lf 3506479))) (node (node (lf 10920940896786378440712) (lf 112155286634520) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879339913230) (lf 9150666024534118629430) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 1098959680723648524) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342691) (lf 118759604551736) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1098987168514752580) (lf 1204363)) (node (lf 7315169293) (lf 927841584031383576) (lf 7315169293) (lf 7315169293)) (node (lf 64327672045651) (lf 1080973869248479296) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 828755793682972684) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 981891931620196380) (lf 1946296333) (lf 1946296333)) (node (lf 134702322458773) (lf 9297969746852769595420) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867820241098) (lf 860277697908342792) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153058410315055288) (lf 9002749779680795328532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31337759285257) (lf 109964249595968) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 1008906378532012072) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 12818645060) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 9002776810074652622884) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 1116971880478343184) (lf 6510092321) (lf 6510092321)) (node (lf 119310502125705) (lf 9297996781644673400884) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250155) (lf 7748461248061741924360) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 990883184466690086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 107212047712272) (lf 1098997064119550020) (lf 10000343173)) (node (lf 16107552912) (lf 123151745286168) (lf 16107552912) (lf 16107552912)) (node (lf 102762974726248130400632852) (lf 1117015860944044096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 909828284765110284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 136350381572136) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1008892084880932892) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555767885) (lf 105014366601228) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 7748461254658811691028) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 918844286085726280) (lf 14698127515) (lf 14698127515)) (node (lf 434205) (lf 123151745286184) (lf 434205) (lf 434205)) (node (lf 1597603) (lf 15839256684) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 972867685371641892) (lf 3457297) (lf 3457297))) (node (node (lf 125356406513826) (lf 918813493921579024) (lf 125356406513826) (lf 125356406513826)) (node (lf 120410282221707) (lf 9298077846437966217268) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 118756383326216) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 11409358890) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 107212852920344) (lf 8117540281008563880010) (lf 13356032135)) (node (lf 8929061901273753084066) (lf 1135019264605519896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769429) (lf 1135017065582329928) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 134148203773964) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 107214463828020) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8265069172313467502620) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766861) (lf 891817740586237988) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056891) (lf 115458653700116) (lf 1056891) (lf 1056891))) (node (node (lf 87971467575444) (lf 1008918479804039244) (lf 87971467575444) (lf 87971467575444)) (node (lf 614467) (lf 1080976068271767592) (lf 614467) (lf 614467)) (node (lf 134156258156708) (lf 6051198663690790535176) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178789) (lf 7969939285930133831716) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707295297670) (lf 85766202163224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 1008906378532094006) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194343) (lf 765693303332175884) (lf 16175194343) (lf 16175194343)) (node (lf 3277149) (lf 12348588088) (lf 3277149) (lf 3277149)))) (node (node (node (lf 900799099506311300) (lf 138551552344088) (lf 8117540285406610391122) (lf 900799099506311300)) (node (lf 31339638464533) (lf 85766202261532) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 9298167931624653324364) (lf 51133398278219) (lf 51133398278219)) (node (lf 66527500640313) (lf 972892974139195404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840616371454885892) (lf 1135007172595253302) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416630964) (lf 98960341893160) (lf 12416630964) (lf 12416630964)) (node (lf 1843297) (lf 105014769811498) (lf 1843297) (lf 1843297)) (node (lf 1153058960071049406) (lf 6272640672762163413028) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269903) (lf 138551552344148) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 1135039055815114792) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205487820872) (lf 8117306057544056471560) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326259) (lf 7748461264554416341030) (lf 3326259) (lf 3326259))) (node (node (lf 102816082649227) (lf 123151745089560) (lf 102816082649227) (lf 102816082649227)) (node (lf 130855776895174) (lf 927843783054721082) (lf 130855776895174) (lf 130855776895174)) (node (lf 16175194349) (lf 909817289648668684) (lf 16175194349) (lf 16175194349)) (node (lf 3342697) (lf 134152767569976) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 972878681561825336) (lf 155655)) (node (lf 1053937981793255562) (lf 837768490630152216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470512453668838203458) (lf 1135009369000771642) (lf 12470512453668838203458) (lf 12470512453668838203458)) (node (lf 7852679251) (lf 1062939679260966924) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 878304192388087836) (lf 1098993765584797778) (lf 1138699)) (node (lf 7852171285) (lf 981870486713860124) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357895706) (lf 1135020364117213262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 1062968266563715084) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771907383428) (lf 918841538850160698) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513972) (lf 981883680853491752) (lf 16644513972) (lf 16644513972)) (node (lf 12987084341976450662432) (lf 105015709040696) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067521) (lf 7748380198661611896868) (lf 8658067521) (lf 8658067521))) (node (node (lf 855771900466610318) (lf 1117015865977405536) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1646665) (lf 900815588623450158) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 7969741112153366380552) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522871) (lf 945847186716393510) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3416479) (lf 14764703812) (lf 1089541)) (node (lf 11745452199) (lf 1135007169977434136) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 1008918473160097856) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 972870983906312204) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 107214463729704) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 7379535384781250838556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 891817738707189768) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 7748380189865518874644) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 10939433024) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389140539) (lf 900822184887795752) (lf 8389140539) (lf 8389140539)) (node (lf 1876163) (lf 945864786217418822) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 828752495953510436) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 819734300642836496) (lf 303139) (lf 303139)) (node (lf 118760746303624) (lf 1008905279020466228) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584194661) (lf 9002839845076273135624) (lf 7584194661) (lf 7584194661)) (node (lf 3342661) (lf 828755796904312874) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 900827137522073616) (lf 134148204068932) (lf 2617319431)) (node (lf 63225878437907) (lf 109956800512024) (lf 63225878437907) (lf 63225878437907)) (node (lf 14564253847) (lf 918844280784126024) (lf 14564253847) (lf 14564253847)) (node (lf 136905641205941) (lf 101162049536012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956873) (lf 837765199141748782) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 900805693018800156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 778252) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 909808493555908628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 1008916280780783688) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 927851479636181032) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 738665108095467528) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 108862657576996) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 9298059812248247402512) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1135006070466052148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416012) (lf 8117513223126915891208) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162451) (lf 1098971775352242218) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666230281) (lf 107214866432024) (lf 134154512400466) (lf 22541666230281)) (node (lf 3825639475) (lf 136347495596056) (lf 3825639475) (lf 3825639475)) (node (lf 66526963769417) (lf 9298239987019668127816) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023667) (lf 1098987168514752524) (lf 2023667) (lf 2023667))) (node (node (lf 14161240211) (lf 1116999922052169780) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 8265123215508996046876) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218653) (lf 972882533879054372) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 134150351650836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 120957017759892) (lf 1135019269370642508) (lf 120957017759892) (lf 120957017759892)) (node (lf 46734412161093) (lf 119852807913512) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 7748299118475156291592) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 990882084955062308) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999399) (lf 1116978477548142616) (lf 57728185999399) (lf 57728185999399)) (node (lf 14765629642) (lf 9150503894947532996662) (lf 14765629642) (lf 14765629642)) (node (lf 16040911055) (lf 909808493555515404) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 1062950674377506872) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 9003002001051137835064) (lf 1204357)) (node (lf 2885984269) (lf 98961684070424) (lf 2885984269) (lf 2885984269)) (node (lf 16309248211) (lf 8265060181606887161914) (lf 16309248211) (lf 16309248211)) (node (lf 16846332147) (lf 91264028819468) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 900827138327379996) (lf 9003074076237361938520) (lf 5033517067)) (node (lf 134702591025331) (lf 1134992876326158364) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139083) (lf 1117015860944044116) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 129749620686860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 981891933633462330) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1135006070465789992) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709823844512) (lf 990896933730746424) (lf 123709823844512) (lf 123709823844512)) (node (lf 8657969249) (lf 9002758795676143108132) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346525) (lf 1135039060579942512) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 819754092523339828) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 7305676339897124077576) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 891803992664358950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 972892974139195460) (lf 4630585349)) (node (lf 16040452263) (lf 1116994970222805016) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 113255335444544) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 97861098684428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956875) (lf 107214866432040) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 945860934235734024) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 7453250299084138692628) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 123156241842240) (lf 1269787) (lf 1269787)) (node (lf 8389091357) (lf 1116994970222805032) (lf 8389091357) (lf 8389091357)) (node (lf 1892547) (lf 990902981514461258) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 828752498369429540) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 79170474672144) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 900818887158333492) (lf 58829174317131) (lf 58829174317131)) (node (lf 8389501005) (lf 972852292208853000) (lf 8389501005) (lf 8389501005)) (node (lf 3424585) (lf 1062942977796112426) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134560903) (lf 107212048072720) (lf 134153707094086) (lf 10134560903)) (node (lf 102816619602099) (lf 1117002666804314136) (lf 102816619602099) (lf 102816619602099)) (node (lf 135254427451590) (lf 9298077857433082495048) (lf 135254427451590) (lf 135254427451590)) (node (lf 1135043461982863540) (lf 111055641018380) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422724115) (lf 918841538044854318) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 7600977378459460927516) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 105013293121556) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664527069) (lf 990873288056537108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946329101) (lf 1135017070347386952) (lf 1946329101) (lf 1946329101)) (node (lf 1564859) (lf 1080973869248479272) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 74771354189832) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7969903257133114802212) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120682653817520134) (lf 8265123208911926280208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 8707836055084459556872) (lf 7584211051) (lf 7584211051)) (node (lf 3424597) (lf 11945934898) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605864921497911300) (lf 112163272884248) (lf 134154915053656) (lf 79791760605864921497911300)) (node (lf 7852171315) (lf 1135030259721961496) (lf 7852171315) (lf 7852171315)) (node (lf 12691900407449987481672) (lf 1008918473160163404) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2023607) (lf 1062960569982205964) (lf 2023607) (lf 2023607))) (node (node (lf 46730922074131) (lf 918841538581725238) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279119897) (lf 810743593928343592) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520860) (lf 1098983323445657636) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 9002956945263654748180) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1117005970372755534) (lf 188431) (lf 188431)) (node (lf 97926681115941660810297348) (lf 138546787287080) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959)) (node (lf 3457321) (lf 6789167522324991524902) (lf 3457321) (lf 3457321))) (node (node (lf 57727112224777) (lf 102258474024984) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 1116992771199762486) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 990873288056143884) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 8117477220718175928376) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 13288128580) (lf 1204359)) (node (lf 7315218445) (lf 100059853537304) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610195) (lf 1008908577555513402) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 990883183660941324) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 918841536836894748) (lf 13624369291) (lf 13624369291)) (node (lf 101716973625493) (lf 7527082315773431414812) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 9150666047623862812768) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 90169885884436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 855786745484361882) (lf 918834384642424872) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 1564740) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 7748398213060121411620) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830169) (lf 810727101253746704) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 7379535397975390371892) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 97865662087176) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 129753513033766) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 734172510832263184) (lf 990910671452045380) (lf 2483200005)) (node (lf 1425552) (lf 113254932676632) (lf 1425552) (lf 1425552)) (node (lf 64327672045589) (lf 136347495596096) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 1098976173398310924) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222795) (lf 112161125400616) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 918820090991345692) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 1062954524547579912) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 9002812830075578630164) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 136352529055808) (lf 10537361555) (lf 10537361555)) (node (lf 532509) (lf 113254932676648) (lf 532509) (lf 532509)) (node (lf 1925283) (lf 14764728412) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 909817289648930852) (lf 3326217) (lf 3326217))) (node (node (lf 3557105701) (lf 837748699823554576) (lf 3557105701) (lf 3557105701)) (node (lf 99740291233316286277107722) (lf 918833285667848244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104127639757) (lf 108860778528776) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244363) (lf 115460130095146) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355835527) (lf 1116999919636250640) (lf 13556842570) (lf 13355835527)) (node (lf 102816619585683) (lf 1008918473160097816) (lf 102816619585683) (lf 102816619585683)) (node (lf 135254024700054) (lf 1008916274136907848) (lf 135254024700054) (lf 135254024700054)) (node (lf 2023543) (lf 120952453627916) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 8855355975473992138780) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977997) (lf 860285396368900132) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606910172) (lf 108861583835156) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127537679366701088780) (lf 112163272949836) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 112155823800360) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 990866690986311688) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 11006705700) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981531652258) (lf 810733698323546136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 918834384642506806) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 1098953083654569992) (lf 7449927759) (lf 7449927759)) (node (lf 3473755) (lf 129754318340146) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110510650499207) (lf 123158389325848) (lf 15838576744) (lf 110510650499207)) (node (lf 3825639461) (lf 810733698323644444) (lf 3825639461) (lf 3825639461)) (node (lf 136904298930377) (lf 8265123241897275113548) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306077785) (lf 851980) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83417800140907063963435012) (lf 1008913531129298998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 918829986595848232) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 105014769516586) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 9002983966861419020308) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 123158389325908) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 1117015860944044072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 7305649318299359805448) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 97867675353126) (lf 3162419) (lf 3162419))) (node (node (lf 10920940896786378424328) (lf 113254932480024) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131405532717255) (lf 9298239977124063477814) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 747687700647411724) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178857) (lf 120958627840056) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 13556596804) (lf 1335435)) (node (lf 892941) (lf 100061195714584) (lf 892941) (lf 892941)) (node (lf 51132995624981) (lf 1117002666804314176) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 93463052107788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 1008913529384468508) (lf 42333143965709) (lf 42333143965709)) (node (lf 828761849185206420) (lf 6863008536317934354460) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990912328639266970) (lf 860280996443275272) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153058410180837560) (lf 6789149498030877360148) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48929945329673) (lf 112161125400640) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1080963973643681832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 129755190755396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 6789203550022498926628) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805813393) (lf 702640709391581200) (lf 10805813393) (lf 10805813393)) (node (lf 14497161414) (lf 900818886352961588) (lf 14497161414) (lf 14497161414)) (node (lf 15772246187) (lf 7969822176946659196936) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 1062940778773151782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 837759150552727568) (lf 120953259130948) (lf 11074084997)) (node (lf 16107552912) (lf 131948912050200) (lf 16107552912) (lf 16107552912)) (node (lf 14564352199) (lf 1135030259721961536) (lf 14564352199) (lf 14564352199)) (node (lf 136905641320629) (lf 12348489740) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035172900632860393480) (lf 136352529055784) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 1080949679992602652) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 105014769303564) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566573) (lf 8117396136133673811988) (lf 8389566573) (lf 8389566573))) (node (node (lf 12550627475) (lf 918844288233209928) (lf 12550627475) (lf 12550627475)) (node (lf 1024053) (lf 131948912050216) (lf 1024053) (lf 1024053)) (node (lf 8929278100447367282850) (lf 15838576735) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 990882084149559332) (lf 3490065) (lf 3490065))) (node (node (lf 125355399856260) (lf 79170474868752) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478226456770) (lf 9150512901047276126260) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127590605) (lf 120955406614536) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359055) (lf 129753781469226) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 10939072536) (lf 8707836091368343273546) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 113255335444504) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287332377) (lf 8855446071655795523656) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130803) (lf 909835981346619404) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 981870486714220572) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733389981) (lf 909832139095752740) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 118757188632596) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084564) (lf 1080976071694614604) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 1117004865827602472) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 6272559592575707807752) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8117513238520078680100) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 900805692213133336) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153036) (lf 1080963973643763766) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194319) (lf 801722100888010764) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 945857082321043512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 89620666974236) (lf 9002984000946279481426) (lf 900799099506311300)) (node (lf 64325255864357) (lf 900805692213231644) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 9298276018015710412876) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 990907372917112844) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83418980840616371656237060) (lf 1135014320695902262) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136351858475188) (lf 900818886352863272) (lf 136351858475188) (lf 136351858475188)) (node (lf 12987084341976450695256) (lf 105015306387506) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105473) (lf 6789149506826970382372) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 1008926176385433690) (lf 1564827) (lf 1564827)) (node (lf 15503794375) (lf 1135043453861691432) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 738665112659066888) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359031) (lf 7969822193439333613606) (lf 3359031) (lf 3359031))) (node (node (lf 129205167055019) (lf 131948911853592) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813011087502) (lf 102260219052090) (lf 113813011087502) (lf 113813011087502)) (node (lf 17248952557) (lf 11006148620) (lf 17248952557) (lf 17248952557)) (node (lf 3244397) (lf 7969939296925250109496) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p31234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x702872c1b321c9433e1a890cea343049c8cfc7e50e9f20643a741d98ade07628cec48d030d466e01c836ea33303f48cbd12b06dd1db640c876c8f0320643c05195827605728c9c63723230dbc8c7c7a510213aa60678b209d433a84754422984520244103518d8e9220428c5c055017243fa8c4c5b30b7214fa8c3c1b30d5e1aa413140b9817202dc012436f86b20dba817c0130a4e06fa7c3c52f003643fa774c4f70e26140a5ead17d0c012c5658a8417086210b47654b15962a10942108ecc962b3ba421c902e94332f5450c89f305b62c5250cc2f114313a9e35684e10da92f565198bd505be2cca750cea11d4e10e47c34ea1884a10847505185835a00fc8ac8521037d40c62129030a30710e42129032a30305140578186a2ff1abc18c450789ee141a8bec5dd0bb614fa40bc819102d45ee27b81910982140a8bcd17922f627c416e89eca2f70bd41718b12a2f30bdc17082f3142d45de8bb886105ea22ca8bbc2f705e621a28bac88111660c944575173864a2caa8b8c05122ab00f403d44199daa40f420c9034a10b3be4821842321092c861ac803901f644ac1b74a2596422892558d15515820c8c5584ea99d523e642118f8aa2df29041918a2ea2db1c5c87491570a7d22fe45f893705e221ea8b5c937064a245a8b4c3630b3e14fa8b3c52f0036076a18dc34f06352f8601f805100f52c865f082f105b62c825f0cb4105be2f82512ca2514020b64520516581be104a8b1c013003601ea8b0d15722b1457e01e810722bb005c03d515b84c600940fe81430639456602881daa2af15b42b486fc849706ac125515586560cdc60251538d5e0c6a609cc2b15b20c9460950e98e2e43a250cca1905b228ca8a8c559037d453e2b080490b0601c48a6c7fb0e6b1f7c39a514b807a02028a4c2cb022e02028a3c19f09d2450a18ec34f063945161a786af0639450e09d8162a283167c04c8208838706b42ad8293038544fe2a38582a27b17a42f2853e86d70d641b5513b8e3e1452828c9c5013a2b1280dd05120720e4480d5051872e0e348285139a272048c08f8de0a273390c08e8dec9d570e5c2a3836e97273634755811f1f490b5e16b913922762e3c17a8b92a2770b6c1718baaa2730b5c50a8a0505ba282289bc041020944d637886e90d3944ce01a912ea2630d3c3078613063144be2a683708f4b1f7c3d2512d8ab619323a4c7df0e9144ae3d3874b8f1e1d2a894c6f30dd215643004dd39b8e374c2108db0a24f14ac29686baa24b148c29286ba8cab15bc32a512388ba140a890c0b50801447e2e9834d0152088a88ec4f70e1e14120e0c1ad053a070288dc7770e85446688087150df9445e08f843101f51dde40f8776a22b06b414b81c180820702889c0b50195443e887902b2223154483d510f8a96153481642af86960aba886c7310f3d43ae1a390eaa21700bc1b641d9835e017411781d8a2130acc32a5107827a04e41e04c8188223202882c7910ee720b43b9418582f20614065510389ee14140ab87e30ea7209c3a951018d561aa429f50ff835e076232ac1af0ca943de87e902b21ee407a87ed0fd079e0f3473c50fda0b20f6473450fb8d5a138436b50f98262121a87bc3d3079a394285ec0bb21790f6e1ed902b07ae39e21edc3d507b6394287acf9707b2384a879ce7520e60f6481350f189ee0674875850521df1e5c3f4c7eb0fd143b61a582d921d706741aa46b7869e1adc874c5db0df9439e1a786b90df9439630e80e904bd059e306853f0cc219420b2c16502e6059a871c2750872033c07e50e185e20b7c5eb50df8a9206e286ec56500960de286dc06f10431d7c398c8210e6143660a5847b0d7a13ca34fc6af0df91a6e34f86eb0d35435e38b86d0a1ab1c943ce47ff90261ffa869c5290a46081a868c6bf0c711ca6394880f0c71433e337811b05911ed63da881f0f39433600a800d00fd432e2a8803908720dc2864c42501a203f2863c66f0236114a862c19102e2140c3aa882d0fc1430e3b0874790021d1a860c12b10371a0c086c7510fd6206a084c6ad09410216086800f0211020e042800b010542de1b190b6a17f036408250b78b3e02641e1476b8d6e0c62002c00500061daa06cc0db01b2061a3b3d0b70ecd42f62f58400a177085478a46db8bd6101236cc6d90dd21b6a85cc1b3052a427a3b5c60904951cb6396876a8f5b1f7c3d647a9903e1ed2392c7250f5142de40f87f68f7b201c3de47cb8e521f2a85ac56106ed1fe62c187278e4e1fe2859c029005e39423d5c7270f5506ee0d68297037542c60d681ba837f06b40df50af903e1d9a856c1ad038542ae2b18582818b0314854c7e70e7b201c39e45cb822a046401245c78b96148c2e350a7822e044c01250a58d5a04f425050a38152030a850c5af07bf02841ef465580ba076a327c6550a4a193a16bd0a121460bbc16b8a16a14742845f082d51481428617482d105ce28925ffc32917fd427e06e861304bd3fbe0ba817b02c53f6e7ed8fe3079e3fba7edc3d107ae3f6a84ec139027a0f127f8d09d1fe20f647ed509d87a60f3c7f34fc9a13a3f241378ffca13b09ec1338fd8a13705dc0be81629f9b10cc20d90049b730e2c1cb83931b713c967e6827b04ce09dc79250998dde1ba409d831a9f9b3f3413782851e3d3f36799826d1f99425e17382e910f5) (ReplayFast.packedGroup 6 0x1ce43d352078b0647fe393879ea2ef059484d816322ee032a8cfc1a123cd45de01e8077026d2f461a791fe979b00f48978024975744bc03d4b0d8e9e1e4c1aa4a9b8b3e100250ac19108be03cc8cf917a936b16f430048e59756239454d819f136a2c345d58a9b17a2469c5e68713094e285441649b5a28626d284fc03d02152efe1068dfe9777148c29986509737156c0de4b81a16206f400690d2936b0c8c5cd48e7a2ee0fca472ca9b175626d41918b9b02762f4435788e511ce2e040b28cc50636090438b86d50dae184c84f85fd231219b437e49b5936a02845dd824115362eac5e88717240e16f49114b8195362f448d38bcd0e2626d40cd84a709d213842828bbb06461f9c0508b9b0e7a482c09d86af063a03045c081ff03fa02ac1e290bd177d48a673a82191ea92f465e883391755489e6e08d7903c63612912c6d724471bcc3004a9b95360cdc5d5522189c6144a0abc0f302ad487e0f58f54a43b1f543f1521b834213948f352198156030290bc5ef047d48568ed836ea34f1c648d34137826e04e40124a1585e22852909c1110255484624284170d85483e0c382bf046548363ea87c0a21715e4035910aa417066c05480c10e761cf43b987e70a0a1b84382822317a207e40fd8b9b23f304ec8a2519fa33e04b21fac37307e9447e2e980a90fc21f9c3b9873d100a447c8fc80c0a4131bac37886d6a40f1c5c90385bd0dad481e274833917a1481633386fca4070eb4900c5d907e547fe359831b23fb185c37e51fb8bb2088a8fcc2170bed47de2c191f58e4e1d7a8f9c79723e31fa42835177a2ee03028f7c0a9018147b637b8232a3d7131c3828504a3d3439418d51e78e3e144a8f2c5950409478e1b3901e8f631ec43f351e1a35217da8efc507233e04aa8eec71909c646aa8edc7650f4d42a68548506a3b31dcc39d51d78d4e0eb424351d5a34a04aa8e9d0a70595474605683f4a39f1ae425251cd843a388a8e5ce27043a3f0a8e4c135090d095e12b82c4a38f014487f51c58ab206f28e1c13d094547062e883f2a37f109481151bd82fa032a8ddc6a3090d46e61dc90bca36f068427285128bf7051c35c84a28beb17ec37085f4a36b136c28951b38bc2180239fc73f0f2d469e27391a6a36320142fc51af8d5a128a405c799101546b6391879ca357068c28951a9a2f2141a8d3c1a10a2546963a88796a32717442fc518b8a0a45e63f48808a2ef1efc39d510b8186442c2fc516d8f961e8a8b0c3cf1e71456e0d08514a29f1e943ac51498fe21f82899c09101321002062c19b01420314282512f809a013c0c3400980121d62891c0c52345445e06085f722171d0440551038bbe100a87cc551232543ce2ef8600a1e30dec22a50ed807e42c23c5c78b0fd943a6074861d04c1438e0d7916ca1bf06cc8ad50c589ee431285ac3512291428e1c8914e9d5706bc8b04a258322440a45fc1af2315106658a8418906300ac88b482f8e16448a416c34721e10f6e1ed90f290570f648994827805e3aaa355c6ab21d120968bb88be903f45e4512481986b244ba409c3592215203e27c90f8900f0d6c85a47eb834e437a3efc71321d91f6601c90e286ab0d1c1aa4223869a088a3cdc1992145141627b850486eb0d6c1ba437986b60de2158c34b0561073e0d481ce839b06a40e641cb8352072a112c34d044906e60d381b8849b06ac1264249835609221b6c35906d90da61ac836886e30d641b8440b86be102a1bbc35b06ed101e1af840688130d7c204448789f2121a1f9c4fb07e5120e27c84828eaf1e6c3ab47998f361e623c5c79b0f151e1e3cd87868e831e6c3a041718fd605c23e1c7eb0f851ece3f587d88e7f1fac39f478f8fd61eca3a8c7eb0ea11e363c7878c8ecb1e3c3b247398f1e1ce239bc78f0e6d1df63c7877c80131f7c00447cd8fbe1f32402c80710091ec640387b08edf201c3b747cf90321f3a3d7c8190f5d200641388248fab209c3ea47bb904e1eea3f8c82d0fe11cae416872a8fa720b43e947bf905a1efa3bfc82d0efd1fd6400880e8fbb20043ee47d190021f423c4c8010f111f6e40987da8f6f204c3db47ef903e1fba391c81f0e451f1e40f87c68dcf20c437347f3905e1b9a3f8c82b0dcd147e3f8851e8fdf1fbc28f475b8fea147a3acc7f30a3d05c63ac81708eaf1d6c0b847558eae05c2395c75502e1002639580088e471c8c004430d86920c32242c4f909090fd627d83f4876b0d741da43b786ba0eda206c35f0819140e27b850289ff13dc27f450189ee1402114c1b104513ba60ce8ee8a2ff0d3c8bf5159835e45628b4c1b122d1454e1a79152a2cb0d948b251098ade44228d1c19b2239459e38990eaa20f0d8c88350cb86b2432a86ec35b21b91dae1a7876aa14b138485241bb808206ea119c353046506f60d681bc840706c410142078362081a102c1b104090f1e1b183c687830d8c1e043bf86c60efa84fc1b3213d0b1e1a882c685970d4416542cd86a20b3218fc34f063d0c661a78318862f0d3c18b41db835e076a0ebc1af03ad07760d781dc841306c4104425b8366096a12fc1b304bd07560d781d4858b0d4416242c986a20b22131c1b304c509760d9825c84c306cc130420b8362082a1c2c36107090f0e1b183c2878b0d8c1e2441386ca104a84ec363213945060d891408a7b14f48b341c18ab6)) (q (ReplayFast.packedGroup 6 0x7540eb80170a5a01241c58561100e0c043ce480786b2209c409880719de0a6c3488ccd085e339a403c433084233a467284130912337c1e78cbc848b19c49588cdd19d63364122838b0ac201240f8929306f31fdc180c72506f10116047804504ce0c04664808f008a099c958928319ba336c675838b19b20e8c5c84377a5122be2180cceb06a233bc94388e50cf20c0466c4045808a0dda37ac4391d510dde1a882fd06ed180e01d880703710ebe024807086ef1bbc1a886f90d2e0b5c6854183997219e46514045811e099c9588cd5196601141bb860303064a6468883af253633f20c1c1830df21152301c03b06b2155c1a881ef196e06e447386cf0ebe209c39392930ce20c0432882d70c22343c20d8d0c86ef0184659826725620d3c6948397253633e43019299074a0dda301d2b11a120ebe1a7835106162e545c682db140d011695883af008a2f4a1d7d2831969011666a8cb325620d3c1a88353071601140f681d503ae4a0c65180150a564a6410583a5193e0dde1858b96808b0e2c391803b06b2155c0d386f502fe0d441a981b90eba1d8c3af87250f4a1c9c1b692930ce2193c32886cf0a5a180c299861103ba1fbc2508045002a01441bb83c5075e32a266ad2b11a26347428f856106a207bc016839103721d7c39385830ce20b5c1808d06996f15842ab81ef072206e43af87270b02160c2f786710b821936299864c84cf09942d08cb719ae099c66c82ff196e09942d08cd704ce3364664d2b103061be494c8454996f09941368cb38b424a6c1068cf285ff0d4417f4cafa3ea15fa403c75f0e4e4a4a3d5d215037117c61a7835106a6201c0ea408f869e0d441a9808f0be21eac403c01704c614b40eb47ab86a20d4c0ea45f186a20d4c66b8d0503aa17c4295834f06a60054105821119e517c61a8835303ad16861a7835106a6097412d852d002e0772123c2471a260fbe1c8851e848f4ac41c5839717a5023e0478ceb1a860874664408f811e091c1f7851fa50632921f7c3ef250632da1f7c5a10f564aec1f7858b0be10fbe2d087ab0a3e182c1f747aba50632a21f7c03b25620d441a981d503ae4a0c1f780150a56329c6578725078a0e2c3ce848906da0f54659451f8b420d6439181ab0a3e1eac1f7d2b106a20d4c0ea81d72506011400a852b194e32a41e1838b07de201a2d0c3ab0b411c8e958835106a6157c2b081dd00a2329a2d0c6f5069e1bec1a883530e4614ac2d081dd002a080a5e9d283194d1c8e1a78353042208142f8d283193d091e0478245a5063272047d2b1069e0d441a985f103de07540eb8cdb19ba33b402280150a56157c0178397041633540478cdf07860fbc40387250f3a485c409408f8b160d640d5834f06a20f34047836d0f3a1fbc3918247048a2f4a2f8c5f12562348a2f8c5f119c1485e1ec8cbc9a7b14ac0ee45f19a2e239c1c885f11025239e0168561072201241a987a70f3e1cdc393806f242e16022f8c02d1a7a0f641e692bd0ac20e44024875d0ec61d7c39287350e4e201c038806f0b02064c05585f111cd4af613687eaa5770d3c1a9859f0132082a95cc52103ad4ade01682730fd54ad68fa8580a5570d4440f51f1a3e21e12418d2ab231a20c2955c54504ea4aaa959c54923ee1faa0b8c4fb015a05c2955c60925554ac61a88353255f15bc02e81dca55b014c04043758ac20dd2955c677086218da954c60104714a9e308864aa54b0d3c1a892a381d2187413152a198820b8c5ef529f8ab606fa94ec2050406148c00681bea5370d3c1a991e4a5330d443488300a52f19dc472529587221584861c04906f103ee01b80fb218606e2949c38b0ac244fa948c60b01ae102a947c0df02152e461a88b9114160b6c5cf528d869e0d4412e825b0a4a003c85642ffa50e0bfa945c6090c6d485e05e9216a5134a2416c82df14114a264f582db15f94a1e37783510df20bf434b5285807e156c856528386a20d4c940c05103a949fe2e985f686930d2435287f0a3fb186c8fe527d9d763ff41448f28a4f71c7c8d55279834644ea3a1c7230e8603ea900c0ad240149de0cf8162a4eb00b40f5855304fe20860388821037149ce05780b10049488638c92208e7f1cfc1aa52718cda0b32937c705095a1412936c4ab075a4152935c1a10a2149a60d18514a433066c90c52678336141a932c4c716dd498e2aa836e9d87369408f8ec2a48f0b8c923526185c6044432e82b0a4bf15dc8085095a4be404433d9094a4bf19dc33e9014a4bb15d45ba524da49a299c22d8a4ea4b745040d884a5012a05041048535004949662ba8b7ea4af15dc8c952558236115a8efc19723bd04ae0cb812aa48f0444923505f81ce038c0c3503ba0be3a1c1e7903aa4a715e41cd4a738b5a29ca928c163228604e4104524f88d2117c62d524d88ce1174523524b807a041a924c4c3098a12f457252478e16065c23591dea48b0d3c09d8186a48704ec18e524180d2484a54dc2070bc62a6a91fc5eb0176100a318d18f0c61481e13292311e494726903836ca20b16541034223a20a088a353c6a7239148f609d9152a477184c32852398f220d5291bc5570c9948d602381cea46701a4095523181ba096a917c11b08a948b61b28363093d48ae1de81450945488e1dc9222a22f027488b52238dd21bb4251817d08011d563a78754a417) (ReplayFast.packedGroup 6 0x344602281e303be344217fc1c105fd4bae0bf92e9a3fa0982973c0b5030d4b960d783610ade4402971c4af0a05264e0c78199032a264a970c5e30a7d488e26b83b92446144c0b9817709461bcc200482d8e2620b296fc5ab0e0617da96ec6130c954b6e04b849107894b6638a8694a5af067c88952d585ba0b6c53652d38c12092a968c38b23354b3e13e81b8a187156c86152cd8ce2428a965c55b259300fc0df52c7884a18da962c29925094b0e0f781b8a5831e843ff85b08f5700ec1c987aaa57f07b40dc52bda15e1cba95cc03b0f5520860238820a247066c89152b7808206fa958c01d001a041a89fd1ff227d4a968ff836ca533156c88a52938c0e18da946c04121614a2606b824ca4ab0e5c40941cd8ac6011c0f481cca4770a743694245872e0912918c5950411485e02091508fd7184c14a87eaa42b0674389835521de3ba28fdc0ab033642a685480c2a3ef156488a51bd807a46c60288080a31b037413051378b2a170a875d1790bed434630980dd052a0982861c29903793ad659c82db16353aa63038d1721911ca639487a2830714840c14d43879e0dc269ec0990b3e0f1a69cc61304c134a637085049a4f0f5c1b84d2381ba042a68bd18d0c71345630986529a2702b48fd42238e2643ac05685d90445343668683549a1f45e42fc4d0da3621e52685c39f0101342606e91369a0b00fc8a84d03851206e2680c593077d33e638c84e724d533ce35c8147063900162a8880d10221ddc3d2800506dd33c638d869c8d3f1c5c34f4cefa3fe1602676c67d03ce160a674c1732379339e02581cc99cb083c6ca4cdf8f9a1dea66ec71b0d2a335e37b860099ab11dc89d4cd18d5a1272666c5950b89332e1139104999317bc2e24cbf8b260f0a65eca5308d631ba65cc2070a5643fa65bc59f078932d60068206996711e4655871b0df932c6275813d09e932ae331847899531c5423c4ca784e63ad2651c21d1b85069e14381a7029e20443a490c89943158c91a4c9f8ac20e442c14c9d87b20db264dc6f10dd6326632486d297df025c04c831c972319bc92a4af9852a48ea54fc48922c9206612687d9065e18e20b8c1710fe51fae36787878aae194a3becce1041a086c65f929b19951c8e126877d0eb51b9e54f81c714f519d61ea88188ce712241e0462581be041a2f8c5230b9f14cc32545a18e5a1e9a2c6c34f06a2184c149825c8a3f0a2c94643ef869e0d441489230834f109430390d081a7149429985c8808b01140d38d3901a633c40f792830be23282022c0d319e2011401d8b90808b33c40d380d31a72152402283c91a06168413287eb25061d8c68b8cab0f4a0e5c1b643a587220eba1a2c06f229a16020d3ccf125060d1468b8cf101a634e42a4804507924ac40d3836d19561e9c3b2834501a634e40f792bc868b33c494180d3005a32aa158c5610b01034e67080d319e1099e0dc91db06d9092613b81b88117022c0468cf725763452123c27f0371011667880d3008909160f8802f0f4e1e7c39b872700e20b8c89f40d386a20d4c06941a787160e5c65340d3a572034a0c1c52b0b91034e1a8835303aa002c0df408f8e6a0eba022c045011e15242a38cda811f34742aa8cea808b34e46788245008a023c13392b10dde0d4437c835301a619c40c186970aae19140d382471a2632a457c83910a56329402881dc848f069c01d81b90c061d7c3938247072e32742c34247a5620d441a98723194e15fc02885ef03ba14ac2e041a783da07bc9418ca2830733c40d3867125620d3c1a88353250607540eb85f1002a14ac2af820b048e060c0f78cb9194e328464f869105360e2c65883a5193610bc1858c08830700ec0c1424786a633c41a881d70a424a0c9588d131a42329432281ef072232a20d3c67125620d441a9928303ae17c42af81a71a26329467f81ef072247dc95b41a7a56200ec28f81838372180c3af8ca70e4e0e5c89f40d399e209140d38045011e099c12383ef06b200ec28f81b90eba1d8c3af87250eee1e943938183072e209c21c842117de32cc89f85810ce619d431287ef0b9e430c1678cf125620d1464c929b19a233e4146858d1a021b9c1858787049a092406982b099670d441a9855f03ad2fbe31092b117de158469392a505412fbe1cb913f0cf2342a0c1c08f04ce091428f92830c424ac41a88ca70c060c140c1451f86a20d4c0f781d503ae4a0c00a852b069e0d4c105820d193d0fbe678851f19e20fbc5c881b887df1d7c3938cf12562344c2b08bef07de160a503c2a9140e0a825f7c3510cf20c146834af9a562344c2b08bef0b821d7c2f787270afd091e67892b1048e2be228fc1ef0a3d32a667892b11a2615845f7875f0e4e160464ec5ef0b8d2fbe1a88353037200b465285c900a234f257cccf1048a023c1338c9d15f21ff43b281b900764a6c5f74c9d86a207b40f79283060a328a57cccf125622be468985610b0233c4122808f1a42155c2f785c50b2a2fbe1068cf697a7155c32585330b812e46016851e95f333c4122808f25622be494d820d19f12e36290852b0b892be6678808f04ce09142b0803b03721d7439290c3250632aa503c34f06a20c0606e8262821b04340934245808a336c122830091cf0b645f748078aae1b3c325430186a2207c1828cd8848b4ac466e8ceb06a20d4c1229283193a))) (q (q (ReplayFast.packedGroup 6 0x503e6de9025072e41aaa06c01d04c114460d18510a8131484a04509781e630d246ec8dd212e239417a886291bb237449b82ef10d1502e51e818b1579502629185eca80f165c1e14333923a223c19988dea25b184c89654058b32081aa01c4c516ad500604a8186a7ff14ec20953fd849e454c9fdc17b0591493e9278c8f08c631829fcc11b27660b329fbc5db040a081c04a93d4a7eb0e5c6aa53f388d61194619410d85c604329f1d3e30e994316257813121894fc62cc8204a7df0eb482c410d8e02043207ac46501e904360c5846501e618a408653ed81e62c1279bc2551e6d2056320861e8f0b21a417188ea8ea34bf43c2877f0fd21d4440a882f024e10dc33f53eb8dee046c9f58b9106c244f40d781b305994fae2f285e90dee0d949d9913d035e0b329f4c01907094f9e207861ea7cb33cc27653e382621caa9f0c4e70dad4f7e0ca870d0de61bb408686210da50436088865d02194f7617388e4a7b716f41f2411785920b1c08b90fea7b30c64987d30f06354f5e0a18206a7ab176c379831b063a06cc12a8207004245f29e9c0f327a30d9c76453cf88ee49a29e6c58f0b854f2e09d93c9849e0c6a9e3c1af03660b1a9e2c6f30dda1b4a9e1c58f0b894b862f392e0a783095418d53bf8e0218a433f53b982364ee45c853bd8df64eee06c810681eb03d4316810ca773187416653b785321b4a7a4c5751e914ed61b28361089d4ece0d983650c3a14fa997c25305913d2616e932e8dbf117c0cb80f3234245ea342cf49071a3d02340c6850dbe1a029d8c13d08254ebe38284c309fd4eb6316862b16dd4e0e22a9383089d4eae048820698ff31fc3168bbca09341ac812838b209148368eb920d24054ea625293a782f6115a9d2c0f515094bde08892f6a733065c0889398a74718bc47253a19ff23fac1c58fdca73f0d9c1f051c389c2470a086c10d0cfd4e763858506a73711c489d5399a34214029cbc24f219d4e567de83971f594e4e08d82cca72313149c7c09f1ce909c61388f5b1d2e09d4791538d9cee19e473d538b9aa639dc1cb8e508f5b1eb42b25389a71231942318c92a71311b42328c58a6874d0c62f846d192d2fd617a82db17e94e1e6538f56a70b11c49175383822a104a976c3670996395a09cc01d02724bb2653cca71e714e061279152a6ff093c8a9817b05994df608892fca6f70cac592501b832e406a9bcc70f0a0d4dde38784fea3e31364251501ba4c211ac8f84db9a03636e279ac39707223cd29bacd791e720e5c7ab537380760dc29b8c04926620ac29b7c65d05c61a0a3aac755024d4cde3899336a6db03940c350c18cba04448604ff19fe2392471c83cd1c794dae0a3813f08254da601d80331cb54d9e08d82caa6cb11cc34e5363807606e23c7c78f10114d867e28faf07163eca9afce8f1cb60e2c7324fb79b8641dc1c8904c99cf10847db45658aca339a9aec17508a932660ba851482d7417c209412d8de61bb464c4129825a05ac094535ba69201742f592eea6b30bdc51f405980b2076a58fc9ff167e0b6c58f4f51a1d20b32703cf431c0e0f3c7a85357809e115a9aac9ff16d6117c5ba535398e216ac63a53518b5630b29a7c5ab0b5a313a9a6cf531e720e546bc5345a68a29c4649845f192d4d2e5208c3d08be30da9a4c05d21fd44368868074a66b016499a52418b5616b45b0481b8cba206c9205347808e4caa2c0c563039a1d9c2c05345a68a29ac22e8a64a68b11ac2328c8c9b7337346dc8daea68711a42358c64a49b493c9265341832e11ac32e81110e16141c3f2874f0f02205c97e812704ea19fa99fc207267b003400a8080a677014402782cca6731c2c0cb846b0a0d3d2e7b58f4b07163d0a99bc46923bd1eb63b487ad21b94cd615c81daa667110c0c347b18f62141a998d14d00dd423e33c908ea65f1974341532d851a0572995c02f00de4ca688688129e6f04ec18d4dfd9bfa3cdc1e98dfa9bfb0f641e68dfca64f3ce41ec8dfea62719743bf9312a64b00bc1cb8047039a4af695e806ea647067c0ae532196ba16bc5be531f96860cb4592531d8c1243e298dc22103994c660298384a62f1824067824c99df33bc1b6531596860d0453e52d3819e4b4a989c8150cfd4c4600a8206a61f02541034ea9884a3aa297bc46925ed1eae2a387aa834f152c0d346038a8e180a920c19324813aae9418eaaa5d7039497552e383224b8a961c54925854b3e01b92ce9a8700d46a152d18a8e4b4234fc34f0d3d349e01a8d26a49f11ac9275203815a480a8ebc13523ad20be27b882ea617155498542ff852e0bfa650c1e9194146d60d091b4a3d706448f5482b86b220aa413c359104d4c3605a9102a61700ec1b653098ac2158c7c6530782760c7a982c011002645f292ac54724a94c0e24483c4a2ef067c8bb530180a60e748a552bf8a8e00ec95f522f8cde48ba97fc613051e194297ec65d055d4bee26d919ea5f3068428752f780da0b7c09552f59b4e36742108d98a5e7165c1e352f189be104a977c5670709015e02b818698c74bbc6318c9108c629ba977d2ef18ba117c52852ef88b611a453452ed8216057a6dbc19f0162061a6d4cda91b6e4bb41c890289b6f36dc6d54da9a5de36dc6d452efa5da405a653c38b1e8d09c6653827105123f62653cca71dcd4bb61cb838d209536de6e0838b1b6d) (ReplayFast.packedGroup 6 0x15e46494e0d9016511a6b0cd610751382e78982131bf5372e10c820d1c15369e78e8f1308423c5a6c4c4330836372a6c1cd891afa078c6e84d6199d2358432486410c8a1b3ca5d92771b0536764ea8a8927e62a2a6c6ce0503c238626c1d48119d2512437986f7047208ac89e831d035a06cc43f82cd060a522a6b0d48119d251242c780bd0de61bdc6c182cb04723634059822b22a2156402080cb063a009c2e2819f07920e1c35e82650dda1bdc34b83a3103e10fc75c8e0d1b4635846a68da71b3a15147544e0d9d8a38340f490131d82391c7e390029c1b38347c18f7d1d3e3f1e2a88ea89d8b45cc76294a90a8e3b026c6c6f7290251246c182cb19d20e1c13280bd0de608e411080b30456032c18e819f05520a8406e82630c3a1bb437b86972916207c8b992f51b1a3cbc77f93251e4d3dbe02392bc9d231bcc37686d49b1b3a446a6820f1b193a4674894711c1a083c7b74d83a902512437b8d8305160b346c9c4750609360e23a8d928097360c6a382131ae1002602580089b0735241078d829a9335240f18d589ecf38140f48df69e173d9c0f48f0a9d2315242a98e91041e3f1a6c9c23929760b3ca408ce928921bcc37b80b30456032c18e81890346067c18282cd0366094c6c954bb86c20e8a6c9c6f30dda1b5425385cd227a16fc6c94ea9829e3aa26c9c459244e364aa59d4b306093db62a88f6ca97327d45af82f5166952de78681e91ed53b168b9932b008e3a8275ccfe51ef23f7c7f48d991d7210940f491729d7b3ae476284211d792c860688423164151561549455054152d615494b385660a9a822c54d0a8e3daa2a7c5490a9e155482254b18ad243faa57c569045e43faa56c56303c64acaa55c02f21f14c960f49324a95352a421c8423200952a67f484251fbd35bea548d631ace10846b754a9a95210e42118dcaa95336d42128daca94f108c7b05173950a45cc59c547183c251c2a52c2cb103d364e596921518064b5459a4d839b26078c6c154a38c0e18e2a50c2a1059a0c12a4fc107054d52762308ff4a937177c1b092ef0032525aa4cc64508f150fea1f8238a9231924a4850e38df61bcc37b8f8721c5525e37986ed0da604b4a48c64122f92cb659e8a89064a2cb243fc8b110fe0c94456548ba9165242a4ad49503e207947ca54959ff207a47bd549398320bc4522548ba926522c6bc549383ca07ac78254919ef63ca40f08d9aa91f3fe47bd81e91b35523656283371831522e0ef8d84a9133f746cd83971ff14f4e5ae89ff16d64f4c54554879efe401c0f48d9ea3c347842338469140147864fe846d16ed2d3e5a88b4f169a27cc38591e0a90b191496c548396a22d2422e8b4ca90308bc11c547f96662d3ca2388090fd23ba419b8b4d234e29fa913d47b244d51f6a3e81e903de3bf2a3ecf1b03c23dd2a3dd47b03d207bc782547b9eae07847ca5479a8f24e569ca8d90a8f308349ba54779a9608446a34a1d85ba2872a3ac2171e2951ce1078fc499cb356c6728d80a8e3011c86d51cb8422472aa37c5430a9a40e234cc6ed0dee1a6274dce9b023a3caa86dc02d21b606e2886c813005e4432a16c1b3285951b601c843921f151ae14786d2a8cb1874a14523b8de61bb491d4abda8ca2af2a34cd8d042235caa30cfa104223c9a7c6c049008e3e32a1fc6f30dda1b4c096943ea84319242ae53a98df61bdc276942126664ea2a20d461156a0cac5fc540ba882502aa33c6f30dda1b5a687c70f1a1d51961958c00a8c712bc6365461866e0c8c553542182f613b4246845697b30b8c5ec4aa3a022087479749d993b22a8a63dd46118f54b5638792d4a7e71c3c8f0c19723c14d2e9a593f32841502e3c5940aa8c3295c2328c6ea8bf2b4422f89e0a8bb39e41098fbea33b1bec863811b2339516e37d811b233a2e429f0c32b17f52abe19b8323155d276617a89d8a5ab16b48f050978de61bb49f04bf38aea41aa510d2d517e60bd4510416b8df605aa47dc78511f53bae77584211d9d2afe51f9097157d493608382a8902b1bcc37b881488c349349278a4b14c6118453654538e220d52a10d45314791e16a1082f50f0951663dd8802a8af065409251f3a3e6459aa2ac0dd020d514e22e8a3898072afc1958c02a8a31c3c8f0544f89d233a493b5179a2f24de2556c33706462ab22f9c7110be5513637686f72897191434b46998c8a1a629ebd17f27ae454aa24c1750302032aa23c7110bed1eae21687aaa88b1beca0f80d9054d510e1b083a0a8831e2c0ca818f13c92a8e55182db13cd507ea0f8262a87f190489e4bf3a5aa2fca47dc8fb10f53fb61e78feca87b0eb4734543ba1d22e42a1cc641054d50de1418ee6a86b3fe433b8ffca8673fd4837867920d550c62c785c0a85f2004361542da83e0092a15c4a509d950a60748412a7f7093c9fd831aa6bb4d7428a542782e6144a927d24d249e11b42328c56a84b094c30f52898c124a229d4c6f30dee4ea2a11c38b056127664ee82dd13b150863c282dd10c923ee49b82db11f54cb609d932d0635507e37d941d81c24db2a0dc4791fe91ec63d8839aa833506456d83271551506619d83251829505e7ec826d1eb5505621f83a29da70f3c7695413816a0ffa61dc70b0e1a30ea950ca2305ba28fa5facbf525411e2e0ce8191032e2772186c78b0619504625784c118a9)) (q (ReplayFast.packedGroup 6 0x41761b6930b006a37e2825c4a127893a0e81b8e83079e4172250c5fd022e34142c7924d0c92190436785c50942520406380c9047217a482585eb022e01e403b816b073e0f9c1b08bef227a0a7c00f8f1725e6380609e92768943045c3248641073a031c064823907ce17ac1b18e01227a128400f92f2a49b045c682858f00f205ac37986ed05421b5415480dd27661714274924ca76705ac15482a101ba045c03c80770de61bdc2928527290208e49b390dea0971bdc82553a98dee207c41293c7058e094c89e53a79e56390c1078fa4a6b738fc7d1820f1e514d367ca81df1ead3efe1eb8e3e9e330bc452d4e03801e005c040416b9f7e05ac2f08e031e3247827dfc5fd02d53c4e7df8e79041e3d626fdcdfb043a085c7894dfb9c3e08446fd532d83ea1db43c95305a60a2a02608cc2918220c9456b530596520c9459a416b82d63c6491dcf6523c13dae7b594731d1d478685d945ca397078c73b504ba7f2431a1c7d04b202e0e3c814504b87260e2482551a580220064040519d80a64bba7c8cf531f22078c8354fb99ea639cc1078fb882d7045c682816aa3230654405517586f648ba875c419162a10bc20a8eee82d743aca40816b0dee521418282390d9e02cc37b9485022e0324863811b233a52841299428a1d7520437686f30dee1b5432293b6902b45041f3416b8dda20540b586cf235652620b5c1171a0a05ac11c50e3a8a64694a2b4b4f9ac22afe78a82131bfd05ae40a81170bd217ac98c80b30de61bb436a84590b1e168c16785cd157e068c8ee84e709b208bc11585c50a4a05ac78b8b4f270e369c6b093d3150a43ac59c4b4f8de61bb436a84a70d7a09942e686f728fe51049bf83050ce22d3c6b08f5b10be3a5a78bc03d27792afe40a81170bd217ac98c86f30dda1b5425384590b1e168c16785cd1e2e16fc274847905f608ac8018abf1559400e37986f722fe0c749d993a69e2f045c40a933d0bd632fc37986ed0daa17a498c80b30b1e1bec37b85c50a4a149c29480c927524cb4270847902d60bec22b941f288a05ec5e682a69c57159c1fb93189c4b0144a5844a18de61bdc22b817b094113462688e098fb61e82644c3cb1cd112e625c84c51911380637d844302d6125c0c34da7980638946d382131c0210847044e258432083471284211c552fbe379942d17de507a133c5550076099a74ec4251ca5382e6fb82131df9358610c820d1b96078c7144c039ac2382a557caaf1805364e84384231df5362e10682191c45358610682191c3d205608b80770dee35843228305276e2054a584d61822e0324063839d29023a446b08d8b1b253a6674c94a71d393a6621084391d31362e17d82532005358637b84751e2d2d3e79c8f8503c640a2454ce0f1bf6078c72c485f8aa200e421c91910c752056324864127d5045e08b881528922d3c93c86f7290a17f42f085dd10be22a4165881f1ac206b481794969ac3522c7fa88bda3c2520a454d35b245e15a243fcd8b1ac1217e1d48117902a17f437b86fb19d2512422c85e10bba2d3ca26887f264636dc9e2934d01da48ec14a94b12922522c08b88bd10be22c4454881f27bd21fe40a8b4f19d2512437985fd0bc21bb48718569025a1b4c9ea8641260a21fc0df948aa1c71bdc2fe85e1265e0b2c09690e294db0bcc5364b4f902a17f437986ed22ea2d3c1825175902a17842fe944922ea06bc7c394969f7f42ec7df517585f6472a43fd17510fe525a58dc2dd163543ae0c78e0c9f3b068c8894f0b8e1e43ac9bb4d839b063c2c0f781e11f392afea058abe8ad315a40eb480b9016514a5efcbdd05be28f251fcbdf05be28fa55fd21528a22f7c51f8abf2731462e387918b0bed400e18286f71e2e400ca2d9428a76f0a3c78b537b96662d4417a89f2a69b0d941b084569c1b3834a2952bd82d6115a8e6c24f22fd400e5c883049e2f4e4c1824815902a400c7b290bb239a3d9478b51cda57a191437986ed102a1b4a85dd0bb0422473297acb33105a2d3295ed481289220548e5c6f30dda1bdc18286d3051e0b3258bc9f5166a0b6c58b517396be2cd416e8b16a00706b4817943e9f3f1bcc37682930da53d9611582389e2f2054a408f171e633d947984f178dee513478b4f659c92083c7d44f198de61bb49db4e038de61bb42cc93f128d64f5a6b8cd7128ed362e8e58f19042e380a6b8c217043a35c26b0cfc31d0e083c7b24b4f8c8a1b4a55ecabd1f3e3dac0f08dd4957b2af46c081e31b152af60f794b6902b1bb440a9269157a1bdc6b08815290a520478b949c957b205437692690dee2054a428b4e955b2ab455e4b4f902a35842d185cd0dee5124a408305059a0a2c9138b4e9017202c2f94b4f969e4d348f08fc7843239ca5a7d483169d205640a81a31f0708e47bec0b301953c7659e833715113c5ea2494a49d8b2ccc19b8a7e9d732dec59f82f513fd20566b088151b3b513423c4b2da8124f0a40ac239045602cc2f585e91d7216fc8ee82cf290211646b0858f0b461bcc37685cd19d2032c18e819f1d8a526436a84a71b522cb440a828b244d2cb66ce8b2d242a4dea762c2390166032c0cf86f3045633a418e8d6128813ae66b086f30dda4f0c32486d5047217ac059822b19d2032c18e81a3033e51046d492ef002a10fc65f942a902b0d849778019087e205429f4ea98af6) (q (ReplayFast.packedGroup 6 0x396a018c03119b6086c1068d1f253633da018c03119fe01140d38d07055a0d3c1a8808b16220c8c58941a7806233fc17f8ccf034e05e40bf8cc302ba053c1af830b19ee4a6c10f8d1e86bf01141a783510dcd00c6018851f1a0d069e37d86ef06a6069c6528d052551069e022834f06a60d7c0d38af086bf01141a98d1d03d20c8c57941a783d23472045c04503ce3472018c045069e0d449518cc50b1a0fbc68d808b1a42333c1af80d1084a00c41408743194a34140d38d1e8e8706a4023811d0e85069e1a78351254616341f78d1b1a42069c667424b81b2427a0e7cad118ea131c63740078ac60ab40f385830fee42bc3bb81cf000e092aa6dcd05019500260d48008a8c30054a30440d8c0e1032a6cc1a1227543be93390ef28a54f8e9f18126a9af0d4c2f486fc9c13136c97c4141828a0502269ce0909a5532e23c837b2995143e0d1850ea997532c20154d58aae1702a69c1470d720c6a878c66308ea43c2a68c5570c01533e1d18478a99b05d40ae45e78a5214ec32543838bce0e0c20154b986c6155ca5c53f38dda1bac9f941418282009240dc2e310350ffe1fe83ff0dee532e0c08456a84f1ab425251cf828e473a35ac71909b2509c8f846b18d621ad429f54c98bbe1002a63c6ad0da9531605a8402a8af1544a2b54c3870e11e2a60c2270e4552fe3ee84d2a97b16442c9849ca973164c29f54b7806a0ed43da836ca94f17f437e54a58f9a2042a50c2911a45526e2e394918e3249a2a41c03f2559520638d8600a8ff1c6ca3bc6630d2951ce00b8106a8e317bc120424783da091aa35c03f00a60e740405461801a01ea1dac4fb09f20ed2a2dc053073d515e210836f22da101e27c8607080d5136701810686eb13ec1ba544783da4b3a1dac08d0769511601f8080a87f0544269440989f20344204542d8e4a4a52a15c71f0a19182e305824a848b158c023879d048a42bc91a51338bbe44cc88254298c7a190c970541f86a2199437e481b88da206a65bc099196d3cd602e8d769aeb198c34b46859aea3cd43424d7f934a01a44f549b39416019c4d94d778ade0e126bacd7f1aea0e2c6bb49c7938e019c528499780da01ac4cb5409a3fa09729d1ca7f00ce277a515cb2700ce28aa7afc6292745185630c86150df92ede20e8f3a948b10847af462b98ea2edc3158c72938b29144e280671689501e307860d0df90c7e357831ea22f1a8c25986c2831b063488b51f38e2647ca9fcc71123e706748f953f78cc2197c29f523386aa05bc3c9874f24654fae38d91890cbe18f434b500b83324faa7ffcfff201610847f053f386f643c40c08402a7d71cfc0615233832648ca9f4c6ad0d521bc423a92d90c864e0c1bf9100a4cf1c3c93353df86f648fa2fcc6e50bf14f3e17a9166936b1c5c2ef89b5016a4c3496b8053279e177c20087170c0216cc84e93d5a2964c8a9e9c19f01954f3e1bd930ca78b18f496c53bd86a20c1440f8d1119b101d638b860080e7198c22a400180ea000403953b98aa21f643048d16a76f1c7423b850ca767040c0b253ad8b260f1a9a4d34916914ea62b586fc8c5f4eb43175087883610cc843462f91ca2db43178b7e961715d458553a7835e08ca8f6d1ed0599173e2ab85cf0b852ffe1b185350a4e170c1f24b9997fe0cc41918b9897ff2ffc5d24d939b26411a298c53127d12ed69d38b9f06722ed29d3c331067e30829bec5210a56170a9b3c20904654d5e029807ea6932db42ba8b6a9ea316442e147c38de61ba43004775823648bc86387231ea103fe68992010f861dd207dc71d0a2903e62aa842301a203ea001c0ff000603e2997c32714f54b0e658932309e94af653e8b43065e2c92118c2311c4949362bc85f4a4772f5c9d0520f9fba0e4c7fc41a78062069a822c555208944b6149912c98771c2461d4d09852234228f8c6ad23e14746334932ea3870b8c9be51738cde4ee284bc5d923a1417601692c2a0071c749e74f378d663cda7b2c6ad23852f9e33793668e4715bc9a4469983561c8a250c353241d05ae0299356822f045c2508f6502d64cf41f683e909ba3674979416b97ce1bb4934811709424cf40b58be70d323d946ce940721ee3c64a4e4d9d8bd6177c11c4be79b3a1bb408b91ab09b212848ee8f65212e0324063816b20052f5e8b98be717ae30aa5f3c2d905e62f9a801c6f7267a46947019003007e06fc81780810a4a172c02992bca0075134a10905d2476176c2ee85e129365014801505d8df605240c384470236207c5f793a129192f5e1708bd69b3b12840b58d9c9a1f343c9bc4f658dda4174934905d02d6128408b85fd1eca5204a2686f7249a4d9c40f524d9a0a513423093a6a0bb045c250816b289a341437680c7019211e48d391ab1e2e3e7e36782a88b170bc41798a668943128408b816b289a01dc37b94af0b16207c41293c7058e094c7cf9421275245f411c504ba1ee3c66a5c904b1e3230aa825c2f305ee28d27f8cff91ef6078c794458b8942045c03c858b025a06fa5f7cffb1c7e0f647ee458b822e01dc06494af018e12840b580790dee412c320858b07da0fa427493bd06c64d9c5f7829e8b17412c250942102d60e1c2c5923a9e6342ec798458ba0ba3fc42f093f70bde162a82ec5df06c6501c00f94908b171af479894610a9a41743d087ff0b62162c70e821d1e21) (ReplayFast.packedGroup 6 0x359e42e83870036004c41c807d1acd36c6a8b80230036004c93d919f1072547c447807d10ba041c6b3c0691ace358c6d884231ad1358e20f841b1ac5359e1b28d671b8e10d46d6551f8e3e5476238850ca45b04f4916551b899212c44c1551791364c4e470813b2a3624328ecc5df07f9344e90c91d91a25238649488e12a3d43be90d8bfe91c323848d3897691e7454c35782950da92386a8b88e110e6065ca9195292a3624349c0915311e624a4a8e90ef0e264c4a877c6af0a4e14d436c86d50e2e25e42e290ef228e213a989c6210c8a25ec9899520aa5311aca92866312f5549e1b0836502225462a92c45927691b6e05d86daaa47547c49455218486093c8e188f2aa3f0ce44be551d85e222e2a8dc323125154665c888f2aa2f545c19f897caa2f099429c80232a2a097c91e890d064224a2a8ac36106ca2e42703c47528fd37f66fe8e06aa2705940a455119ffa09dc7ad550f8aae171224ac6fd092a3adaa86c6cd0d921bf2a85d50b08da119c508550b976211ac505550987c61002a83c6470d35541633782caaa072a0419d8b60aa03093c18347b18e1e15d423387b09dbf409483784391dbd53fe773842320cd53f6233857b0f612b7e25584c5097a2b7aa7dc48b0d7534be1eb83cf1a5d53e626184bd16dd53de2ef919ca9eb068c07d42d585ce0b5458954f38b1e164437e412b88d60444171812aa9e312fc5b054ef85de2bf29bcc45d26f153b614d8306a9d71ba430f54e98e2a1a729bcc9f908d62db2326c5230c99423608a905f211a145299ad39301d2431a96ec27d085e437295cc6110825411637b86ed0d393d0e2a790451e86150c7a0508f8c7a190c29f508ba11e422a846c6eb08a53b3e1a980b7012e061a744c6630cde0c0a73ecfdf082e3fa2214ced508523b3a66dccdb1cfa10847444d779aee39da809c66505993bee33184529de7404c7798efb0532401c2178ec09de710b421c8ef29df73bec217908ca0270a5c14e9012a4a74b7414f51df80720db2878c0b5015e0f0a809d007085a404a126c6090499053601a85470ac633ba066c14d019a03f286ec55525712e9e801807a974702d4a64476f832212bc28243f59fba437486a930a82df05bc5048afd11ca0bdc11a8ba90aee0c1c7fc416f88ea28248018ba724a605bc1678afd0d3641ac94281ed1ea505be11a8ba920062e9c3b781d3141201849bc9335032e1c3c28391df0fc205bc3df90f108ea2e8c91785d107e94de623a8ff48edf07145048afd00c208d45d48b8f05be04443b788e520062e9c38791df20062e9c504925388be2e923b7ca0915fa0b7c0308ba90aee1dba3d7d3790fca1ebc92954e78e3a11cc934539d83364e72003c60904d6001a8cbd19700054e4e3379392a27f0e5c89f9254a9cb1224a3254e386f65312a70c2990526433a676c56319d9537e1ec8fcea9bb166c24783c4a95302642cf82069d6f1854209408f811e1d8a141c6110912104a136c28304da3ada317c2650c5d50eea1d90cea7ff148c2998652a4270b6c9094b9d973a0c8c5d641298e2604a29e0c4331a4d4e9e2998412a6db47f41315359845a43fa06dc5570b2a042c00e80db01ba082418d91530d66194a9a9cbf514e117e638487930f2a205c40285f90d054c460bd831aa43b19a416582cd04a60c1a243c505243a121a954c1e503d21a0a6c6c1ef1b19482e35993c0a2c3075c0ea852b2621447e31086d4a22313a436c47838406024604894008edf49840fa876f0f05438e332869c9ebf11a42834ebd8e1e447c9334dfba9523af263fcdfb1cf518ae3158f5f18fd3fb6a328b909edb0a34183486f9242247c012486d90de21b40124b0d8aee07d2305c60b27ba296a305c2e905ea2832094c129032a2c3206bc0d70c1538268b08f4c9bf740b41ec907a9aef40a41ec90769a57164c1e24d21822206548714d1f879e34aa68ec5370a52172268dce3f182b3fb47ee4b11806a0db429dd20b0149147e1f393ad07d911560d092f90a2a382437586ef0a3e11540ac853b02364be422a81a11c12145437586ef0a3e056429d8181049649e427291a70b8e03ec1828c1503820a4440f909917de3fd458887431a3a30aa60ace0925f211540d091a701f649e427285150a3e1bac37781590a7606041258d1b060a045489793b50dd2305432582a121be08e260ac1a1234e03ec28a927925f2139428f86eb1c12115437781590a7606041258d1f0b8e1ba460a831b052a157268fc3050b8e207c5f78ff51856309468ec4651469346e18285c71e6e305440f8bef194b30b41968bfa982b0c142e38ca50e870ce41918c1488ab38240d085150dd6147c377874308a92c462e39353212a31ca22ad3b508a611540298b1101ce4ffc09b453b88a6037c29d916481bf4ed4229818701be49ca683c54d222133fe2a38f6c99ef0f647ac4cdb882a10b47404ccf85e64d62661ca7105e23102652c81f17dd2c4606381868b8314dc29485c095e314d429385c08fef08cc11c46e783624e9a28fc00b001a003c03c803d0a3e02cc0d085150dd61b9c22a874382f60572373c1a10a2a1bb497c84e51c121b9c85e8d77263208cc295919504111b9e1e28cb70a6608cc209858da18e195228fd27904710fbe1a9871f0bc21bf21afc35102264db417fc6650591069e09b815c811737ec7d78f43041e))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c1f485af1241036e49490a112620d0444587b9245a24b42568cc90e0a13dc352834911960d3406d87f30fe21fa43d988230a0a13fc3618169082e121206dd0a112620d0444587b9245a24b42568d67126a1c1435286570dc2549449b84ff0fc62004361862101b6381c48e47b99cde359c49a90a112621c141a0888b0d4a0d841b284a7105254a436189370c4241cc3f2874f1722381c47587b910d141ce25386a5214224c438288290d8624a41b284ff085a105c8114829894e332485089310e0a13dc352834911960d3441488230fd21fc427f86572a4939be85089311242359c49a8341111639bc916892d06c60fac93689249cdf428435e8e6f08f613aa737c92d06c60d947374d67a14224c435e836106c60d942f79073094e359ca0989252346248457893ef125a39be8e78e6ea34742844989073094e0d2446585d30e0a0d0444586a509be24b449485f723163c2c404880302d21ecc4009210a0e717bc85089310682222c35e922d125a12b41b1907307ce2bc26b3c3491196174c6b38842a1430d0444586bd214243be27290ee87cb0d8c1f250a18d7a24848508af1111d42861a0888b12522484885892d03420fac49283ad27364072735c36106ca2e44475811110d11a961b183650d4a4f6a664c34911960d841b185cd0bb20ff449243eb86c20d8c8ec434987d60d248d1893a86930d248f58e6b125a0fcc26e8cc89cd739ac1f5888b214224c425781911b8e24941a491e3199247ae11a8934999339ac29385351991478e2d185bd126a17448c550a19b8e24941a491dd12423d9c49683ad0e3224a480e907d88e249a280ec92106c6478c48e4f6789b20fca655ccab08ad0fae1a4823507d624ec49a8dc7124a149c29a85c306c60d947b391cf125a548c49085ab06c64fba7b3c93b1cdf0cb448143eb86920d8c7b2892d1b8e249411a89351cde0fac49085ad27dd39be293853506c6171427483e69cd70d8c1f490f712410fae1b184e907d5363615d81da9acf066c8c549458b8a43da43ac875239e219a482c36306ca24148e789449a5336347b34cd186c20d9408888f3972223da447c36321ed1f5e3eb89870e1e26323ebc7090e1626123ded09b04651d065c8888287e70d8c1b28cd087bf1744a2843dd9136359c4474349869217843a043499b8e2494421836306ca23cc49083491206473c49683ad01420d8c7344349869224c46e3892511e60f7435a893a87bb0f741a48931108623cc4908741233e222c04f84cf1ce90f761a489311086371c49288f312421ad449d83dd065e222a1eec4a71b8e2494885892d075a475c3eb87bd21410d264218dc7124a23cc49085390a4e0d841b18365033641f425383df125a473c48183dd07e624ec38286a50a0a1f8c400834907e234a449b89290c9618a436183cd203934a63a0871b11e60fcc6944dfd88ea22ce33193b4869341f425388431b8e24940cd83f312761c1428287e106ca0d8c1ef892d239e240c27d88b3069134a629385350b921802459c6e1126e195c83e84a71086066c1f9893b0e0a14143f2874f06c20d945c893b511d621a423a87b9923a4bdc45946e186c20d9432e8b9111d50fce1b2836307be24b48e78903214a0cac44543dda0fa129c421819b1b8e2494479892101560d8c1b287b91a520f746fe86e107e61efc3f089290a0210547354dfd9086371c492907d094e066c69491eb0a0934a642188f3014224821efd07d094e210c0cd8dc7124a23cc49080ab075a37f42d183df0f731ee43de87bf0fce34a41f94dfd9b8e24944798921075a210c1b1902f014237f410d8e6ea0fb371c49288f3108624841b1926d125a48b49c8888a91e71d04a1e893106c623cc421907d07c947ae3f3873d243141f60cd83650b4616f449d870520fa1f8c4008341111648b449684ad0d461b0c8139061084224a283ed1eb24de41f2479cdc7124a210c3a0943d1262066c05584a72a4616f449d87050a0a1f9c39e88f3108554a626f892d125218a488b48f391e6030aa91c36307d150f689184e31276486c8d1c3411115448e1b183e68d6b24844218363234e1ad4445892d013e50f23a0c7411165442e26d922c8f8b198c23993b48e83371c49289350ba2210c055836122c61d0449d87032a52442c1d1891c8e8324d44218741125a23cc8914741a2c6210c47989351b8e249405591a31262548c8e087c50e82030ca94c19310d1548e011801b0042004c1d6886f09c60d946d58dbb1b7e106c49451a3a24624b40cd80c30e7a1f9c8d184a91251448e1b183651eca1ab4445849d094e137426c89211262027c891552189be48b2a8fc5a90bed371e2f58dc6a7b7240c3519225a39e24b283ec92d245a222a6e3c36106c602ec2024cb382f605d40b048f3908621a403388b281b736c4a8b8dc711e6036c1b083651966198c7f78456996723cc9ed83870a72149c1b2864b08f241f481b8421211123ce22d846310ed036e91285bd27b60e1ca9087170042004c1a7813b0d5e47e436a91050bc232cca8f88f301b55486a908367204d548648383231241547e1b2907d206e108c77852258e2e48929edd22d06c6547c4bf84b1096625749ed898aaa3f48b41b184bd097e12a44ad93db1305371e6d89517113e0d8c6e384bd097e225c9ed88a29b8f008c0098107204e0d94770842320c1) (ReplayFast.packedGroup 6 0x473c4c088690742261c1f28963144a26344bd84bd26ee1f843df8829114208fc4b783ad238205b496a423f9b8e08fa3ebc8690742261c1f28963144a26344bd84bd26ee1f843e988a110ae0d8c3eb89911eca26048eb892c8faf21a41d0898707ca258c512898d12f612f49bb87e7100a20a43eb951e944b22841b18365144a26048e790a5122e264419380da944b0e844c383e512c60d8442b930d12de25ec25e886901b63ba43f087bf240639b2450c85707ca258c1d0898706c20d8c73f84ed13022284986926d12dd22864508e7f130204c465883a1130e25ec1f28963097a1f5c73e8a249cff0d8c1b291cf22d62282658c8a107ca028c4b148d59cae39fc2108e8c90af215c1d0898707ca258c4bd84bd10d2066c28087e70e7a02848f788d51b8e48644b74c9986c60d942528cb109390f961d083631d7a26343eb8c990fce20141f288d51dee49fa1f2c3a119323af43eb898d10521f9c40285f71d7a26341a485ab13220f9419b88a087cb13a41f24c998742261c4bd8c99130212a475e87d710d213fa496c6dd12dd0f961d0898719323af44c6886900420f94933892d10ad0f961f287e7100a168c75e898d10520e843eb85f699333264a9088a099331b844c8836506c6326277bc5a307d13af675e85bd2a453af64c889298672036a43dc365204610e483343a18a72149c1d089632246138c32589290742258c90d88a112f6008c009887b1d07041c079894b1d9210847734e7d81e621ea4a5c3651db90e86494897b074249e4741894a9933473c19789169297252c4c08f671931252e49483eb12de0d8c1d6901e87430e8449483eb12de215c1b1901f075a260488588a1013e39421d0c92912f60d9c4a5847107412bc60838ee6925325ec29c836306ca39f4494896315e226448d388a11d7a215c04f90f71ce239444038ef3884239ea75ecaf113223d9c4c087191252258c4bd836106c6504c934896f075a407c741c36708e2252a578c92912c626344bd85390a4e0d9435e85a90c962bc483d902b08424192494ce7d0792138c4948341132139f61b183e712f6258c73787191ece469c8d589811142215c258938e9cdf14e4293864b12c626344bd836513222bc426485a92106410421090929cdb08d446a4e6b8f8e4a4270ac0db11f620b26d7c54725a215848a7413590a622cc27c88d30efe1cac6d792fd026a090c91e8912880b0d841b184049b731c2c9714daf913e234c429813111661caa6b3c18b032620e249bc36106ca24da689c19b1d79342e0408da899f30d841b2865d17222192664c2eb05ee2392479c36106ca197447948b3815602a4459487586c60d9443a4c998792149c29a83630b9243da478c36106ca2e44478424d8cba470c126867e929f0d841b281110edd24ee385886906c20d9433f89378cba1dba3a0c36106ca19743a041718bb205c249ad3cf01b524c6a1787e2925b1b7428f49259cfa10b420a9004880b02d420248d3868e0d341a488d2916725b46e388d2908702ac054884287430d8493c83a090d311644598925125a24c4434894708d6252a498c361073e21aa496c459116624b4234846d130d24b622c88b310ee119c43d4929914213944b143a1a2c60e82492c459276a1bac1b0836512433264228491d9e663eac1078e4a920b08d403f49038642006c00983611a1523ae2aa936291971994163488b86922342437c13b062d11f681d847d20420f4c72a480f9d06203c81083d11ca921a61b0839e88fb0f3423e480f87960f5c736447d87b239b2190c3611b720c8219ac24f058e0b1437893108667087c70a432186660c84a2195150a7a203c23e88b51f3607940f083351ec511f645a81ef03e207a47bf847d1e11203ea2188b51b0e37340f181e71af6367c23ec527222a0a644078942866b3bcc4a14333a88636bc45a903903de40bc79e4321a88621a4437888b11be0c84a21886b05d622d2190c86906ca3d741b18f4f11be22d419a8321066611f4482433586923e1c78481e91ec50cce46f8335242a0ccc4a78cf9128d222e6bd886fa886237c0db88b490d3149c00990ac9087233c6e389529053174c2e8896f1b8e2352411d32900e1203e1b28b15207a1f5677b842320fd1f0637886d28edf2e4447f46c386960d34462423f804214d410391f882d312ac90640db847e24c40b480db1276008c00d802100260d8c36e89250d8621bc3b787b9111606448f183e88f731b8401084e90a3d1dbe06d893b0036004c011802102d21b74361886f0dc21cee253851e8dc313741f946dd86c20d8ca0946c3847e24c427b80db12760d24465834d06ca249405686c3125a42941f986a51116129c09781910dba14043f08e6b0e551b7606d893b0d4a05ec1b0836508b21142361c23f124a24c406d893b0692232c25583ad240648343e087bf12061f543f086c3111647e40fc80fe8d87203c36e876e847f05a406d893b0e3208fc83e891c847f036c49d8f67125a05a48ee892106c20d8c1c39413124a24a41d6901c82d30d2411f80db1276008c00d802100260d8c0b4886f090b16f41f44169890a05a2352c36306ca509a242c4850d4a24c235ac45921d51a96421819b0692232c1b18365014247bc689873b03f61efc4819203244912161e480db12760fac35a89248183066c060416987d6249206dc0db0b46)) (q (ReplayFast.packedGroup 6 0x255c08688ef0d5e04cc27c834b0cba04441718897031603cc09881270eaa1d343bf82af04860c6c0bd84570dee10144a980ad025e233a03ec36106ca2e44004809f02da21a403e84e309ce255c08688ef1096359c44b84f906960444171884301ab03cc9f1407d8012027c03e87d7127d01f600d801300fa0354004809f07ca008c2939123120e255c425813300d2041c0ab8d6301e635a206ac0090fae03520abc0230026041c1ee41338d5e1c64273923d034204ec36a8af902c1035600491a7013e225c4ab802300360084009886d020e03cc4a540098266002445180d50a72149c325802300263a0c43e4009801204cc4c5809f21de259a099d51501aa05b431485390a4e192c3c283051ff90026a8a800881df22bc19a88a6801321a40b680d502e212fc14e87e5102e0f9400488e90cba4efc17088ae801321a40b680d502e212fc14e87e5102e1fa438580ef09f60d8c1b291cf00120d2c32e93bf05ba0b841a481330fe61a8c45d41338bb22292004c36506c6473c0b888f500120ce41a440098a72149c325815702da1c2c0b880d510d212fc14e87e31002445c35187e10f7e1f943e787e90fda03bc27d801b06ae14bc1b083650d86077446285d9015a480484b87f307660ec432b86590cb6115c432810f032e1d5c2408133087610f47cc854d007200220b8c15702da21a406a836506c60f9448c91cf130612a414e87e5102e24ec1b0876f05c2230a0abc16d0e1613f407784fb01aa0f94434836106c60d943148919126e473c4c184a9053a1fa40ab951511fe0d2c0b8842108fe405c1f887f282e30d941b183e51232473c04f896701aa14e4293864b02da418443d82b109dd043604f83e506c60d9448391cf12b503be07780d50a72149c32583e502da21a41b18365021a05c48169067083608fc380892d121625b48e7829d12d61f8c40083e90b46445a11fc36106c60d941ff897282e303bc06a816d10d218a44b9898b1b8e1b741f588d910b6344c4c7410d81aa14e4293864b013e0f940b6836306ca241c4b3895d239e18a425f84eb20e903be06a809f02da0d841b1836507fe04344a9921b09ca0f8206ac09f07ca05b41b1836512ae08fc486897d239e1c044ba84f90d460d3406a8969109e03bc4bb40d592fa0d941b183e5121a473c4ba84f9013e255c06a80ef82e20fca06ac42510d205b44be836506c60f9448691cf12ea25dc256829d0fc21f4c8dd86a30906035427c8701047e0d343f885d70baa20cc1ab80ef0c4e188c3ac87cd081503be29c85270c9603ba212c97710d205b44be836506c60f9448691cf12ea12b414e84f90e021f84351823f069a1fc42ec88d10bae175429c85270c960d841f88425209e0d240ce816d0e02027c41983570c4e188c3f7879d06d20dc401794fd117110961b09016869b0d1c1a6888a87e743bc44d417186ca0d8c1f2890d239e25d409886a302da1c0411f88732a4e062c496896902e2234419d834882e30d340b843e1813e2ffc4a9410d86c20d8c1b283ff11e225cc44c810d10e10ac61b08365172223fc43484e5131621f44b18197129e0b8c8d0429d8e1613fa04fc09f11c214e4293836306ca407c82981570846106c82d8ed920aa1944325829d0d9e3d3410d905882af0d8c1b2901f0842414a077c36320b5027e47083e502da14e4011852700260d8c1b280ef013e473c7b3910b0c962464314902d20ce108c578409f944a0fac470816d0a72149c04f864b02ae18a44c8896e82af260c1d68972813f0f9451280ef07d6055c4708539013e139c44783e1100e0eb4158889c87c328941f584e71132238429c888f100e0ac6051896e82af243c1d6890a813f289493d88e110d20d8c40786af0e3e0fac36a8db102ae0eb4426809f08e24bb44a04157804214d44c68207025f0cdc1a440ef91c203bc253892907e62282077c8e107ca05b4434836306ca03bc8e789130e1613fc3f18753056242943528887025e06441f083cf02ae219a1f0c36507ca4294356816d0e1621a427f87e30f760d941b191cf110e006c009925b0146387c10a83e0856305b41f2836506c603bc8e789130e1621a447083c90a72149c3258c9912321a84314897920590936050921881df28941f283eb01de21c41d6887481df28941f5824d01de0ac41d688f085630d841b28b9111e909364bf83ad12d903be0b682e30cba28942f788e107ca21a41b083650e1613fc923901b26824e643f2806101de1e0440b8321049a4dbc33f92a908f21de42a2842508720e1c39382b1203128961e485270a6a0d8c4a24991879e40b24b7c365105122861e488a1099225bc451498d91c247e41f9889d0996149c8bf80db02da14e41b1865125fe473447a82dd130f3f6c722498186c20d945c888e892f71bc436a4929897a12c44bf48e182da036c494897d07ca24344348337113604ec47084a709ce25dc45c82f3242925e626183cd12624eba427c8691b8e1b741f588d1109e25e493385d3229125be253922d2a35258e417819710f924b61b0836306ca0ffa48bc9690dba213a450c8a1099e132c4be48a192ce13344ab4857832a514a11fc16d06c20d9411f48299ca23bcc73847d786c6138c1f343e58646036a1d0cdcb1c1508fe32e951882db05b43eb891682db28941f283a106c60d948e7816d09d639ba0b6c36506c6) (ReplayFast.packedGroup 6 0x230418f832311590d8600c81ad035e004403d922686af00640d681af0022335403f9226869b06cc0d88923067225c418f832312110d2e6948d491a8d0d2638e851286430b7429b85290b8a007c1e190f6831b14dc16e801f078608d429b85291289022e14e808b046a0ac2045c29d0116063449e8849003206b40d880110562241445b806b1ae233948d38d1c831b2124449818d056306b42948537036217148f0418d927a00640088905116e01ac04e8d528117212414e81af0362022c0c6895f0bc208cc0bb939a831b0634388891e831b224c14e82dd12a2174405581ad036242ec0c6408b85ba25440d082b109b6139c4ac896512aa4e6c4af85c10ba20c8423b8703035a06c42d592df011621fc401842d1002445a190c4e703424e6c2e0895f12aa25942f389610c5216ac83d42dd817617ac37342b1835e06c43de86ed08e249aa157cd1d23c10a7646483230672231c46b81b3036245fa121c5e5046508fe2bb801a844b077434d866505f9001630480050c6d006e0ce85d10035062e004871b17a905c62368f4882db089c11c41618d0e1a3437e41578a364b0209ac5630a92078c2c141338dee1bb434a412b8cc215c2086cb1508321ad43ea40f58e26402a06dc4c7105903560f48ea080fb31d419d8c2480c7129424f86ad09e9006e3888d0c802733a40ae400981b6058407a902f0266062c004801b0a5e0d9409588b511be251c38e8943021a004c0f481ef00c61a4417d81db1e023c1c2108f0e80c740bc03e8f288027062c46f88b50026006c040852700c617bc817807d00120354a45853d1f0e08bc1138665283e04d40778f5081ab062c46f80d50026006c040813300c601f4004886906ca1a4417d8d6f01b623b40768d20821b04cc00489430026006c040807d06ca04346d18dc91b661a442108dd6821b0354009801b010205c40d180630bde3e0a06ac1330012006c009836101aa21dc23b808102d903560b080da815b15441b7406381ea018c06a823f2a2a036c095800906c223b4423930d046a250446680ad0bb2071c11287730f221f7c121406381ea2524a8a88f900c6002443c811101b6055c3e2898481ab02f48b194bb00c6043406d80bd00120354121c7c5128d0436009801b017a01fc086423f81ea0d8400d80131a1622d20b0c07d10d247ca031c0612976058400d95150a5e076c1b0823f129222d443588ed046a018c46681c704863e3c0f7902f1e05090ea8a88ed129208d446681c71f0a3e542a380090ce215841bc857c847f0184086416182e221840b0886a83bb1c6c34a418b8662036a0b8c171108e019c45a417180da01a441e416d9b5221aa0b0c06b1069055e03e9336826b51a46d2413390d2240a095c01b00260d8468540d5908e066443487130a0e03543f389410e7a371c3cd88cc824f1b3c2e4407d80fa049c430886505b2036a093c0db0012199403e82cf10c20b9443180ef067221f2086c3611b5101f603e80db05e20c8c45740f59bfa0022077c7152895035605590a8815335c4672409f8e3608f203ec0db05b60bc445580090cca036c17382f1059e229c9fe83391185008e33282ca80431c14281400982da008400482f501dd00261b2836301ea473c054802101aa065c0b6870b00fa21a41b0800911361d040ab882f0fca1d3c3c088170d062e444419261025607a444040098152002404f802312ae13a4a8b402381ea002491e82430d5e0d941b191cf004203540cb816d10d2043401193cb024e23d43cb84a90fd220ba011c53900460d841b28b9104bd049e06a8021126a05b2086c1970e161974088875081eb02a401080d5032e05b43858009013e0f94434836106ca2434483888701ea1b84274890f095220bc3f2874f102e209409380ed1966260422b865d0dd61bc488f867e815305b406a870b00420f94054890d01ea1b7c171898081eb00841f28111130102a61b28363239e05b401080a905ea03d40b6802105ea03544348975095e4852054c36506c6473c0b680d50e160084434834901de03d41a689752a4e234486280a9015a245a07ac16d01aa1c2c010807d10d20d8450a8061299e0c82077c34900420f940b682cf05c60bdc17788ab1f0e03ba06ac0db00fa043442988b30042064c004809f12ba1b844bf83e512261abc668816d11e6234c4bb88690e1a0bd407a88e301aa227c9e588f7026a48e206ac4f901a9043603e8009013e25741f28913228e227c19b80da804301f443b810d001205b41b1802110c215dc2428878804321cc0b6870b10d2008408680090dba1ee442e917b0fca205c67c836106ca1a0c5c888fa80430f94433807d10ee002409980210a6a47e410383490d5e21a40b08e15242a4f2c46e41618012043409984e926260f9425488748267002408686e100fa04cc0ab8975113612bc4bb415782ae12a4260889c82af227c25a897e8267002408686e100fa05b4099815710ee21a4385882f22f6066c41c415780fa05b44348975113636e44bb41338fca205c0b6807d10ee1c2c434802300260d841b28cf9020e2e4409988fb0cfd04ce4398621060a0d9447d8dfa825f00bc411410d813e008c00d8021002621b203ec009013e008c00d8021002601f43eb886c80fb0d841b280090e32043403e8471124104361b083651722002404f83e502da21a429391dd120e))) (q (q (ReplayFast.packedGroup 6 0x18c27648698c8a219e38a86d290cb04fc0c348638de21ba434b484f90c6213c55a486386720cdc56648618d3e439c275485d90ba0ce419b8ae490bb30e41a08aba90b7211474b4859a9660c1a42ad315066e0ce454741278aae049a429c51b080921463659406909f0d04610484d8a8e33ba1a2c0470ac60d12425ccf10d36155c28d4849826e061a423d50b11c9115e1f88456908b09f41408f5a90872fd49509352908330c416d8be8806f154c01b8d02907f1f44237483da3fa097a24cc49906c120ee24d83c6907314b4028804f002e0bf41a89271283e44bc1898260906f086c10c8e86906b05041de809a9067050c417c13f0049209604b83c4871f0e3c82440eb822603aa411c3371759208623491f2901f120c06545858b0a4ce23d7c19700da1eba401c0c91a7a02048978147228120061bf839e8fe715549b940b9817208ca2f1c17d220e42742f184028fe30e5c0f790dc8817181c2054071809207c41c880708fc715148554071823a00ac03847e18192061a3efc30f030d1f5e2a8919a8fab09d496947d388721f6489580ac8f9f1f3c3e98eef08663b2a3e9c41b083a3b523e7ceeb1df11f362ef8401217a4eaa3e2c0bb22051a062bb82f70d011efe9a78c4b0b5e319a3dec187026e42fa3ddc5570f0e4ffc306860f0cae170a3dcc66308ea1a723cdc66f02361dd499a80250906050c0c347858dee15ac89083848eff1dfc3c28123023e3a523c2cd73024235723bfce9b1af51de65a38b4515ea2d34593816916951dce85e8a9a80af015c1c2476f835e1b1436585b722ae0faa3acc71d08e651da3abc1ed2565078601681e110411bd62a886f48eab00b402381e100e11d4e00e82088ea3002c87f46f584ea1bd2156c551055a00123a6ca49149612b4528470b8aaa09f438547418e820bac1728a328e8327cc1738b32820b00f4082473b8072465a385d37323b623aa381c27527711c062ba857915191b862a3803906e11b7e475855523b64dca36ec2f311cd1b0e006801d021503063f3873d01811ad64e484bf13a1182e3058c2b146a0bbc5d046b196c212b45ac46a58d4a12fc2548c788d4b31d42568c6c8d331a6426094628d332b4c2548ad08d0b14cc29285c48cff0d3c38c86af0a69196e255911c8cb313648d543ad9a220eb232bc5ff294d189e2da85bb07d5188e2db85bf0a35179e323863f07d517662ec937916da117c50045d993fa2ddc2328b6888170344211840a8baf33cc13145d585123aca2e5c4df027a057a2e0c7870d29161e26f83bd07cd015e02d8056814f4f2c12783f3014d057e0cf815e8b0b1fb43cc93ce8acf12b45a544878e4642f479a413182620644243453f8dee1bb434b453d8b5a4e7ca2c85f68a73161c28b85848a6b159c9d440098012423a298c0090d6105060048140834f00240d34137801204da297c00927d1149e00493ea8a3700249fb44e78012474a26dc009285112e60049496893f00249704485801245da241c00924e51206004913c88ff00245e6443d801222fa21dc00923111096004917c8833002486f4405801244620b3c00902cd0ffe004910087e7002485343f18012172a012c00900490fae004853e87730ee489043e59d82078c74a43e19bee3c3410b8efc87bb033c304869887674e4c18243b1806a0daa1d6c04519d6079c66c43798cc611d4678436583be38641078f7486c717f42ff836182fe1bf21abc1b3035e404a11fc2f3047d0d3605a9508863f065c7af42dd879e52da122c1e50489091e2a48246856315449e0429d8aaa33fa0c6c549288d03d632f93c48173002411080110171030e26584b8814f1bc4166401f835a06c400f8bbf1c45022e22f92148023022c00888b081170c8c14e8011011622b200fc1ad0362084c10c8f148023004414e81b3035e06c400f85e1046605f4053892f0672262418f8356814f0a7400f81af0362178411980a70562030c0d691e08187066c0d681af28f60b7406182cf0e7a03d43f3834d0b7a24e4382818d0a090d360d681af123e0284190ce13239637fa158c1af03620a7400f85e1046605f411a81b310820ac442c831f064620fa158c2350672210200fc01f05610b7616e81ad035e3fc40d681af26990b760d681af1fe2079c0f68f04855f02ac805401f803e0d820c6c4bf124d01fe2e88e0c803f007c14e82af09be380200fc29d01661b9c37981ad0a5214dc0d88321031a007c48091e10b86045c19488da803f0a7400f82dd0e7601fa0c6c1b303624c1a03fc29d01661b9c2e6807f031a004414e808b069a0d5e1918910869b06748c5418d853a022c0c64321855e0a7203fc1ad036242ea008c29d00fe004405986e70dda46dc157c08b055e22241958900855f0c8c19b8884831b24cc1918914811706cc0d88317063205f437986e6802301fc14e80110481006626b83c680230b740d781b1046a178490d823302ee4884008939b0a6236a4446891b06762532008c019002201ea03fc29d05ba007c29b81af03620f0c045818d06421784119817d02ee0d341b1883b06ae0abc051883706ca4e6c42a883b0a6e007c1e18019035a06c40088531108a01fc342857b041e3ed21b2c3ad25f62142157c1ad036239a41d682af10a10d8e29b801f07860d340d681b106c6028473483ad12560abe8f882ae86c706cc0d883610672) (ReplayFast.packedGroup 6 0x501494e83e921ee025478c8187076e0e7c3d08291232a110c6fd885c811b17bc11a930d0352180437d8a710dee1bcc401854f1e8612ec99380bd07d20232538c235035218042ed81170bba29c487691e10de606c4369c0090da52a6e0f1884c94e3045c8768e25060e086c9938a7129523cc4539cbe7103d29c61f48f1912dd29b61748b3294d700bc1a248a183d22282526c84f02762502524cb3306722d4a1a2c1e9068928962a19370942b39e410c8f5893a344bc04049cda36242d23ffc21f043637fa0d4c235261a1bac37486ef0e2e1c6c40185ef03521ffc3d4c3a3139a1ea23ffc8030ffe4b242918947139b52a4a2e49c99cca084c7d949b7928a250403b81a69317255c724494787d243dc78c887da1da3fec14587a128b91ffe2a78f58835308d498686eb0dd21bbc38b871b100606a41adc35b0ffd1d460de90b10a421d423ffc3a30f530fa487b83b6835308d498686ef0e2e1c6c37586e9100606a44a387a92952087c10a8e208f534b2429091c70a8243b413292cb07d243dc78c821f1c76397c7268e631cce38440dd828b06ba16242b18de51c6200e43e9832b07b91e86987929c835317bc11a930d0dde1c5c38d871f0dd61ba4401854f035116c610a8e1c897752a485d447b8a4214b432543b798320ce462741a9931606a41add4a912f106a62a1835b017a0fa487b808d259643b49648521238e252c10f8e511cd239ec70985890352079c71f81bb051637a443e8e32811b37fc79c8f4d006a0db42c4808d0f3a1e9c3d087a90e721ffc1db80a50b6211ec0a584bb09e23d524c5c21f1ced153e05e821b136e153c9b4904d1b86262c83b49b78436032406389a7836a478473c904d205641dca5490fd0ac222940f681e312de3e5c02881d519720ae4a00498b83de4dc24c4c3c709220fb2401c98910063edc7a5935f2592148429191c7131652a4109936093234134815838b20ed200e6d48387270e4b2401f85210a46471c4c5880312f1263e73182171f61263640f93a0931700fc87683e921ee262c14593d90e85262e1c390b52475262610d821926bd261617b82f11581260e1f9830493030bdc1788c1e838f071c5f2459b8b361aea4bfd4931689251e7a3821d1cc125164a28947154a0cb4561497d842a387a4bcc21f042a388a4bbcfa31c7e085c7fd4223966a2d6c5aa822315ed25d64f8833713a920de41b8f5292e729b451e497191ca28342358bb892df3ca471f821d1ff525b659991f3169925ae599896986462c9a41ec34f061e20f24b3c095004925960f881eb1ed6258e70282171e3525866948d4892bf33ac1078cfc92bb0c1c5f3495b8cde046c165828b2725256610f82151c51255e10f82131f511f7e1a887de92ab27ac4f882e91401254e7b181f11af51f7e08d87df219d254659483231669253e55e821b043e34a46a3494da9160eb48ab81d6929727d45ad8b5f0b0a2cd24a4c11b0cde093c166494786460ce455947438e8632924a2c33706820cac6034941928230841968bf892871c5c369494186720c8c60648238682208a49fd40723fa0a9a49ec331067a0cfc561493b8b6616e41ff890e927331bc4168c2490b730648f98c48908b216c422827f1dcd236646082c8919b23644664937a37e3b2249ac3ed09ae34f2499c46b178524be46082cc925b0254104492b8e121a0a494c42b1df1249e2318bc29247047477248eb869e1bf435bc6b711d524869448cdf2521247e7ee86792059246e28d86948ccf1c5c33386fc88173aec7f98ffd1fba432c8b6840a923353cc2e14917a68629c4526846714d520f60c380e181c220f248ad4f30d75244e2268449073d19362ab864d0b8524462df85b7118114dea0392368a5314dc29485c28ccf14d4333843a921f230437e490d85f6179c34b490b9e663c7c13a8e94921304cc82285e705f9241e2f38694920b11d41d449038cca0bec07749018e2a507a43bd0b1037a002c43b48fb91f6265247fc5e1044200441a9871b0a361bf247dc2db134d23e616d8b2291ef116491748f5a2ae076a479c2bb0df923c621a87ce91df1f3c21c908491db1644475c6b307d523a6902866b07d5239e6ba847891c70dfc2b848af97ba22bc61e48e18bc2088400883530b72214a35ac6b5095212b44e648df801214fa46ed07b0cf241da436c86d1ada04846e748dba12a422a46cd1391a8a04846aa48d78a624f9a469c4891a79234621184391d01233e6f18df5084237aa466d1391a9923267698eda879b378c6f983cd1bcd231e2d78a72918b10e421b9036885710bc218842b2085230e29a8384918319b433483ea917f166c37e48bb8d121a3c37e48b99cc239441c58e76916f16541f548b5a24a1bf2459c4490df922c634586930df922be1718a3c915b0d0452148ab9b6e213a453c1172799229601a884c9147345c07e48a1805e151c9b8489f8b921aa41f5489d98ae5044563489b8e36179c44cc51b0d2d225e05180a11341223e9c68e3e911b3a149fa8e549117100479a8da8911304042414887936e0cb44e140078cf215140034885a9e654342e448838746111c1d44881a16e43da43fc8690de203ba43ec4390c1236ba43dc015280921e62ac913690ef14840ed48758ada3632439c27b11c921c642985c290db048c08e8ef490d7071402291fd058253cc1f54063887e)) (q (ReplayFast.packedGroup 6 0x39da41cc3050542281c13181872736244c430416b819200a42ff85fd003e2a6c2d985b9136a146c0b5895111b60bf41a8893b110a20e48a5816491b74cf465f94e90d2e1b3c36288db02c1254600f84850d9e4a1ca86416b805217fc0648a9b0b6608d42fe801f0b72146c34f8205136a240c3228ea715664cf4701816b0a5a214c98c895082d72b0c209816b22952ace014801f0b7216cc28d847529092a6e54d802901a603242ff85fd1c062acc56983510cca507ca798aef02762bc684f815c95df0d4497486bb267604f48a5815c95a72acc11a802903062a6c99e91051c06034c2ff85fd003e0bf412f8d750aae52e42e48ba30b221dac98c8ad295bf362c9c34ab38052060c2ff801f156608d4014818315364cf488280d30bfa007c56f94b90bce2e8c2c8931924862b4e569816115cb0e3c4a04adf80522a6c99e8e0301a6031c06485ff0bfa2b0c01e808100a62b4c027912f248a04f49b68eb7054229341c7868b02d52b4e0148235220a25464a88cc495870a9c8ca82629537031c064801f00ee01e40d38a9b156a2af61a8824a956b0bf41bc4ab386a2243633294f312192a6e1bc829b1c0d29c65a182df17c529ae6d0900d03de3cb2520c37d261927262a392a50af9269e5958b39064e2dba4c7d4f30bcd262e4fe8b3d05b62c724acc77d19f6083c670495180620114014930d12a232fc68f81c692a34e1c1078cfa929f130425f8a8e896b1a6463b8c6f096a2b5234ccadf0d31251e90a8b35166e49b459d490992122a0425e8a8492131304a0148a5a80e192a317c8b3123a13ac31786d3114a099c2b18efe82d32c0457d8b0316122bbc0b48b06838f2d140e38b8491b70d3c018877d075a34bc4a848c38236061a452c84d114a00ec6fc48b39f4e391c1078f2e8f3733243cd82e505da29023cdc79b11c919ae3358570914319ac471487d9ef23c9c0f18fe49007079c0f68f008f370bdc1798a088ea338246ff46d39f7e3fda355c8b3230113ae7d08e39041e3c9a0afd5031669018e277851e80b7007c36940298052016c38d860102be016c38d860121e6018c11a802928ba501400a890525dd057e2ee85db046a1c8c064805329ee01e41ce8e07003e1bec2f3879b1211016e11a80290e461aac02d830512b60c1a02dc15f0d5606b403186ef046a00a4391898b103e0b2c16381752892016c96590ed007e5114148824f034e0e7446d8ab082bf1aac03186ef046a00a439181f929524a74401815f09d62e8c1f490f728920e1478c835b07520c142388da51f0240440f482228d5721f4182806302363c4c11a80290e461bbc1ad83510ea208140cf86ab128921f611a80290e462f9c3d4406380c625e243dc1ad0ab6179c0de46ef8dd6335a2d8c2cb059a0a2c18340638b6221ec1d4847500c513ae005801521a606fa0afc5210a5632d40df40638dde08d4a5490f707d23c642d8887b07522e0494e8ce9030a00a4391847112b6111421f8305239e057c10393ab001a032c0df929f033e44a403192b121ae21f20afc5230a661aac0df864b09d601040af887d9bf601f603e8ad090f71bbc11a94a921ee0fa45d18b8103f216c40c280290e4606a40d1895b10fa1c6c3e1860110f6230a43ecf19060a523c11145b18dde00a4965803f255a0e74a3f880321da08d4391895b060a207c4ab85b090074b24291852121da4b2c01480c7019208d439194a9253a081c5d183e921ee0d3c04a9319030e0e749cd895b1c0e112c182881f1fea24943d0ccbd18e51bbe85d87a10dde177c0148235280a005497789050f4208d4377802927e2512437b872306b60c143d4c81f12dd1e8637785df0bba176c11a80290e46032406394f7073a49e485d86fb036207e4a54940507d243dc04a8187023624245eb83051fe2088a377d0bb0dde180438f871b0dd608d401494a9174652a40fc94490e460fa487b87a1059e253c11147a1a9160b2c5eb82228ddf42ec01480c90c021c7c38d86ef0dd608d439181f929522e8c1f490f71e32088c7f8830502361d463c1835b8596540416641a999d2032c02b852b0451023601d8a9a805306a430082350bde02341ad8fb70f420e8c40189c91f6e0e8c40180bd00521d4408b87a8805321f40148e1b1cb622846ad4029928e00a42a382131f5d00a601483451f2d251e1098d9490fb3a3c1098fc48f4328541adc08d0352180411a85ef1b5233a4a2486fb017a0e8c3d0880306b6263c43e94b10ea236dc08b884e90fb150c43e8e4d1c2229ac6a8487d8a86085c6c789471ee10d6e6d483a30f4221f43a8811706b521f640180bd10fa269c4ac4a259a9629ac70f49a79ca2354c4508e1290fb02f410b887c928f00a41a2487d9b2242cc7de8f7303d22892401d4a917020fa487b8117076d1e8685d83a31b5252a4a0283e921ee00545a294b1244d02360468235035218042ed87a128ba4b2c37994a9128e21f4167853e8f43478404680c7019206a430085db0df608d42f787a1134e3d623d0c387267d12ee08b8306811b02340d48979019218042ed823527364cfa046c979046a06a430085db011a12ec53894a907d243dc1db854f88ea0e7a25dc387267e25e2108c211043a38a2046c235261a06a430086f314e2176c04690ed09760a2c3d0897889771bec37b86f31006031c064897921da4b2c37d86f32952) (q (ReplayFast.packedGroup 6 0x612335c323066e2a42306c5b90b6617fc28d88990d8a195a1bcc3790cd60384014823507461c8ca45837f0b7216cc2ff85fd003e18341ff843b0dfa185ca0393d70d3918be5bf833916810de61bc80e100520ea41d1866b046a060c0eb948b01a617fc2fe801f0c5e48dc23884450d56218424288548c5f0de440f80e100520e8c1d4866b046a060c0eb948b01a60e1c2ff85fd0bde11c422294f30cae17242ab82a1055203741318861062218ba1bcc66b06f11aaea04869d9e4a2bec1918afc8cd70c140708904838f207c68d808c82d7155c32540e1805217fc2fe801f02d6071c1a8869d1c060384183866b0b6616e449d88c10a5a1a7c13090ce8cd705ac0708307005208d435581c681c31a74701933d038e0d4407080c7019200a42ff85fd0cca507c335869f0d5a0524461466b838e0d4401485ff0cca53cc11a869d267a44140b580e1030617248e385570d2a19ac5d19319121a2ed234ec16b038e0d4401485ff0bfa08d400f869d060e22cc2d985b91276230434f8959073a50ea459c1c702d61a74183823500521aae0c191c717cd1a760e380290bfe17f400f941f0a5e071c01485ff06a21994a7985c90aae381a0a2c14502861aea315c35107e600940c380e50599071e0b58029046a0bf4315933d220a071c40f8fa3042638fa335c0c7019232fc695930d088e11140c3849b0cad071e315816b05fa031c01485ff0bfa007c0e385b30b72149c28d838311b5071e11a9281005218ac99e9105074205ac17e80e1003e060c069866b17464c644868a19038d19ae2ff94b91ae9197e331869c8c5708d4940816b05fa038406380c9005217fc2fe85ef070e197c1ce930d0cd6207c4a8862b0d56346c046910523ca025441e9152811b0e8445984eb0ac602346fc82131e211aae65f8d010d5a1aaa315c0d3246e18aca5491e5107a346c7928ba1066e2a5a315c0d3246e24744a288d91a3618aa335c16b1569197e0b582fd018e032401485ff0bfa08d493c865f103e19aca54910523ca025441e8bd122a648dc7928ff51a3625c2335c02901c205ac17e865f103e25447dc88b30cd616e42ff85fd003e20044dac3ff240a10ea335c0d3246e247433b893d11c9197e0b582fd0052007c678869b1096197c2d9878682d7038406380c9005217f400f816b0b6616e4335835111821a7c32b86c50d5a26d499e8e030292061c23f82a9056a0a9a4dac16b0cd60d4401485b30b72007c46086570d8a17f411a85ff1276038406380c900f225641ce8571277652d24acc8e30e4648ba4a8c0292536207c1828cc1042633d2335c0290cd64a6c4ac466b846a4a04014816b0b7216cc07080c90bfe17f43068951267a380c88289b5060a281c335927b24963e7a335d4990cd64c041544a07903e0c1493c8a071fe222f2503ce4304263e924dac01f0c8a246c28d889911621a7c3569187029211fc1534951805205ac30685fd046a01dc0ea8801073a19aa306c5b90b6617fc2fe801f10a60ffc21d83050dfa185c30682a082d7038406380c9049605ac06c924a9227244c4a8490da70e358442a4907871e213a46cd4a919e634020b5c029003e17fc0c180e1049605ac48685fd0ef203840b582a7049e25120b5c029046a05ac99e91051c06034c0c180e111b22e8c98c8907103e0c149d0884e920f00a40c1816b01a64cf47018235220a23645d1931901c2092c2fe801f120e0aa414f85e704c616440b0831d071e2932483c02901c2092c0c185fd003e241c2f385911175241e014816b01a64cf47018235220a038412580c7019217f4153826328fe22c418981870886369c42e48d9803e52e469585d7054d05ae01480e10496060c06380c90bfe17f400f807700f205ac48688d90306034c125801f0bfe24342fe89070ef20a9a483c5ff056a0adc127818729e6195c0a086ba82d700a4070824b0bfe17f40b5830511b30aa43bcc557114905ae01480e102d6092e1a7894482d7060c2ff801f08ea05a633194f3120d038607089b50052469c2dc85b302d6031c06485ff0bfa08d400f8779060e281c01e816902c612148a18fef25d6427409b91b123ca236402983a1103e4e840e3cd1b038d05a601e83070d9e1384085824b01ba0d3c9de8f2502d1281e01485fd0bfe03842d985b9003e4c8c0b2817f10731b2441c4779a34e281c99e9105197e47e47b28a9b007a46c4040846108f2014c1c78f910ef12a6e991816502fe1b3c7cf950d054e0adc1824a07803e01dc03c8485034e04dc27086c902023404012809b253620e6474950c81c3038441c816b0192380c578933d060e00a411a8183238e17fc2fe817b02764bac09e82c51a562e8c98c8a9a81c320e406380c9003e01dc03c81a7157a00a400f80c900ee01e40d3883902d60c1c0699237018e17fc2fe881f01c223945038d1b17420ce45de4a07805208d4a5488b3123a19dc7fa839d213e4c3400e8cbe81c3481c792834f01c2491241cc16b018e032400f8839267a380c503803d0102014c027924515360d44572847f08f2056493d4a9b903e0c149d08940940f00a441c933d1c06034c0c1816b01924c8c8ca813d140e34ac5d1931908262e42503c30504c60a7a41cc0c900ee007c03c81a70052034c2fe85ff018e05ac24281370202201c41c8351118525463a882191c25244e3a881e30432) (ReplayFast.packedGroup 6 0x415473a83cf204d107e20f88f12069286e17a8a7c940f2db459c82f513f116361ce858c93a30bcc1788a6092e725cc17882f7187926d659e8b7705ea27f24c7c74115fd187630e936b21d1139e9e384e693030bbc61b497185d20b9c53348af944222ba4b5cb6d16362ce212ac255063125a675a89f892c328d416c8a1a92bf0bc416c8a1e8907007c24149518e361a5a474d41911d125364a8894c92b329c452148f991f2280a4a8d2bd06760c94598494d951e4cbc53e493d8996133c648491d98fa0cec56a49159922305c1938c329227302c2318c16921b0c4415348ef812a082a474cbfb156e0cbc61648e3a10a23bc81887ce915713f492488aa80bf0fc421f805e91b7417c75b48ab839e12fc2608ada8a0b1c144988504909336fc813839720e120ee33194e8904716e438b89b48f0b23a437e477d9a6615aa355c0412941199e0d786f111823aaa2b5c51b12361b1437e453b812e0f02293c611054d124e08394b486c304f41b044678d5e250a025c04b10fd10ee0cf80c700ee01e4424436182fe0d8409d8914877b0c4c97443b78e260c7a1d8c35b0d750eb632b83a1a9e6155c36285c8846b1c8ca8241d59e56401c0f78d9e835300f4a26404b8a4e198407740458bb617742f3853e806301148ab4029806200a42ac81bd22a20104007800d1a0a17f40d682350bfe44146748185009606a42d985bd26464514a208da9272a1c8c33382130d8a1ab43648d2b24f62e8c556895b230e0a8c16783a11562119c0ea43a1923611640eac6991c2e355c74581e9128d06a6025802900623414a248ce922a2003411a91050bfe15640de8041035a06a49918945062e0c741458293049e1644a448899103d03864c08a3305e6293a025c029006234141d1837f03aa038402541d5805200c46828904809700c40149151008234146749323074615640de81ad00962514905837f0c4d038601880291a0a06142ff8559037a454402085fd035a10ec49d940723fa0c14151404b806200a468283a3075206142ff85590b921114a794031806200a407085bd03aa33a4a24804b1b5206a21bcce7703de354a0d4c01f109e25045da819f264649140818888809708d4391802903aa061401880e10b7a012c89981a9033e213c1b1c8db10a9012ea3c804b1491075601480e1006216d411a933f005203842de803101920d8c0ea8ade86c729344278941176a4c8c1a7810313a1075606380c9006200a407085b50b7a17f411a80530e462d3c42a822307c60d343c281d506c64f52125c1a30195088e00f816302ca00f409b41d5a63214b400f84df0d7604ec922809b264600f41f8408da4ca2a12018c02901c216ec2da85ff0bfa08d400f8031030a51241d18723011a230416691fd11c6189a0a2c33915f9023611a802900620e8c39185fd011a15ac471408d846a00a401883a30e460ea4674838701c216ec2da85ff0bfa007c1f58bd123ca11d407083c90bde207c182808c806300a407085b50b7a17fc11a801f0192031c03b807900624a0c8e381d522ae29040a283e70446230a0a2c52d003e52a41258145077a061c89382bf062d092e1f9883b030d088e29681450926009409f9126838f05ec04d83f2806301e403b80c7019200a407085bb0b6a16f400f803106a2230431586570742230a0b4c0350a760ec20a6c93d104624f45498339153900c603c8077018e03241c3802901c216f41e4801f0bde05a40bf834f008a4a6c018824b136e12141f1809b004a040417e83ad0efa05344af4169870e00a407085bb0b6a17fc2fe8235003e17bc1db837904460f8c0e3847502d1088e01485bb0b7a007c242822312890ede00f86f111d10e860bd81450c360b320b4c029003e17f42ff80e10b6a212c17e88e302d1071e18281c686f34794111c8e311d507ee1958a9283af0c8c19b8aa881c300a4070823506f217f42d981d7003e16e4460869f23ca51e41a8950d19d207ec93b944083f700a40709449046a0de42fe85b303ae007c2dc88c10d3e4794a3c83512a1a49ec32b86ad0d8a17fc49d85ef017a0e8c52087231a02012c1d082cb059e07ec3a88c030432083414e8a251c5107ee57b8b2903f6088a1bcc02901c233a41bc818303ae0d4411a83b710aa067c96b80cb00ae02bc6d4910512822ed41278316876f00a4070944919d20de40c181d706a208d41db872321fe36a445543b786f200a40c180e1046a012c89994a9220a244c00a83851b520eda1bcc1d701c20de41d182350e462f9a1bcc23501c200a41d187230752075ca2483790096479423a866f06b50de60708ce9003e24141838855033e05740818101101d012e025947d042634a20ebc90d03ae0de407080290bfe08d400f818519d2183440f9489123a253437886aa923b2ccc5a28d1b295245144b4490d860a00a40eb85b3003e16e428d86ab8052038411a81d70bfa1a7c8f2947906f20614674944912d6489c0ea8db72881075e01480e1046a060c0eb86ab29160de40c28a491b5251e442a9133033e06a2355c0e1030a1aaa459cb6f06722ce2355c029060a007c2ff818305fa1a74355868b01c233a411a81d706f2243423988551166067c96b80571b5124360708ce908e622cc46dd37511b308644b048b3805217fc2fe884f1282067c43081628d5751fc182469d8d12263a1bcc37901c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x423408d90c70826124c90e458d84a650e2207c6cb0d8a243a1f7c72129e50eee1d88305073a014c11c82410442031c064807900220fbc1dd840f07d21634119809922820fcc432458d8442004437b862b02363b3a207c23904820c1c1828c21081e1632610c2210022244408b8b1726fe2054119458d847208840088241060e0c142c682330dee4f343158525266a046c86391810825163689b893f0aae0a9a1ddc3ef076208e41108011048201e406480c7060e0c14029887505720acc2b78187087605049dd8c1707d20fb404b802520be16341dd84ef284250e41f54c17856652d42ab8c11287212ba608c72112310fbe183830515360fbc207c28d27250fbe54d840f076208e41108011048201e406480c7060e0c1402981a718220c1408d866f09ea4e4c1ad83db127e0fba608c2210022045c4b34a9b881e0ec411c83050566302a207c3b104720884008824100f203240638307060a014c2e38117081e259e1199393127f0ad4a0e8967030d103e18283b10472090406380c9060e0884008807900a60ae458a843b27750fbe54d8e7704263ef21d8c3b1060e0c141f783e90dde1f0c207893f049e4c441ad493fa2824782207c0530052455454e9461060e0c14a5a82b3081d0fbe1d88029046e17840299155060e0e742ff893f1002189a1d8c3ef00520c1c182823718220ec41478c0a876300a411b85e11822180438b83b100a645541838305054e093c27a8c1387b61d0a608c39d060a0c1c014946100a645541d885ff005208dc2f0801f1002046c337882309ea195c1d6890d296a2fe41ad88ab15590ec6029802922aa51841838305073a05941d887c3279600a411b85e10c021c5c182837b218e19cc87b87428763014c014915502ca0c1c182839d005208dc2f085ff127e007c400811b218e19bc411865729e60eb424594b50761302e9c9822723c12ffe1eb8c8897f339d47aa820f1f750fbe0148bf90dde1f0c1f7823697f30e7489d817702e6014c014915528c20c1c18285fd005208dc5fc86f105760adc18d8bfba46208ca5fcc5fd0e3e0fbc1d6890d296a08ca308d4d309dd103e1ce880106f6431c9c986110826103c313848907d1103e1f6840f0a3d2fd60bd94cc8cdb17fc2ab893f075a22943368a9097d348c48f64be582821292432c86500492f5601c9198969f50740124b4b8896110c1cf4ab59566171a536d0c7073a2e42471c029162e171a3e7c8a107fd1ef60d782b90f79107e47187cf086e107a4f6c71d21c5261e18382fd0e3a1a56332869485a327b416889f087973f6c4c38b4f079638f2464cab516950f4e5368afe85ab0bac16a43cd879a23241e983d91d8d2ece2ab94f30d8a170a5d0cb6f08be280a506cbd51419236e57e91f31611126624c88da941b28341788ba0961723945858aff0aee2eca585c57b16152f7617582e505a6285a5edcf3919ee37fa5ebc7150d2d2f5617582e5146922fe2cb88be979b13bc1f64bc5a74e0f1a5dfd2b91df510462088efa977b1a3c348866506a238ac24a90c696373894a624a9995320cdc5d24a1fa24a0faa1e8ce5107a2407a137c26f050a3c8a4c7d0291636415a4aacbc3178a4fe45d24741931e1d0450f8b9e8f371e6c4aa8bb997720bd49ee4bb9a9de2d025dac90105f92eb607a9136846301441188ba3a83e23d207ac0f5090215aa5c2c59d0b3222ea144c289252d2e061a8866529e52d562e3871515661a5257acaf529512d3e7ed8e38956b15ec55a8c4096972ad459f4b3b8e2a226236ac7150da9243e1a8890e965339d40a78ee0963b0bc416c8a26885748fc2154b1b879e39da58cc11728611f4e73a90271dc241d43e98fd2962f045ca864b158b8e0d4443a8ab3296923e647c8958960f12342094af9a19e53945c84af79d72333c6614af5a47e42da578c03f28b601ea486c59d121a0822477c13b11dd2bbe37886e90d291f4e0a787d291a70fa446983ec803300641f649f793ee2c6416d8b3692d325a44af8bdb05be28e24b0c961162d15ae38a856a937f26fc90a89ca95db05e40ae4aeb8d1e1a72572c5250b851c063808aed0af62a2a56fd4b907cd2b4ea22866f26752af6070937a956b15e42ba8b409567155c36594f30b892aa66398b570aee31c254ec00f22b92a6e6098c110aee4c123b7d1710edd0e8638d83510cca507c17d83a1044929060c0921d0c4d1dbea30803d00f6139c7b6933a895f16fc3b74131895e04c20d3c01f034d16362c68f348ccf1bac333466b866219aa462c431118923862d988e08f5f11a43d748a78052229a3e9c0390fa5175e30985d6815f02bc06547038e222902359c4390e050956359825484af044c12b46598e32196254bc03b24c5189e00f8626952316e42d9801f07d500c60e2803094e300a411b4a4d8e12495a0b8c71102e129062bc91928eeb19bc3ba458183d21602242c01f090912e600f84b8881f007c2b7858d081e189a4e0c4250ae116c61829461003e00fc5f089830b6124f649e84c915d524a6455893d15c12206129829e8dbb0bdc4e0442b87922202213c427125110a636e842b08511b7681b903d086e3b3200cc01907d10b8636e8bdb05c230da494c42d12512116422927c931326241f44961a1c22582512d33b0c55288617282eb1485287e1788a0a936b30fc61384c9186525ce4b989b491e3) (ReplayFast.packedGroup 6 0x4cf4083868f01ea0bf430e86e71176501c33985210a56074c32982330d5e0822339d319177a42f230ec691245d03d606f8083020e1a4434786890052469432380f50579041e06f808329ce0af434e82fd0cca037c701909f010600a411c80c9018e4cf408386730c3a1b9c480950d04661ab435782b92a26061a373cd9d2339187638a866502362e440c3861d093208bc1664673a46208ac138c6af1201041e06f8083005219b42e3937d1c061a7484f82fd0472032406382cf0ce64c6408d85eb23720d340c384131df6107c22c810704e22552339c0df010600a433685c70d3a08e499e923f0dce018c37f867324611bfe67989448dcf0bf4701909f02ca4bc45c8469d857a037c041802904721b9ca73869c8dcf0bec04180c9018e380c99e91a5022e1b9c153847f237a06a4119813b24611b9e38a91870cc61bf234ec0df010600a411c80c91c064cf48d285c70d3a0a9c01e847f0352009409e815900a648fc28f469d81be020c014866d0b8e0bec9be82390192380c99e828d1586098c3399319217a46e41f1946503b919ce2e38239247e018c35c8cf3045622c4483466d8a662b9231bcc1f0aee3072315d25d16ed0c9e5a98b33064e2c9a2c3d36b030d153e2348a0e877b485460d411387263d5a083c693077a22c206fc0df020e044c2a78305060e0a3c2c38029181608da2c3c10701be044c01482370a9e53b418383050bc2155c2ff94070cda178400f85b50c4e23040e985708227044c1828107060e161c120801f081e0af230fc93507d1103e2ab8595226e229c2074587a3c2161c083811329da0c1c182824100ee031c2ab8239114e08cc58a91dd0b9d161e8f08107022653b41838305048201dc06385570472229c11982bb182e2c5207ad4f301e9153e348839e88332cd48f98b5a820f037c083830708320bf2242c285286d041e08380df0c3e0c149c28a6d090a090411b923f28c2153c1e490f70ce60f6a2a7c237247e2a74a30854f178a12241f68af523c1153e182922f03c61c5c37f8237247e1f0c337876f08b2046c167806107d2161c2a794b502ca0d6c474454f894e13d490a93cb18fa0c9c60744858c3e0c1433784850cae29b40838a9d0bfe037c2fe8eb70d5a439c24a848b0a9e0f443a1461f820e381c1204587937a309c8fd8c2287a323c45ff83d08a9f17fc2fe830528c2007c2dd85b514e22304487876f121a52d41198571148114be240823289af16f412044939f7a08347ab4485820e0902225c03d02b605645d5443b8cc6045c38a852f0df9030e0618ae0883311d491744179eae39dc10e90768763260c0c343a180ee00a491784710cde046c53693930e42061ca578498820f041c15ec7ff142905a674c8f38820f041c03c80770192031c01480df003e069c242843b01b200940b48239045607f42a78305060e0af44718b170b0e139489b8721116905a603c8077003e03240638107034e03640128485026e10ec06f809b07c60e7c84f8475060a0af4471410780f201dc06480c701be041c2a7801f060a0c1c49f8169293d0da6a3282a686af00a42e3410780f2031c0648113060e05a41828107054e093ca5a89450052045c3fb411388ea044a0eec41f10b9044e1cf80df83ba0ec4089868f01be078e11b91b30481062e0c5824083bb0ec4089839d00a6031c064807903ba0bf408d90c706ae061c82f8141177d0776063802902260ec417d8655003e0dfc2f38b85048608e20b7c0290471044e06f83b1073a3374120816f05fa014c0648079003e077421d81130216069a0eec39d07622bbc099816f05fa240400f80df19ba08e403c80c9018e014c4b382b302da21920b7c39d0762037c66e824107620bec32a839d0266037c66e80c7019201e4801823904660e7409986e715de157402982cf10d205a401282010132025428d83e921ee061c1bf844b07d6187c14681a7021a073c49c416981b2507415340df87620e7400f81dd0052037c17e866502d21a3c2ab8b8101eb08e407a891882d30ec406f82fd03ba01e406480c70052007c1ce805302662bbc11c896705720acc0b687bd08760c64138866b02dd037e1d881dd0052037c32386890d1e191448c40df87620bec0ee8079073a0e1c0998655018e00a400f8239046616545d68053018e032432a8133005208e411983a107922bbc05e801f0ce2150429285bf08320a9c06c802503fa025433180df0896021c15382652562052c0b481e306d23d1410c8e5c86d32c4466d41e383c60da410c8e55082e394a1b4cf3d082e3cea0f1ccdb085a108410c8f5c82d3269c24981691f16411c0f18f4482d30da40b4879d1d0239ac71b449389ae22a410c8f3b09263c8226bc36902d21e8c3fa86372516181c71a4419a83a10621d0c0290cc62d520eec01f07620e7412085fd03ba0e8417e436186c205721d0c71b10021a74a3f41dd8e36199417d83a1283e07742de860f0f0d124e94894a525150eee2ae82a704a645a21d8c3bb07620c141ce80530472090411080c7019201e422a926900221bac24984d707d22a6c11380990c552a6e12083050472031c22a92690dd21bb438c82330566219618c894489af014c18283b10472090406380c900f20eec1ce845524d21bac37687190442004454d862b046607f44a24493a4d21c64375850f060e0c1447184d70b9e)) (q (ReplayFast.packedGroup 6 0xce41918a3080e7114402c948b0b0e075431f86530caa198c16980732706038c2eb829e80b3161c0ea8295219e019440f81d50b0e11440e0948b00ca194c322805926fa02a2329c22722c118d600594728c232304163458d81ea0904059823280cb161c03281d507521184a44864514a20ce451945878d3615722b4ca590b5629721fec3fd217a15a2032c0650b0e18d42c6458783aa161c03288cd0aba1a6c32288790c21153e9a88c2880cb161c1e3845f08d611a422881d504ca0704148804122a2153c10f8d4d1c9638e40328e2c8c775074131406580ca4c7231ac21f1199153e84a8da51fce153c80a45b1824604842d8877e878f0f1c2ae461d8f4619dc41f458789e611422aec3a908c10f1e0ea869b0c8a0f1c537833914790f1e2c383c70b560ea42ae43c78b0e44d434d845103aa0ea41e3858d0382522c14a8339065a05b418c8c00878f1a6c3229507226e0f1c0e088cd0c22048c09082131abd18461098b92878f541c34d8645226e170c30e877f0c221dfc34d86452a0e44dc1e3461d852a1dac19689128c23048c09085b183da35aa2c6c86d1d85161e0ea869b0c8a0ea4631455d98be118c646454fa95618247e545198c76146431a445188a21762297c33913e111460ea869b0c8a14bc5d0833908a227c2297cb7906722cf2279cff91b3607bc79444f18aae1a1432844a3a31a3c9224fc8e5161227ac2c28afc893314e48fa905c83ff07fc07a445188be2ce216ac23304750b4616a82d0889f08aca02440f97ba103c50482d91409103e17882df171d0f4e24f91208153259405443c7841a2e4a1e1c48101e9016632a805900e507561d481d50f360f0a176c3d31992293c1768a0a87870754a4e42d3a18e195422784510ada01620eac40f05a608e45cd83c303aa25b21e1c40f0786103c24c81b7078d126611c8b9b05a63ca2213c66319e1103e1698ff5081e0b4e11c84271736126416987408933254c0f581ed1b990b4e1698499124e284224cc45b0a9d0b4e16982eb05ca411489a8a1712020cfc51044978b5617d2213c427208a44d40a28b0f12020dda213d045226a109c19f8a0312020b42213d135208a0b9c213833f1685109e48082d4881f103c1cc83951fc9103e6d183931b310f4e1e98b50878f2ec4505845f175d0f0e4f98b4d08be2d221dec0b327550eee38d82408743211c585900686d35074130431ba4824c8211cc69b08c21e6c7fa416f9f8e3d4a099c6d31fb904b605380fb807e43b407d830506d205bc07a80a721da0a2c01f81bb035a0e1c09980c900ee04b4a4892690dd226dc18d8318825b029c01f8133019206ec03b81a7018e03ec18280f5259214949628d05035a04b411c86d906a613b40a088c28473032406380f506a608e49618c128473046c2c38a6c825b029c01f8133019206ec03b81a7018e00a407d830501ea0d4c876828b2592148c68281ad07d20fb411c8c9b025a13741dd914104660ae476793df078d08e61f683bd047213ba099c16f15e2029a07dc16f014e43b414581bb258a0bec07d813329ea020a099d00315e103ee68290ed007e2bbc43491852592148c0d680fb288a014c027807281f72bbc09980f50742031c06480770466069c1de84f50636082407d9141012a128a18dc31b03fa20ba1dec3e907da18448a043a1826652041204369a362256a0b7c3a10192031c1b48305014e51ac07a835321da0a2c9648525258a3414569816f0db2046c536818720be2c1a1ddd1cd076305b49bf416f819205ba1d0c369014e341412086ef0b610da6053946b2592148c68282cf06d211cc07a923f08b211d499e83c321ee216c4c8821f11710da634980a728d603d41a992c90a4634140f1923f019211d499e9445131244ba11cc141106a0ec211bd45306aa30ec64b40fb834e0e1c07d823709e20f6c25a87d2846f03ec5e6416f818e0e820a4c3bd18ad029e053810786a603d60b7823681bf109c21440a781be020c06480c71c064cf407a8305060e029c1478107022e0524041949108c2469441b8029081e3ee2083c0830052173c1dd9392814f03d4183830501be020c01482390192031c701933d020e045c0a480a706d219bc08d922f08a6061c29790bd092e1634209436981060324701933d234a11fc0d481590db1029e06f8083060e045c18280290472031c99e80a7296a0a9c119824f2461029e1838305010600a411c80c7267a4694053414988f21c6432c91a70cde046c37e81870d5e0522083c0f5060a037c0418029047203240638e03020e19bc37383690236114c0c3852f093242f4390849708aa143c279841307c648741ddc16d23c10da606f810700a6020401e86e701ea0c141838083005208e4063844706d214bc85e8383296a0eec119452f8dce19bc04180290472031c99e93191e6a14ac1ad936686d3014c040803d0dce19bc04180290472031c99e94b506b62fea083c0f5060e0c1406f80830192031c99e91a50cde041c01e828d237a2892083c0df010600a407a83050cde031c064811b17220c1c1b4810702da0d6c4a2410781be020c01480c701ea0c1c11c8107060a15748d294b522e614ba1b4c187027a0da2083c08300520c1406480c71c06171c336811b1722061c209848d092e0f9a053c03d051a46f40d48983014e2fa207ac0df010600a411c80c71c06) (ReplayFast.packedGroup 6 0x249ea198927286924a6a8882851e51249e33d867d20f123b6476831c923f247c814492595260bd44eb491397520bd450948d186a20adca79487ba4864f921fec65507f91ad635a88d0894b053c73b429d90f60a747a285451e810d3e1a788ed116105060a084a4921b31642bb8c5a920f05dc28a48fb9892312c6268c19168a08fc62248f98e3246aa478cec91dc60e5c6b248eb82a605546f448e9929e0232468c9cb13a612cc4e744ff92662392060c0c109fd233e3e78784919b0a34a6948cb860e11dc4c3420ba48a082a423cb170d9a1be234ccb7916862dfc2c28a028b43056431a40c38d32211c06143f38b4232820aec17d02ee0572085c6c302160fcc06e82cc872b503c1ca8393073236aa1cad029072a3702256ca0313f612b44fe48b9a0f240b41cb8dc484b309648bf46318dd625ea15cc0ad0aa218c2116c351045a0ae40ac415b88e60c1a0acc15b02b2061a45ac6c90c3253ea1f8c09b07e122b68149063084241e244dc28d0765076632a81d9121d22362fc885690f70a742a98549208d1f3e37987ce904b2234412889a83df07bc43d48879ba622340f78886915349645be4897a10e225a266c8a9099a132c5b048a9951e1324540489b976e3d1244bd033083a411a446cf69148a3cfa443d091207e1084840487b9b1236b420e8db490db2f1c2568bc0896b12a425f8bca811b02345b440c38d32030c25a4865a18e0c12426ccf328ca0c6418b861926d5211e25a84b109962b9a41fd06120ea10848134839832e0f7a0e7c929039d20de5ab8b6929f21b9a417d46519e643a2412c43308363d82089c1131e71200601a8dfe84df09bca0b46f98de21bdc37c87848fef164c41247d3a47e19542ae46db8aba195436d4527a8ca149c2094485890a3d6c1438e968f1719541cf476985e6279a1bbc9d118620bdc1bb475386560d04606459d9b26460c77684211da114c62ce83110ea64db2252c53109491d0e19c8c5c8e0b2d6ca788b568d43233c4688e9d1cb90b86170896a83af075c9f08ab68cbf133454445db9f5a339c7e04045808a1c7c31f85da8c8f225c828463f8cc64d921e3c60d078e2772306c337115918065338a3905d2283a2edca730e850eb644683ad1ab20e4c6a743ad872a0e6472c41e5a28a51020bad06508463b92095ce71084637a2039c65f00e501660f2869e808b04ac02291c500b21c6c09586010bb6177443d853e8257016400f817502560d86083860c82570164095817483cb007c2ed85dd11bd05d6022948b028904ae0958863128504ae38d801f0c7a190c2128600808b011402c88cb0e36199434b8293052a240c0118175049e522c0bd815d12990116083804500b21c6c6ba40458fa6016438d83610dba016438d8029003e0114025863f0fa6191c0f28627025614d4350868f0b4618844b4898b0ed212fc0cd850486c30eb434381e283cb168c310948b03ca1a3c4b4921702c21a1c19c86a117be12fc382818906c21e2a323c7d3291e0164323801f008a1c6c33886dd1fea05843438591075a226c1e4855f0fed1ffea5483e68fef3fe46cd913f1fb91d0e2f794890e851c16382893100410f1e19c89e8813b0f1c540809d13591f4e02c87bd803e0114a40476991f626a2049c093078901663b4847900b1071e0c081c68ed329cc3b447a186f632fa3c3c093030d1dfe19e8a808edf2144362853515211da61c385ef0e8703d41108ff91fba3dec6cd85470b0105160a28b4306622c3a377c88706721bba3a0c57111d51bbe4e183231375051619f814482af0db40ab884c8dcf2ce490a8b688dbb11640f140a98152290c1968a2888bb1e8463d845f08ba296a369c8cb05a11a764928ffe8d27281c2c58a3905ee30da32fc65f05e21b7232fc99905e626721bbc9d1146d0c06150830105510b4620782d106ed078e02c81e30e3a197a347c959163a23e2339caa31c8d175e0d18f7c83c701640f185b1834614367be80f488b73cd45f341e380b2078ca6c8240848b19bca7941e380b2091438c81e300b2090407a85e1048a1c64083801f0b6616e441c850c848b09143cd881f272e2512122c3a92912213a100c1070ef1075638f91b283a3074407a40e3840208ca02cc0e308b60754122869b208a541c322937d226e01648a882930016163486781da80b3075402c845b048a038c34d86452a0e44dc7dc424580b219cc071867108b601640ea869b0c8a16c4122906c8b6307946cf900720123dfc7f0856306360f2489f45878b56280a23ec8c1059511461ef8a82878f028c050899e8667088407a4245a8de0f1c2eb833308a2161c2d88221072e0914a54847c8ce701941e345d78bae11442c383970b61175ea3784510666161c2c081cd0ed21e942d885ad102516c610f8e548b0f087c6aa4245848a204a228c21f1d090796a4381e508a2361a2aec5eb0175116e02c80e319e219941d48ff5281e28620f2c1e703ca3732228c1f103ca3e6a1e3c3c7043e084c7e143c79c4e085474340bb817608ca071c3a900b23fd4a078abc80e726544d882f51351016602c855c80cb089c07a4059884e0754032858700e60164a70881e80b301cc02c806508a207542d8881f272e4d2c179916e80e7161c0ea807329c20f1c032896908b60ea450c40738b0e0754322913500e6199412080f501664fec9e989448153))) (q (q (ReplayFast.packedGroup 6 0x2fc422f819700522fdc38788fd00c201e403b8107018e04dc0c3810f1646289c5f1868f23aa1b9a446c5e12799221e96581e28f9b4c641ca47418c12033c45146e785e20d52201c47106f64fcc48384028da70bd44464193832601a4236870d05ea48cc805469f8af201b46e0465f8e1e46a4526465386f61bb437b847126b918ce2c9950e8b5f46ac23c459d941a2cd44fa82e7160115ce369879a8a5b2f9c1314503aa1a0f9a092c197024a1d3c3f2850300421c3c5be4457998233641078cf4869f09944b343158cc6115a0eec5730c65023632f808c834b020c0f1417d8b2a1f320a4c275262d03561678353003e15642ca91f7238a454468282990516003400792310612534c0be80290bc201f42d786710e360bec48d851b069e23fc329869f0e8214b418a82290b92111c0c380d50a16221c20981dc81ab0f242af852d08b2003c13281a52766129c97881491172035437389bf00d622ac4908dba81ab03546b7859d227e24da0a4c14901aa29222d7c2270b5e471248ec90f060905f612091c522a20034918828b0ab244dc8a9817d02e6536a474c4e902c916be4ad83048a9f153c2d788e8923301bc8a68c9e91af1baca754163955e2ab41ef88d68203067c0b181010206112a48ac01f25b22bbc311886687a717142c983d2896712cc5fc490d866e2b1a479d37d226e20da009c19f002523b6238838480bf017c01248e98b5a310a3c1cbf50f06231e5fa92448ad300a446380290ad1235e46b8aab06462ae246bc32b066e2ff22c1d41508f1120e99885828897120c0ac443d887a112c4b645118e321442464c21d1e51112e464843d08951c063808a7f159615dc56443e191ae4d22108cf310422079c0f683e091af3aa448648d59fda433a11fcc1b18ae316c62c823f18a10ca6194893e91373fec441cdc303e241da41bc01f11d91f3e2ac8ccc8f431e8410f8e588f43087c71c8e5d1c1e001c71747718ab217123a9c93b14d51ca662385ad18b11bbe11788f284ab1dac12a466b92a644da31bc753159a0cb4553462b83be3e2229dc4910a75176e2a8872889eb1bc43748bb283f719ac0fd443d887a47cc27a425584aa0faa27ac8c90c6d10f627a843d126513d62bd857718bd112e8f9862a84233dac4b182111ed510f62bc8c6086a30c8c19c8b30856f25e4a2e425d92fa396a129c0351a89091610c88d4845b041c48c407d80fa04b4482407d848217f42ff810700fa08b43b7812d074508b603e81070bfe1de20e7c1070f0905a609683a880fb04b41d185fd00fa16e42d98717003e0c1448792e50f9d057e0a78d5280fb04b418383a300fa06ec1468141876602a612e872280fb02a40b280a9060a007c0a081bb051a4ac41d1866f06fe01f42dd81690c4d01f61d483a3087e1e841e8807d03de057a0a0c3a30282073c18283b306fe094c31341cf803e0c140a085bb0b6a230405483a3221215bca5a862722a200340b4c37b11ae147a0a0c0a9060a0ea40a08471039e25244ad8d83129905061a882bb296a15642e485910cad02a62538305075211641d182cf02d20504272837f110610fc313921d04a63cdc0e28723045a089c15381b50152176c4d340a98dde02a40338d6f03e624543b892150fd24e7461b4141803e05a42dd83e307520e8c15b8245051a010c0a0424582d2007c1d4824507450ade00f816907520e8c145824588e20c142dd85b511820ecc277856f11ae189a0b4c30506a20b3c0c184f5048a10f415394b5056e093c0b492fb089505a61d48459074610fc913883702d20864350444b8bfe17f432b9125110910f618283510202040c44d843d089509162ff824489eb0ea423884f4828311c41bf8381087e050206acd6f01aa1672122c3510ab209142e44329867a0ca453d473f943a28da32fc8e90cbe2de20e3c0090a36535a0ccc665038d02fe0cc873f017d22ae7bb8d9703d23f520e7c1cf115626d449e891c924f249c49488e4930f24944724141828213ba4a8c51b12a1260e92982a892f7079c7ab44f389e625ec6e081ed1af125ee0f881eb1ead1d4668d875103da263a49dd21f1ba207b46be486d8f120be225acbd329aa1a3434394f2896721b425a8bcf09662f22261c4ab0986322a251c4a3108921061a8893a88a31144420493583ce24d206fc45901bd22d60148b188c7f33245dc44118b2222d2071c71d0c7d02de05b80e2822b045420848b7836222da3bec7150ef9017e005805e91170e1c445493b8e2e24ea435c1b310d50f7613a83dc800b1544002405b8e2a016a025c01f009521b64368bc292d7113c29845fb8bf61ab4915923092cf21146918f2488a30bd45ec43f18ade0e8a0c0c451151505ee0bd818107e125960aa81531bc1176e35082130bb5256609b81628cd70cf43358329154925561988329067e301a475c8eb1651225e7e68fe8910f13940b2444b8896220c0ac41c7838e0b223d0d2b10f4107be412888703de225a05dccb70175254e2ca93d723c914c629886fc929f1114a864943801a441249fca7706562bea49ccccd0fed097611387f681cb097c12e80e522891fde6c58abe83f719ac0fd8b9489b31c6426c94c68f0f1fdc3c38d2a89ff13fc50749358cf21f8a05dcd011a5617ac05d801503b524ce64b91f318811be637586f8925324a413d951092630e7c1d4805322a9) (ReplayFast.packedGroup 6 0x2c422b85a307c60d3403184ef008602149589231239e233421f948b074636a47624043844e010c05984590362051c0fe91cf29a603a402f4147a816058a031c3e3004a4cf491880c9004a4cf4096820b00c606a43748147239e1f7c15491e8896f21e407a80b108ae175c012812d03521126154814c840f2594722814f1d7d02c62ca819f01624a6c25b88ef040e47949d59323030e451c8a186c30892238a25bc4b7033e165492844b788ae02c48d386cd041602cc9e9420b804a04b447340b18162067c2ca85c70cda4df492880b3033e06c427280cb07c6009485e933d1c0611e498c923125e20c5401e88c68163067c0588595023308a406540b192861654259819f002a02c408c820a8967009404044a1a5362144309822b12a5115e22b8557226e1b2c362929b0b2a06c43c24457845603d2229c59d1e32240c4b0444d84ee099a225c5bf07fe1e1221dc58f0bd90fd62d58c8687a718ac7a0437186e23d5c2a38f3886e315242aa902886bf1c64a868512869f00941d1432d91a642da18bc21927150bce867886b17cd096e2dd89c10c4d088e96480448423084444b900e8423084480084211fc508467e6841d1fbd081650d8a8c834f090407a85e1046505ee083847e8297009412040fd807203f48958370828725545ce832d06722e52087c10f16f212dc5ad410f89561ac206cc80310f902dea38857c814b15e459c409b8052043c4f840918aa218e2043c02907a501fe19b8add00fe2ba203cc2bb060901de25d858c804b04b40128d05016e38fc10c8f28804b02dc71f80b712ee06c405b810717de02440a180c9018e01dc03c838712de43b496582a301b20094043809b0f423f9a04dc0b712de43b404892cb054601e40df8541020e032406380bd070e00d41b687a70e7202940a593ba812302dc06480c700ee01e4048809b044625da09fd0bd01e9026e03c81b300ee031c06480b7020e5074012813f01220fa45f7839d02862f9c04d817b1696081408380c9018e00a431d85250c264b2434d869d155219ca04dc1b3030e20cc5f3863b2546185c2294091834e04fc0d981430192031c03b8079020e507401280911066026c102c1fd01e902460d980c70192507401280290422165404882050456113412d950d07ce1a1429641a79a0a06cc0a180b70192031c03b80790446115ca0e8025012e00a40d3831d0421096e336852c84235074014858d17ce18ec12d8525114d04fe05b80c9018e01dc03c813f0446346c05b82111c7e090e10f8ffa844706cc95d8099169d084605b8d0502860e1c7948f7b07ea3faa0d3c6f30b19050e014816d027f02dc0cc897682173e7c4228dfb153103ce25e8f0a81e32f6c0f68d7681d703ac9d28a7681d703c49f640b7821602dc0a1813f00f201dc06380c901e603ac17b83091561042e085807900ee031c06480b701e603ac09f832b13b9066668287f6827f01e403b80c7019202dc00f881f255604fa0a1c0b7021601e403b80c7019203cc075801f103e4aac1958a7d027f04dc461410b816e01e403b80f30192031c19180eb81d6042c5978b2505ea27ba085c01f0f3600a440f824f10660662075c01f0f36207c955810b049e050c01280d920be04fc07541438f36207c1278029028606660b683168217042c17882f71809042e51782f3145103ce1678a73016f0b3c05b87150f7102de07a80f30456066408588a1016d042e03c82cf253e069a05bc07900ee031c064801f0332042c08382cf016e009406c941d053d02de03c80770192007c0cc80f501e608ac08582cf016e179c0d3c4750d35042e00f82d10cca042c0d3814c81e70664079801f01ea041c16780c70052163412185e90a7e4b2c2f387bb0421066603b802902da06648c281db26fa47820ccc02902da066496587f683330b3c014816d01ea074c21d819900f201dc06480c706be041c15b82cf01923414111419980f2007c03b80c9018e0b3c1af8025020e2e9c01490ed23c2171c336883506d20664a5c83e3069e12ca21dc079003e01dc06480c7059e0d7c01280f5005205b4a57814309420c5a079c0f3024a3414014816d056d0496014816d0fed03ce1678be701e5043e59f8b3d10722cda079c01f05a20afc347852f05a225a403c8077174e262c34784bf0052007c064806108be043c5898111024a0cb407680f3164a465453e42bf820e10ea087c10705b60cdc53c83390876043a111c2a10552515415f844b044524de30392c6926701b40ca87110af24cb43734929a26a41145d148078d9e049c06981830b1e201c490c557113e058228ac7cd109d05e638f851502f2007c49085b90b661b242fe87849243248438f915b109d2486014808307291f363e6838e913f164444f4907803a00340fe80b88faf10e43eb487785160acc43b45538aa600b413f81eb037119362ab8f51279a22ec32648ff8cca2f5a06ac00d01aa4412409d14d075d1f8606387e084a70db4409825282cf1bf40b08bbb02cd1f065f387232875180630087c112e226023e0c8e505ea2e92375c6eb0f8123f61839381060905fe0bf8aec9173020c02248ab8f36228e230941a8b3301a44d6452b8d5e1b5a101c209040614ac2cc835308091b4643186d08df71bdc37d8e911566519a34ac69505f91de636787788ca700fc9ab44038ca6100a087c19f144e)) (q (ReplayFast.packedGroup 6 0x4f0c083858d10ea238c2028358830b0904043c0d5016e156414581ad005211f422b832b010d02de06a8061016e0614014807d0b7a021c1a089c716a506168a8800b01aa01842ac828b053206b412088a7031206142c680f510ea175c0b683a30caa15bc17d843f04a60fac2db83ee84a714cc33688d7089507762ed80ac831315640d6828b01aa0954a20812b81aa018405bd39504264e2a043d3a31341017e14b8ee3025a0a5c6b2805f010e03542ac8299052e3b9c14580b71bbe3774304830b197619c477382651bc60e5c09594ab1bde10b43508ded109a104445888a700fa115a05bc299052e3b9c2a2805f010e03542ac812d05f619c40ee818922a2002c07a82210db623c415d807d048217bc2c083bd079a0f3c12991ff016d0f362af856103b60e1475143bd84263ab215dc1070052229c2c681db10ea2e34281937c83bb021c2ac805f025a0bec14b81ad22a2035407a81dd11e21f4c0068cbf275a0f8c67993b3288107760838593025a01f401488a710e20fc42c64189852e021c06a82131d5d058e1c880491231021e14b8086825715141de405f852e017c043c12b1dc9017e0ee855901aa041c1e6807d0052229c2c680f5060a017c15d85d7162e304202fc3cd00fa0a5c0ee801307520e8c2ac88a7051600a406a812b053206b42c680f50a1a0c140e985d70312017c1f385930b860fac97285830351017e22c855900be00a40d68685010e058a1e6c1dd052e0f34009829703ba359414b80d50516077447883cd10de11fc1098eb0879b0a5c14581dd0ab203544788299035a0f3425b84ba84ab45fc9be82548977135c42744b780be51021e6c107079a11f425b8029114e238c03c858c896f191c6a2847f9bbe3774185845688fb45fc0c1825488af28ac4dc43cd9dce09941ac86471bc635146ef8df11bde151c30483bd8d8210cc22f43598052229c2e385c511f2164c89083d111f5077614b812b007e4544772412b852e087c6f1821f05320a5c773828b025618246ef412b852e087c1458ddf06b2019414c82971dce1afc10f854b0b4609940d583bd005e115c1cb81dd1bb607a42c0812b044252a41e6445f8c72463c4134457852e087c6f843bd852e04b46b24359842a0a5c75841dd86b2152c2d685a524aa1e743d187ef0fea07721a2c04703d200bc1cb83450b5a4caa1d8d12f28890e860ae87828333010c0cc4353832e197a187c2f724bd05d60ba86a48587065c2d583de8473351c10f8d80846f0fac1ff94f30dad08c6155886c84531384a32420b879215a20fec547284507660ca86e6835319a4a124175897a130a0b6c0250751008625f802082b3430c443405580aa4d620abc02527a502be01280ae828f165411440438052010a095c54302ad04668b38236820b06bc0ec40e987b205d2058c3d90255025600f895880ff1c5c3b74063a50608c202fc02900861dac8bf85c28043065c22f80208087165402f81a30232009402f804300c647749be92690a1e1154376834d0a29018e02f80432935017e021845700fe03a434d80b1226e009494d8063267a380c68280c92462451c04a805f0f3621141d040e9825a01fa058c04300fe115c058812d004a08e2058c55900fe00942ca83bd2536115c058819f24a204b4154810302b2013c04040b180fe115c2ac8095804a4a6c096933d1c060324154805f246101fe2ca83bd00c6010c04a85bf07520e5403f409581621654031804308ae06c489b88a701d2245404a86c90d9a247204ad13708ae18c4082809524ee018c89b84570c62041404c85fb0086245407480b1003a0354958852710c904160218457226e018c48a80e9016248c41d8830481ab03548a840e98086078a058c0b100860bf40f140b180c606c405885bf1222512407a929b0b2a06c4115822708fa0b34183871512021abc918801d25d102c6021859507520e54114807fa7a6213a031c063025a010c22b80630d3633342ac80b100fe0c3c15089268163009499e923080ff010c22b80630d3633342ac929b004a06c4064933d1c0611fc15488aa80c7165411480cb033e010c66683950ab20ea40b692271d89010e2d18459016203d4115804301d2018c03f812d020a33a447e4105a816041203fc0f500c604b42eb406381ea08ac021807f01d2018c113835301622f9c0a3407f81d211e405880f5281603a40318227045611642d194e317ce026c40f91f300fd051e38c91ab129e11c44c68ec481d303a4021871508ae35d2074c063008603d41158353016222c435786c9228220541e8930480c7018c07a8459016203a42d1940b045604168a0912102c5018e07a80630bad03a622b80f506a608ac113804300c61abc0748595036222c4a458559167503a607a804300c633a447e86af044e522c8e293c9103e523a031c02501ea4cf49188e031a0a03240968043044e08ac05983530162115c02f82a900c61f848a980e9020a32a441e410591fe2572074c71906be0b0c41e406388ae341401280f5267a48c409680b106a60324701805f0552089c18785731fe1017e0d8805f0209010e07a83530162115c0d8887900860094096933d0192380c918814d0552017e150830f08fd010e25b887901ea089c0588043244e0232021c04301ea089c11080bd1f2641c481393251b7d010e25b85c710f203d4113822b0166) (q (ReplayFast.packedGroup 6 0xc940c7c195031e278c1a9d1a7067b0ce453443258052539c1f087110bd644841aa87930eda0c9419e80611f390cfe19b89e2867b299c0fb8b0d036a06dc0e28a0f067a1572192c71100520d543c9876d29ce0f842f59121064a316c036893303ee07140da81b70aba239419ec043228225241828672864b1b4c18fc45908da52443a142eb8c7a190c240864503c612943578b98857f237c24a417194c6315c0b88bea849716b42fa40a5814a2e0c5d2824b067a2aea125cba5049630cc8d3833f1871092e5d2824b04e702cc0ab424b805230d43878a3918360c7c3f2876d167215e403682eb036e07da052c24b186e539c008824b186e28e45c18273005230d46198197064a30bc2e88d0f057e029460d42bf947200a461a8c33032e0f7c2d582bf18710c9661985eb005230d451c94c506e64f7c60d87af167109ce0598029186a28e41398c33032e11a460d93df057e30bc61c85d102ae2aec26385ab231509ce22c94f4849719c40148b83186a092c60d85751472306c59c806d0d263fe40968dc0849702cc9ef80251672092c0148c35185e19c451c934b06a630ca136c90b04da09cc2ea408f952a2e5c1928b9e805b4174016808e8afb2d048f98b7687a734142be40d990fa03641e9457d825a0ec67f881df8762077c0f68f94876325ec78240f181e22fba083c107076108de08382368ae7041c9dd435f820e0d7a0b3c10702cd15ae08387e08ad3041c3bc454b820e201a2a4c1071241150e08389288743041c1d04101820e04022a0c1070ddd14de083896a8a6b041c3c34531820e14c2299c1070b4114be08388468a5b041c467407f820e01fa1b4c10706d11456083941c89eb041c27a4513820e22fa287c107162d140e0838ba289c3041c55a44d5820e208a261c1070ad512ee08388a4896f041c57544b5820e14da257c10711e9129608388ba892b041c4294483820e221223fc1070f75015e083805688fb041c2574457820e14d2228c1070cad058608381608897041ca794411820e1252206c1072a191016083936c87e3041c30a43ef820e501a1f2c10725cd0f7608391fc87ab041c37e4187820e061a117c22f1c490f369728104877b041c99942bb886a0aea1d6c1d301e90d761c992dc82eb0654909410f82ea043c5b843598de21ada1a1c22b0cd50cbe320864907d50c36083864c861310b42178ee6854f0a9c01582a2857710cc77342998056471214bc39720ed097608386cf096909563b087f5126d000e08e81510005094e228873f14c106ae2a391c882ff011c01785470ac60e5c241415f819e03da0a4c3e51d3d03f63918b1a819b01448de802522a9024638d91b2810f2714035806d1335017e01489fe8057021c066826500be02440a4817f0532443c815802b029e033c21c8bd501fa0e5c6bb402b8c1200ac0678e8f1cb610e41cb8bd506de057c3ce832f04a50336048817f0c120524096805f04ca1afc066821f075a077472a82bb1cb103360bf8091025a017c13280cd043e1afc3048e5927160772066c17f0d7e021c04886090292017c13280cd043e09740afc39703b9033610f817f010e0a6488780910c12017c0a481ab02be0a5c1328255086e10e43508e57019a393c1ae8589061a1d6c1ee872d06120524032929d2636383a186c561087e393212ac6bf0c1200ac3a08639101a1ddc12a428b83d21f8a0a4c12d053237141868091025a017c13286090a961afc0a4880d0c7210e41454149861a0244096805f0eee052414586bf06561aca186c087025a370a145c21f1a9d077601c843903b903362448cb681230a2c14c8fd9025a021c02f8265019a3f5c7e7830d0a963f4c1ea8090819b0a2c0668fce861b0c347ea40cd819a0a2c14c8fd900be10e40af812d010e3f5c7ea830d188e537c719430d872e365a066c28b05323f6402f8439010e341c01c815f04ca0e1c3eb879d0f4e1e8c3e3874b0fea033406894a3081a436486440cd851604b41d483a3087e3f42048c6bf10be00e421c91df0f461fd40488605042a1e9c3a580cd0fba1e340a9873b09aa161499c830d06850c2e155865485f7087c81542538eee05220afc25302be0b5610f8e5084a7057c043902a82bf0a2c02f817f02be0f2486587a70e961f640438fd700be05fc0af83c921961e9c3a587d90516087c719417f8532021c83d8299043e39ea0afc12d00be0a2c14c826504a60f24252815f24aa1e8c3fa87a70e961e743bb814f1cf638cc21c817e8577033c418425586560522129c18900bd06b64548b528037299452f8a390036298a0c4c14f1ca1061621488c501be10d4844417f8aa2033c304881881ab00fc0299483016f009403d4087810e017c14582991a0a035405b805f010e34140af40b79b2e36ac6e28d9106161f6488d8148810f0a5c2ac8087030a454400580d502fe057405b81890b8e17242c8865710ea069a0c4c2970ab2021c0c29151001603540bf816502ba02dc0c493c32a1a21d416a4189810e0a5c0b286c90ab205fc0d685b30df2195a0c2c297010e02dc14580d5048217f4437816507c623a40ae807d00c2069c4458940816f021c03082970025021e043807d01aa00a405b8559035a4544005828b04aa22d4083858d10ea238c01485590b8a164c095c3d103ad021e09580b70ab206b406a808722a2002c0c28b8d0b8e) (ReplayFast.packedGroup 6 0x130a0a8c01f0a95024e0a88cd301260b4c10c8cc682a3331c68c803509f213dc0a88d3f07b206dc69b8435064a19d20dbcd1902a234fc2a68093063e34c466384fb09f234ec0db8d2505ba34d4217839305fe34b4141848919020dec62a42dd82a234fc69d81b71a4a0c7c21f8d30836f331c68c8035071606da0a8cd3b063e34c468c8cc709f213dc2a382dd05ca34dc21a815109a6349a16ecd190a8e024c66383651a5a0b741c9838b06a634d21b2c3e30b264c0c00e8282863f331c68c8093084610243e487cb0f6e1f6c3d1882b1a7e0d9418f836f079e34b42c9812686df1b8469d431f9a32108c20487c90fb6331c27c84f705ca0c7a1b2c4f909ee0f241da8d2d07c60c7ea1f8d3685b31b3c0b0816a85a7070467142b18726151c1b74093998e024c10f8d3e836f0b4c0db40939a820ac40498d1884e312341de40938aa20e1c66382dd1a5a024c1f1831f1a6d024e01a8d3b012634d4216827081270e1c01a94571a62154416e8d2d0b2634ec1b28cd305b210cc69b8489153e10fc1df809322061a121b2c387006a515c69884391a760b6601a82d906a710fc692433d87e24594220848b07a90ac668c82b1198e35042a882ff08420b7419e8d31087e34ec1c58d24867b0ac46a08cc71a3234d42a8842d05fd0ac61588d2c84e313dc13843258f460544a5f42b19a82331c68c85931a760d4c35e82b11a6e0f8c36486cd003e0c94210833d1a621a1424483f10bbe0efa192c0350b260b6469283250f4608644138ce3195a156471581ce86a7164c18f8d3707c617242ac821919c50cf621c842119a62a7c698432589ee1f2c3e884071a6210fc69a8677072611ba18fc6c1056313e427b82b107ae10cc26842ff879e0ed43da8d4285d7154405690f90f3e14743fc42e5998e34dc1eb8d1885b30e2c05682d3a1aa0dd2138c3930c3a02b20dbc54d193906d62f082210022198c38d8e0707aa46cca68889e82f70b4417f879a81df43d47c240e183ea009499e8e03003e067c16780e101de34140da87510b2642740bd9322836b00a422985c681df06d407080ef03ea00940cf82cf036e511406a8107009e178c011904a836f077c0dac0e103ea00941678051288a03c44bf841703da329c7ac8dff298251d2070c0ef059e2f9c0fa8025036a03840148af70af20144a2281b70086124a107c221049507de7de820f1ead06de1f684e508f2118483541b5836a07d4167802501de19944e6803d036e07dc0b2424b883e006a0fbc2cf004a19944e6803d0b960f8c24388d4836f009433289cd007e0ec20dac1f5059e00940778665139a00f42e583e9036a2f9c16780250cca273401f803d1c06031c0cf8bf5232a0bfc69c869b03ee53048f041b5804a19944e6803f007a002c701819f120646540da94af0552149c44082d30b3605820dacbf5004503be0fa81b7036a009450c85791cee207c207801f01ea03bc11fc21f20ed03be0128029059e010c68287d301de4df48ac931906ca4e1a077c62301dd06de0da81f5004a28642bc881f081e00a416781b720ee010c68285c723f2171c3428645060107de0cf88d5172204f41de41f5833e14320dbc1b50b5a25820dac029147e00a417882d91445063ea16872e82e319e4657824682331bcca6e8400822b088400d40a58b7216cc261401b814a006c4fc811516d20ce45b78331066e0c8c5828a8516561abc8fc804310d216145b64115814a006c19c833716de469c542410988e20ea200dc01b0212009448240db833e0094286401b814a1a4c014810901b6055c08a81190f2a201401281710aee063c22c81e3060a45d400d846b149a320a0c7c0a50052042406d81570d26045408c81710aee17e20b8c0a50d2604240ab8c8f004a47cc22c83a882af00942d840db805202941928029171602cc0528a6505e204240128011191a47cc22c93450cc6036c0b88c9481b700a406d815715c505c617592d8821300a4052818f021229946468c5905e22082084c0a5031e045408482cf05ca257c2c582f1141e0cf433293fd064628b208ac19d032a298a084c18f014a514c3ca88050212298c523882d249a129c2d185ad07da294a084c029014a514c3ca8805031e00440b88b8718ae042411f8c5123e6174422c92df0cc6317441d92d9025a0baa084cc5728a61e5c3f485eb067231740da8c47223a196c8f984a7098a315422c924f158e04f408a91af0212198c38a8410836b17ac3d99121036a45048a3890c836b17ac89083ab07723154014858d0fa606d444e92d7019a23a20dacc57242a1a9c9278271181105c605294530f2a20143cb87e90f26205c3b6818f00da15e449983b70e0607dc0e28b89190606d40db855d01662f0c0218171192207d40968ff082e315741c190bd2282167c4a486af02e2016c64741f58af216ac6ea418f814a03d40c782f106a5063e0fa8469031e1c4401494530f2a20141258c510ba212548ee94e718ba0f842d585f28497514c3ca88050e0615e418f824b18d50c7e2bc94530f2a201438184c70f26205c38891dd07ea539c4058c850dca0c7c34144c7948e1c0c52f44958ba21ca42fb446980520c9619c8337192a469c57141f5805217ac890832514ca31640ca806d29ce0f8464993890e1a43041aa8bed0f2619bc08d876d03ea07142ae835b22810d4e1a9833e864b))))) (q (q (q (ReplayFast.packedGroup 6 0x67c473802503b2444c0f9c3a3165a111420641d984e6239a0eac24103a3007c36485b90b661be4228410b870e07448d386cf09c61b3436493a12912074c22b843f2632142c222835f0896177c1fd85c51e2e156408541d183a2074e9078ff483a3530c367866317ad021e4e280870b3227d20e4c9971afd0296052879a81cf039c9d841c58bfe07520d0c4f3093d065615482a70a2a0ad413141758e0a05cea7c8b7909922da2039c3cb00e5049e5da8306822305b400f83a91a0a04e489d871f0bfa0684096839f0222014c8b8878b0ade150c42082010891044607a8139227605cc2fe871f02da0ea4a308177046648c45e8812d003e165442581a1285634141cf893102ea06543138127022106562908983029905d633f8a90829321044708304827305b4120413786a24c7a088c2a9048208943cd8ebb1fea3fe479482891ff904266f48ec907b23b92081c10309ea170c36583d4820716f423f40f384ca11fa06cc04328c2332a067c60904ea51b205dc7f700860af2039c2070111012e167807300b2025402580a591fe0b4204ac073059e01645eb86610d36116429f886311fe025438a91a701ea114c12082d112d203844348b1f13163a9c2d18043017603cc2c683fd0ba227da04ac0950b7e16dc0398059059e007c59d409589d201cc02c8715059e1b42039c2cf103e01cc3cd84e9003e4ecc06780a5026e49dc7f7816523a20b2411d82950482189c8884073812a0904081879b003e207c38b80d900e61b242d985b9121d01ce08182cf103e025478c80730d2602848678229027620a2081c79b012a007c40f82cf019e03d412087170bc20f5435481030db204ec32482c703a608da081c0cf0bc221047f7823a81b317f425c40cfa41204e431840958f36207c16780cf03fe036404a850f05820a8c90b82a0812b067c31880a502ca040c04a40d98052033c08b80430b19033e0678065056d033e40f82cf17cd02fe337881e814b002c00a81d109cd024e38b86ad1d4e43ec09c83d48113029455b8089158a278404980290326268a049c0a501122b1456b8ab713c20bd40498aa10cde046c3388a81126607141ad81d6812702244f080a50cba2b1423682e301262b5c2ba892b103a1e6442b8ab681270294049870d156d024e05280291346206c2bd8a80811302940448ad5156e16144f04089832a029455b89930e1a278417a83550f261d3c0ec8089270a2a840ba846515a102260848403070206544d18acf01562adc05289e105ea1c340ec80bf08e2264c1aa87930f021d3c3c88347070e224444a8a81025a01ec06a8931004e07cc5508655022249848e18175039203640a48093019e11941b58089235907ce54080a50e1a0d543c9876d17ce071410c81f283b306544f089a300ce2a020cac0a500522b5c38489e1032a2b5499c87ed0f320764540419593c200a456b80a50ce211c4a488adb032a2ada0dac02503c5029655b81b513c202948f982f1150106d6a2f80a595b22b5414780291346029456282b3159e278403480ab08e606d456d8ab713c21c1c80582cf04c10ace23980a5158a1c74449913b02ee53248798593109604b41ca41d5889617220dac473014a2b144f08ad108c6224c0da85df0bba1f320dac0750b6616e43be40a581ea11dc44985e103aa02940ea818303690a3e56c8ad529ce0902130c2db13da2a820cac19515b20bd4a298793102e2b4431484650d022a020ecc1d9156d080e5f390e4802317942f48221002214fc46f8557111906ce20e9292809b0134027853282bb356c10d8d4681cb0a3c183828f0c26190c34487150366039415980f502ba02cca0f82330d5e503410140e584be039400e8536847b279c4ee82e913ad076e01890fe8277184c0ed85230c92156c09d8261003a08248f0413b827647e40ed864900b2184c47e824101ea089c0228be7153a097a0edc0590c264bfc328829303b6093c3d441db80b2184c1208717047a06cc21286c707aa4bfc0ed82bb04c61c5c363866f07a90aee007801700f601120edc2c10ada076c00b8404847b14ac868816484770eb416541ff8d9e1b2c362855702720f5422893c302ca07fc30990d102ba451c11e41ff8d8a1b2c09c83d50aae11441a1823a8273155c09c81ff199a08ee367816503821fda0ffc557003e16dc37c418b8b1a061407a4139803e155c2d986f880b3190c02c86c5003e04e42d9851b08a104e602c801f0d8a190c3228715027212940b3883a8273016400f86cf0c7a190c322815d09b608ec0cf93c324ee04e409e851e82f7007c212415d844200442404139801a04e202cc63d0c86191438a801f02ba1abc8fc817b0d221a1c0b380590902113c11d86c3033e0e820bdc15d247a19148fc86af02f642e4361844f120105ee0ae863d02761abc00f8643264605ec2528481084a08f20bdc15d23f2007c32194e903fe146a0aec15d0c8618f400f818a82bb0b9415d86450c7a0b345fa815d033e0da40f1928502f625ba172c7150c8a190c31e82cd02ca1b1c00f83c302cd0b360e08663003e190c32286c30406478215dc6910d121c5487d801f0c7a190c32282fd2706046c3ba90c7090251941ea92e50599024e049872a830b150418240df81be10a40c282bb1de10b7622c869b08c10b4e4318502836f1c6c344844b0d22155c00f863d084a) (ReplayFast.packedGroup 6 0x3643dc82a900421e6c4228b03134a2bf438682ae820726bc59c8b6916c61c348fd40d987a605441ce8153002234142ff85fd0bde0e1c096805101b20b4c14e935b0d26040c6018439021d054e0cc824082a30664041414b84d60a04749410fa0f23ff47ad904f0ac205ea081ce9703da3b8a044cee71fb209a41364031809a452a008c011006202242ab91a5010600a49e6815302f9022636788f9010500c60088031004a11dc04484d702cd02262e7816b0e3e17f41f74011825a022401880f50296020c02180c7002208ca044c0890052007c018855701060e740a8826107a61a1c0b385570c42168c2e492a70b2652f41e8810e811300a400f80310aae16f42da80830bfe17f41ce83ef04b6189c28d847a806308bc08181550d961b140ca808902c200c20bec66d0b8e4df456f417b83da4ad40c64155820608bc2ab81550b26170c0148089010505561f3817c82070144040800d1996009c11781d5035e1b3c2a5847f079209940a985ef005217fc2da808300fa15a42f383870ce2157c0818f5703aa01440408027001a332c36781af0a960f2423f8265045e054c2f78029010601f42ff85690b6a0e1c33885e70abe040c4e48f388207124c08192b282a71b3c33684f505b1040e0f689c909d50226012946119960334965807d070e05940c281030112081c0bd8bf90926054c0aa81ed1bb105ee96581971805040e117855707ce05ec2c986670205065e0b2809d01121dfc5fc826702a637620c2c02528c201f42ab83c907a2164c65f8633050e17220bdc0cd004a01f4965829f0c260144040802728c2332c0d78557079211f41f385932972170c2af85ef2596124c14f8613070e300c4e486710c9500c636280510d9612bc0ed80310d9e155c04180290df606141794167832e1b2c36781670b5e020a0b3c1970d8a07fc365855725960f4c0b386411272007c2d9817b0a59059e00f8557177619440b384f10652184c2f093d8832f007c348868706c213820bec01f0aae060c2e485490be103161f794b8804300845bb80c5151a469c317402180422a34062c337168100860be8b7b00422d04062819682fb17bc5a0817d032f0ce45bf417d89fa065a062cb41033a1c4c27e82a3036a26c412080c50a0e0c8c3f38b2f0e7a0a248fc828f196e05f45af824d16c9031627e81b5048226c41518b7316821c4c22c81e300c20ac414780c516bd0ac62548b6c836b00a404a857d08b206d445e42a389fa024c0148197812a17642be409381ea09042f0809280430b3c5a091670f2e1fa401489b109fa17645b68a01032e00849338b7f16f61c5c28084bd09522d7c5b985bd21f50a3e2de87170f861b5c2748337151909d64ff8a010aea27ca0e4c1c913662bfa139ca3504e628d413a91a714ae012c147845d23e628d2147c28f234e01640258a570e2a294c51a8ea714aa12a4416428f81120cdc51a4289a47a00a409d8466850f1c5c07a87c5073a0f340224275866e0222139c33914b9098e024927482f305e4a1542618bfa11442b8889e833711c4088410f935a2d6c5b0810f16b2066c351850480f301e4270415d82ba08e6651823884ab3fd42178eba8273151c09c4245811e23e211dc9e705ce2b020e3c643038d00ce11d803b0066394211dc8011e7108de38a862307a908b61f383e9014613ba114c6870d1a08b208ac11501e901ae23a838480d31994273406780ce12b40348b4d0ace2d4a033c06700d61d3201bc255006d0896026808083e70c2c17c41e58d3621ca0eec04100564a3a0ecc67905d502de1f98826810302dc04041d5807e2f8402884b28023004423c41d1a34e2d320cac3ef08f904e61c98ced23fe0ac205fc07d004a00a41ab83e70cda4df4294816d074652e421f80db01ea088428681a30376006c0f78825011a0912051c5bd0482023e36686cf0216029404784e311cd023e05186cd011e1b3c6ba881e8147028c337840c8147042c014808f012a1b3c25385cd0a7e4f0c08b855905da0214305884511ca244c4928709014614f430040a58d9e1a6c05286cd089602fc04740a5811e1b3c0528559017e143c49340a5811e007c09c808f0d9e029209cc8c1103d042e0da80250746023c3678445014b143c052408f83a2090408586cf0d9a023c2db801f0b7e226427484e303a21b24012816d07460dfc1bd852f039e10ec0428221044a006a085c6cf0d9a023c2db801f0b7e226427188a2811f042c09c8195011e191c71f408f832a1b3c0478ff529220b720cac08f03a206d412041398d9e023c34d8ff503a204e48d38460811f1b34367808f234e0764473408f8d9e023c7258e47032a074408586bd1c72077472081d50c0e108475d82410a8a00940428d4d04ca117a0eec19503a2090423884ed0912010c4268d1b03ad07567258e391c820a1c30381dc832b1b3436788e70216065468d948c832b1b3c26c810b0b264b6c65b81e4811f0744342810b0d9a1b3c6ba81d50482010c0ec847909b2142ca468c150b2643c496d83c50a6a536c8a292b1032a211404741d98d9e07443668d7503aa0904342820103e6088400d81d9004a11c4112c5831bf50806012837b074507ce0e88241004a07ca0ecc0430d9211c443d84ed003e1b3436780850c6a4ac408b850f29c60cf43378cbf060201045f241d58d9e1b340e891a703aa)) (q (ReplayFast.packedGroup 6 0x2a2a02fc08b00bd025e8d3809386722df203cc05f16ea02540cf84e92136032c0b28b3f00c203b49aa812880d30e1c03180831b51018e6d4812d01364e8405f809300f201a41f483ed012e02bc2b580c3036202641968315023600f403182a905a1018e6d4812d01364e8405f809300f201a41f483ed012e02bc2b5838f018634f408d848f09ba137c0fc83ab0d1a0584031822b076227dc34780ff14ea0cec57940c3817e025c8f040af892234f48f040979b5202fc03483ed07d20e1c014809b019207540838097092234f4979858c80d302fc6d48387025a026c04980792742032406180af03aa00fc083806912c20f6c29d90f6815f4e1c6d4812d017e4e8405781ed082d02be6d4812d012602fc9c3899100f219c49d08277082e087405740c39b520e1c99e40af815e3942049cda9025a038c6d4812d012502fe6d48011071d02be3018e60813748fc07a40939b520e3c00893a101263c641f483ed15f2207a049d3a100520f6c6bb90f7012615d457c88428127024c0788020812736a40ea8be7131901e61c38479071d01de004807c80e707b4010400980ee01cc004807901260f8c0cd809b09be1ae44a2409b81b608b2049c02900ee01e437886e90de6009400481e30126173c03991ab0b06532c057809b07cd02be03b80790d72036c4a24079804a01e204dd3ad015e067c07a92b1041d024e03b8009004a00a40f180930aae08a2049c0250012218c03cc0770086036c674831d128901de03b801f0e2a01cc2db85bf001200a43118b3b057e13d4a6b80f480ef01dc05f807280ef002401281e30012042c47c8459281601cc2db85bf0b46007c03b8e9129c601e4049834f06fe0fac1ff809b0352021420f8600813700a412988af07be210a03cc07900ee007c004810b11f201cc2db85bf00862f9c049834f06fe4b9410883eb003609640d482210f81024e012858280f3002408588f9004a160c004810b00ee3a44021834f0422006c11092af0052163203bc0730b6e16fc00f8043005213d436581550ca244c40fd407380e600a401283a9074611142704073801200940f180090052171c08580730e2a18c434b40738052171c004810b11f2080422c85a300e6026c4a58059066e01dc2ac92b702ca502c0c08f1c80ef00a42e380090216010c5fc40738052171c004807708b2042c47c8685004a010c039875301ea088400d81ef0126039c221804c80e700a42d18559256e17140b28593281601cc57b897307be0dda039c16500e501de8e280290b8e002408588f90d0a009402181a1094621148fc80848013036c03c8025008600a403b85bf0b6e002436683a319d20f348a2858d022e07ea004c07900ee16dc2df91dd003e0094004804300523a440b683a3018608dc09383050b0606a41bf83ea81874b942c64077804a0ea403c80e50086002406d815102ae240c14c807700f2010c00480db01ca05440ab8117120605cc47c94e308b200a45c6802505320b3c9588635051a32fc9c990ff0442006c2c183d1093a07bc5ad80c3128d05ce03c80e50086002406d815102ae240c08b80290d9a062a0abc8cb060e1b5443d81fa82a301e436488f90d5a036c14c804301862fe2072c07900860bf408b802500520e8c32a858c80ef00a442c8076817f0094a27407981b601e419980bf001200941d483a3087e092a03cc07902ae13ba03cc0430dfd00260a886c50d9e1b2c0128043005201e41d3845700121bec252818a8013007c2db8009065e0c1a03cc151003e1b1436585570d22039403c85b702aa0c1a03cc02900f1039634881510d9e1b143658025008600a407286fb03150396348801f01ca1b1436585570b6e05541819449125d055608b81ce82a3155c014801f02a24df433684b70c950546014830c829718c404786ea827b00a448b411588b2188433d81e481d703ac1cf408984da022413f814a81d700441d14093894e23e40618cf303ae12f4556405981d605448d3805916d212ac5b38115012501660758151234e129c25e84b116e21ab409e90a50126067c07a80b3030e055402c86d482ab1764221811b02a90546075817302ea129c0a84175879205d407584a702f205ec0be84c9022905f601481ad08e24be20bcc4a701d6067c0bc8349004105ee075819f094e0d220bcc0290ce205e4264801b16d627e459c86930ba616a48c8417980522dbc5be8a031686119436940eb879203ac2668a85099e2dba075c0eb09960cdc59c40eb82f2129c5448a8509622a1c0bd93b702fa02144ea80eb150a4f4453f417d8c8a13620bdc17915121c64253817b2a3a29fa0bdc17915122a142588a8713aa19644cf8021032629f20bcc3c91211059e088817882ab207c1828ff482a741bc1428f5282a3467c120400390221d24001413b8e2a071a087c6e906b104060f4817e81b307b41ae40b983fe04ea04ac0290129029e01580a680f71a6c493404d82024c8a008c0d9019a0f4c0a8815301b2013406680111a0a17f407a803d004a2a7405c859528c208241ce87c50bfe04b43dc807a820705d441f88b280f7009401e807b009e03340968021021e040a026c025007a01ec026919f22bd043e3cd881f049e0b12081c03d00f6013454e812d00c2116484f8103272e084415084410a6103660a88025002234140a98061025a17fc1ce80f50f8a) (q (ReplayFast.packedGroup 6 0x1ee03381170112034c213816b00f504163f9930b072639cc6f4842301d710fc73840898bfe16d42de85bb003e03ac09380890ade04140878142811317fc2fe808907ba2284313408981d6019c022839d022216d42dd8029003e049c08485ff0bfa16f425a81bd0c220dfc0e783eb0c3224c416b8089021a13fc7fa412781d617fc2fe85bb0052019c0938045073a4b2409483dd07de24c41524129805216ec2da812700ce011400f80eb073a212c96485bd02d624c4154412781d617fc2fe85b50b76007c033856f020a19541f5886b0c1e0a8495b82a6822f00a4089c0670349042e98487568213019c1b0847f12a103fe82690a31b8503de21c84211db903ce45e843c806f0f6c018810907924cf4a6e8d770052017c1b38063014615d4715843f02c231fc28c80370b524192078c1131ea503b62a6854720ed036e39183b081a325fc42d40c3852e370a05cc0c310cd02be1388412814b00a404f85c6814715d42bc8020813f02942884099a60207d498082410132011432a94c1219e1aac3fb409d81720a543274099837603d41208099051a050403380908133019c0254087815e354a039cd651dc607c475d40719c7e07c46a9406d801a3e8a025c091060d00367de81f11b21002ea4a948f1b0a079c6e0400380063ce4005821b2055002e81480671fba003433e90250022019c7ee800b1f5a012c038875d215e03d4110822700d90036006902900063ce403380731fb901c681480031e72019c7ee81ed06e200cc0dc404b800609dc79c400da052000c79c80671fba07b40058fad06e219c4025800d10c61b1427a860f0aae17bc45b80330abe15fc3fe876501e606e2025c0670dee113c2fe853f09c202642ab83e70d9e4f32006c00b1f5a010c006809f0cc60f52006c00b1f5a165403381b1001a40b42ab813b02c2036a006c00b1f5a089c7c282210ce2019c7ee80432052000c79c827f001a48c40198247295a1d741c390af219a01b2006c0670c421a6c7ee80031e7209fc814800b1f5a089c7c2867106e2241c006804b204e00cc12394ad0ec201a43fa81b3087e408a025c0030066019c7ee80031e7209fc814800b1f5a089c7c28563044207b40a38371048e52b40b8875d070e01a42f790af26fa171c03683e30ee64c62006c0671fba000c79c902903da002c7d68043036208dc025809d1ca1002e001820d1e71000e728821f2056000c90b8ec8800703fc814800d123e40b410f902b1fba03b40788d051b5615647ee800b226e1f3c35e80a3204e10dc0018518801b087c8158d051b5642cc2ac80ff1fba03b400581c11d92021c0c4807102be03dc7e780d103860a4c811800d0406332c417407189ea1d143988071202e042c365845704263eb425088b6821744dc07840ff81fe3942005ce51001603fe03382fa8017394400592cb008a0194078c2131f59002e7ee80f10bfa17fc8a88d052052247c0058dab008a07c4169802081e30b5481540ed84f609e481681c11d91039e03483a3135502be03380e701f602ba073c067025a08e2072c02918ca293c6298c61058631a206fc009048100b61c8802c81b716544259136819700f431a808080ef3b7c03b902d08623b22053c987047a0bbc11d4015802a0034040409780560c1a00ec489050600741e0408d9246370a043cdab023a3b2203fc1eb089901f603381e280ef0c2476f406da0523e140e68daa80cf01f4065806d02ce019a036c07f00ce01dc03691a701a61c7c8da8087060a0ecc337894911a21aec228408780ee007c0368067233e152c3ac407f82b6019a03bc011011a019c8f3817700ee01b406d8299012e01a49ba85fd01ea069c043806d00ce007c03f814909b219fc65b812a811b01dc008829900da019c38f80db003e0234364809700d2115c2fe814901e9025e323834b1d89023603b884f053200441b1408791b22152036c0670e3e01dc2de85bb2436032c096884f072a01a40a683c710ba21542fe806d010e10fc6b7828d08e60eca043c691097501f606d824080cf036c120829900ce032c096922680cf037c03e801100ce01dc22c82cf010e016420c408788b20b3c424896c80cf01f4008808704ca037c14c83c900ce36fc7aa907120ba1d8c3d29255204d019e03b807d00220a640468d790b7616d42de85fd0bfe036c00f86f900ce439c09b408d80fa03942de807d002217f42ff80db0d1604dc10c807721ce019c6a9407d853205bc0438097014e19c413280df053217bc046807d00b236fc7aa90710732126203ec087014e036c03e839516890236043809701be17fc14c801f0b7a16d42dd891b053605940469228812f0b3c0968169117a0e544b6408781be17f42ff829901b601dc04180e701da22f48348dbd00b20724043809702a503b607385fd0bfe1a541f78689036e1702073c0df05321164744845101ca1a44073848502ca23ac53b40e7859e236c3fb826f0622186c8c640e580ee11e206fc0db00ee020c14c80cb244e020c25382cf25ea0c5c9ba40cb80ca032a033c0670d69036e02180cb85321fda061c1fb0d5e053205fc0df003502be10f8dc2812f16f425a4093a1ee0fa4139408b8ab60a4c68a407993ba1da44ea405f84822cfc5b5805f16ea025c03c405f80be01e619b8a8a80bf017c04a809280bf13f402f8059097e13045ae8b7d00f2) (ReplayFast.packedGroup 6 0x4b471f827d018200c2016c0270ce200b201bc38d04c500b67308221001e37fc73b8069005a089c0558e51001e37fc2aa8033000e428c6a9801123c100b673b800f1bfe384c19085650ece04d2013c027001e37fc0038e511cee00b49808de9025a38fc0f6827d006303e4075402d805a39dc0078dff000e0de413a402d81be0072013c00f1bfe009c1bc8016804f004400ec00f0579005e72880691cee39840078dff0aaa00cc0038d530142428c1d78049005a1cdc09782650f4e0f242d68a971cf218b42788e7a801f003c1c3807f2715003e0078007003a223c0188021002e218c01381bf22a242c429085231cf21ef402d858700bd00c60078e3f1cee01c40f381d51c25005e00e8e7b006e003c4478e3f1cee001c728802103b21a6c29f8017087210cc0188de91cea398490b928d067a158473c887f0776082c0d54037801e38fc1328281251a37a2018c43f002d00760078e511cee151c00381c117364a7c0ac92cb1bd209940138d5300e22c84738843f1cc2063c1d240179ca239c441484230205003e0158e77000e39440dd8b9b01f606f48588de91cf6354c9c58525001e00c437a82ab04be38ca003c017000e06ec00e4007800e007400b81c1111d00766f48017000e19c4728801d1aa6047471f802b06060aac01b8e7b087200e471988771c2602dc73b40399ca239ec21c80070ce2354c08e8e3f002e00ac18182ab00721f543bd87a5271602b201bc017003a354c08e90c31c7d00c672884390fae02dc3ce8e130eee21dc3ea8e32803b01f400b800725964e3200bc0071ca237fc0198555018a38fc17b82ef03721d8c3d280511ce600c401b930b0792016473a8017002a00444478e7921ee01740588283003a10fc9818a9d0b2e531202ec03d0449005e72880071bfe155401980c51c7e0bdc17781b90ec61e940288e73006e4c2c02c8e750eba1ddc85782e31aa604746f48e77111e32847098017074610fc73880d71c661fac15e4037a71639440188367000e37fc2aa8033018a38fc17b82ef03721d8c3d280511ce601a498080dc806339440038dff0aaa00cc0628e3f05ee0bbc0dc87630f4a01447398a970dbe0e1c02c8e7500ba00dc0188de880bb39440038dff0aaa00cc0628e3f05ee0bbc0dc87630f4a4e2c54b405188da119454b40179cee001c0628e3f05de39446ff8d53023a37a42aa803305ee06e43ae87770e4a0b8c3388479252a398421f8f351ce23e7406b8e33013a0a54042400780ba04b4003805d259638fc72880e71ce639dc2a3805d1bfe07b402880371bd200f400b8080806f0044967827d0e161d8486e90f70fea0e1c01b808280a339dc6ff81ed1ca2005c040803d1bd209f421186031ce210fc7304017806637fc73b801700a2014c034810b04ca09f484f8de881bb39dc0828e50800f01740968e771ca239ec02e80e71ce638fc0358dff03aa384c0678935000e1fec71987a50fae37a406e8291213d033e1c3807fa90601a2035ce511cf6154401d827f048e07b430187611cc21fd421f811080bb039c7398d53019e042471f811d1bd239dc6a98dff1c7e07ac72882770fe2180c730805d1cea106c075405d9cee39449c58d531bfe38fc0f58277257e1d7c39385390bde00bca568e130c06398402e92b30abe1fc403f83c9003e10fc414825d21ee0084343868d00d6144c1fc83f70bce05843618118822339ec73888292525042606280cf9ca2354c01781091cf604440338e791cee4e2c0678de903ba39c441486070d7e0ae2067ce510fae033c3cf8e330e4e0a2c43b8e128223039c73981091aa638fc08e8de9271601c40888021008245445a48829251e18946ba829110fe4264193411180e211d401041099aa6430c71f811d020707046f440e781ce39ec0818e3f0212354c08f8de925320312084c067258a0af2081c0e71cf604846f481c10246354c0908de91ca200cc6ff803d019a39dc7098393027252b420a8265251e39c2073ce51085a039c71f8121024637a46a981030066033470981391ced040e0738e3f0246354c0908de903aa384c71f8e51085a0354730838904f60ab471982910229039e0968d53023e37a407381bb1bfd039e033821b1cf1034e71f80c580ce0af2060ce7701570de40f6807d825a38fa03dc07d00f6026a03ec07d00f60e7c014811300fb004403e807b00d102867308d531cee204c0fe407d80ce01f4050807180e239da050c067008a0194044c21300d901f603381e308b201ec1d1802901ce01f42de8a4880fb2d1c055801f00ce2d1402c80a114922ccc1b080210e1a03040e88ec480f7019c03e80c5021201ec1ce80450112060c02e88ed01a611142fe85ff090615642798861026d034e03e81090112034c033807b018a060c1ce804500ba01ac0b588ed087e11140e2855909e6040a084c067018a3cd40848044821f026404240c580f60044062410d888a0f52062c10f0bbe04442b780670bfe195417985590b76007c24380c5021904460338044821f17fc1be85df003e04fc062808900fa164c2e4855900ce0114086c4f300fa164c2e485590caa01ec08694b50289043604c88548213004403d407d80f6019c03e8011008901f603d85b9088a4b94228407b822e007c1bf807b0bfa135203dc07b1a0a01f203dc1170112034c033842702d601ec15480291261)))) (q (q (ReplayFast.packedGroup 6 0x9434d82dd00220fb41ed80d08033038c00ac02500c2008c00a801b0032003c55e8036803700a40224019819e005400b80230076028c20b40158046005422a84e5007d005600a80250052032c00d8abd00323fe41038700803700b404d80d50579005606380230346011c00a803d0ae500560119223019e018c8ee8029004a001c00a85cf0be2193c1f683e91c56006c10c80f08037068c223850907ca04341f786bb06260a7a00ac0cf00c60f24001804b087e102c018801b044203f400a80390065012e0e980770d25011e067806300464774012802926324df430f91e0808b09142e3403f80220fb200cc0f5044200940118abd002a1394065801b0032010c682801104aa13aa00cc0190c3e148c9648f30807700440524037804a00a45f78c4b04e6313418787bf004a2af401191a7006e5232016c0230052004404f937d005900e605a87732282207c9cb879a806f04cc0478bee8047008c01288a28047008c01280610052025401b8abd00be0084034837312e6502c3d84037804a2af4034803701aa02a201bc06901aa077a016c0f5247e014c040803d217a08846ce8025234a00a400885c70cda0d34a5c80be804700b401180250052469401b803906e619bc01d90bd0bd61c8428983d5007e0ec42b7811b219e15ac1ee83130936287a01fc017004a018401088bd001e1a642ba839b0f1e125a01dc017004a018411a80db088e008445e8bf3001d00e60308069247e003c07e83b0806f009401f80d5139a1bdca62402d805a008a019c029000e005c03083b10042003c2ba81f6805b009401480f5103e48fc7fc80d50caa0ec40794023804600a4003881f005a00e49644023804a005c030845b00d223dc00780e50aee2af47fc400f801e008c00b80330012370c01b8d9b05a2207c2d5887f0d1d00de0078023006600246e18003002e0bf4132802b006e35e2019c00f0046021c01940378b5a099a019c00f004628646cd402d8052001c016804326b5008e0148025000e04b405d8d051432090a007c023001e04b401280c90176341496481d5020e0adc29183351259007e00f801311124f4a007c00f006e370a007c0431b22084c0074023804643b405d4023804600cc5cd8124804700cc001804500462e6c033815c804737046c28d9b004635e43cd803b04ee19c4a5640239b3600a40e080231ac901160198003055602f401780451f2a011c037872f215e48d40e5855f0a2e08849a3804b1ff201447ab81c10ab633a4009898f1aee52a441b81fa8097005c03385ad20ed011601782ab017a151c022804b000201bc7c6805900b62e6c782405b80ce086c7cb40599ef604740f1810f1d49012e39b87310f4e1d7c1b6804b1ef601641248f0480b33dec01481c11d4a008e00394490026053c01180a680a309dc86d404b802e019c2d68f96808b3dbc6504033806604945f3803580ce00d41834033808a00cc00f94490596052c0a1814d04ae067c0098041101d011603291c5056d00ce03380970376004c0194017817600a402f8045002e010c6828089000d005e014805f01ea011402880b3002e012c06492c903aa005406a8025020e033c29f8523046648fc21589891895012e014805f01ea01140254051a596012e0058227056d011600b8067025a430c01580358a1a067c019c0b90299005e01a802900be03d457b80b3002e019c00480430066068ca6d935a802f03d40228017012e478200bc02912ae005a022c0f5044e01147f892c9291d011607a8227025a025c913403580522bdc01a8007057a00e601a8097048500d603380430ab24d6a019c13d00522bdca0d403181ee53fa013c0f500f6009c018802b009500c603d80270006178403a8091001e00cc1ec8bef00622374896855b03824a9c07490cf05c100c603d802700662fbc007800307b200c4048802103ce220c0ea80ee806700c4013807b001e178403a80910f8600cc0328035042e3e8c01c8fc10cf200840ea806c807344b49658319001a04da01ac0270066019403d85e100ea02443e18ffb006a237489692cb0632220c09b403580f6009c048802103aa220a019c02700f6000c076800f006a00c4019838706da1e7c39382230ab600dc83d8ffb126a3e5a01bc21f001d00ce03d8091005200cc55e8ffb042e3e8c03288b8806701ec0018029072e01a432980451b86019410b9394806301ec11f800e805b23247fd402780f60af200ec079130a0812007c00700f60072003c0271cf6005c728800f1bfe001c0168d53006200dc2a98e610ec61c8c39a8e1327161d52018c00f01a500b60138e7b001e37fc14280271cf600b4739800f1bfe39440968e771c7e07b43d5402d825a38fc0078dff1cee223c0354027802e003c003802723c252a40494027802e003c2ab87f7226e333436787fe802f003c06980171bd2009c7398e51005a39841c4800f1bfe4b740f68e76802f00e4728802d1cc2003c6ff85550066001c0188d531cee4b3400b4039801e37fc1bc8031804e00b47308221019a39cc0078e13064239441c487ac805b009c01681e3005a38fc0138e73001e37fc72880531cee03646f4803d010100b6033801c804f003c0628027005a38fc33880311aa6003c6ff938b04ee003c6ff81eb1ca21554019800703c206e4709876104621952018c00f1bfe001c72893011bd2) (ReplayFast.packedGroup 4 0x87c00340018022000407a80b327a60f1a006c011018500060008015002e004404a800d0026078c07a89f108b215e401291dd281628f4687870f0dc6174451b90bd23720eac0988a3a804b0004006800304e60d9c51c4013801a005404a89dc801b005404a800d0b460cdc191833113b6275c3578869272e2762006c015012a000c000800d28160cdc0008017002227940f189d508b245e4926400da3ba09cc1b3833e800302ec0018015002e0044000854701da15342a885f5001220243f4800d012a023c4ef88f914961c3c0c886dd0a0d0036004801114a241e40e080130682277a000c00d002a000407083c6801b000405d80150022002c032800d00462af400482151105008e01186451735008e0a58bd6803716b400b40018002005404a89748003003c00180bd00021cdc3d387330f121d1c00d83c9005e02ec00a80110052082c2e380231dca070483b88dd20f6040407f827b03e63e5a011c0bb0006005413c87d720f6022c7eb860d02bd006e05e910d001d0066008808c802b00640218014803300446cd8017017a3fec2d3801900063dec1a28ff88033019400acfa30052084c0034011825a004406a80ba8023004406480c7004a380c00c8015017643b496494450a4a541c02780af1955004600a801900224b2c05d401180d2)) (q (ReplayFast.packedGroup 3 0x4405e80ed00160474002807326564d1c0248ea51dae15bc02a93d310a9001600a800b0022003400381c100821aac946801f0c4a001483c81f110a900167e48001002a215400182f703e20b7c7ea88ad0009002e0088007001e002c0328d910012004410a8dc2801300a400680090ab2001c00891c5289233a402688f30c6d003600a8095000e0004001801100462af431f881f001251248e890cf1a120a4c12886d90d2600c426e8412800f001c00a80950002004c011863f003a207c19b832b272e2c92003c001070e004c0318007001a2152009c01700221a7a006c011033e4b5c6748056800f000c014937d001a) (q (ReplayFast.packedGroup 2 0x540148453000e00643b8808f0b260f42003c015000a006c2294003800a000400a8029000e008c001800986360bc42a74003800e008c338801103c6000c90b80ed017a370c83b889b005e058c42a80992099001e0e08011242e001400a80171e3216b444d88dd00410016004800d000e0f240008003002a) (ReplayFast.packedGroup 1 0x1382410022000405d802b218600d2000c0bb0002005401480050006001c2e380090031001e00180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31234 : (runProg 6 (evenMask 217) (s31234,get4 s31234 0) p31234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h107 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s31234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7674,(R u1 Z3 1)⟩,⟨Z1065,(R (R Z4935 u76 76) u84 84),Z1065,Z1065⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5659 u96 96),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6911 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4124 u84 84),(R Z7837 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1304,(R Z5064 u84 84),Z1304,Z1304⟩,⟨Z2313,(R Z5818 u106 106),Z2313,Z2313⟩,⟨Z3095,(R Z7026 u70 70),Z3095,Z3095⟩⟩,⟨⟨Z491,(R Z4470 u96 96),Z491,Z491⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5226 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2476 u40 40),Z6414,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3265 63),(R Z7178 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u107 Z1800 107),Z5429,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2670,Z6762,Z2670,Z2670⟩,⟨Z3575,Z7341,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7743 u98 98),(R u65 Z30 65)⟩,⟨Z1129,(R Z4987 u76 76),Z1129,Z1129⟩,⟨Z2144,(R Z5716 u96 96),Z2144,Z2144⟩,⟨Z2965,(R Z6937 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u22 Z263 22),Z4184,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1336 u94 94),Z5118,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2344 u111 111),Z5978,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3124,(R Z7058 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z581,(R Z4520 u96 96),Z581,Z581⟩,⟨(R u30 Z1501 30),(R Z5245 u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2525 113),(R Z6566 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u96 96),(R Z7217 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z788 79),Z4758,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5533 u96 96),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2750,Z6825,Z2750,Z2750⟩,⟨Z3635,(R Z7424 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4006 u96 96),(R Z7764 u98 98),(R u65 Z69 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5010 u76 76) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u107 Z2218 107),(R Z5750 u96 96),(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨Z2998,(R Z6976 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4250 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,(R Z5146 u96 96),Z1382,Z1382⟩,⟨Z2361,(R Z6054 u70 70),Z2361,Z2361⟩,⟨(R u30 Z3196 30),(R Z7115 u116 116),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4560,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R (R Z5266 u84 84) u96 96),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨Z2541,(R (R Z6651 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3399,(R (R Z7254 u98 98) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z914 u84 84),(R Z4857 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1919,(R Z5567 u106 106),Z1919,Z1919⟩,⟨Z2800,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2800,Z2800⟩,⟨Z3682,(R (R Z7473 u40 40) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4056 u76 76) u84 84),(R (R Z7819 u40 40) u104 104),Z141⟩,⟨Z1286,(R Z5034 u76 76),Z1286,Z1286⟩,⟨Z2256,Z5784,Z2256,Z2256⟩,⟨(R u127 Z3049 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4396 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5174 u106 106),Z1403,Z1403⟩,⟨Z2384,(R (R Z6206 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4614,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5284 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,Z7282,Z3493,Z3493⟩⟩,⟨⟨Z973,(R Z4912 u76 76),Z973,Z973⟩,⟨(R Z1950 u40 40),(R Z5606 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2841 127),(R Z6889 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R Z7647 u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7680,(R u1 Z18 1)⟩,⟨(R Z1074 u86 86),(R (R Z4968 u76 76) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2105 u43 43),(R Z5665 u106 106),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u49 Z2921 49),(R Z6916 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4146 u96 96),Z7845,(R u1 Z199 1)⟩,⟨Z1308,(R Z5069 u84 84),Z1308,Z1308⟩,⟨Z2326,(R Z5843 u106 106),Z2326,Z2326⟩,⟨Z3101,(R Z7030 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4482,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,(R Z5231 u84 84),Z1447,Z1447⟩,⟨Z2492,Z6458,Z2492,Z2492⟩,⟨(R u63 Z3269 63),Z7183,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨Z1820,(R Z5490 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2706 49),Z6775,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3585,(R (R Z7359 u98 98) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R u88 Z1158 88),(R (R Z4991 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2148,(R Z5722 u96 96),Z2148,Z2148⟩,⟨Z2977,(R (R Z6943 u70 70) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),(R Z4202 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1340 u94 94),Z5129,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2349,Z5998,Z2349,Z2349⟩,⟨(R u127 Z3151 127),Z7067,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z589,(R (R Z4528 u96 96) u106 106),Z589,Z589⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5249 u84 84),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u113 Z2529 113),(R Z6590 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7231 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4773 u84 84) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5539 u96 96),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2767,(R Z6839 u98 98),Z2767,Z2767⟩,⟨Z3642,Z7432,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4014,(R (R Z7777 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1257,(R Z5016 u76 76),Z1257,Z1257⟩,⟨(R u107 Z2225 107),Z5757,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3009,(R Z6980 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z396 88),(R Z4326 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1390,Z5154,Z1390,Z1390⟩,⟨Z2365,(R (R Z6090 u70 70) u116 116),Z2365,Z2365⟩,⟨Z3211,(R (R (R Z7130 u40 40) u98 98) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z669,Z4580,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5270 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6715 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7262 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z925,(R Z4884 u106 106),Z925,Z925⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨(R Z2804 u86 86),(R Z6871 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3701,(R (R Z7571 u40 40) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4080 u76 76) u96 96),(R (R Z7823 u40 40) u104 104),Z159⟩,⟨Z1291,(R (R Z5041 u76 76) u106 106),Z1291,Z1291⟩,⟨Z2260,Z5788,Z2260,Z2260⟩,⟨(R u127 Z3057 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4424,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5187,Z1407,Z1407⟩,⟨Z2394,Z6218,Z2394,Z2394⟩,⟨(R u127 Z3248 127),Z7158,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4624 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1733,(R (R Z5294 u84 84) u106 106),Z1733,Z1733⟩,⟨(R u113 Z2633 113),Z6744,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7289,Z3505,Z3505⟩⟩,⟨⟨Z980,(R Z4920 u76 76),Z980,Z980⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z5630,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2850 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R Z7651 u98 98),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R Z7685 u116 116),(R u65 Z22 65)⟩,⟨(R u22 Z1083 22),(R Z4975 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u107 Z2122 107),Z5677,(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨(R u113 Z2946 113),(R Z6923 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4153,(R Z7850 u116 116),(R u65 Z232 65)⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨Z2330,(R Z5849 u106 106),Z2330,Z2330⟩,⟨Z3113,(R (R Z7035 u70 70) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z518 15),Z4498,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R Z5235 u84 84),Z1491,Z1491⟩,⟨(R Z2503 u111 111),(R Z6482 u116 116),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u63 Z3273 63),Z7190,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4732,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z5511,Z1828,Z1828⟩,⟨(R u113 Z2731 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R (R Z7378 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7755 u98 98),(R u1 Z40 1)⟩,⟨Z1168,(R Z5001 u76 76),Z1168,Z1168⟩,⟨Z2152,(R Z5730 u96 96),Z2152,Z2152⟩,⟨Z2986,(R Z6962 u70 70),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4210 u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z5136,Z1366,Z1366⟩,⟨Z2353,Z6010,Z2353,Z2353⟩,⟨(R u127 Z3162 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4540 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R Z5257 u84 84),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u113 Z2533 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7236,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5547,Z1885,Z1885⟩,⟨Z2774,(R Z6844 u98 98),Z2774,Z2774⟩,⟨Z3656,(R Z7458 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R Z7788 u116 116),(R u65 Z117 65)⟩,⟨Z1264,(R Z5020 u76 76),Z1264,Z1264⟩,⟨(R (R u107 Z2237 107) u111 111),(R Z5761 u106 106),(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R Z3015 u106 106),(R (R (R (R Z6994 u40 40) u70 70) u98 98) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4344 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5158 u106 106),Z1395,Z1395⟩,⟨Z2369,Z6134,Z2369,Z2369⟩,⟨Z3224,(R (R Z7134 u98 98) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z689,Z4590,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5275 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6722 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7270,Z3437,Z3437⟩⟩,⟨⟨Z960,Z4897,Z960,Z960⟩,⟨Z1933,Z5586,Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R Z6878 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3729,(R (R Z7612 u40 40) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z165,(R Z4092 u76 76),(R (R (R Z7827 u40 40) u104 104) u116 116),Z165⟩,⟨Z1296,(R Z5054 u76 76),Z1296,Z1296⟩,⟨(R u107 Z2273 107),(R Z5799 u106 106),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3071,(R (R (R Z7016 u40 40) u70 70) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z471,Z4440,Z471,Z471⟩,⟨Z1411,(R Z5210 u84 84),Z1411,Z1411⟩,⟨Z2398,(R (R Z6266 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u127 Z3253 127),Z7163,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4646,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,(R Z5303 u84 84),Z1737,Z1737⟩,⟨(R Z2645 u116 116),Z6749,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3514,Z7298,Z3514,Z3514⟩⟩,⟨⟨Z990,(R (R (R Z4926 u76 76) u84 84) u96 96),Z990,Z990⟩,⟨Z1989,(R Z5637 u106 106),Z1989,Z1989⟩,⟨Z2860,(R (R Z6898 u70 70) u116 116),Z2860,Z2860⟩,⟨Z3767,Z7665,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7735 u98 98),(R u65 Z26 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z4981 u76 76),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2140,(R Z5708 u96 96),Z2140,Z2140⟩,⟨(R u113 Z2955 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1329,(R Z5108 u106 106),Z1329,Z1329⟩,⟨Z2340,Z5919,Z2340,Z2340⟩,⟨Z3120,Z7047,Z3120,Z3120⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4512,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1495 u94 94),(R Z5239 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2511 49),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z7197,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4740 u76 76) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1838,(R Z5525 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2739 113),(R Z6819 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,Z7387,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3980,(R (R Z7760 u98 98) u116 116),(R u1 Z44 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2156,(R (R Z5737 u96 96) u106 106),Z2156,Z2156⟩,⟨Z2990,(R (R Z6972 u70 70) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4228 u84 84) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5140 u96 96),Z1375,Z1375⟩,⟨Z2357,Z6026,Z2357,Z2357⟩,⟨(R u127 Z3166 127),(R Z7108 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4550 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2537 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R (R Z7250 u40 40) u98 98) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z888,Z4839,Z888,Z888⟩,⟨Z1899,Z5555,Z1899,Z1899⟩,⟨Z2790,Z6851,Z2790,Z2790⟩,⟨Z3671,(R (R Z7469 u40 40) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R (R Z7801 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1274,(R Z5026 u76 76),Z1274,Z1274⟩,⟨Z2242,(R Z5771 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3019 63),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z5163,Z1399,Z1399⟩,⟨Z2377,Z6186,Z2377,Z2377⟩,⟨(R Z3228 u94 94),(R (R Z7145 u40 40) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z704,Z4602,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5280 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2574 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3465,(R (R Z7276 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z966 u84 84),(R Z4908 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,(R Z5600 u96 96),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R Z6884 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,(R (R Z7617 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z180,(R Z4112 u76 76),(R (R (R Z7831 u40 40) u104 104) u116 116),Z180⟩,⟨(R u30 Z1300 30),(R Z5060 u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5810,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3086,(R (R (R Z7020 u40 40) u70 70) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z482,Z4460,Z482,Z482⟩,⟨Z1418,(R Z5222 u84 84),Z1418,Z1418⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6314,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7169,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4664 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u43 43),(R Z5309 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,(R (R Z6757 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3555,(R Z7333 u98 98),Z3555,Z3555⟩⟩,⟨⟨Z1023,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1023,Z1023⟩,⟨Z2016,(R Z5653 u96 96),Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6905 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3794,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R Z7675 u116 116),(R u1 Z5 1)⟩,⟨(R Z1070 u86 86),(R (R Z4936 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5660 u96 96),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2912,(R Z6912 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4140,Z7838,(R (R Z192 u76 76) u84 84)⟩,⟨(R u30 Z1305 30),(R Z5065 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2316,(R Z5819 u106 106),Z2316,Z2316⟩,⟨Z3096,(R Z7027 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z502,(R Z4472 u96 96),Z502,Z502⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5227 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2477,(R (R Z6422 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3266 63),Z7179,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4708,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u107 Z1808 107),(R (R Z5457 u96 96) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2671,Z6764,Z2671,Z2671⟩,⟨Z3577,Z7342,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R (R (R Z7748 u40 40) u98 98) u104 104),(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R Z4988 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2145,(R Z5717 u96 96),Z2145,Z2145⟩,⟨Z2966,(R (R (R Z6939 u40 40) u70 70) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u22 Z267 22),Z4188,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1337 u94 94),Z5125,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2345 u111 111),Z5982,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3127 63),Z7059,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z585,(R Z4522 u96 96),Z585,Z585⟩,⟨(R u30 (R u22 Z1502 22) 30),(R Z5246 u84 84),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u113 Z2526 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7220 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),Z4759,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5534 u96 96),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2753,(R Z6826 u116 116),Z2753,Z2753⟩,⟨Z3637,(R (R Z7427 u40 40) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4008 u96 96),(R Z7765 u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1235,(R (R Z5011 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u107 Z2219 107),(R Z5751 u96 96),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3002,(R Z6977 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4252 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R Z5147 u96 96),Z1383,Z1383⟩,⟨Z2362,(R (R Z6062 u70 70) u98 98),Z2362,Z2362⟩,⟨Z3198,Z7116,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),(R Z4564 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 Z1523 30),(R (R Z5267 u84 84) u96 96),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u49 Z2542 49),(R Z6702 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R Z7255 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z915 u86 86),(R Z4858 u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1920,(R Z5568 u106 106),Z1920,Z1920⟩,⟨(R Z2801 u86 86),(R (R Z6867 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3686,Z7481,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z149,(R Z4068 u76 76),(R (R (R Z7820 u40 40) u104 104) u116 116),Z149⟩,⟨Z1287,(R (R Z5038 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2257,Z5785,Z2257,Z2257⟩,⟨(R u127 (R u107 Z3050 107) 127),(R (R Z7006 u70 70) u116 116),(R u127 (R u107 Z3050 107) 127),(R u127 (R u107 Z3050 107) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4408,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z5175 u106 106),Z1404,Z1404⟩,⟨Z2388,(R (R Z6207 u40 40) u104 104),Z2388,Z2388⟩,⟨(R u63 Z3238 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4616,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6738 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R Z7284 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z974,(R (R Z4914 u76 76) u106 106),Z974,Z974⟩,⟨Z1958,(R Z5607 u96 96),Z1958,Z1958⟩,⟨(R u127 Z2846 127),(R (R Z6891 u70 70) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7648 u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,Z7681,(R u65 Z19 65)⟩,⟨Z1075,(R Z4969 u76 76),Z1075,Z1075⟩,⟨(R Z2107 u43 43),Z5668,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u49 Z2932 49),(R Z6917 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4148 u96 96),(R Z7846 u116 116),(R u1 Z200 1)⟩,⟨Z1316,(R Z5070 u84 84),Z1316,Z1316⟩,⟨Z2327,(R Z5846 u106 106),Z2327,Z2327⟩,⟨Z3107,(R (R Z7031 u70 70) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4484,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u30 Z1452 30),(R Z5232 u84 84),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2493,(R (R Z6466 u40 40) u104 104),Z2493,Z2493⟩,⟨(R u63 Z3270 63),Z7184,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,(R Z5491 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2707 49),Z6777,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R Z7361 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R (R (R Z7752 u40 40) u98 98) u104 104),(R u1 Z37 1)⟩,⟨(R u88 Z1159 88),(R Z4992 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2149,(R Z5723 u96 96),Z2149,Z2149⟩,⟨Z2978,(R Z6945 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z309 15),(R Z4204 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5130,Z1341,Z1341⟩,⟨Z2350,(R (R Z6002 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3152 127),Z7070,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z590,(R Z4534 u96 96),Z590,Z590⟩,⟨(R u30 (R u22 Z1508 22) 30),(R (R Z5251 u84 84) u106 106),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u113 Z2530 113),(R (R Z6602 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7233,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4774 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z5540 u96 96),Z1871,Z1871⟩,⟨(R u22 Z2768 22),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3644,Z7433,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z104 1)⟩,⟨Z1259,(R Z5017 u76 76),Z1259,Z1259⟩,⟨(R u107 Z2230 107),Z5758,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3012 u106 106),(R Z6981 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4328 u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1392,Z5155,Z1392,Z1392⟩,⟨Z2366,(R Z6094 u70 70),Z2366,Z2366⟩,⟨Z3214,(R Z7131 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5272 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6716 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,Z7263,Z3420,Z3420⟩⟩,⟨⟨Z938,(R Z4885 u106 106),Z938,Z938⟩,⟨Z1929,Z5580,Z1929,Z1929⟩,⟨(R Z2805 u86 86),Z6873,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3703,Z7576,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,(R Z4084 u76 76),(R (R (R Z7824 u40 40) u104 104) u116 116),Z160⟩,⟨Z1292,(R Z5051 u76 76),Z1292,Z1292⟩,⟨Z2261,(R Z5789 u106 106),Z2261,Z2261⟩,⟨(R u127 (R u107 Z3061 107) 127),(R Z7010 u70 70),(R u127 (R u107 Z3061 107) 127),(R u127 (R u107 Z3061 107) 127)⟩⟩,⟨⟨Z455,(R Z4428 u96 96),Z455,Z455⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨(R Z2395 u106 106),(R Z6222 u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4632,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1734,(R (R Z5295 u84 84) u106 106),Z1734,Z1734⟩,⟨(R u113 Z2634 113),(R Z6745 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3506,(R Z7290 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z984,(R (R Z4923 u76 76) u84 84),Z984,Z984⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z5634 u106 106),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u127 Z2852 127),(R Z6895 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,(R (R Z7653 u40 40) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7686 u116 116),(R u65 Z23 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),(R Z4976 u76 76),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R Z2134 u106 106),Z5678,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4154,Z7851,(R u65 Z233 65)⟩,⟨Z1323,(R Z5104 u96 96),Z1323,Z1323⟩,⟨Z2331,(R Z5850 u106 106),Z2331,Z2331⟩,⟨Z3116,Z7040,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5236 u84 84) u96 96),Z1492,Z1492⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z6534 u98 98),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨(R u63 Z3274 63),(R Z7192 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4733 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1832,Z5519,Z1832,Z1832⟩,⟨(R u113 Z2732 113),(R Z6790 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R (R Z7379 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3946 u106 106),(R (R Z7756 u98 98) u116 116),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z5002 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2153,(R (R Z5734 u96 96) u106 106),Z2153,Z2153⟩,⟨Z2987,(R (R (R Z6964 u40 40) u70 70) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4212 u84 84) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨Z2354,Z6014,Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z7095,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4542 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u30 Z1512 30),(R (R Z5258 u84 84) u96 96),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2534 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,Z7237,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4816,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,Z5548,Z1886,Z1886⟩,⟨Z2781,(R (R Z6845 u98 98) u116 116),Z2781,Z2781⟩,⟨Z3658,Z7459,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R (R Z7797 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1265,(R (R Z5022 u76 76) u106 106),Z1265,Z1265⟩,⟨(R (R u107 Z2238 107) u111 111),Z5766,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R Z3016 u106 106),(R (R Z6995 u70 70) u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4356,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1396,Z5160,Z1396,Z1396⟩,⟨Z2370,(R (R Z6143 u40 40) u104 104),Z2370,Z2370⟩,⟨(R Z3225 u94 94),(R Z7135 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u30 Z690 30),Z4592,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5276 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R (R Z7273 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z961,Z4900,Z961,Z961⟩,⟨Z1934,Z5589,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z6880,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R (R Z7614 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4096 u76 76) u106 106),(R (R Z7828 u40 40) u104 104),Z166⟩,⟨Z1297,(R Z5055 u76 76),Z1297,Z1297⟩,⟨(R u107 Z2274 107),(R Z5800 u106 106),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3073,(R (R (R Z7017 u40 40) u70 70) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z472,(R Z4444 u106 106),Z472,Z472⟩,⟨Z1412,(R (R Z5211 u84 84) u96 96),Z1412,Z1412⟩,⟨(R Z2399 u106 106),Z6298,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3254 127),(R Z7164 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4648,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5305 u84 84),Z1765,Z1765⟩,⟨Z2652,Z6752,Z2652,Z2652⟩,⟨Z3536,(R (R Z7300 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z991 u24 24),(R (R Z4927 u76 76) u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2001 u40 40),Z5648,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u24 24),(R Z6899 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3773,(R (R Z7667 u40 40) u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7736 u98 98),(R u65 Z27 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4982 u76 76),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2141,(R (R Z5710 u96 96) u106 106),Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R Z6930 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4164 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨Z2341,Z5958,Z2341,Z2341⟩,⟨(R Z3121 u116 116),Z7048,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4514 u96 96),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R Z1496 u94 94),(R (R Z5240 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6546 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7199 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4742 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1843 u40 40),Z5530,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2743 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R Z7389 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3982 u84 84),(R Z7761 u98 98),(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5007 u76 76) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2157,(R Z5747 u96 96),Z2157,Z2157⟩,⟨Z2991,(R Z6973 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z346 79),(R Z4236 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R Z5141 u96 96) u106 106),Z1376,Z1376⟩,⟨Z2358,(R Z6030 u70 70),Z2358,Z2358⟩,⟨Z3175,(R (R Z7111 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R Z4552 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 Z1516 30),(R (R Z5263 u84 84) u96 96),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2538 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7251 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4848,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1900,Z5557,Z1900,Z1900⟩,⟨Z2791,(R (R Z6863 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3672,(R (R Z7470 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R (R Z7802 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1282,(R Z5027 u76 76),Z1282,Z1282⟩,⟨Z2253,(R Z5772 u106 106),Z2253,Z2253⟩,⟨(R u63 Z3023 63),(R (R Z6999 u70 70) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4378 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z5164,Z1400,Z1400⟩,⟨Z2378,(R Z6194 u98 98),Z2378,Z2378⟩,⟨(R Z3229 u94 94),Z7150,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z710,Z4604,Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5281 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2576 113),(R Z6729 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3467,(R (R Z7277 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z967 u84 84),(R Z4909 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1944,(R (R Z5601 u96 96) u106 106),Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R Z6885 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3745,(R Z7644 u98 98),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4116 u76 76),(R (R Z7832 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u30 Z1301 30),(R Z5061 u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨Z3087,(R (R (R Z7021 u40 40) u70 70) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z483,Z4464,Z483,Z483⟩,⟨Z1424,(R Z5223 u84 84),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6322 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7171 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4668 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u107 Z1796 107),(R Z5310 u84 84),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2667,Z6759,Z2667,Z2667⟩,⟨Z3560,(R (R Z7336 u40 40) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z4932 u76 76) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2022,(R Z5654 u96 96),Z2022,Z2022⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6907 u70 70) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3799,(R (R Z7671 u40 40) u104 104),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,Z7677,(R u1 Z6 1)⟩,⟨(R Z1071 u86 86),(R Z4966 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2029 u111 111),(R Z5661 u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2917 49),(R (R Z6914 u70 70) u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4142,Z7839,(R (R Z193 u76 76) u84 84)⟩,⟨(R u30 Z1306 30),(R (R Z5066 u84 84) u106 106),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2318,(R Z5821 u106 106),Z2318,Z2318⟩,⟨Z3097,(R (R Z7028 u70 70) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R Z506 u76 76),Z4476,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5228 u84 84) u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2478 u40 40),Z6442,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R (R Z7181 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4712,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,Z5464,Z1814,Z1814⟩,⟨Z2672,(R (R Z6772 u40 40) u104 104),Z2672,Z2672⟩,⟨Z3578,(R (R (R Z7355 u40 40) u98 98) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R (R (R Z7749 u40 40) u98 98) u104 104),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R Z4989 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2146,(R (R Z5718 u96 96) u106 106),Z2146,Z2146⟩,⟨Z2968,(R Z6940 u70 70),Z2968,Z2968⟩⟩,⟨⟨Z269,(R Z4196 u84 84),Z269,Z269⟩,⟨Z1338,(R Z5127 u96 96),Z1338,Z1338⟩,⟨(R Z2347 u111 111),(R Z5990 u98 98),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3128 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z587,(R Z4524 u96 96),Z587,Z587⟩,⟨(R u30 Z1503 30),(R (R Z5247 u84 84) u96 96),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2527 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7226,Z3318,Z3318⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4770 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5535 u96 96) u106 106),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u22 Z2757 22),Z6827,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3639,Z7429,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z4010,(R (R Z7766 u98 98) u116 116),Z88⟩,⟨Z1251,(R Z5012 u76 76),Z1251,Z1251⟩,⟨(R u107 Z2223 107),Z5753,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3004,(R Z6978 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4320,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1388,Z5148,Z1388,Z1388⟩,⟨Z2363,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2363,Z2363⟩,⟨Z3208,Z7117,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),Z4572,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R Z5268 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2543 49),(R Z6713 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R Z7256 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z917,Z4859,Z917,Z917⟩,⟨Z1922,(R Z5569 u106 106),Z1922,Z1922⟩,⟨(R Z2802 u86 86),(R (R Z6868 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3688,(R Z7486 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z155,(R Z4072 u76 76),(R (R Z7821 u40 40) u104 104),Z155⟩,⟨Z1288,(R (R Z5039 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2258,Z5786,Z2258,Z2258⟩,⟨(R u127 Z3051 127),(R Z7007 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4414,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,(R Z5177 u106 106),Z1405,Z1405⟩,⟨Z2389,Z6210,Z2389,Z2389⟩,⟨(R u63 Z3241 63),(R (R Z7156 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4618,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5290 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7285,Z3496,Z3496⟩⟩,⟨⟨Z978,(R Z4917 u76 76),Z978,Z978⟩,⟨(R (R Z1971 u98 98) u104 104),Z5608,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6892 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R (R Z7649 u98 98) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7682 u116 116),(R u65 Z20 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4970 u76 76),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z2108,Z5671,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z6920 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4150,(R Z7847 u116 116),(R u1 Z201 1)⟩,⟨Z1317,(R Z5071 u84 84),Z1317,Z1317⟩,⟨Z2328,(R Z5847 u106 106),Z2328,Z2328⟩,⟨Z3109,(R Z7033 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4488 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1473,(R Z5233 u84 84),Z1473,Z1473⟩,⟨(R (R Z2501 u104 104) u111 111),Z6470,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨(R u63 Z3271 63),Z7186,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z5509,Z1822,Z1822⟩,⟨(R u49 Z2718 49),Z6781,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3604,(R (R Z7363 u40 40) u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R (R (R Z7753 u40 40) u98 98) u104 104),(R u1 Z38 1)⟩,⟨(R u88 Z1161 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2150,(R Z5724 u96 96),Z2150,Z2150⟩,⟨Z2981,(R Z6959 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),(R Z4206 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5134,Z1343,Z1343⟩,⟨Z2351,(R (R Z6003 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z7072 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z591,(R Z4536 u96 96),Z591,Z591⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5254 u84 84),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u113 Z2531 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7234,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4775 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,(R Z5541 u96 96),Z1873,Z1873⟩,⟨(R u22 Z2769 22),(R Z6842 u98 98),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3649,(R (R (R Z7446 u40 40) u98 98) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R (R Z7780 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1260,(R Z5018 u76 76),Z1260,Z1260⟩,⟨(R u107 Z2235 107),Z5759,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3013,(R (R Z6992 u70 70) u98 98),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z411 1),Z4332,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1393,Z5156,Z1393,Z1393⟩,⟨Z2367,Z6102,Z2367,Z2367⟩,⟨Z3217,(R Z7132 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u30 Z677 30),Z4586,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5273 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6719 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R (R Z7265 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z940,(R Z4888 u106 106),Z940,Z940⟩,⟨Z1930,Z5582,Z1930,Z1930⟩,⟨Z2806,(R Z6875 u116 116),Z2806,Z2806⟩,⟨Z3704,Z7577,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z161,(R Z4086 u76 76),(R (R Z7825 u40 40) u104 104),Z161⟩,⟨(R u30 Z1293 30),(R Z5052 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2262,(R Z5797 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3062 127),(R Z7011 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨Z1409,Z5190,Z1409,Z1409⟩,⟨(R Z2396 u106 106),Z6226,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3250 127),(R Z7160 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4636,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1735,(R (R Z5296 u84 84) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2635 113),Z6746,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3510,(R Z7291 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z985,(R (R Z4924 u76 76) u84 84),Z985,Z985⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R Z5635 u106 106),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨Z2855,(R Z6896 u70 70),Z2855,Z2855⟩,⟨Z3764,(R (R Z7660 u40 40) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,Z7687,(R u65 Z24 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z4977 u76 76),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z2138,Z5679,Z2138,Z2138⟩,⟨(R u113 Z2952 113),(R Z6927 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4155,(R Z7852 u116 116),(R u65 Z237 65)⟩,⟨Z1324,Z5105,Z1324,Z1324⟩,⟨Z2338,(R Z5851 u106 106),Z2338,Z2338⟩,⟨(R Z3118 u116 116),Z7041,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4502,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1493,(R Z5237 u84 84),Z1493,Z1493⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6538 u98 98),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨(R u127 Z3291 127),(R (R Z7195 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4734 u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1833,(R Z5521 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2733 113),Z6791,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3976 u76 76),(R Z7758 u98 98),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R (R Z5003 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2154,(R (R Z5735 u96 96) u106 106),Z2154,Z2154⟩,⟨Z2988,(R Z6965 u70 70),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z335 79),(R Z4216 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5138 u96 96),Z1370,Z1370⟩,⟨Z2355,(R Z6018 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4544 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1513 30),(R (R Z5259 u84 84) u96 96),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2535 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z7248 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z864,Z4824,Z864,Z864⟩,⟨Z1893,Z5550,Z1893,Z1893⟩,⟨Z2782,(R Z6847 u98 98),Z2782,Z2782⟩,⟨Z3661,(R Z7465 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R (R Z7799 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1268,(R Z5024 u76 76),Z1268,Z1268⟩,⟨(R (R u107 Z2240 107) u111 111),(R Z5769 u106 106),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨(R Z3017 u106 106),(R (R Z6996 u70 70) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4364,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1397,Z5161,Z1397,Z1397⟩,⟨Z2374,Z6174,Z2374,Z2374⟩,⟨(R Z3226 u94 94),(R Z7136 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4594 u106 106),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1631 u24 24),(R Z5277 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6726 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R (R Z7274 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4904 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1941,(R Z5598 u96 96),Z1941,Z1941⟩,⟨(R u63 Z2820 63),(R Z6881 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3735,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z167,(R Z4104 u76 76),(R (R Z7829 u40 40) u104 104),Z167⟩,⟨Z1298,(R Z5058 u84 84),Z1298,Z1298⟩,⟨(R u107 Z2276 107),(R Z5801 u106 106),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3082,(R (R (R Z7018 u40 40) u70 70) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z475,Z4452,Z475,Z475⟩,⟨Z1413,(R Z5212 u84 84),Z1413,Z1413⟩,⟨(R Z2400 u106 106),Z6302,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3256 127),Z7165,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u43 43),(R Z5307 u84 84),(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨Z2664,(R Z6754 u98 98),Z2664,Z2664⟩,⟨Z3542,(R Z7304 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4928 u76 76) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2002 u40 40),Z5650,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6900 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3774,(R (R Z7668 u40 40) u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7740 u98 98),(R u65 Z28 65)⟩,⟨(R u22 Z1095 22),(R Z4983 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2142,(R Z5714 u96 96),Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R Z6934 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4172,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1334,Z5114,Z1334,Z1334⟩,⟨(R Z2342 u111 111),Z5962,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3122 u116 116),Z7052,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z579,(R Z4516 u96 96),Z579,Z579⟩,⟨(R Z1497 u94 94),(R Z5243 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7201,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4749 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1853,Z5531,Z1853,Z1853⟩,⟨(R u113 Z2744 113),Z6823,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R Z7392 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3984 u84 84),(R Z7762 u98 98),(R u65 Z63 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5008 u76 76) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2159,(R Z5748 u96 96),Z2159,Z2159⟩,⟨Z2992,(R Z6974 u70 70),Z2992,Z2992⟩⟩,⟨⟨Z353,(R Z4246 u84 84),Z353,Z353⟩,⟨Z1377,(R Z5144 u96 96),Z1377,Z1377⟩,⟨Z2359,(R Z6034 u70 70),Z2359,Z2359⟩,⟨Z3177,Z7112,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4554,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R (R Z5264 u84 84) u96 96),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2539 113),(R (R Z6646 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,(R Z7252 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4850 u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1906,Z5558,Z1906,Z1906⟩,⟨Z2793,(R (R Z6864 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3675,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u76 76),Z7808,(R u65 Z130 65)⟩,⟨Z1283,(R Z5028 u76 76),Z1283,Z1283⟩,⟨Z2254,(R Z5773 u106 106),Z2254,Z2254⟩,⟨(R u63 Z3025 63),(R (R Z7000 u70 70) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4380 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5168,Z1401,Z1401⟩,⟨Z2382,Z6198,Z2382,Z2382⟩,⟨(R u63 Z3232 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4608,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6731,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3488,Z7278,Z3488,Z3488⟩⟩,⟨⟨Z969,(R (R Z4910 u76 76) u96 96),Z969,Z969⟩,⟨(R Z1946 u40 40),(R Z5604 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6886 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3746,(R (R (R Z7645 u40 40) u98 98) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4120 u76 76),Z7833,(R Z189 u76 76)⟩,⟨Z1302,(R (R Z5062 u84 84) u96 96),Z1302,Z1302⟩,⟨Z2300,Z5813,Z2300,Z2300⟩,⟨Z3091,(R Z7022 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z484,Z4466,Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5224 u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2454,(R Z6338 u116 116),Z2454,Z2454⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7173,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4672 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,(R Z5311 u84 84),Z1797,Z1797⟩,⟨Z2668,Z6760,Z2668,Z2668⟩,⟨Z3561,Z7337,Z3561,Z3561⟩⟩,⟨⟨Z1063,(R (R Z4933 u76 76) u84 84),Z1063,Z1063⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5655 u96 96),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u88 Z2889 88),(R Z6909 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3800,(R (R Z7672 u40 40) u104 104),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R Z7679 u116 116),(R u1 Z9 1)⟩,⟨(R Z1072 u86 86),(R Z4967 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2104 u43 43),(R Z5662 u96 96),(R Z2104 u43 43),(R Z2104 u43 43)⟩,⟨(R u49 Z2920 49),(R Z6915 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z4144,(R Z7841 u116 116),Z194⟩,⟨(R u30 Z1307 30),(R Z5068 u84 84),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2319,(R Z5822 u106 106),Z2319,Z2319⟩,⟨Z3100,(R Z7029 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4480,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5230 u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2479 u40 40),(R Z6454 u98 98),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3268 63),Z7182,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4716,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1818,(R Z5466 u106 106),Z1818,Z1818⟩,⟨Z2673,Z6774,Z2673,Z2673⟩,⟨Z3579,(R Z7356 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R (R (R Z7750 u40 40) u98 98) u104 104),Z35⟩,⟨(R u88 Z1156 88),(R Z4990 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2147,(R Z5721 u96 96),Z2147,Z2147⟩,⟨Z2976,(R Z6941 u70 70),Z2976,Z2976⟩⟩,⟨⟨Z300,(R Z4200 u84 84),Z300,Z300⟩,⟨(R Z1339 u94 94),Z5128,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z7062,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,(R (R Z4526 u96 96) u106 106),Z588,Z588⟩,⟨(R u30 Z1504 30),(R Z5248 u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2528 113),Z6578,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7228 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4771 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5538 u96 96),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u22 Z2766 22),Z6828,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3641,(R Z7431 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4012,(R (R Z7767 u98 98) u116 116),(R u1 Z91 1)⟩,⟨Z1254,(R (R Z5014 u76 76) u106 106),Z1254,Z1254⟩,⟨(R u107 Z2224 107),(R Z5754 u106 106),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3006,(R (R Z6979 u70 70) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z385 88),Z4322,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1389,(R Z5150 u106 106),Z1389,Z1389⟩,⟨Z2364,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2364,Z2364⟩,⟨Z3209,(R Z7129 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4576,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5269 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6714 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7258 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z922,Z4867,Z922,Z922⟩,⟨Z1923,(R Z5571 u106 106),Z1923,Z1923⟩,⟨(R Z2803 u86 86),Z6870,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3697,(R Z7487 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z158,(R Z4076 u76 76),(R (R Z7822 u40 40) u104 104),Z158⟩,⟨(R u30 Z1289 30),(R (R Z5040 u76 76) u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2259,Z5787,Z2259,Z2259⟩,⟨(R u127 (R u107 Z3056 107) 127),(R Z7008 u70 70),(R u127 (R u107 Z3056 107) 127),(R u127 (R u107 Z3056 107) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4416,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,Z5183,Z1406,Z1406⟩,⟨Z2390,Z6214,Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4620,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1723,(R (R Z5293 u84 84) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2632 113),Z6742,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z7287 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z979,(R Z4919 u76 76),Z979,Z979⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5623,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2849 127),(R Z6893 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R Z7650 u98 98),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,Z7684,(R u65 Z21 65)⟩,⟨(R u22 Z1082 22),(R (R Z4972 u76 76) u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u107 Z2121 107),Z5676,(R u107 Z2121 107),(R u107 Z2121 107)⟩,⟨(R u113 Z2943 113),(R (R Z6922 u70 70) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4152,Z7848,(R u1 Z213 1)⟩,⟨Z1318,(R Z5072 u84 84),Z1318,Z1318⟩,⟨Z2329,(R Z5848 u106 106),Z2329,Z2329⟩,⟨Z3110,(R (R Z7034 u70 70) u116 116),Z3110,Z3110⟩⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨Z1490,(R Z5234 u84 84),Z1490,Z1490⟩,⟨(R (R Z2502 u104 104) u111 111),Z6478,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨(R u63 Z3272 63),Z7187,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4728,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1826,(R Z5510 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2727 113),Z6784,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R Z7367 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7754 u98 98),(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),(R Z5000 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2151,(R (R Z5725 u96 96) u106 106),Z2151,Z2151⟩,⟨Z2984,(R (R Z6961 u70 70) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z328 79),(R Z4208 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨Z2352,Z6006,Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z7074,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4538 u96 96),Z618,Z618⟩,⟨(R u30 Z1510 30),(R Z5256 u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2532 113),Z6614,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R Z7235 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4777 u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,(R Z5544 u106 106),Z1874,Z1874⟩,⟨(R u22 Z2773 22),(R Z6843 u98 98),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3654,(R Z7451 u98 98),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u106 106),(R (R Z7781 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1262,(R Z5019 u76 76),Z1262,Z1262⟩,⟨(R (R u107 Z2236 107) u111 111),Z5760,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R Z3014 u106 106),(R (R Z6993 u70 70) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4336,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z5157,Z1394,Z1394⟩,⟨Z2368,(R Z6130 u98 98),Z2368,Z2368⟩,⟨Z3220,(R Z7133 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u30 Z688 30),Z4588,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5274 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),(R (R Z6721 u70 70) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,Z7267,Z3434,Z3434⟩⟩,⟨⟨Z941,Z4894,Z941,Z941⟩,⟨Z1931,Z5583,Z1931,Z1931⟩,⟨(R u63 Z2808 63),Z6876,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3710,(R (R (R Z7590 u40 40) u98 98) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z164,(R Z4088 u76 76),(R (R Z7826 u40 40) u104 104),Z164⟩,⟨(R u30 Z1295 30),(R Z5053 u76 76),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R Z2263 u43 43),(R Z5798 u106 106),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨(R u127 (R u107 Z3063 107) 127),(R Z7014 u70 70),(R u127 (R u107 Z3063 107) 127),(R u127 (R u107 Z3063 107) 127)⟩⟩,⟨⟨Z463,Z4436,Z463,Z463⟩,⟨Z1410,(R Z5208 u84 84),Z1410,Z1410⟩,⟨(R Z2397 u106 106),Z6230,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3252 127),Z7162,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4644,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1736,(R (R Z5297 u84 84) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2636 113),Z6747,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3512,Z7295,Z3512,Z3512⟩⟩,⟨⟨Z986,(R (R Z4925 u76 76) u84 84),Z986,Z986⟩,⟨Z1977,(R Z5636 u106 106),Z1977,Z1977⟩,⟨Z2859,(R Z6897 u70 70),Z2859,Z2859⟩,⟨Z3765,Z7663,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R (R Z7734 u40 40) u98 98) u104 104),(R u65 Z25 65)⟩,⟨(R u22 Z1086 22),(R (R Z4980 u76 76) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2139,(R Z5689 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2953 113),(R Z6928 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4156,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1328,Z5106,Z1328,Z1328⟩,⟨Z2339,Z5869,Z2339,Z2339⟩,⟨(R Z3119 u116 116),(R (R Z7046 u40 40) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1494 u94 94),(R Z5238 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2509 49),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7196,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4737 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R (R Z7381 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3978,(R Z7759 u98 98),(R u1 Z43 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5004 u76 76) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2155,(R (R Z5736 u96 96) u106 106),Z2155,Z2155⟩,⟨Z2989,(R Z6970 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z340 79),(R Z4218 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5139 u96 96),Z1371,Z1371⟩,⟨Z2356,Z6022,Z2356,Z2356⟩,⟨(R u127 Z3165 127),Z7106,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R (R Z5260 u84 84) u96 96),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2536 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R Z7249 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u22 Z875 22),(R Z4838 u96 96),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1896,(R Z5552 u106 106),Z1896,Z1896⟩,⟨Z2787,(R (R Z6849 u40 40) u104 104),Z2787,Z2787⟩,⟨Z3665,(R (R Z7468 u40 40) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z1273,(R Z5025 u76 76),Z1273,Z1273⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5770 u106 106),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3018,(R (R Z6997 u70 70) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4366,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,Z5162,Z1398,Z1398⟩,⟨Z2376,Z6182,Z2376,Z2376⟩,⟨(R Z3227 u94 94),(R (R Z7138 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z693,(R Z4596 u106 106),Z693,Z693⟩,⟨Z1659,(R (R Z5278 u84 84) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z6727 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R (R (R Z7275 u40 40) u104 104) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R Z965 u84 84),(R Z4907 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1942,(R Z5599 u96 96),Z1942,Z1942⟩,⟨(R u63 Z2823 63),(R Z6882 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3738,(R (R Z7616 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z174,(R Z4108 u76 76),(R (R (R Z7830 u40 40) u104 104) u116 116),Z174⟩,⟨(R u30 Z1299 30),(R Z5059 u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2285,Z5807,Z2285,Z2285⟩,⟨Z3085,(R (R (R (R Z7019 u40 40) u70 70) u104 104) u116 116),Z3085,Z3085⟩⟩,⟨⟨Z480,Z4456,Z480,Z480⟩,⟨Z1414,(R Z5213 u84 84),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z7166,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4660 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R Z5308 u84 84),Z1788,Z1788⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,⟨Z3553,(R (R Z7325 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R Z996 u24 24),(R (R Z4929 u76 76) u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2015,Z5651,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6901 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3793,(R (R Z7669 u40 40) u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R (R (R Z7741 u40 40) u98 98) u104 104),(R u65 Z29 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R (R Z4984 u76 76) u106 106),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z2143,(R Z5715 u96 96),Z2143,Z2143⟩,⟨Z2961,(R (R Z6936 u70 70) u98 98),Z2961,Z2961⟩⟩,⟨⟨Z262,Z4176,Z262,Z262⟩,⟨(R Z1335 u94 94),Z5115,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2343 u111 111),Z5970,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R Z3123 u116 116),Z7056,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z580,(R Z4518 u96 96),Z580,Z580⟩,⟨Z1499,(R Z5244 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z6562 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z7215,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4751 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5532 u96 96),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2745 113),Z6824,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7395 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R (R Z7763 u98 98) u116 116),(R u65 Z64 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5009 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u107 Z2217 107),(R Z5749 u96 96),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2995,(R (R (R Z6975 u40 40) u70 70) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z374 u24 24),(R Z4248 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,(R Z5145 u96 96),Z1381,Z1381⟩,⟨Z2360,(R Z6042 u70 70),Z2360,Z2360⟩,⟨(R u30 Z3195 30),Z7114,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4556,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 (R u22 Z1518 22) 30),(R (R Z5265 u84 84) u96 96),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2540 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7253 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4852 u96 96) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1918,Z5564,Z1918,Z1918⟩,⟨Z2796,(R (R Z6865 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3680,(R (R Z7472 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4054 u76 76) u84 84),Z7810,Z139⟩,⟨Z1285,(R (R Z5029 u76 76) u106 106),Z1285,Z1285⟩,⟨Z2255,Z5783,Z2255,Z2255⟩,⟨(R u127 Z3045 127),(R Z7001 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4384,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R Z5173 u106 106),Z1402,Z1402⟩,⟨Z2383,Z6202,Z2383,Z2383⟩,⟨(R u63 Z3233 63),(R (R Z7153 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4610,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5283 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6733,Z2594,Z2594⟩,⟨Z3489,Z7279,Z3489,Z3489⟩⟩,⟨⟨Z972,(R Z4911 u76 76),Z972,Z972⟩,⟨(R Z1948 u40 40),(R Z5605 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6888 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,(R Z7646 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4122 u84 84),Z7836,(R Z190 u84 84)⟩,⟨Z1303,(R Z5063 u84 84),Z1303,Z1303⟩,⟨Z2312,Z5816,Z2312,Z2312⟩,⟨Z3094,(R Z7023 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z485,Z4468,Z485,Z485⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5225 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2475 u40 40),(R Z6410 u98 98),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3264,Z7176,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),Z4696,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u107 Z1799 107),(R Z5312 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2669,(R Z6761 u116 116),Z2669,Z2669⟩,⟨Z3572,Z7338,Z3572,Z3572⟩⟩,⟨⟨Z1064,(R (R Z4934 u76 76) u84 84),Z1064,Z1064⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5656 u96 96) u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u88 Z2900 88),(R (R (R Z6910 u40 40) u70 70) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3813,Z7673,Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31234 ok31234)
