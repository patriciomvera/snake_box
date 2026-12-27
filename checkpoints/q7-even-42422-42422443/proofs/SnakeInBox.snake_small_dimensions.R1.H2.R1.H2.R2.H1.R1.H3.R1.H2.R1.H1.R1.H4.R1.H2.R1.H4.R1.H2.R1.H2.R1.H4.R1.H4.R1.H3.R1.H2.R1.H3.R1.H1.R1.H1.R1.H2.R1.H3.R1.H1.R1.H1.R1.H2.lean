import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 972870984980430890) (lf 57349)) (node (lf 1315106070263595012) (lf 109955994976280) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1769673) (lf 8043744299713359953998) (lf 1769673) (lf 1769673)) (node (lf 7047274569) (lf 990868890009567240) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624369291) (lf 3440961) (lf 8117513256112264724548) (lf 13624369291)) (node (lf 32439284441139) (lf 7600977378459460927516) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 14965932040) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856913489) (lf 1098986069003108360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 1099000914557960212) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 8707691942095406694412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 1441187619047669792) (lf 109963645616186) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12839492372788973043788) (lf 122610311200838) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980549869) (lf 909808495569223700) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1204363) (lf 3522845) (lf 990889781536456754) (lf 1204363)) (node (lf 860199) (lf 900819985864507416) (lf 860199) (lf 860199)) (node (lf 120410416439435) (lf 1135039055815114836) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 765703198936973320) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093899) (lf 3342663) (lf 134148203872326) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 864790088797028396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843418129) (lf 134148203733000) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 6979977224) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 3342709) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639513) (lf 100067638165556) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882121) (lf 122606955855914) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956283609) (lf 909804097522712588) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805813389) (lf 85771570872336) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 1062972121162809418) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 990873288862040084) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 7969903268128231079992) (lf 10000375941)) (node (lf 1053937981793255562) (lf 13690830872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688525) (lf 105015709261880) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824868412175078228012) (lf 93463857414152) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9731956875) (lf 3277139) (lf 9003074068540780544074) (lf 9731956875)) (node (lf 12148170901) (lf 12885426220) (lf 12148170901) (lf 12148170901)) (node (lf 133605361377491) (lf 972854491702034444) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329300565) (lf 6272559594774731063308) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 12550824091) (lf 981883680853753908) (lf 12550824091) (lf 12550824091)) (node (lf 67626206978123) (lf 1004418177973239864) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 1098955282677825548) (lf 16980599019) (lf 16980599019))) (node (node (lf 778255) (lf 9297969740255699828752) (lf 778255) (lf 778255)) (node (lf 47833655336967) (lf 113263120072776) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990887) (lf 1099000918718709842) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 882796791798988838) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677860873) (lf 3375413) (lf 9003002001051137835064) (lf 1677860873)) (node (lf 16040452263) (lf 85767544471580) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849485) (lf 122606955347976) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211023) (lf 909828284765110280) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389081661512728584) (lf 3244381) (lf 990907373722501202) (lf 10035389081661512728584)) (node (lf 135802102669491) (lf 1135019264605519916) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 882786897200971796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980596) (lf 6789167508031340363788) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6107144219) (lf 12483584058) (lf 6107144219) (lf 6107144219)) (node (lf 16980025501) (lf 9150449851752004452406) (lf 16980025501) (lf 16980025501)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 8707664924895688933396) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627507527822) (lf 963849490866536464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 13690896460) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 129757338239080) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 8707691958588081111082) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 9003001993354556440618) (lf 90119)) (node (lf 56628003266567) (lf 136347495268376) (lf 56628003266567) (lf 56628003266567)) (node (lf 50032947060747) (lf 8855419053356566134862) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584161865) (lf 747678904554258440) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957888523) (lf 3547567) (lf 972885278631592004) (lf 24740957888523)) (node (lf 63225878437907) (lf 9298086840443081441308) (lf 63225878437907) (lf 63225878437907)) (node (lf 130856783569098) (lf 118753631862792) (lf 130856783569098) (lf 130856783569098)) (node (lf 13577380161132323242064) (lf 120952453644296) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655833) (lf 7527172397661583638574) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 122606687420454) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 882782498147827724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10477894764999764770828) (lf 79167790186512) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581241) (lf 117660227125306) (lf 1581241) (lf 1581241)) (node (lf 121510733389981) (lf 129749620613190) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056891) (lf 990873288056635412) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 7453367412465659838520) (lf 7158066364012550996100)) (node (lf 860169) (lf 12482723864) (lf 860169) (lf 860169)) (node (lf 8634004080183119200394) (lf 136353804124246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 909818389160312840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 3244363) (lf 120953259130950) (lf 112710479093893)) (node (lf 1482805) (lf 98961684070444) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 666609717040283660) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577880275) (lf 115455700910088) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966516703378) (lf 3424633) (lf 98966516703378) (lf 98966516703378)) (node (lf 136902151184565) (lf 7527136372163099492404) (lf 136902151184565) (lf 136902151184565)) (node (lf 48933972287513) (lf 1004418177570586674) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153058410315284696) (lf 76972793921548) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14832345237) (lf 927820693310373904) (lf 14832345237) (lf 14832345237)) (node (lf 97926681079912863791333380) (lf 117660629778496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 122610311200848) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 1098959680724336660) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3391789) (lf 972878680488017976) (lf 1105927)) (node (lf 7315234859) (lf 117653516222488) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 14966128703) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 1062942977795899400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 3408215) (lf 1098993765584617552) (lf 11745222795)) (node (lf 16443187381) (lf 109956800512044) (lf 16443187381) (lf 16443187381)) (node (lf 981902380672499858) (lf 105012756545548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 7969660049559096819724) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 48929945329673) (lf 3441023) (lf 48929945329673) (lf 48929945329673)) (node (lf 16845856923) (lf 117659824472116) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961242) (lf 105015709335608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 747678908983590932) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 9150449830861283524624) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 1135017065582329928) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 122610042863704) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 91266445082662) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1138699) (lf 3473719) (lf 107757508804676) (lf 1138699)) (node (lf 8781505959233624260750) (lf 810733700471226396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 122607894986760) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 990893079265738760) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970662170764) (lf 3514795) (lf 9003074072938827055186) (lf 87970662170764)) (node (lf 100617327796375) (lf 119852807913516) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076821) (lf 909808494965243924) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147495) (lf 7969759128750899150860) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107127819) (lf 13423370312) (lf 6107127819) (lf 6107127819)) (node (lf 138551351525532) (lf 112162400469046) (lf 138551351525532) (lf 138551351525532)) (node (lf 9224371956382669815962) (lf 1004423676336767044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 8117396136133673811988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 4362346525) (lf 119856431841296) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874309) (lf 117661435084876) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1099008066416705644) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 7969876238833885413418) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 828760193340211250) (lf 1138821)) (node (lf 127005875298439) (lf 900818886352863256) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291233316286277107722) (lf 138552290541646) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 81368558239752) (lf 7315742795) (lf 7315742795))) (node (node (lf 24740957888517) (lf 3260741) (lf 9003002007648207601732) (lf 24740957888517)) (node (lf 11289920815357227327506) (lf 117658213859356) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 44535523156041) (lf 120952655151112) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248952557) (lf 111056043720712) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 11677630510) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917878962176150) (lf 1004410480452206634) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955258445950943288) (lf 8707745985290935238668) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10478164980977407000588) (lf 79170474541072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559289) (lf 900825484228100160) (lf 17248559289) (lf 17248559289)) (node (lf 121510666272924) (lf 1004418179181199434) (lf 121510666272924) (lf 121510666272924)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735)))) (node (node (node (lf 73733) (lf 3227941) (lf 882806689014251576) (lf 73733)) (node (lf 32438747504683) (lf 12885426200) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 138553095848026) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722662957) (lf 990883183660941320) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 918820095555379338) (lf 3178833) (lf 990902974870585418) (lf 918820095555379338)) (node (lf 7852171315) (lf 900819985864507436) (lf 7852171315) (lf 7852171315)) (node (lf 50033618231379) (lf 882782499154460684) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 118754235842568) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 7527172400960118521908) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762043081) (lf 122607492726834) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 945832894541742092) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270359) (lf 95667175669776) (lf 270359) (lf 270359)) (node (lf 112713432342661) (lf 138551351017536) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 129757338239056) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 7969759143044550311974) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764852231) (lf 3440943) (lf 1098979471933440056) (lf 4764852231)) (node (lf 1433647) (lf 14362001432) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 122604941836296) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 97861903990792) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892968591) (lf 3359067) (lf 1098997064119550032) (lf 13892968591)) (node (lf 1499191) (lf 1080973869248479276) (lf 1499191) (lf 1499191)) (node (lf 51133264076883) (lf 1062972117002059788) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028069) (lf 6272640659568023879692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054144109948558278664) (lf 1335320) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953542813) (lf 138550545711156) (lf 12953542813) (lf 12953542813)) (node (lf 138003542139091) (lf 1098983324787834936) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 8117333085738890510356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 7600977371862391160848) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 119860189937736) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 120953259155548) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 1098969576328986662) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033517067) (lf 3391803) (lf 8117477227315245695044) (lf 5033517067)) (node (lf 16174817425) (lf 7896071240443822080028) (lf 16174817425) (lf 16174817425)) (node (lf 1062962225558880396) (lf 12818366472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 107756837699592) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3260771) (lf 1062970465587101788) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 138546787287084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045637) (lf 1004418175557320724) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 6789203536828359393292) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 13826023502) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 12214501430) (lf 516155) (lf 516155)) (node (lf 51133398294557) (lf 1062957271447494724) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599005) (lf 7969876226739257507860) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805813393) (lf 85764859985944) (lf 10805813393) (lf 10805813393)) (node (lf 57730333810761) (lf 138552156323916) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 801717702841434120) (lf 7449944167) (lf 7449944167)) (node (lf 3260685) (lf 93465468256298) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1098976173398474802) (lf 1138823)) (node (lf 1035927981061849222) (lf 1080962874132037656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455051) (lf 14630469716) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846266603) (lf 990873288056143880) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136196747268) (lf 3211591) (lf 118753162035270) (lf 81000834017453136196747268)) (node (lf 133603213615283) (lf 136349911810076) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523123217) (lf 14966128648) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 1098989367538040840) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371656237074) (lf 3539315) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279119897) (lf 9298140893534214635566) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 990885382885965866) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1062926485121712140) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361549) (lf 7084252365015470014480) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 7896134310629814681664) (lf 680003) (lf 680003)) (node (lf 138553297830044) (lf 111063493050442) (lf 138553297830044) (lf 138553297830044)) (node (lf 974943) (lf 8117540251321749930004) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 972878680487936056) (lf 4630618117)) (node (lf 129205167055019) (lf 1080973869248479256) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688581) (lf 9298276037806919712880) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 828755793682972680) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154255887) (lf 3342673) (lf 990902975675990090) (lf 3154255887)) (node (lf 7852171285) (lf 102260219002924) (lf 7852171285) (lf 7852171285)) (node (lf 102157552558725185994768402) (lf 1004413776973873164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329415253) (lf 1098999263142838280) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838921751) (lf 3391869) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909034) (lf 112162266251316) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354006221000) (lf 101161445670968) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 990868890815528972) (lf 8389615707) (lf 8389615707))) (node (node (lf 221199) (lf 7600869285471334072336) (lf 221199) (lf 221199)) (node (lf 918844288368394372) (lf 8043699260418551283784) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 115455701016658) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 7969822193439333613606) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 972878681561825336) (lf 11208417415)) (node (lf 11745452199) (lf 16643981336) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 122605478772744) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399416012) (lf 1062947375842476040) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361882121) (lf 3490139) (lf 129749620686928) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 963882476215304236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 1004396185324437524) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 7969741114352389636108) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054252200188107194376) (lf 11678277678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980074653) (lf 7379562420672666271798) (lf 16980074653) (lf 16980074653)) (node (lf 138003407855819) (lf 909834883244310596) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558109) (lf 7231925398996240449556) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564823) (lf 7896134284241535614992) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 927853679062138956) (lf 40136939708425) (lf 40136939708425)) (node (lf 860261) (lf 1098999263142838335) (lf 860261) (lf 860261)) (node (lf 3162371) (lf 828755795293700138) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3522875) (lf 990899676335702084) (lf 13624254603)) (node (lf 131954281660560) (lf 7600959364060951412764) (lf 131954281660560) (lf 131954281660560)) (node (lf 1695823) (lf 111057050353672) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 972885277557686280) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 81370840555540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 828739302619283468) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 1597524) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 68725718556749) (lf 12818448454) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224653533) (lf 909808493555925012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 1080949679992307736) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 981897974504915022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 909804095508938760) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 990885382684540970) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8707836073776157229098) (lf 90117)) (node (lf 1368103) (lf 112155286667288) (lf 1368103) (lf 1368103)) (node (lf 14497161412) (lf 117661569302606) (lf 14497161412) (lf 14497161412)) (node (lf 66528037642341) (lf 76972793364488) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3473729) (lf 945863680867319876) (lf 13624500363)) (node (lf 63225610018867) (lf 918820091528314908) (lf 63225610018867) (lf 63225610018867)) (node (lf 61028197556239) (lf 115461539381256) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695761) (lf 5369282568) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 3244397) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 100067235512366) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 882796792805621798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 9002839847275296391180) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 16644333688) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253865320504) (lf 113262180548666) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12839352759550854397980) (lf 12818645062) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980549853) (lf 8707773011286746021908) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335435) (lf 3359007) (lf 1062947375842918450) (lf 1335435)) (node (lf 7046750217) (lf 100061195714584) (lf 7046750217) (lf 7046750217)) (node (lf 129206509461643) (lf 119861129461846) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 828753594659684360) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 3424585) (lf 115455700910150) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 900818886352863276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 134153237331976) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 129749620490248) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 9150404814656219037748) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 1062942977796333610) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956283577) (lf 8707773006888699510796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14832378013) (lf 810727101253910544) (lf 14832378013) (lf 14832378013)) (node (lf 46734412161093) (lf 12885590080) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 8707854076080038838292) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 8117477220718175928376) (lf 13221601413)) (node (lf 1053944578863022218) (lf 1117004865827602456) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710733) (lf 107764958093380) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623227781164) (lf 972870983906312200) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9731956871) (lf 3293523) (lf 972892974139195472) (lf 9731956871)) (node (lf 16443154611) (lf 1116998268757737516) (lf 16443154611) (lf 16443154611)) (node (lf 120410953375891) (lf 1004421473555382284) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 3359103) (lf 14429905047) (lf 14429905047)) (node (lf 16845856947) (lf 12080283700) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694859) (lf 972882535221231672) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 9003074034455920082956) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 819734302656217104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 8855365006862502707272) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 990910671653404760) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 882796793409601574) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 40133852274697) (lf 3391797) (lf 1062950674377801784) (lf 40133852274697)) (node (lf 16040452239) (lf 10469343260) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 105015306240008) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584210991) (lf 101160438923272) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512712200) (lf 3277149) (lf 9003002015344788996178) (lf 10035389081661512712200)) (node (lf 101717107859607) (lf 13825065004) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748852) (lf 7231889365801174908940) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3959644179) (lf 12886237248) (lf 3959644179) (lf 3959644179)) (node (lf 105565599989916) (lf 7527172402059630149686) (lf 105565599989916) (lf 105565599989916)) (node (lf 8191345281055680184474) (lf 972885278027612228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553884) (lf 7453313349478921994260) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1318945) (lf 9664364560) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1080976068271833164) (lf 48933166964745) (lf 48933166964745)) (node (lf 958565) (lf 134153237332072) (lf 958565) (lf 958565)) (node (lf 3285391) (lf 9002839863767970807850) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 1062942977796407338) (lf 155655)) (node (lf 100617059360903) (lf 11677319192) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 9298140911126400680014) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121032777) (lf 765693303332175880) (lf 8121032777) (lf 8121032777))) (node (node (lf 24740957921293) (lf 3178821) (lf 9002983993249698086980) (lf 24740957921293)) (node (lf 11289920815357227335731) (lf 10469670940) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 122059683872910) (lf 122610042732552) (lf 122059683872910) (lf 122059683872910)) (node (lf 13577380161132323209296) (lf 6979895304) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 112161863598126) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 1062940778773078054) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 7969876222341210996748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127537679366701088780) (lf 810727101253746704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581217) (lf 119859250413626) (lf 1581217) (lf 1581217)) (node (lf 139103053766813) (lf 134155384815686) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 81370840432660) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3490079) (lf 882806687403638840) (lf 1089541)) (node (lf 7046897673) (lf 900825483422728216) (lf 7046897673) (lf 7046897673)) (node (lf 8634058123378647646346) (lf 138552827412566) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941613) (lf 91264834125832) (lf 1941613) (lf 1941613))) (node (node (lf 702640716170477700) (lf 3260747) (lf 129749620686918) (lf 702640716170477700)) (node (lf 3825639475) (lf 981883680853491756) (lf 3825639475) (lf 3825639475)) (node (lf 12396716465226540187664) (lf 747674510333100044) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880243) (lf 1062964968028782600) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966046916740) (lf 3449251) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 7896071253637961613364) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426865689) (lf 1004421476105519154) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284664) (lf 1062926485121794060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345229) (lf 79170474704912) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 119859653066816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 12818645072) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 9003074038853966594068) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 990893079265935416) (lf 2617319431)) (node (lf 59926403964941) (lf 688152) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625501773) (lf 129755190755423) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104396091621) (lf 1098971775351734280) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 3424599) (lf 990910671452045392) (lf 13892706443)) (node (lf 134702591025301) (lf 963880277192015916) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 76972794044428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 8117234002149041668108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846101) (lf 3506559) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 119858847760436) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 101162049855544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 6789167512429386874900) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 7527172381168909221904) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 8043744296414825070664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 1062968266563772504) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 972868785957175334) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2885787659) (lf 3506487) (lf 972885277557702724) (lf 2885787659)) (node (lf 12953444497) (lf 98966515908636) (lf 12953444497) (lf 12953444497)) (node (lf 130306960629901) (lf 107764957872136) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 101162049536008) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3162467) (lf 990910672257384536) (lf 1204243)) (node (lf 135801968418983) (lf 688172) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610181) (lf 1004413777510744084) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 8117333081340843999244) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 13691543628) (lf 6107389979) (lf 6107389979)) (node (lf 138550948823196) (lf 9150503894947532996662) (lf 138550948823196) (lf 138550948823196)) (node (lf 1810525) (lf 107764958167108) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 828743702276407316) (lf 16980599029) (lf 16980599029))) (node (node (lf 2214797329) (lf 131951059927056) (lf 2214797329) (lf 2214797329)) (node (lf 44535120437257) (lf 119860458373196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 666609712007053320) (lf 16443547845) (lf 16443547845)) (node (lf 3457287) (lf 882798992432857130) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 8117396152626348228658) (lf 1204357)) (node (lf 819750800901554310) (lf 918833285130780696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 981902372551442516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 909808493555515400) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217805837) (lf 3293509) (lf 1062957271447568452) (lf 42334217805837)) (node (lf 102816619602099) (lf 119857237147676) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434573) (lf 122610311200776) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541484) (lf 972888576092618760) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 1135002771931168814) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 1004413778987139114) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 76971183226892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164982626875768844) (lf 9663873040) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 138553297944732) (lf 1004421477716131914) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 945837292588253204) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 8707746009480191049784) (lf 4630585349)) (node (lf 10994736874783114616842) (lf 1116998268757737496) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51132727140427) (lf 136355548954736) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727060930637) (lf 91266444738568) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095354028164) (lf 3211601) (lf 111057654382666) (lf 918820095354028164)) (node (lf 64324987412501) (lf 100061195714604) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026216531) (lf 1004410478438940684) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 1062968266563715080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 3187075) (lf 3691192343) (lf 3691192343)) (node (lf 136352328261814) (lf 900818887158333492) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564376776) (lf 1098983324385181746) (lf 14564376776) (lf 14564376776)) (node (lf 1153058410180837560) (lf 9002956940865608237068) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270351) (lf 6715425569931664982032) (lf 270351) (lf 270351)) (node (lf 125907571875973) (lf 7600977402648716738632) (lf 125907571875973) (lf 125907571875973)) (node (lf 942187) (lf 134155384815696) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 765703203097755686) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8117513249515194957880) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 14630469656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458639373) (lf 81368088477704) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298240007368016167116) (lf 972875381952888840) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600842263877932630150) (lf 3391835) (lf 120953259130960) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1117002666804314156) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 1099000914021089292) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 6789149493632830849036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210772) (lf 10940022812) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980123835) (lf 7084387493895012302902) (lf 16980123835) (lf 16980123835)) (node (lf 121510733439131) (lf 1099000916973879352) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 765693307493105684) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 112159850332176) (lf 1564827) (lf 1564827)) (node (lf 44535120453701) (lf 131954818023496) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 122610311299164) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 801734199140040746) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597722763) (lf 3440955) (lf 909834883848290372) (lf 9597722763)) (node (lf 12886327440) (lf 105563585773596) (lf 12886327440) (lf 12886327440)) (node (lf 1062970472097464460) (lf 6375915528) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 909834881834975240) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3309923) (lf 1098999263142936668) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 14362001452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995510293) (lf 1004421474092253204) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 801717706465624076) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 117653516222531) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 68725718605901) (lf 1062972120760156228) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 8117450179329202356244) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329821) (lf 864776894657298456) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852041) (lf 9150666036628746534988) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 828739301008310280) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1062942977796128810) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 972875381953134642) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1116991671687872536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 16107044948) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 81370839941128) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136398098436) (lf 3227975) (lf 120952453726278) (lf 81000834017453136398098436)) (node (lf 102816619585683) (lf 138548935098396) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 129755190755336) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 115454224498696) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 7084369478396991160372) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603593) (lf 1004423674591936554) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775554777) (lf 909804095912099852) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572230797) (lf 7379400270195359711248) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 8043708263219759530048) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 111057654505546) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 972858890352525332) (lf 909407) (lf 909407)))) (node (node (node (lf 172037) (lf 3457321) (lf 101162049650744) (lf 172037)) (node (lf 129204361715851) (lf 1117002666804314136) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551710789) (lf 105012756471820) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 882798990016725000) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301739535) (lf 3162451) (lf 8707854105766852788298) (lf 5301739535)) (node (lf 11363716797751741530132) (lf 12482723884) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102158438002440724053245970) (lf 122604942393356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 129749620686856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 927840484922605620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16644776136) (lf 122607895101496) (lf 16644776136) (lf 16644776136)) (node (lf 8389615675) (lf 8707854071681992327180) (lf 8389615675) (lf 8389615675))) (node (node (lf 778267) (lf 810727103401459728) (lf 778267) (lf 778267)) (node (lf 8412634141899923931268) (lf 112163608428616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 122609640210514) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 828753597881057318) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 91269532598407) (lf 3277107) (lf 8707836081472738623544) (lf 91269532598407)) (node (lf 11745452175) (lf 16912449560) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871749) (lf 105014500835336) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1098976173398310920) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10035172900632860393480) (lf 3539291) (lf 134148204068944) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 981896874993221676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 1004400583371014164) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513076) (lf 8117315066942334484492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (node (lf 12953493661) (lf 7527136373262611120182) (lf 12953493661) (lf 12953493661)) (node (lf 120410684874907) (lf 1004413780731969604) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 801722102230433812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 8043708236831480463376) (lf 1826967) (lf 1826967)) (node (lf 48933703852103) (lf 113263388508236) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 1099000919389798492) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 7969822195638356869162) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 3350935) (lf 107759119499332) (lf 11476787339)) (node (lf 131954281660560) (lf 900805693018800156) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523139655) (lf 122609103093768) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 990899676335603720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 16912449580) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 122605479460884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 7969822179145682452492) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 14362632278) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 138550679928886) (lf 1564855) (lf 1564855)) (node (lf 51132995575837) (lf 115455096930374) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050861) (lf 972858889278636052) (lf 17249050861) (lf 17249050861))) (node (node (lf 1400995) (lf 98959536521240) (lf 1400995) (lf 1400995)) (node (lf 14497161412) (lf 13825114190) (lf 14497161412) (lf 14497161412)) (node (lf 16577781927) (lf 76971182751752) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 93465468338218) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 990885383489945642) (lf 155653)) (node (lf 3691372583) (lf 5637505048) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1062926485121237000) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 9002956971651933814852) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 112160655638556) (lf 63225878454323) (lf 63225878454323)) (node (lf 100949364644900102929465358) (lf 115455096930312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323242088) (lf 115454224416776) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 102266258800686) (lf 35737953558553) (lf 35737953558553)) (node (lf 103366625961301253300994070) (lf 972868785353195558) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 882782497476739084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143888187405) (lf 16912769148) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705568800) (lf 12482936890) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12839492372788972978204) (lf 6980100166) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980484317) (lf 945837291111841812) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1098976173398753330) (lf 1597579)) (node (lf 466953) (lf 12214255640) (lf 466953) (lf 466953)) (node (lf 8634058124478226456770) (lf 8855419057754612645974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 882796790993436680) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787525) (lf 3162443) (lf 118754235842630) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 918833285130780716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396716465226540220488) (lf 134148203995144) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16443662547) (lf 134148203872264) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 3375481) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882073) (lf 1062972119015325738) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641107641) (lf 972854491232206860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537312397) (lf 900799095143497744) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115943860034904130) (lf 1116998268757901376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827031) (lf 122609640030288) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 9003001981259928535060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 909828286778523704) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 13825064984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 122609103093823) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091627) (lf 990885382684229640) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3342675) (lf 990907372917112912) (lf 11745239183)) (node (lf 134702322573461) (lf 918844280247222316) (lf 134702322573461) (lf 134702322573461)) (node (lf 133605092909203) (lf 990868890211549196) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 666609716033650700) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 963870385950048390) (lf 3383707) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550758555) (lf 1080962874132299828) (lf 12550758555) (lf 12550758555)) (node (lf 104576584825608357357961290) (lf 1004421476508172344) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 6567788569145960087572) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 100065222246416) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 963880277192114248) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 1004423677678944344) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 91266445000742) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4899086345) (lf 3359031) (lf 1098979471933636664) (lf 4899086345)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 122607492284424) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 945857082320945160) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 3342685) (lf 1062964968028962898) (lf 9731956877)) (node (lf 135802102669479) (lf 1135020364117164076) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133264076869) (lf 81370236370964) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 765688907164893196) (lf 2023543) (lf 2023543))) (node (node (lf 6107127827) (lf 13423108168) (lf 6107127827) (lf 6107127827)) (node (lf 138551351525556) (lf 7896107283534492270646) (lf 138551351525556) (lf 138551351525556)) (node (lf 9224371956933029675162) (lf 1004421477313478724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675347548) (lf 828743700665794580) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214830105) (lf 8043744265628499492880) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 1135019264605585484) (lf 57729259986953) (lf 57729259986953)) (node (lf 827461) (lf 134148204068959) (lf 827461) (lf 827461)) (node (lf 3293443) (lf 882798990151155754) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375385) (lf 1098971775352242218) (lf 9518817189505810874372)) (node (lf 127005875364007) (lf 819754091852234776) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 131955220676686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205487820872) (lf 801722100888010760) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42333143965709) (lf 3195205) (lf 990899677141106756) (lf 42333143965709)) (node (lf 11289920813158069854226) (lf 1080949679992766492) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1071978770998050958) (lf 120952453586952) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132188991568) (lf 129749620408328) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415255) (lf 1099000915765919782) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 8117450174931155845132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478164982626875818004) (lf 864770297587499024) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2105537) (lf 131953878499386) (lf 2105537) (lf 2105537)) (node (lf 139103053652125) (lf 122609103142986) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056879) (lf 1098959680724140052) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3522847) (lf 7748515317645549535288) (lf 872488965)) (node (lf 1333122668064718856) (lf 918839882200645656) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8634058124478159274122) (lf 131956025983066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712109) (lf 945847186716147720) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7526974222789667537028) (lf 3293515) (lf 134148204068934) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 12080021548) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716465226405969936) (lf 765688908842614796) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16846315731) (lf 1098993765584617480) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733704834072708) (lf 3473785) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 105565196386356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426767385) (lf 105015306682418) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854497302812229816) (lf 1098955282677628940) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117288054694580748428) (lf 9664036880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 131954281152576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 6980100176) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 6789167522324991524902) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 101162049732664) (lf 4764803079)) (node (lf 7315234829) (lf 136347495596056) (lf 7315234829) (lf 7315234829)) (node (lf 51132727140365) (lf 105012755791880) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057823949) (lf 828760191729549320) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 3490135) (lf 118754235842640) (lf 11745222791)) (node (lf 16443154581) (lf 981894675969933356) (lf 16443154581) (lf 16443154581)) (node (lf 1089990970752647314) (lf 122604942589964) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641320629) (lf 666609717644263436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 48932092846089) (lf 3539327) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 131953475846196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825607806998102042) (lf 122607895380024) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250171) (lf 7453250299084138692628) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 900799095949033488) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 117661166649416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1062972122102333528) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 990883184466690086) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 5033271307) (lf 3522871) (lf 107759119417412) (lf 5033271307)) (node (lf 16174817455) (lf 8855247889082935050268) (lf 16174817455) (lf 16174817455)) (node (lf 1062970472097464516) (lf 107758515421192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194319) (lf 1062950674377408520) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3195235) (lf 9003002018643323879512) (lf 3422724115)) (node (lf 135801968320663) (lf 131948912214060) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 122605479264276) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 765688909446594572) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 13691805772) (lf 10537361555) (lf 10537361555)) (node (lf 138551351476380) (lf 113261912113206) (lf 138551351476380) (lf 138551351476380)) (node (lf 51133398294605) (lf 107759119622212) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180253) (lf 8707691946493453205524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362346521) (lf 136349106503696) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745221) (lf 131955086458956) (lf 57730333745221) (lf 57730333745221)) (node (lf 134156258156740) (lf 747674506507681800) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178765) (lf 8707746001783609655338) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 828760194950823986) (lf 1335429)) (node (lf 1035927981531652258) (lf 963869282075574296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 14362001492) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 81369229328392) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 1098986069003403332) (lf 81000833945388945089052676)) (node (lf 100617462112403) (lf 9150566931048665137180) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 12818645000) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 111057654333448) (lf 1990771) (lf 1990771))) (node (node (lf 83417800140907063963435012) (lf 3506545) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 117659421818926) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101206) (lf 122606955659306) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 113643491687329514818043960) (lf 972854491232124940) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361557) (lf 1116971880478343184) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 1135028616763637916) (lf 990902975072010314) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007711) (lf 8707809040083765051412) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 9002893914660080746552) (lf 1409392645)) (node (lf 10994736881380184383498) (lf 109956800512024) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 59928820162635) (lf 138554572243056) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 1062940778772611080) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095555379332) (lf 3244369) (lf 1062960569982255178) (lf 918820095555379332)) (node (lf 3825639445) (lf 12214255660) (lf 3825639445) (lf 3825639445)) (node (lf 50033618214931) (lf 76972189859852) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 120953259130888) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261812) (lf 109963242962996) (lf 136352328261812) (lf 136352328261812)) (node (lf 16644776150) (lf 1099000916571226162) (lf 16644776150) (lf 16644776150)) (node (lf 2056315) (lf 972854492306014220) (lf 2056315) (lf 2056315))) (node (node (lf 778273) (lf 7379508356586416799760) (lf 778273) (lf 778273)) (node (lf 125907840311429) (lf 918844280784126024) (lf 125907840311429) (lf 125907840311429)) (node (lf 13060808272824844976194) (lf 1004421478253002834) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2023615) (lf 8707628905994274553894) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79187223900077411688054791) (lf 3506479) (lf 945857083797553208) (lf 79187223900077411688054791)) (node (lf 11142328850567594819598) (lf 1135026961187029016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 105013292728328) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 990889780730806280) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3440987) (lf 1062970465587003472) (lf 1187857)) (node (lf 65424633258023) (lf 1135017065582231596) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610195) (lf 1004393986301149204) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641205941) (lf 7231871351402665394188) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252196339615170568) (lf 1335340) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550840477) (lf 7527109351664846848054) (lf 12550840477) (lf 12550840477)) (node (lf 138003542139083) (lf 107758515437636) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 8707628896098669903892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826971) (lf 8855355968876922372112) (lf 1826971) (lf 1826971)) (node (lf 48933166964805) (lf 136352864600136) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 1062970465587028060) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 7231952432688632627242) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10403029131) (lf 3473723) (lf 8707773037675025088580) (lf 10403029131)) (node (lf 16107700398) (lf 9150449837458353291292) (lf 16107700398) (lf 16107700398)) (node (lf 8707854107422429315212) (lf 14965850120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 107757508788232) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3342691) (lf 9003074078436385194076) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 14630469676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045589) (lf 990873288258060308) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 1335380) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 119858981978166) (lf 516143) (lf 516143)) (node (lf 51133398229021) (lf 1099000917779185732) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 882786897804951572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12953329809) (lf 900805692213133336) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874249) (lf 9298276018015710412876) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 882782497342062600) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 909820590197129258) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 97863514849330) (lf 1335431)) (node (lf 466983) (lf 1135006070465789976) (lf 466983) (lf 466983)) (node (lf 120410282221707) (lf 16643981396) (lf 120410282221707) (lf 120410282221707)) (node (lf 15906726059) (lf 1062930883167813640) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3260743) (lf 6979977286) (lf 86321394720907)) (node (lf 133603213631667) (lf 900815587817930796) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 129749620613128) (lf 62127843418185) (lf 62127843418185)) (node (lf 7718199347) (lf 118753162035208) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 3277173) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 7379517383576880857140) (lf 8120705081) (lf 8120705081)) (node (lf 66526426882133) (lf 105014769811498) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554745) (lf 7969903243938975268876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14832345243) (lf 702640712344371216) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 113262583201856) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 122609103339594) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8707836061681529323540) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3522857) (lf 1062950674377523256) (lf 4630683653)) (node (lf 837765199679471754) (lf 112155823800344) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 105013293342740) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 93463186325512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154239495) (lf 3195219) (lf 1062960569982451786) (lf 3154239495)) (node (lf 12416622771) (lf 900825483422728236) (lf 12416622771) (lf 12416622771)) (node (lf 102158438020455122562727954) (lf 945832893937762316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867061) (lf 134148204068872) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957843482) (lf 113261777895476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 1004413779926663224) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9003001976861882023948) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 98965710602256) (lf 188431) (lf 188431)) (node (lf 1026930679425286276) (lf 9298077857433082495048) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 1062964968028889170) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 8707691956389057855526) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 990893080071340088) (lf 13745036271623)) (node (lf 16040452267) (lf 810733698323677212) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 122606686879752) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399366860) (lf 882806686598234120) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10035389073414974177288) (lf 3178845) (lf 8117540285406610391122) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 13690830892) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 828743701672427540) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863540) (lf 747674510937079820) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1946378259) (lf 12080144436) (lf 1946378259) (lf 1946378259)) (node (lf 16980123829) (lf 864791189650931766) (lf 16980123829) (lf 16980123829)) (node (lf 138003407855771) (lf 122608700489796) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 801722102901522452) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 113259361976336) (lf 1564815) (lf 1564815)) (node (lf 57729796874311) (lf 963882476215369804) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 129755190755432) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 8117396148228301717546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3375425) (lf 1062957271447371844) (lf 13624270987)) (node (lf 16107700368) (lf 8043681221830785957916) (lf 16107700368) (lf 16107700368)) (node (lf 61028331806795) (lf 12818448392) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 107759119400968) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1117024657037197356) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8117396131735627300876) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 14362894422) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 105565599039546) (lf 1564847) (lf 1564847)) (node (lf 68725718556701) (lf 122609640030278) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050845) (lf 81370840350740) (lf 17249050845) (lf 17249050845))) (node (node (lf 1466531) (lf 100059182366744) (lf 1466531) (lf 1466531)) (node (lf 14497161412) (lf 1080977167783460942) (lf 14497161412) (lf 14497161412)) (node (lf 135255904018598) (lf 945832893064773640) (lf 135255904018598) (lf 135255904018598)) (node (lf 3457297) (lf 1062942977796210730) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 8707854088174666743850) (lf 548869)) (node (lf 6912598055) (lf 360472) (lf 6912598055) (lf 6912598055)) (node (lf 50033081294923) (lf 119860592590926) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121098345) (lf 1098955282677071880) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3522881) (lf 8117540277710028996676) (lf 1155085)) (node (lf 63225610002451) (lf 113260167282716) (lf 63225610002451) (lf 63225610002451)) (node (lf 131405532717199) (lf 122609640030216) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488510992464) (lf 118753161953288) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 105564793733166) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151126) (lf 105014501376038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 7453367388276404027404) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51129237020685) (lf 702640708586242064) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253865320480) (lf 1135009369000935482) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 139103053766861) (lf 14966128710) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345131228) (lf 972858889278717972) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3440927) (lf 882806686732550200) (lf 1335443)) (node (lf 860217) (lf 1116992771199516696) (lf 860217) (lf 860217)) (node (lf 8043708269824413548682) (lf 131955757547606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 91264163037192) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479126669) (lf 3195211) (lf 1062968266563715142) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 927840484519739436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396576851988690042896) (lf 134155384815624) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662515) (lf 990907372917112840) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 3408249) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 7379562419573154644020) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 1004413779524010034) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956054201) (lf 990868890010124300) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506572181645) (lf 918813493921415184) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 8043744292016778559552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827023) (lf 122610042732624) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1062930883168501780) (lf 2105535) (lf 2105535)))) (node (node (node (lf 107762072780933) (lf 3375405) (lf 8707773031077955321912) (lf 107762072780933)) (node (lf 3020251149) (lf 1117005965339246616) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 120959097626716) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 93465468026888) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892722831) (lf 3424597) (lf 115455700910160) (lf 13892722831)) (node (lf 12416622741) (lf 927851479636181036) (lf 12416622741) (lf 12416622741)) (node (lf 1089990970954113218) (lf 1004423672578670604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434528969722038816768052) (lf 7748299120674179547148) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 3408255) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856939) (lf 1135006070466052148) (lf 16845856939) (lf 16845856939)) (node (lf 104575551798932480008470554) (lf 1004423675531460664) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 7231871355800711905300) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 105562780467216) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 13422461000) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 118754235899992) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 909818391173873702) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4899151881) (lf 3424567) (lf 9003074058645175894072) (lf 4899151881)) (node (lf 131403384938639) (lf 7379508363183486566428) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 105015708942344) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 972878680487821320) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3318163) (lf 1098993765584797778) (lf 10805715085)) (node (lf 135802102669463) (lf 117653516222508) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672078421) (lf 122605479182356) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147507) (lf 765688907835981836) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959644171) (lf 13422362691) (lf 3959644171) (lf 3959644171)) (node (lf 1135012671697354908) (lf 109963377180726) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9224371956933029609626) (lf 990899676537126980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498824900700) (lf 7748461254658811691028) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 2214830097) (lf 117657408552976) (lf 2214830097) (lf 2214830097)) (node (lf 48933703852101) (lf 8043744298613848326220) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 134155384815720) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 882798990822244394) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 9003074050948594499626) (lf 1106053)) (node (lf 127005338427527) (lf 864790088797028376) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291179273090748661770) (lf 136353267253326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 828743699054886920) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 3227973) (lf 8707854102468317904964) (lf 42334217707533)) (node (lf 11289920815357093109778) (lf 1134992876326518812) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130856783569038) (lf 120959097602056) (lf 130856783569038) (lf 130856783569038)) (node (lf 16175194349) (lf 134148203790344) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074117) (lf 3441009) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543157) (lf 963865983540953134) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568621101266) (lf 882798991828877354) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 113643749955258445950943320) (lf 882782499758440460) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164982626875817996) (lf 927820693310210064) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953526433) (lf 138550948364346) (lf 12953526433) (lf 12953526433)) (node (lf 138553297944780) (lf 945866978798223434) (lf 138553297944780) (lf 138553297944780)) (node (lf 1056863) (lf 7969939277134040809492) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 8117450199120411656248) (lf 1409359877)) (node (lf 1400875) (lf 927847081589604376) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 136354072559706) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 972868784883023880) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918813498284261508) (lf 3490127) (lf 972888576092667978) (lf 918813498284261508)) (node (lf 3557187605) (lf 1135006070465789996) (lf 3557187605) (lf 3557187605)) (node (lf 1728595) (lf 1004400582834143244) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 990910671452045320) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966516703364) (lf 3506553) (lf 98966516703364) (lf 98966516703364)) (node (lf 1116998273120780468) (lf 9150449850652492824628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691760790363645214744) (lf 97863514972210) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1121531563521802424) (lf 8117513225325939146764) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 270363) (lf 1134986279256424464) (lf 270363) (lf 270363)) (node (lf 125907840344261) (lf 136352327729216) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 14966128720) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 765703201487142950) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617368583) (lf 3408175) (lf 1062950674377605176) (lf 2617368583)) (node (lf 1351139264859291660) (lf 138546787287064) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59928820162573) (lf 76972189384712) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 909824986230177800) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706439) (lf 3211609) (lf 1062968266563715152) (lf 13892706439)) (node (lf 1098979476296319124) (lf 13422362668) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8929206034056095482002) (lf 1062926485121916940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576181) (lf 8707529812508821061644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84626873552489231146975240) (lf 10939924496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953542837) (lf 136351522422836) (lf 12953542837) (lf 12953542837)) (node (lf 121510733439179) (lf 1062972119954849848) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 7969759133148945661972) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 109960827043856) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 8855401035659521736776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1099000919121363032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 1062940778773151782) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2885804043) (lf 3359035) (lf 909834882237677636) (lf 2885804043)) (node (lf 16174669969) (lf 102265050841116) (lf 16174669969) (lf 16174669969)) (node (lf 990904631520952460) (lf 122608700391432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 1098979471933243400) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3228003) (lf 1062968266563846232) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 136347495596076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 945837291984273428) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 9002776796880513089548) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 13825761358) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 963870381587464246) (lf 532543) (lf 532543)) (node (lf 68725718605909) (lf 122608700686404) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599021) (lf 7748515297854340235284) (lf 16980599021) (lf 16980599021))) (node (node (lf 4362346513) (lf 138548129792016) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 136353133035596) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 765688905285599240) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 93463857643562) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 8707691962986127622194) (lf 1597573)) (node (lf 1035923583015338118) (lf 12080021528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 1080981565829988436) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040960235) (lf 945837291111350280) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 111057654333510) (lf 81000834017446539126980612)) (node (lf 133602945179827) (lf 131951865233436) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434569) (lf 6980100104) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679251) (lf 1062960569982205960) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639541) (lf 119858445107246) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951382) (lf 1004418177033715754) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 76972793839628) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230805) (lf 6641530507245635469328) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 9150503900445091135552) (lf 614467) (lf 614467)) (node (lf 1135028616763637916) (lf 1004423676739420234) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959)))) (node (node (node (lf 106501) (lf 3326245) (lf 101160439038008) (lf 106501)) (node (lf 102816082649227) (lf 13422362648) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388921869) (lf 138555109113976) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 1098969576328445960) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3293521) (lf 8707836091368343273546) (lf 1171471)) (node (lf 7852204085) (lf 1116992771199516716) (lf 7852204085) (lf 7852204085)) (node (lf 102158438020456222141603906) (lf 909804096918732812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 1062970465587003400) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838659591) (lf 3375485) (lf 5838659591) (lf 5838659591)) (node (lf 1531963) (lf 918833285667848244) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 1004410481391730744) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615723) (lf 8707836057283482812428) (lf 8389615723) (lf 8389615723))) (node (node (lf 221207) (lf 7527082309176361648144) (lf 221207) (lf 221207)) (node (lf 1026932878649893058) (lf 7896125307828606435400) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 1004423677276291154) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 828753596270444582) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 9002956965054864048184) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 16107044888) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59929625468941) (lf 81370235961352) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994218402152652) (lf 97863514603528) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361898505) (lf 3473755) (lf 1098999263142838352) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 112155823800364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 765693306889125908) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461493) (lf 747674508655378444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84628054252200188107210760) (lf 548908) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980074677) (lf 102266795671606) (lf 16980074677) (lf 16980074677)) (node (lf 121510733373595) (lf 122608700407876) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 6789203541226405904404) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237135) (lf 927820693713305616) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 138551887888456) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1062972122370768988) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281792) (lf 7453313361573549899818) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11476770955) (lf 3506491) (lf 972885277557784644) (lf 11476770955)) (node (lf 16107552912) (lf 7527172387765978988572) (lf 16107552912) (lf 16107552912)) (node (lf 1062970472097415308) (lf 111063492804616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 945863679390810120) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3178857) (lf 1099008059235991656) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 16107044908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 1004423673115541524) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 7453313345080875483148) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 688195) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 68725718605853) (lf 111057050353734) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050869) (lf 9002893894868871446548) (lf 17249050869) (lf 17249050869))) (node (node (lf 105563922071696) (lf 10469212184) (lf 105563922071696) (lf 105563922071696)) (node (lf 57730333745161) (lf 963883575726997582) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 76970511663112) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 9002920928561263624234) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1098976173398556722) (lf 1597575)) (node (lf 319497) (lf 864791188308672536) (lf 319497) (lf 319497)) (node (lf 129207314800843) (lf 16912449620) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1098959680723648520) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 3293511) (lf 129749620490310) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 11677319212) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 129757338238984) (lf 44535388905489) (lf 44535388905489)) (node (lf 111830139851395719213236274) (lf 120952453726216) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 83418980840616371656237060) (lf 3309941) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524816023577) (lf 7896026217641687826484) (lf 66524816023577) (lf 66524816023577)) (node (lf 48934106603545) (lf 93465468461098) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 8117477196528920117260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805813397) (lf 8043483056850111528976) (lf 10805813397) (lf 10805813397)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 1062960569982378058) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 9002983966861419020308) (lf 2105595) (lf 2105595)))) (node (node (node (lf 565253) (lf 3162411) (lf 909828285167910968) (lf 565253)) (node (lf 1053944579064422562) (lf 981896874993221656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625469003) (lf 105015306608690) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630434348) (lf 909820588183601160) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5301985295) (lf 3227987) (lf 1098989367538286666) (lf 5301985295)) (node (lf 101716973740181) (lf 918839882200645676) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438020456222074355730) (lf 1004418175020449804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528305913909) (lf 1099008059235991560) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 3506557) (lf 12282159239) (lf 12282159239)) (node (lf 12550824107) (lf 9298086853637220974644) (lf 12550824107) (lf 12550824107)) (node (lf 51133398278219) (lf 122607895183416) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 1062926485121990668) (lf 16980599027) (lf 16980599027))) (node (node (lf 778263) (lf 8855247882485865283600) (lf 778263) (lf 778263)) (node (lf 1026932878448541828) (lf 927851480038883400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 7453367402570055188518) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1677795335) (lf 3326259) (lf 8707854095871248138296) (lf 1677795335)) (node (lf 11745419407) (lf 900805692213264412) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629963) (lf 105014769303560) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 101159767834632) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512728588) (lf 3195229) (lf 9002984000946279481426) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 1117004865827602476) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 1004403881905946644) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498612) (lf 8707610877302113878028) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3959660571) (lf 12215148598) (lf 3959660571) (lf 3959660571)) (node (lf 16980123805) (lf 105565330604086) (lf 16980123805) (lf 16980123805)) (node (lf 138003407790235) (lf 945863680263340100) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227619436) (lf 801722104512135188) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1826959) (lf 9298086833846011674640) (lf 1826959) (lf 1826959)) (node (lf 44535120453641) (lf 981896874993287244) (lf 44535120453641) (lf 44535120453641)) (node (lf 893029) (lf 129749620686943) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 828755796904312874) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 3408193) (lf 7969939303522319876164) (lf 11476885643)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 6375997448) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946257) (lf 1062957271447273480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 3178861) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 1135043453861691436) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106587207) (lf 1062972117538930708) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 828739304229896204) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618171440365453450) (lf 14631067738) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 7527172404258653405242) (lf 1581121) (lf 1581121)) (node (lf 68725718491165) (lf 120952655151174) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664527069) (lf 1098959680724058132) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 434221) (lf 105557411594264) (lf 434221) (lf 434221)) (node (lf 1646788) (lf 1135020364117213262) (lf 1646788) (lf 1646788)) (node (lf 8121032807) (lf 972854491231649800) (lf 8121032807) (lf 8121032807)) (node (lf 3490065) (lf 8707809052178392956970) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbe1bd82ee85e70dec17942a783fa0a9a150c1fd05410a960fe82a4848b07ec1224429873a10a2215c39d085513361cf84cc8a1f169428745118b4a144290fc66d222115a62d185688acb168c2b245638b46158a2b3c5a30acd477e1cf91dea3af07ec8eb51418b4a45028bbc1fd22ed45461bd9150a43b011488c521b88ca196a90cc1a9025120464958810904b20940e14839925620e290bc86b119b23a446648679256219a90ac05703c1484e36383ab1126247a908c25b00f60902907c809123d48362fd872a91f317a447c520b8c8a192c2e7520982f604ba133c7bb04ce07822e1c0cd019200a21d5c3930755007e2e1801f042d481e8fd869296b32d6426a84ef09d63dba5accb5909c6137c7b84b599f1e13dc83f4a2196b20c6c5104b5994560c245ac44cb873e132a902c4e32101480e0bd80c103c120864448820a40305ac39e84b10a9147fe295851d14a147f68448f9b09e643aa8fdc66b0cd2173a494c92b125147e6190830b063a287a8fbc259047d47d642b888aa3e73ddc84584d7210947c67d2909109c2438a8f2c7a10f521e1a265c6b109952d865b091e4a3df169437e8514a3db34046e084e11ae9132e08184caa3d715c461751e98f9a45ec8ee85cea293010c8a451e78c2601ac2da823311ea211643d8844877f11641df4b6186360c245b051e5944e0c0c5195101a20212c461451e381f213328f0c5a50a69477e2d185a5098d47762fd85f90f75476e1cf80f9099545ee3e6917aa25b0e7c2654a2194420c0c515484da25a21328ecc0b904a9475e31380830485475633b86730b9d0e9e1c983a6a3a701ac11a51d1939629dc0458ac4a39f473c84483e520d5473e1f783d92149443e2968bcc9df714942918bd49d933b240a681491d853b2677d81471d912cbe597910f1e1a10ec79d510f965e443c21c8f10a21f10fc597cf231e3e11447834b23889a112421b9070963720fc3f64a1b9c723d2c0a48fda941b443c5068a1b16360c7c5914a1b860a0c345974a0da21e286c5068307141d47363d4879f0e61472e3e08760a393110421e908ea38f00e48e151c580e208d28e1c5dd0759224e4738892a38303bc01d82b909c6450c89ed13d0235202647388089d4f1e0c36e480b90f6202a73dcea71d72137c73d51bfa37e13d426e8eaca37f3a9c2718eb8a37b16fc2e08750a37716e42dd8750a373044c0c651b78f5e1eac3d4820d05ee075c13451b58f5e1eac1078268a367198c1ba80b904a546c63e18384a35f0e4c22385dd075146b612c8e4aa2bf01ac8af51ab8bbe184c0359159046646a641f882ea34f463c3e587baa34b01c411948579266215a8d1d1a30c6a18dc5f851a395ba18cc57d51a1818e03a28cfc5cf0d96194a8cec103099d0b661b982d8a33700cc1d4519980f2109a8cbc17302de109a8cac5a50cba00a40b681e0a32721f48c8c9451099072e0e581dd01d1206649d8818a31f1d0439f85ce816b187c33d40b18162004405a421783f2085a8c6c0790851462e73a8ea308763a428c4c1b901bd461e221843b1e1112362d380d10919461603c842aa0fb461483e84531e55461622884571e11460e79390d508aa41e28c0c373040a198c12a81bd05b545fe39e816b067545f61bc874d22f719a43dd51798b460de43a787baa2ef1ac408182a2a2eb1a842e786f30dbd45ce15984f701da04728b8c5f700a60f3a8b7d0590452399a8b6c1810a7a45ae3a98596a2d301040d281248e671d143dd472f8e661e843975167835602ca8b2c7cd0f0d458e06a80aea2c3240c418515f805a113c06c8096a2bb16d447f893311d5456e3ad84f50d91456601b824d0401455e309824b0c7945561a281e0a2a7223c481c92312054546380814305e5453e304863c914b2294499888aa29b178401e84f70759452e2e585bb2293119c1df51478d5e1d3c152514589c603bc08e51438bc60ae410051418e02050c289513f823a44f641988079212201a89dc8a512661fb289cc1570e2e44de40a88e9125d44d61b981330dda0b6c38b8865128a2492097c7430ac904a609780130251190e03b80aa800f10d4003463f8c8616ac31f51338c2210fc320513180ee0964120511f81ea03cc0f0448d8cf212321dcc39b077144360fe82c52219001e0038003223d44be2d3848c913f239c44f512d928a242a895c9331149225e1cd83be8fb71f6c44b51198736446241fc933107d44a61639124a24f2264453512587120cd2891c0031183184c11947e38fc62302000c007000244862f983cc91f311941df47df8fbe23e242dc7e310b522663ef8898a23f1844207511d9152248c45f43bd87360ef2421c7e71085446e32088a5126623fa88cc5eb077d22b607b812c8fcf1f9c4564841924621023fec9130ff9445e0f880a30359197609e81410051196632e85b90cb1445609f813b0051444e3a181730ac944462d1841509190e1e1b78386857f0afc07b82a28dc7022c06d46dd8dc616ec36e510fa21e444418c8301143d44468878b6105fe28ca887c31305f60c44513426583f2099411e510d81ee1a9c151505789e2136482b510b87ae0fbc1f68e86a213125c5ed5107893e12444ee5105893a124c5e0510380ae01640f05101985e147461150f9808643e287fc041025943f626984e51f2143ee018803b006e37aa87cc45d077d) (ReplayFast.packedGroup 6 0x4b040bb829ea58f179c36d52c1a2ee4b0415052c58c4a090a961c7390ec5495e92b8192a28f0a948a386b10ac94b063578564a57f050c28a525590da1e728d9c2312366495419e52bd8dde0b6295dc41d02f6159a95cc415256f1e7c3d192b58ace4ace0e8912ea56320840c7525590e2213a3f5c15f0e7649540c747e590221faa025c04b0bea1f92957c8210ec14ab602080aaa55705842a452a983a2159a953c04311f14a9688f812aa5473af4950c2271cdd4a7e4088881070948f63a1923ca53b20640c7529b8c9e1a4a94cc5b90b8e1b7a94bcea1044238aa0c5c10d03154a562588544a5270e1c0c79291903e22120b7c0a3232905b60b6816f0051476e099815690031a948ed46878c120194343880101c54a3e0f082e904d1242e4858688a51b11d4945c5eb0dbd4a2632092878fea241a942c6f90f75121633384848d571aac3dd52838cce094a940c7d9105e080293fc7b104d149f60af873b067949ee30e823ea4f317ac1de52778f8649d61c392738ec649c648c887ea4df08c419e526d82e648f2935c0430771496e3e4925aa4d3055c40887faa4cf20dc44a5265870a498e9118156a4c3445417a525f8e9e15a292ec3872462037a92dd23724b3245c3445257903620440a9481791a2205a92ac763104320844a04ee7849a3b9a929c16b0e7a0cf2774cee9049a400a928c16b0a9546268c4818ea49f06bc19e524d8bd20eda925d231070d492609a8156a48f1f0c1c3480f901e0542922c1730acd490e0e880e8a48305842bb87390a9548fe1148ea2a47b10542b3523b882a1232901c90b232221bc9018252a47305f43a785668d1b04340c646878d1a1e34343523783d248d63e48386a46719bc34952318ffe2212917c48d04ed48b6488868aa457057c0c7522980f202ca913c7430acd245e4438916a44b0634407c819101d488e40a8884a40706e419e520182c21ce42588548a3f30e241b651f78cce09528f9c0e30ffa20728f4c7e31121476639c8548a39324643b151c7814e06b28e1c845105546c623b8471082a164a8d5c13502a5469670e8f6d04563e9a3f2c7e51051467e06f86891003200448b519b8cda123a8c3c9090b69460e3368692a2f702ec07051738206457e35882a4a2b7003c00d812ca28707e48f4426786fa099a89ac5e7233d44068ff9100a2632d648f95121861a44d283ec5db22b52d8683e91828dc7079c371494d8b46480a4a5c59d2401252622191c8928f11548e347418e8245ea4a2c1f923ed0efe1ce83be92870dd48ec493ba3f22d8249cc36f236124d61c991c2926709348d5492b8726466a491c61523492476125915e92270e5489048e98076450a473c435230d236601e9172911307ec898425386ea094a209c39708250f261ca83c8879f0e541e742db86e60b6a12ac37504a9103e1cb840e85af0dcc16b433986e20ce212bc37504ad0e161b7838487070dbc1c1438186de0e021d4c39307510e961c983a4875b0e4c1d644bb873212ea1e5c39507950f361ca83cc896f0e6425b44bf873212fa25cc3990971151e2ce85468a9716742a544858b4212122a2c59d0a89208e4448822910f22244434879911221e2436c88910d920f6444883c9003222440041c391d2070a40fc8e9103d22be47488ae90f723a446c47ff91d21ffa40ac8e91029003643d800c906f21ec41b47f590f61fd242fc87b10bd1f9647387e4916f239c45b47f391ce1fca461c8e71185015648980549223244c48848539226214a425c913109520ee489883a918f24ac46348cb9256232a451c92b1145246649d893891a724ec4694871927621c2431c93b10c5212649d884891df251447747e9928a1fa2468c94511a121be4a2886e90cb2514432490992122472471c90911c5238649188e0916b248c45a48a9924622a23f7c9230fdd233e49a88ce916724d4459482d926620b23ecc9330fb122ee49988ba8f3b25343ce48f5928e1e72479c94b0f3923c64a4879c91df250c3ce469f92321a7a2dac8f10b6923b647785b491d723b42da482d91d616d2415c8f50b6920a647985b4838720ac0e148279052070a411c82d03851fae41381c28fd3208c0e140558fd60152006c7e900191f963f2800c8fc31f8400647dd8fba00323ecc7d90019488623b842aa423011444b433b86e20cea19ec371067915362ce854c8a9316742a445038b3e140a283c59f0a0d14162cf8504a2131274884440d872e1032208c3970821102e1cb840a897b0e6425e50fd89da43f2904c1fb242123e61cd88f8a3c7168c904412f8b4604ba8a4c39b229147161cf91e2a36b18548e240cd819a46d28cbc39d232d46661ce9198a33b1ac48ce5185873a46128a6c393229945662ef9158a28f07f48a3517f86e245fa8c6c39d231945c61ca9170a297010c8a551138b16444a134c37d04d108f60fd823c848307ec120423f83f608fa87cc39d21f10eee1cd83ba8ac3168c2b043b787360eda216c39d0859109e1ce8426884b0e7421242bf83fa0afa245c5a7091512262d38488891f169c24742f186f60bc217ac37b05e90bde1bd82f6898f0e7c263434d86f20d3210cc1f9043108560fc8214843707e410d424383f6090a132c07b04c90a7e0fe829e854707f415144cf873e133a264c39f0991084e0fc82128a2f169428b45158b4a1452289c5a50a25)) (q (ReplayFast.packedGroup 6 0xf7c23d936d1a3a01c42078c5b06f60df4453889912260f32144c2830512177c2348ddc8b57325466493591bba4d9c2d59364a6cf33249b593591bba3254018828318b64d9c9b68d1d0c2a366422d82871ad608049339362a6db319c62d536b98b6091c9b4cc671a394d966c1804d050610bc2d4828908b636ac6cc83df08f601b49b283cca6cf4d646ee8cc9192a00c462d9367050e08029b3cd83050610bc41788352256224c9b18d6b08b636ac6cc847b00da103a9b1c031050610bc6bc83a8a6b318ac9b151278c26184468e93591b31001e1f283dd18f9000623d8007224e000299dc1cb26754d96893840ea6c71ee43d3837d06ee072c349827aa6b7003c1de534586fa0ddc13a53418d4a44b26bcc3d907d635e2699c89f1051328e2df865a98cf0de41bd837d18c708fc9a0823c85074d1414182898bb217946b54283a68a316c1418d831ad632541ec81dd06f60df41bb8213042a00642df8275233610a46d583ff1b3211ec2188bb28507316c9a28d3305060a1c14482270452319a144cc5b268a0a2411482c919450a261448b54922717bc10a4289807e0e4c1bc837b06fa08a4109821505124d6c00780190b6e16fc63182450d32317c9b1882f0fb620b430a8912a6c70de41be824518be0804123865b189a0d8405953618bce1b642e38652a6bf16dc2df8656a61344dc0a953038c3646328a7c5e70efe1b62699c283050e34cc8a7930306f60ddc506832f1a91453e1bd837706561e9c3da872b169e08a4651870918cd34ce8a782829a5b171c36d4287855234b469982ab229e0a1a6a8c00f003604aa143c2871aa1378e3c086e09a67378c699914f86f20ddc983428786f60ddc984428385060a1c696c2a91bc6453c1588d2ca29f0aa46f182b1229d0a1e1438d6b16ab08a4635428785064d7c1438b550452326a5aac2870d320de41bd837d0452084c10a8b55003216fc309824518bd0a1e6c18ddd192a0f641438cc908aa4564933892aa6bf4d741448d2ca6bb453c144c37906f60df49af821285070de41bd837d05060a248a7935d26bf006c15385c104294d761bd837d0425453e1148c629bc70de41bd837d05420a7c2e0801b0435323e1eb83ef18e10a261bc837b1bc634b435382c305410a0e1bc837b06fa0a246b58d831bba0e4c64a83d9050e332422a892b1116225441b91590506084c10a80190b7e17bc122882d0c263472143cd8307b2013401f837b06fa323c6cc821506f20df42df85ef050e347403b8244991f1ee40ee837b06fa08542df848f2319320e0358096851308a46358c9b051231dc9ac8c830c26317a641c28918ee2d5434e803f06f60df41098215122600642df8c7119061f6c21583d71116153c1d48451191d2d56144839326b623ac44c891386f60df41098215009200642df8c7118ee10a41eb847912250a2601f839326b6101421d861105122d54141882911da224c481914f07514d6e2f98c7085131ebc1bc87b906f60df414485bf0c52086c00c823c96ab10ec01f8201106a224c1d483d718e10a0e1bc837b050a0a0c5aa428986f20df4124823f18bd0a1e309839306f20dec21d80710752222c41687d905120a1c5aa535986f20df43138083048923ce46688f2a68b316c1bd837d268a16dc10a5357886a18f29aac61310594d4e00783baa6a31854207534da69a2daa9a7c013112d4d36182830d172d4d2e0078896a68b4d1462d53498fc622729a3c8c310694d161bd837d112e003c1095343a20e2f0424a89cea68316fc00c821aa67f186c8c2533d8bd2225a99dc37d06ee09ca99cc82f106a20c489587f31206103c04b849b0c794cde2f983c8a66b153c8c2533380e2185420853318f0a06ac1b4532f830e2a2a996c70709de1b1a995c5eb22914ca6435881502a5341e234889698b7341c1148c5aa64f1a9436c53258c36194a991c043112d4c8623483baa63f0de41be927aa63b06941b1531b8d4e0a8298cc06b01314c5e392832ea42f485c977531586f20ddc1b2531380ee08f2988c5e908ca0eda1e7c3e50be601341e7530f8d3a03c425d530d81f204aa985c37906ee190404c875303020d9a984d30306594c1e3c08364a60b1a948e253038f4e0dec3da837706561caa975c52525d54c06432887ca5ff1f2492ec1ef24b94bf65e98bc10936273a262c4c50a2d1aae35786aaa5f71cec3b152f99eca0ae48284485817e121297bc17d0e9e159297ac0c1018600a2979d23107094bc60af873b06754bbe377813905b54bb6118927ca5d704d43758506a5d317941d552e781fa00a214ad11500520a5417951a39cda05247b6510fa21e468c57b52e58aee15c460f52e3861a04cc37682daa21f468c61a863917d93bee292852b1829148677d8a59146e14845284efb9df6443c61452e18c6a1d9a96fc1430a2d4b763758712a0e32cbc4a4907108aa42ea07ec10101fa078296dc6370c662bfa4f6c9ed092a303a96cc37902e207828edc1730836159a031c06323b54b5e61989ed0936303a96ac67901a2123a95ec1392579494e1189252a5a7067c88f52d1808a04aa967c33d259b21c443f525180ee211e30e82408f1b1cf492842538462093c423884b2322220c129878d070d4b2e4f68c0f09322f52964c6a70dbd46e60b085712371242e477890aa313079c3ff881f231147ce8f98188a583) (q (ReplayFast.packedGroup 6 0x89c10c82171cde0b7412891ad1cb61a748f343c19d4a09342e985bf0b824dac8ac883112064e243098e4b235a09021d9c043008a004c008800f0b6e17442dc85bb0bd617a41da83b3078217d4271889f268e3afc703936b270d4e2622786830c794e1e8ac88311206093475284091d3210a496a8221270b085c71b5347801e004c2fa84e30452227a04dc44f01b2026a44fc5bb0b6e43dc7a08ebd113e4d1a9c1c06d0886025a9a3c00f043e3f4410b825104b224cc80645f58b7616dc2fa8fa71f52386c7669347043e3d2410b825104b224cc7a953818a764d5c3e887ba8beb16dc1cc82291c3a387c6f586970bea0884704821704a209644998e0aa6ff113c70a537d8b1e05cc2cc537b8b1e16649bcc1730ad14d5e29d86f50a65470e12c8240881318443419356878300ac009801108120f0411491c2a6ef0cfc15252a185623d72875c06d0c2243aa8e1c5bb0b7217441cc8e1d1c3e37ac12686970bea45644178835106620fc45d87f312121b2436387530eb61c2470c8e0f238638349a2853d0856165c709818100da110c04c51c3857a0a9419b833f26e6382a2fac5bb0ba20aa415882b71c1a383c15182a505ba0cdc19f8e091c1617d430991c326e50f062dc85d10056004495082290d2e03bc1cc82b90782381431784bd0a7a10ac6fb8df90be6184429f85b51c02242440386c9228a4db63a981810b2d18be15c88c50fc622ec41b891b11d21b2436385ff0c5e16d21e0c2b90d2e0f0446288bb101620dc48d914511d21b1c305809317690f069bb869701de12ec25e853d08563a3474b84ff00da3acc9b683c1176a10dc751537785721a5c077936f22b220bc41a88331176202448484bd228a1b24996907d0a7a06043a985971d5d4dd62f983e5009a0f32141c5f307ca0a0a9b9c6130496474a9b4c2dd04314a8695082291c0d4a8695082291d7d4a8607785bb0b7217440158013002208a4126936b22b220bc41a883111762024481811d0302061c75c92a11cb64d1429e842b0b2e3a643a9861108861902950d369057a4a829b4d369166d4dae1578e5b21de088471b5369889e3a92877c2a9056a0a8c16e8e6ea1d7110c207447985ba0a8a204c5b900224dac23c840921ee3d048758ebc913f004c15782b5113e409483282dd043e3f42875d0ad26d2436a204c0ef0ba200ac34b840921de3cd4758824d05724ddc47484bd106a20cc29e880912124514364907d03021d4c2cb90ea881303bc2dc85d1005600442048ebb1e7e0ae49b988c5101620dc08d914511d2024c9ba53738d2e03bc0158011097a14f421590ab217a0134036936c88131a5c07785b90ba24dbc701937326da4ddc25e853d08563c5c7908409176a0f7c79453778572231445d880b106e246c08d88e90d9218e49bac06717694dce0268f16a6db0ae434b80ef07321f64006891b118a4db29b8c80b02354dbe34b80ef049a0ae4474882f106622ec484936d89761b1c27e87030a6d4dae7d38e1b1d9a3df47c59369889e0f7c5da534785620adc9a38f5f1ed60b7410f8f48a68f0aa415882a31ebd44f689e9158913f0aa415782a3204911e623c8f17215642b4745824d0292470223cc0ef09fe11e41f18ebb1d7a380c34b824d09764d1c474447989fe14642578bb5178a28d40a48ebb1d7a380c221824d08f220d4474447989fe143c28887b103ae11e42148a351f02052474a44799186227c23c912f07960f24215800b0b6214f425f52df8e024b7a9b3c03f0401446e03686110886446c2075363a6c608029b2c02101654cc61bc837726614c1e1bc837705924c1a9b1c857105d4d76392935985921b72753c2c90e4a3a9a949c1e925254cee3c0933aa68b03c434e84bca67f179c370533b8bce118c99ac61b0cb54c764438930a617118499a5127851e217c4154ddd8f8e0e12037c4511269013e037804f0019360e0208d7981f2049a664c5b91937171c36c4c95859a1b72647c013004202ba63ec6130c7931de00c80ae98e3004c01080ac98d70eb48a9863c98cf0eac8f484ba98bf1e1432d4c4d989a000410f8c9498b716ec2e3865a989b08840004b5588c64cfa144c53f08210006000828926ba316a143d1610c790a0e0268cc880030a0c000933b08d21ee43d386932689001e04c857722650006003800116aa313462d8c67048e317a000c2890452001c00082890bb20a0c2178c5b06f20dec1be8c7104020a1c1548213042a313400c85bf18d6323c12283a918be2254447861300d61fd4481930a98e3000414485d9050610bc41a889318ee31aa003c007051208a46388001051217641bc837718fa080415482af263a315263ec2890bb20a0c2178835112631de64783a8850f0a242ec8c5b04020a1c64d4c718002001c62d8c6705121764141842f191e0ea4445912b16aa31c462f82491936118c63b8c7d1ad701c430a8d1d88f6103a5aac2290511001e5aa8288800300fc01b8031189a31ac1418469006200dc01f8289050631ac6268c711936001c22e8c7d000231da664c47b079916ae0a5811a8513360c14187b903ba32542d582891bba11a42318d6b225e36646bc8dab07fe244e23d8bc08513316c144824926d10a2664a85ab0512244c6b59363111e240c8938283085e0df41bb863d0cfa09d2489d1270b56360c64a804d050610bc22e8dab1b32) (ReplayFast.packedGroup 6 0x4c10381871d7211947528ebf030a4dac75e420780da10141e0802b076603bc05e869d1cb61a542d98051085e004c04c87ed0fe220fc89588070822047429f82a91d720a942328209066e3afc0c1d3731c9502f61e080bd1c96081c74c83b301de0144015801300220f1c1268ebf08ca060c75c81870a7e199408e43c7878202f472582071d3201b41d980ef00a210bc01582091d72061c29f88410131082674c806d085e00ac009801108ca3a9475f85df0c22060c0c2d33922b1060e15482af1cb60cfc15281378b8e090a05ec3c1040e3a646508ca5076603bc02883b1085e00ac009800f0732091c42f8eb908ca3afc05e82af0eaa396a05ec5df0c2a091c03680ef0732456429b8933105e06140c188bb0fb220b410484bb026e02f41e38055104d217e07781870a7e4c64420c4bd11761fb23aac2b51cde10bc2328ea51d7e227c2ef8615048e01b410487ed11fe026404b863d0216128c51a42098c2a20fc3ec882d0412248a103c3c1076603bc028842f0056003c1cc845b08b23afc75c824d0bbe061c29b82af1cb61c143f6883f0eaa392c309806b046620b412882070bde4e123aac0110c4e1d5a382c1872632392c19f91d68a6f44fc8ac43c1876603bc02883b10056004434b83c108b6119415c8537030e1c148a28803100e215c41988e9048e38fc30e8243066e0cfc1478e4e8a6f178c15c84e30d2e03bc42088c5124212ec363853702364704401824710ae1d5229bc70309fa149429b8eae90830ae434b80ef10be20dc47482470eab391430e8243066e0cfc1478e548e0b138c34b80ef030e14fc8a28665897a22ec40143c1876601441d88011001e0f0475d85e30572138c34b80ef0e0a20bc41988bb121212ec363932d09fa1c0c29b8eb287830ecc271869701de01441d8802b0bb60ae4126936f22b244f44178833106222ec4848903097641f436385251d623abc22c8e9d08123a4a1d9c0451c36011470f86970bc60144217801107320ecc70e845b08ca384c70c806d0a7e136c1e08411115223b42f98e1087831a5c30786151c16090c19b833f1c1a0ac4078828f268a230c42e43b3808a387c34b85e300a20ec41cc824d1c2217cc1d98e1909b638541ee8ac88767011412684591c2a384c30883c080a301140288e1f076638422cbc7d10a871ca41e1c7b10d250ece02283b30022385470d85f31c3a093434b85e30732088470483c10c1e184c8e18e0a878345749c443b3808a0ecc1e184db1c32150c1e08e0a8a8701147088e1b0be6136c70c86970bc600ac1cc82470a8623b44168841105e474c1008337044e0aa43c28e0f07120d922a1c04509b638641d9860f18bd0f0e022802b00261d54705824707862b5c02283b30cb638543c2844d1c310f0e03582470c1e171c30c861b0c2e384c6468e190f0a0f0c2a18af08787384c34b85e3095e14f42b4817d078620bc10082a923590f0e1cc912b117620b420984b7078638422a1ce190c561a5c2f18c5318ae0e6457485430b2e08044178833107e20b448482330d8e19943df86e9239223d22cbcc5918aa0aa415882b71c1a383c15182e10b2e1eea8d6c2a505623832646c4af0ad632323aac04507660044257861d0eaa384c215861d07824bdc1214757867e090a3aac0450766101425790ef0ede0f042b087551c310f063c290ee80a30f040288756a2db186c62f4e378e861582646c5610eab14fc2208bde838714fc5ef405189c61a5c07783b300560ae42f1875500a245144018807101222ec419891f097a23a436482470ea6196c30e861b1c8a14fc71f40518eaa178c15c84e30d2e18ac07783b3005600441cc81850306061c6488c8d1c6e43bc722824700d623a4417883311761f6448484bb097a04dc36486c70e721efc3b1893f0386014474450ef8c3a196a71bc1870bc60ae43a986c9124220dc47482470126391459b861d06ae090a3aac3b300561d5447482471c6e1e14877516b8c3a195a877c65b0c3a391a71bc2b90bc6138c34b83991c6e45144018809123e1b2436387530bfe196c307882c9c6f06043c285989a3b096442347558bc60ae4271869701de1d523abc3c1076600ac009800f095e3af43ab91bf1d1e3a9471b88d1105e44ac62f860f0c3a186c7258e9900d610dc68e4e37848e317c30e8e4a8eaf0f041d980110ead2a0e37e85ce91a3176410082af056a088472d8e6f113f38dc16e90ef0b8208623abcea50eae3a9430e861b1c963a64123843715ad1d5e3ab8ad7089a317c75c4757848e317c32d8e4b1d72090c0c3844d06b22a0a241c61b08510f060158011001e120c1e045978efa163a241c4e30d2e03bc15c85e309063aec8ac882f106a20cc45d8809121212f48a2907d0d9214f40c0916b1d69120e2f182b909c61a5c07784830b2e3adc3828755905e20d441988bb1012242425e914522da1b22382c8e9048e08847248e3504b218be12085f58b7e085a2cbc2b909c61a5c0778187228a200c40388bb106612f4474853d0a7e091c74b8e490a97189c21544838bc60ae4271869701de0e648ac913d0c5e20bc41a8833097612f489588091212167c09a853d228a4cb483e86c90d8e06040c281830ea61d5c3aa87090e0a055c2cb880d191a234447787e90a96120c87543c1802600440078ebf1d7a3a3c2f982211c6e0f0412685d30732)))) (q (q (ReplayFast.packedGroup 6 0x168c07489e8989314fc52ac5a315e9293e2ec80370401001e481800693b71a9c07b82c50549001e036861108220934036800693af17949b348d988be1c122a4c4ff08f616942d38c02822b036423d83c713ad013e02785a5193204546e485350e4a08946a6411591b2374c64c811519f6013c1668129034a33343f88dbb03be073426885488d8b169460a41158d8a045246cc04f022a168c3c18593035233ec362c6c51b92052464c47e189fe11ec5fb46c5809e04542d2853519321c940a38d4c8bef11848cc410980a617dc1e6404f8b4a168c6f3804f085e04246b78c530bc229546ce8de1087210f46e98ccd149e16442c78181034e1d4c67d803d05721b146dd839f233a477c6988695241d1b1634b8eb9228904266d7804f085e04246668437089e36743828de08213013c21785a30b4e46646ce8435086637849538dd2809f013c6b786c52672374c0848de70f5a1e943638de10f0e1d6c60f46c7808617a468346c5993233340278d6f0212077c0e685499b5e03a425dc0d913c5043e2d189e88213379c08a85a50b4612ec67d810f09c613d40848dbb1ba6477c26491c10b76452c0098de1077e33346d78d87193236741ca804d00da11ec3f088a921d512ee6f381df039a1d5c6dd84db1ba64ce46668daf01d2361c64c80d9078e11ec51f8d9c878f16942d185a713b212c44ed404f9bce293c01f8de70bc20eb44488909009e1a5c1e384bb05721b1a25dc1151bce013c34b85e1075a222c45d83c701de3abc25d43c7822a16941e3870323c23bec6e443c799f6379c0278697238617841d68891121222543fa86c50d8e0aa41e392191ba50f1e2d185a70a7e15dc3ad8d9d1bc2392c38284630c3610b46908ccd00d2091c04c404fa386379c2f083ad112224244458857112a045462485a50b36168c6dd839f233a34c48af8699101617841c982b311b203b436486c703ca05841e3828f051a15dc2a4813311aa236c433887910464b8c027927c9d5f1c0c2928eae949f13dc26f8a4f19f54ce62d18467265b06ac2c84bff8eb62ffa651c5b71945483e15985a308d64a9c8e0858f0b2235bc3a981810bc21b2490788d8a507168c3bf846b0b1d49d6234921ca487036423d89daa45b11948f3c5e92421472621e83aca387168c60c51c18b4a168c27b84e31ade36ec47c8013099146b61d6926726cd457e3ab8cfaa2bb4dc444a513f859a1b82725c5a30b4e3286041862708592ba635382a4947f11648804a3d8f06164a476c7530b251d5600c80aa822b23b408a8ca11b75045651f87550eae33ec08a8ccd08ce292c5748d6e822b168c8ef85c70b4e16942648021085a36741cb8d870eae33ec3528de7099634c415980eb0eaa28f43a98593030200d4036811510061f640268c989943392c2588a4a949f1d5c6dd4a3f947a1d4c3aa85a30b1d28f65278ca10eaa23b42d285a30b22163c89f8a3f147a12c46dd91df09961d5c3528d3119f6379c1598361142544fe2d185911bc229546b791011b3a110c0d58ccca203168c2d38427084a00442dc889694ab314c21d8d9c949f32843aa87b70f4a169c5278cfb1b5e1a4c5258ae91ade119c52281df039a295c24d80e91325293e47685a30eae36ec8808a550962293a880c7571b7644043aa858d02521b4c89f51018b4a168c29a8dc92202292a89fc7571b761e942d287b31bce0b1c6a6872b0a6a372426a870b1499384e2778a4a99431d543c28a5a8eab1d546e985a31c26294a635d2710ebd1d5652d8dd318d633ec6508a17055e34c43aa8dbb09ba44fa3aac5a50b461d52635cca118d604a289ec33f06c531ae89e8d31034a33346508a170562379c3c08c6b1bc144f61ac8ca101ee0a948af86a7227944fe0ff8a04a27b374c6f38dbb09b6292a727c0f7025532866508dd31c9e0aa43a982bd0f020b1c6988de719f603b434c84f50bc600ec08d8eb9a41e1b22727c7ad0f4a391616487869943374c7228ca106c2393a757d1e11b91393e2d189f714a615c45254ca19942379c6a682b7142d39166e98e451c97168c5294ca19ba6168c6508a171c96393c72ac9f714a615dc52d4e4f8b4a1b4c36791df0a6a36ec6e484d11495392e6508a171ba6168c1b08a531c8b296c709c56f149532866a682a919420ad41558cfb1a62069435380f7199a0a9419f8d21048e281a706c6a70dc132861548d4d056a04a467d4c6b849a281a62ac0bf2505314e2d185a723321c1466684551bc12ba627b84e11bce1fc46dd48d191a20e12490c7c9070523b62d28a5091a348b444148c3a4e21d8244fc49b1805217e2698757197d2106666822918a1209e2928b488eaf16942d187568fe31a948ef475781f213223aac39f23391cce1c4832e8e0b168c2d3869b8c361092332c5a30f0a163a2d6c7c30e7249d229bc5dd18d50f1e34d873b051d0f063e8873087671f343994289838a490a104c06d08820a22103c24d11d106161238e48817b0ac415c8e0c80a300ac009800f095e014421783b3078202f48df846508b23a9475f8e99049a177c0c188d11d79060e0368611267102f61e083b301de0144217802b0026004405e86950d3a396c10381851d32116c22c8ebf1d72061c38285370fda0aa441f82a5066e0cfc0c14207849a091c75f8e4b0c3a1d5a0c2c06d078200ac1d980bd0b5a1a542d98051085e) (ReplayFast.packedGroup 6 0x2fe62d185a7180d0b2e6888757000e013c2d185a7074221045aa8227250634541658d3b1a8234f469f847b09b214fc5fc41c389b210e40e14d158596351a413c827142d0b2e16583ff16693446027822918b133fe16e82a099f717a4021932099db168c2d380790859338e2d185a708ba466266fc5a5179933661f083d71ac91f9e2e9935486cf4a7c0a942919b4214fc6df412d8042004409340958aee3062003c04f012a001c04cc229193d001e09680071c96025404c804f0f6e1e9467686830d262bda096c12d000e02541b385a30b4e10942dc8427004200447258099009e1edc3d286930522115c22784551b5228fc6ae42918c2600dc2ec85a3052220d441887f312064c649c4864103021d4c2ca8cd88523184c01b85d922b20aa467187e719be0a42671c9050fe64c640c081248fcf4e249088d5c86cf04b430980071c96025404c8037009e1764217836703024c643fa8907271231221b3c42f025a184c0038e4b012a026401b804f0bb21f9c98c87ed0fea1fcc41f8907106a4dcc9c4864122b20cdc3a98227055234fc1c483668fcf001c04a87e702593366309806b006e17646d48ce311fe241441f87f3046633646414ce38c26168c32085770afa306266fc61300d600dc2ec888b112a223c41f87f5120608cc641938919b3094406a82271a7e23b61c4827a8fcf10bc309806b1c96026401b804f0bb2336447687e699b310bc3098e4b0132176466f93890c8233646d44cdf91fe241c41f883726e645641148337044e0aa41b1838918d133662d1857715e904b6003812d009d1f9e8ac82a9025104b6725822918c1026612682471a49025601b804f0bb2001c72585a30b4e1c1430d842f08b610b40348099048e33646888d15052222543fa812d0302025406c8c60825b013c3f385a30b4e186c216802100220b1c0964099800e1c1422d842f006e013c2ec8099112a0a446718d5c8133168c00385a70c3610b4010806900221c142178037009e1fd441b8099012e293c0c080d5044e0aa466f8cf1871209f4327836c99bf04b466f4ce38b46001c2d3861b085a008403480110e0a116c0278ce319e21fcc41a8a4f055204aa678c42f006e026404b818119e22bdc327882919ef089c69b4cf18b4e339e24d8ae299ab11ec0844ccd8ba636cc6c5840908f6326647f912b21d523b62d1883510621fcc4764c8d8352314e163812891db240c04c8641030223b25e1c5d30b4a31ec6438c8100da1844341840911fe44ac2088c1b0962309a56dc229009d002e179893a800f001c005804f035204a416387e6947b06a42d18a3c928b06a43c2882987120b1c1b647e7844e1f761148c68878f187412142918752043e1f783e91901002e003804f19d60f1c0368ce7021e338c2eb8039087a0f5c1d4888b0fb6215c8958ced08f60f34084840f0016012466a85b30c1e185466c8259128a084c19b82d105220cfc66d44bb871209f2259c5a30f06163a087c397009e0f1c3db87a50b4a168c2d38ced086e11ec1ee810f08ca33fc34985d30c221a0c8758bc318123014453912b0fce0ebc3ef88ff10522ff4306863b0d2a12cc35b87030ea6477c36c8f96821f169c5ed4007800e33dc0878cea878f17cc673410f809e043c678853f19da021c0ef81cd0b46169c6738c5901d2490a087c06d072e16942d184c901d631646738ced005a11ec02687dd11324dd2003c007010e077c0e685a7021e1d5c25d80e91932001c08784bb15b6136c1e34bdd8b4a14ca1e3cdb3010e077c0e68d8b01d2329c23d80d9078d2b6e003810f1a4212ea4cfc99f0e121c1c6a2499f9b9e1c346a944bb8eae36446d184db1b1a021c0ef81cd199912d61148c6e878b08a4653411581ee0a92087c7571b6e365c04381df039a169c6d480e90229001e043804f133e043c25d80071ad211bc21e8039009e175c3f88db700da0e5c2d285a30b4e2b6c5ee8bdf17b20eb425a888b0fb20f146c04adb887a1fc46db8c530b4a168c56d84b115b1314e12682471bae346c2f38d30800f12ec03687f10f5a11043f78c530bae00e46468cfb1b4a0fa41d48895111e1fd40038dbf0bce341c04c82471a2e34c63c090ee9a0f168c2b88bea99f711045f04c8d89b23232629c4410fe2168c6b0853f17d51fbe043846e8fc3187432a44bb8fe2021c6c88d971ab6114c26c846f17c1001e45487ef000d043e90e87f1010e11cc0878d07097637146db87e11b52021c0ef85a5039a168c0748c9301b233ec4f447e19b5216942d387e11b0112ee3f8808703be07346298da51a6203a425d8c869a633694698847b1af934c62d185a7180e15bc3c08c1098a714fc69084d11b4e314c06c8c8a98a7021c6294d218a7e470a683c08703be07346c88d931b2e36342688ccd81d212ec63d410f810e487423987f103be07340748ccd1b22363463d810f01b2278c2d28cfb8962279a666c08703be073407487f10b4e33346db8da9022b324c08a8d80999b021c0ef81cd01d21fc42d3810f0a7e32666d28c871afa036423d89dc989308a4640410f810e077c0e680e9021e17ac0ed87b30b460b343c086dd0dc21c9435382f31696294c5ba82ff1a7e0364634499f8fe2021c0ef81cd03aa168c67b8ceb035a33c429f8c491932316467680e901b2267a64ccceb19ee1fc4678853f010e022c629c1df039a)) (q (ReplayFast.packedGroup 6 0x476e0d580b0a3932aa457886bd15dd470e01080aaa383079492b4a61822229828d6c461231946a603b80ae95ff1b0c35f8afea33b03ec151515f81da0a32889c0190481060e21a81829bc7187c9104d938df2378a6b7c1ef1b2516a609c8d6e813700fc2d4402d805a026a66fc7c125c1018e0f58062998f337c6634c05a3fe301242dc5e510b535a62f38d68a20f00e48e443b386f20eca877c57124013a0e2f28e829183092c4604d078af6341a262c6f90989407e2c491daa03307a49234f7f8b0e48f24a3c58924d90e4e1c989469d5f031c8cd4d098b46444a62ecc5d1a113a0e01f83a89ce30d941b681710699392e021845d2451230603588c09bcf153c2154de38b9a172c6f0c65d0a29376e20c80cb0915375e38092be85b31bb416c4dcd9b9a2f426dbcdb725f9374e0b985649b9b27a424c8c069b931ec43d586b323f536fe3a38dbe9b8b073c0e381ac9b7f05cc26085890ac936ee09e84c49b6f36dc24c84a3181936de4ee849713d536d630f842c9b5f441c4e9849917b536a66d489eb093a274a6d4c4a3093e2fb26d3cb9d09322e4a6cbcbd7183e14a452d4d938702464c4a14d87825606b26a7c1f10186078266ccd4f1b0e337c1f28cd89b0f353c6638e7507ba39f26a7cd8719be353c66c4d87998e39c26a7ccdf07ea41a26a4c3250429336666c907a99bf0fac66f4d479c8237ec4998ea29a83350415782b9203d35069508f8c9a7b34f415882af1efd34f67ad82b92031345668a902505723d7a68ac2b1055e3ea266fc3ef07b2427266cc3f507be41b2663ccc71d420f5c7414cc787d20f4c7454cc38002088410e8d48995f1aac1524c678b4e031c0f04c4983da054a614c1e903de07b44c34c1791c222fa609c59f1851302625885711f21301652c851f18512ff614082ba979f19c42e7485f8d4e1b6242dc03f23591f7603b82428d8b1e8c3d587868d3b1f2c394454983e2029c8d044b383d248aa1e2c307060a2962165c4c90b764d3a146c69905190a466a681cd03aa1f7416582910a92330c0038107078a12cc0d68007265e3712259c7b70f4a169c51f84b308ca364c6e686930d8a369a2a4c29105961fc46a687b70f4a169c34e8549197e36dc0038a3f096611941e28d911b7e1a4c6d286c588f61a0c5fe45498d3a353414882cb0d8a041c0038cc7147e32e42a48cba8d8b353427f85a51a220f1460a469d9a9a1a7426884ff0d891a762b582910fe207340ea8cbf000e061c08383c5035a2a2a148c2cb0bd61fc434e8d4d26564c8c67187b70f4a16942d384690d260a446d48db71b2e375c341847b09fe3012148c7b70f4a1a4c2d3885f05222f3c6c8885b1b492f3e2d284ff09a214fc60b86831b19217e42f87b70f4a1a4c2d18dbf1b4a1a0c616485f8b4a168c27f84d118251a76165932b19c61fc43ee8d4d0b46169c6c98dc51b6a14fc3638d471b9a369c341847b18110b2e3ee8d4d072a18042d185a719b212d42eb8d15000e34441658757179e217c6618dcd1b6a34ac01f869d189220b444583a9085e10ec8cc8d929893183c3088ced1b25217e5e78d151a221d5c00384b50bae1f746a68cd9189232bc65f885f0d3a03c427f803f18cd31265e78d151a221d5c3ee8d4d19b20b2c25a83fb1a9a336468885d7007e34f4445888d11761f7c6248cdf0452321c6328d3f89fe4c3a66fc51d19bd34f62d183a9075610bc69e8d3e9893175c300860d01321a0c6244d3f89a613946db4bcf9a9a1f7466c8d150596344462e910d05ba1d5c1fd87b30f4a1cc466c8bcf044e35125e7cbcf0e1a2f525e7c7b70f4a1a4c2d28d411a9e34fc27f8683179d359607780ed1a5134561e287dd1a9a33641fd8bc688f31a9c23c47dd844e34543ee4d0d8bce18746b44cf78e4a334e1649124999b1bbc09c92170a0d32662d285a323be13242dd8bc380260ef242dc68308f63032332c4650cc916d623d8bfa881323a48d48922878b10243f883c509da13846da8d15044e35021e2c4090fe20f146b084d71aca345467b4409878a12d401d85d9078a041c6a683950c0216942d185a709ee13cc1eb91ed1bb634341cf919d0992477c69a80eb0042006c2e086950b8e0abc2168da308120a3416882188813217442d88930b6a0ea4308842f0cca37a21e2cd4d078a16ec8ef85eb1b0e17a499c8a3f0812138c6d18cd31bd2093466644098bb232fc6c88da51b7e11ec64c8408878b16942d183c5229228fc5e187f10992004c44b88f9085e08a408390fb18a231ec6538c9f190217641268183040d2f0e51f87b70f4a08a46438c5109c6329c259842f08ca1a4c64f824d17850f161e28c9309ba08a46434d9d88b644026c3cd871bb6138c6db4d8789ea13746e043c58fe2324c27a83c4992708a46494d81804210b26b7d2170a0935a63c08654881309342044d57834a4ab215fc2dd057d16ae07784d70b55354e16e82a300364da2300c5f31a9917fe19285348b5316a42d886010bfe484a6a6c22918e9046e01d811a9a8f1edc3d286929a7b069c2c84d3b8f4a16943d9872b0a6934de16e8d3187120caa692c22118bb08a462e4d2180ee090268dc5e71bc5345e0d288289a2b1c948f042cb85963444003884105522fe60d281288597344400382cb10821d5c2d18b5524ea4a0c6ad8d611ad214fc5fc85a316aa356c6ae847b1aad) (q (ReplayFast.packedGroup 6 0x507483b4e458f561e8c722544d839e14cc2c885530a2d48d691a8688a8973c0421b9046a04f4e641f483dd204d506e3e3941b070951263dc87b7288f03f42645445802a008c0595071a0e22f52a21c1ed146d51068828bd2a61307b44a85071978e29fc5dd9309146d0f161e29071063e2892909d213140150fe0f681e913e94f967c884df1ee54dbe5c9936f17594f6e3d587b127b5149e9f28a371496149c52c4efb9df6292aa1ec7c90d1150ee07b8126a873464412a43d987b23c5aa1bc3eb1fd550d623580e8a8671f2434254318f461ec4a17c6d30e5550b6369872ca8571f243429235922e48d28ffcefb23fe292a505ca0b140e294c9298a28a8532bac5c28c1924a62c42a13c46507fd509604f80a52229508e0bf81e0a843071c0eb80e88a071bac281541f8c0a1a12a0ec1ed03d227da410c73b02be20843b15415a6ce0a9a838c3c516f121e628c94148f3b0dc4376830105021e744368879165f0b640db833a92932cbc838894908ae114c83a541ba63a1c52a0cd17325bd1a362be868ca82f47bc2e754058f8e5012a0acde10a41504e24a8c0ca5bb4c7496e499983da07944cc5411a09a1c1c828540fa092434438490cca81b185c32952158f721edc84c92150435502e08184cc9b4f369c4e353e5a7ca14b42958bc6a813005401180aca7471eac3d893a2a80f28dc52284911481095e05f8256a80b1efc5d85403946e125c52253678f721edc07d9366a8031f241c253ff8bd20ffa9cbc59f272d4ff6063848aa7db1f1c5d653a589262a1a84cc05927d93a1e84c93a507ea0f7474353a59d620f7c85250999d3a42641f290cc941b28348b750cb9bae1482431c86310fd430e9d28a4096cb04d40998b649bc34ecc6f050779462079453941c3a15e41dc86181c321954fee5d68b9d09262e5287fc0f721fd4b9e2bf857717d5016e3dc87b70f62016c28b839f25cd4fb63dc87ab0f6e1e8c9f653f98c3e10a29fbc07500e607829fac043015545563dc87b727ba4ea48aa53f38c4209029f8c07f03c14fbe1de8cd8a7db477410d53eb804e173426653e993ee044c50b53e7801e006405953e5983a14a45ea53e3973a2e542488b92a7c30d5c11f53098a561f1c18f9308901b0c7c9f047e98fd220329f0c52b27b14f7e39c8b8aa7bb188411f5309821a15ec55551c1821a15ec8e050b5a6121c5a203c493080e42d29edc6cf0d654f5e33986770f620e7c9d891d503f20bda994c20526511fa60b087e8955707949eb8384954f2a9c2038aaaa7b304340f6857d12724f5e44088851022207c99753d582661bb49c853d386222d3a9e8c58d0c9e1b129e7c7b90f561edc3d891fb228607ec0fe93c8a79b0bcc178813f042d4f2e14e93c9a7920bda9d7caf9275e2baa9e4c1cf06994f1e30b8654a78b07e40fe82f0a7871884690532fa65e054a877c59f21de1ce447ac8d311e94f0630b8656979f19d45e753bf821a13ea9dbc7bf0d761c4a012c143276e4b7a00bc017004a02ca9dec7b90f6e447c093436786220d9a09cc13911014eee0be8368a7734ee45698a090a522bba9dcd3b90a5a14ac56453b99402149c502436783da0d9a9dbc6b105ed0d9e0858366a76b010409353b3873e143a9d8c1fd073e1ac42e7419b833602ca95ec29705e504e637781390f561ec44658867257927c652e89fb140a044c4f852bd8a0e4af4257827f0d654ebe2958a068e331a9436f47158e321e2c38a44b3812612ca9d6c6bb0ec14eae2c385669f3714547cd850ea75301ec12053a7a19a41dc1eb9098a74b2eec2968beea74715a40e78516904320840c653a1826a49929cfc6c3169d4e764388824a7372b3c571849115b94e66826903707ae40aa9cbc73b24a94da63df86bb26d14e560868158a727162c9225391a6121c4a585cb0b092a2c3252fc08d14bd4e3e1f28f28a71b008400d80d2a7170a4c8a84d3d9ff60fbc7f34d1582860bda05ecd151a7a0f9405e4a8d8272141a530ca8d14c229b2546c10b021a2d12530c111151929769c58a6114b94e2e085810d15514e263d187b106521caa9c3c3270e553cb679487091e594e161a9835d054949561b986ef24aa4bba9bbc4b10a0d4dd65e9852d1865319e0f88c669f3704f42664f7b9ee23dec1eb8f9aa6e7159c2b0817722594ca699492eea6e3488c62451cf9232249a8c3d1870d9139e68e78e78a6df125c5ce434b869607829b5c6ed061a1c5a9b4c5790ecd1f963f28152a6cf03fc0f05355892e2b8a9a7c17d02ea133289bc157226e1c4a9a3c14305e94d16494870ea13f3a8c86c83e5213d4b0e018803f1c75495e07f9256836307a449c41af91a621fa0c9c16125624b0a05ec0bd1c3e0abc72d4191867e0b3a0acc191035e064a0aac15903620552997c1b703194c8615c84f710b54c3e19f8368a60306ac1b652fd86aa02ca971c05904314b861619376a4cb07b493252bf9d4e17b4956c46707714a9e23380b297cb06ac2364be397c618d45f252a18b0e1e1a885d10b18654a0e0be834ca4fb0b2493ac725066948ae02c922aa41f1f1c0f6920ea217295c2958c1a9cf33ac48858e78a4db05f40b9836aa4af0d0415252478f7e1af438952438e4a17b23aac00f0ea948f619f87dca4570b8c10c521780ea0664059521395a60c7c55e520fa5c64c041c252018a1607828f6c3450485) (ReplayFast.packedGroup 6 0x14c4194836104ea0b1c128825d252e399c1ff809711fa391c4998e0291fb3ecc9ed88c1923a2c6c4604097a52e174c3418fcf085e116411480970be6183447b88fd225620dc8ac8d6a9f9f309c52b8bed152e306c09a844f2381141609a85049ccf399c7e7821f1d75399e11482211c69384622c93f89907412473383f520b1016e02d936506ba1ec46419459002e517477d8e10a6cb1ec402d9235a8b2499a77dd4212469016e641805b15a350c429d47ed80ce055a02dd45d002e0aa41ae82c721f63bec13a825104ba1fb402d43ad89e20eb23f6c42f01aa336422d929715a250f49b287ed1fa150f671e941d87ba391a568c3df07ea28e610f8fc480b7320c15e835d002e1464a2e836104ea19e412e80c505f218ac3d8805b1726508407482f703c60e0451c888110222b440ab813316cd2b465c9865f04524afca158ad09473500c51c541b9bee0f5c7014efb86ba18ac6418361278217a413a86790cbe3364a30405b8cbe016c5e94c05980a3bea6f7c917287935ae6fd8df91bde35ac6fb535180e24d42a0ac4d709d2438a7c8c4ef09ce13547c851e3a3c6120a756c4f109b23ab2718ce3104423ad27e6c21f04523f32641c78119054f6e10f8edc990751746418e329e9317a49e04c83802e499c194945d05520b1c9ff86170cae10bc87d827504ba094406a83ff08b63d247e8936522861fb664187ed0fe620fc41a8923149e3a529b2cfd1048e450a7e8cded0442380a7a4cfb3257e087c1148fd11e9210247e352bf9f66087c11482471db94a9e5c28be109662a2a933d45b002e5174a1087b104d60ccc7ddc2bd05ed04e61cd83fe802f005c7dd926701ca039c13883ff254e04e49958e451c6504e695387b90f6e010c3d587a30f0e119c90b81e11c660d843d187ab0f0e119c90a93e7002e1ec409c92bf0d3904e695380170f620ccca32813908014a9e021839b0cde1eac3d181f9277a519c00c8361254e1e1a944c4670f0d499e3478fbaa3fb275c9338e829f774d948fe87ab0f464f6c944839b08ce1e1c72282c30d9e5054719cfbb1c46089c10e8e329f7708947dd54158f6207e42fc91d5279a08527ddc229043e3eea9edd1fd26464a228c5d18b0862111c74b53bd8bf2085a711ce231cd54d9e2fc8261042d4d968fe93c108d24a261ff80169c47088471151fd802e0394073945d23fa10040218017075e0d843dc87b7242e078490a93e7002e4ef49449431257f14c41928144a5131b5c1ab835d0b764afc9448138a3fb47f4a2652bf86665072944c7b128ca0b3c9a39414a46b0bd449d4139827214d290ac01326c947f69ff8016a287391c7dcc2211c4139e634b86c89b93181ca0d405b80b62e4a09cc3252861016e3e4943f2469005e07280e723fa005c09c87ab0f6209bc3358669014a027c3d18dc90da650c434e87871a924afc233853319b225a402d89650b9d37268fe81390f561ec4138826f0f4637243c38e450dae1b3c161801f05e214ec49d8e118a4e3ee26e4c0e501ce47f400b80a7027209c413780a5013e161c23387830bda33641ab853b0f0619ac33493bd0a4e25a46e48e1103fa4d9c2e7817f052e485449d8fb89b9325a415e83331bae51244b28dc89b772f3428f8a36827339e4073801728ba029404f80a723fa03943dc87ab0f6e1e8c3d8835706ba09d409c86d328621a743c392bf0b0e14cc4b4945f0b9a36ec944413982721b5c3678783077a11b41ce945e82730d743d587a30f0e161c23385ed0a76450c3d89077277a25a429382cf28be07f414b8de1127604e28a1c2bd06ba1ec44b4946527b6517a73cc017014a47f473c86d727dd39e63d587a30f0e119c66c40179cf20d84a2280172286519e36b9468a28739e48fe87b10cda19a48c680e701ca450ca1894670d39450e73c826f0cd60d849f38217252e39e4138866d27c651041b09070803f1ee43d587b70f62007c8a154698d9e47eaa20d26b19b150dea208bbaa40308a474e4fb792ca25ac24e89809cf31ec47db945928b609847db852724d619e4339918d1cf250da7dbc35d04ea19cc33c918d240138ae7158fb6a40347f407380e50f561e8c29d86d306c248043c354679c8a0d849004e2b844a38aa7dbd04d1f6e088c731546586660af468a54638ce246149fe5297a8ae4a5a715c21d1c553ee67dc90590446399a09cc96517262f4c5b38bcd23aa04e4a00546197762e4c5e98a7f220a496a8fec7b128c247f4a2cc6d30d3947f6363945928c6039c053946119b2098423580a501ca4ef429391fd178d518e347945aa3fb47f41148e2f844238baa30c68f01ce51641ae827504c2029404f86510d8e03942998cd912d2517c02dc5cd0cba016aa2fc96523a95166363868f0c2e51741ae82750cf24634a2c545d84c2516e1ae8274a8b33364a1bcbbb286e5104a2b4fb38452087c7d95437a52e50dc1108e2908623892a2bc229043e3f22a1bce7d08623a5269ecd3d1c76391c1f48e409a7b34f41fa9436a8ab09246f7545384923b42a11c247201506160c28e04a7c318849f04ee984923ba277dcefb18394f6ea2493daa8171ac4a0552898cba508a708c783059d025e6fb8e3d1c2200d4035c613049601ac9448096a8a309247d9544f849238e27eac2491fa9513636b85eca83b505416752018f721edc3d885330b22513490093a2a0ef))))) (q (q (q (ReplayFast.packedGroup 6 0x167460c547b8b3a51eaa43c3cb1b0947a626f83ab23d212daa42cdd5199e367c9858dbc896f16742cf8697096d520e2d084a728b60e92a3fd47f29030fac1f48c96a8ff35b4a3ec3f518d9305e2ce859f0d2e136ca3e8c17096d51f62ce875b09b61602a3dc75b0b0151e627884f71afe360c67254778c36379aa3ac5a10b3a184420553378b42167c99b547380da1032a38c39b075e505a02dc1a500b537962d09470994b32941148de4a8e33a0ca2d84a6a8bb1684a2e44118c221042148c0bf052151be24d8b3ca6874d0c5dd483d907a24c2a36c6cb0da22f3aa35c37b0dee1eea2a5c0830a9551a637a872aa207440c10d4a5f811e297a962c3472589519e35582a0a73f1aec9cf46a98d5a1aa43dd54618df21eec3568516a8bf17a41dd545d9d06516c25244ad895a516e45a888ea8ab1a8c35087baa5bb07bc3e392dd0709514e0f3808b031d51363a2834ca3ef1ce42b7875c9a8b02fc8fb4d439a8a350c0f05449840a250aa1fc81910fe0e02a1ec6f30de2173a031c1ef060a4a7c03154398c3a1f729c1c7d124161bc4365872aa5e71bd489dc51503ae123a875d383227643aa070c1ef00c24bcc07052eb826a1bac3e3838511022044465892918924bac2718712a447488ca0054318e861cfc3d485311f3550a61c4872aa8471f2c3c353ed8d961a729f0c37b0666330a9dfc0c7273307c407453938f9a1a4a9b2c6f50a294d5630d842ca68f11cc237932f8bd20ef293fc4d909e2439a426c1f904d11a2693f82f6890b07bc1c342558cc61a2442682548523199c242829104a94bfe361856f0962438a95ed2f301bd473e8e7875ea54f423426e9082a49707bc92580da9937179c64d8654a51f1a9426352678b6e16fc32a525989364bfa6e4c31d1b91064e0f3808b032548a602283b8a427186432a48af8cc2125c34548558f561e7c3494291915e215208fc291009d04663e492590705001608f80050231470618d83031449409e9cc902720620f4c81d4d83834e360a4ccc1eb133144263e293eca0eb1bec95e40258e020092838c743272513163809346827b04f4262501f8e96407a834c37d251d40ae33c866d04e93f5e0a185329e571e041674a4d86360c745264ef78636292a473c44f086a3bda1f6c8e707d93bd67958fd7088e113c77a4fd79df211548154f2ba09e40cc2248f008c7718ec459890095cf2b9c7eb82471e55416623092289f9b124c4b74ee3849a09247714fbb845a20e44404f23a8463cfa1f6c3ed086e112483a43ed9e2210c479143e187da41a41f0907a87db0fb41ea909c90770f541f683e72139204e41d88129e8f44c45ac84ed09a63e5a78dd10917da124688484911819055e0ab922307013bee3d587b10a2e073c2b24ee991c2223a722c4391e3535262ba8c18963702042ad817e95a33d1c1108f7494eb3f04110907a94173b541108f0e8967091c204405b80f2118c059401f803e005c02d84b304e21a3c3378a751c661ec4a2c8fcf1bae0d5c29093dd1d0e45bc90984fb9dd22c6a259c05b04e21ec400f801700b651641998a750d1e0b1c33793e11c8a0be433687b90f6e197ca10828909660d5c10193bd1bae353c2908e8720ee15ac7e684fb0b0e282c82c8b9089f741c427d4a75803e1002259cfbb0665007e259801f15a112ce1b0835d20ee007c17c805b0cde19b400b94210d1e4f842598fbb14ea399c5558ac094eb197c93344b38cde19ac6a4853a803f0d8402d80171df609c4a10801f0cde3f3c719401fa0ee1eac3d894310d1e1464337866d0cd61e8c32f8357257a4f3417a93dd003e080c1ff86d707420ebc3c382c10a6a15ac28b84af14ea12cc8e0831b1ffb0c7452c4a75a0ee3f347fe8a75064227ca7fec31b13ed3bee02d801704e21a3c337866d0cbe0be49f083571df63f3c1b082c71ff9282e1c08881110a21f4408881f10de282ca14810d265d3ff67fe90772382499e1c0887d232248d45718a9f156a02fc1028254a46b2aac7334ffd9cce2aac5314efb802e016c144866f0d1e4f841ab8e450ad60be413887b90f6e508428c866d0cbe0c947dd8203277a0ffc0618d4f07420b1c07481e31df612bc7e684b30b0e3ff48e0cba320b32b045188b0716fa04341188f55049a3b027fec381110221f4463886f14164efca1444b3896613ee5d18ac1172a28c45838b7d012604341188ec089670e044408885118e207c7fe84fb021a12cc5204ffda54e2baa259ca07096628a27e6cfcd14e53f5e5738ffc9f9b0e045438a6510fa02fca1c4fbb8f623eea718cfcd1c613f3e2fc82149f7b2d7c1848a309f5b04cc09a8b729bdf37bca004efb86663b9e96f8534843b18443098fd680b7016ca2e8e3280b7005c02d926706523f3ca2e8275043a19e494b8aab1da72b3c6b5d35515ed2b9e1248ee6955735ac78e4a05959228142918ae6812f0434555405b80b6025c1ae80170f62517413a821d04a23bec1548e2b1da637cc4998e389da7087c7d688c11da5087612e827480b7025c02d945d1f7a089410e8e349f7b39b410f8fbc9df750c477d50039e02091c7f04d6b849a35aa717ce2f1d613f3e02d945d1ccd025e3d8809724693c7612694549ad7087ca2948e791ce113c2238f069637400c1238f3691fb113c21a8f1c812f146400b945d00b6391417c83d10ea60aa406a92670e06) (ReplayFast.packedGroup 6 0x1146bc4c9d8b420fd465e4ae18b4216743ee8d212472123460343b58fea10bc2d0859d193a0fd41da8ccf08ba367c6c49337113622a420584130c1e348c44482231a150ed664e83f50fea10bc2d080d9094e0ed445848ad8b4216746628cb70b02102c3a9860f0ca91fd657088ad19d21fd28b1c5a117f5446e30d85ce99df10041db4ce9994a446c36391e70822521427184f5000a225c00891e70d8e32946748cee99eb22d444d4cefa2c6168444d88b5115208a4252947324d23242674d1e9086e4cdc450889b106e22d4a418cf519de51dc674511b800a329488d88970022010c0228be122da12dc8f493371142226c41b88b5290652161148c56a907168411488e91922313c0478437095649a633e9482a3d335fc65a8d7b086e51dc6bb516d917a22648b1d33718e708a4639511b800a225c0218be1089a104265ec0d9094d2a062268cce915b2b8465285d5292a2a04456844900720ea41da888a915b2b84a4a8a81194a1754456803f23d122b66678dbd197a367c218911b1baa2f8427b88aca23717549344cbd8baa522c62fc4051b7a3754a42854f0b8e4714a468cfc914b00e4a3988a507512a06652800515021124222843122da32f46ca8c5f223616843c291db0cb2035433e84aaa23722c43ed9337223532f62ea859b073a186c5aa918d0cae458c00a802b008247a46268a83291e4c2c65e548f8b3e33bc27b8c14a2db32dc8b68cc49a5f1a3c3dd4a81800a32942d08add1a5e523c25384a501aa19f432b93c10c1e186ca4c80b12922022c2448a80a93316748388beaa92316842ce8cb70816229c44c93371969523e2ea85a10b3a22c445987db2256223499b83a9125645341d2802b000600e427884df081a446c32b9133189e458e03c918d1d5e02ba899ccb71b2a52446c7511b8c3635da697c0050b42167432d86590c1e186c33e84a511621f6c8959337081635da209c5a10b3a01c430a84129507195c32d866d0f9a1d0c3dd86f91505347e3ed948e95c300141e883e907ea0edc636400595c2001260bcdc707e6325a570c02d192e0f7c6c2402d87ea0f746394005805a08a40024a7d8b4210d4a3a84a514f322cc45349018b42167c6018c1311f719b42d7c7d10d25001665280050b5e00b246fc519080123763e886f50e5116be2d788df11b9239699b8c7291bf1a0c2d08c73266e226c45a84a5095610bc22580d523b6324246ec5e90fe922e600d8126915b360c67e45af8bd217442d787f5845232722d7c207082116160d48cfc882308a462743b58fb64cdc6c442078b421a0c227824d094a22e445988b7106e240447d91590c7a18fc2d786bd0c1900b60028ca50822332c1da85d10bd200b46ef858522b2081c15482b119f234bc02288ac8b0b17a46ef844f0b4220d445b84a701b2325a016cddf049a113c0c085851ba21fd441a87f300591fd610381a919f116160c08037049a16842ce875b223616146cd88e50fea4c6468f91d706b22b821dacccb0bd2377c126844f0ba216741d783b511ba060446f8dd10eb6161447287f5005b00b464b48df8b3a16245e848dd999600dc6ef824d089e237422c8d9b0306456410382a9025233e246ecccb1bbe16842ce8dd108e6305c6dc88dd14f2105453e48dd830e35e467c4411800a17a46ef85d1194a16842ce8043082210bc233845d1ba2366c3ad94751156229c89588e3116623fc2c284a72266060406a82490c86347a208c005008617a46ef8ca50b3a52640c0949b035637443ad88df0b0a01a403c88dd1b3644ac20848df8b4216743ad858511be22cc8b184a6a937112c0d58dd0a933001402185e91bbe16842ce80b300d201e46cd8611086a104c45388b32936129aa4bc6831ad902b60d584b7015a138ca4c4005800a525c6b6549b81aa02c2a4cc04119c1525e002949480b7010402d5495845231b2a49c899291f4cdc6aa490d81b231b23efc079015d001648680050fbd522e222926989e249a41d2547b888a3752934c88b111a1f6c45993371b1237962d084470d0612923efc7df088a32f61148c908fbf51fc741888b0fb64cdca3f8de528ba089c06a867d097634e204dc89b0fb622a4445840d00060ea2002c90d194a51fc2f6948f291610c421785d1007e47a42dc87850cb219f4a498cbd016206040d3947b057200fc2d081b5037e070427b83ab01362254446880b0fbe22cc00282270452183425580db0e0e49a265ec5d1007e47a42dd85b9197a32dc6f3854f00421332a49c67d0ba200fc8f485a101aa12ac45887db266e32d42dc822918f24c2c64254919b0633a2a45c5d1007e0ea4a2e888b0cfa44aca4585b90b421674235845f196e10340348071195a090412c82211955523e2e8947f007e11241d48de528ba222c06c867d225651cca41548b8f0a1962a41cc790f0a117c32c54738b421674a39490d921a3292a3dcce9261633ba002c4f705720012486d47f0ba21e6c2d0859d037606d43c78c972916374422284f11256520c44588951122223406a80d9225620dc47188b3199651ec2c184a51bbe1a140c08915121a02c440f884908c606246cd88e9081a01c4127548b8ba251fc01991e91b7216eca4591c519f2523627b9488a91716842ce854f1b3610c4495888b111a44ac4599475081a129c2528ddf00da035433e8ccb08d602c42c58658a913)) (q (ReplayFast.packedGroup 6 0x124402e80031ba20ed40028ca5089a2f8444b84f5008a33e2248d0f919950ed62d0859f076a10546018491076a105402e8003000a32942d083a50a62303a248c3b5082a01740018005194a12441d2c5a1074a2fea248cdd10b422fec35d86bf09e2136c27a8c1109222cf2208c799036a06fc3c790b4876b01740018dd10b3a0ed46178ca508222f4460c86bb0d7e13c426d84f518622d2c248cd6d1b7233e41d8841386c235e2208c3b50821102e3cc81b50f1e0c7c38b931d28010f2e063848e876b01740168003000a32942ce853118320e966e884f109ea02b66b68cf9013701141de405d8b3a167c02e809b184616842cf88e08137000c0028ca5015a026c2a78db91b0a0f442d0859f07fe325c0c5804d096e4d241e540ad80ba16842ce859f015a2f9c6008bcb093a127c6128eaf13c902b602e854f000a0edc0018ca50b3e36e46c28d6d09be0f4c5e2409b805a01760018005194a026c056805d074a1094215801100fa0ed41dd8d6c876b1674298919b18322fac2c78c2f091e30b435f84a113d2007c5a543a580ba000c205405d815a026c20983b5010210ac230842f194a178400185a10b3a167c52983a507d624ac144888b13d21f6c02e9486874b16740568a5308260ed40e78519000632940da81bf0f1e0e940808c19099a13dc0a88815125e12442988c2f0d7e129c9b58b4b05f241d45ba44918b3a000c24844a78f3206d40df878f227112963d88516882702b42d0859d180e0724247866d185a104c5f58591094207c44f44413800602b42d0859d180e07242478ca5082614c4248cbd107a63612209c59d183230bc35d86bf18622d2c2c6801f06ba07da1dac0ad0b42167460383b503ba1ee424743b5815a0e94a05850b013615ac28c8ca50b3a166c0da81bf03c201f46f38c1909ee52045e8853114a630bc35d8c310b1a2a4c1da815305f21036186915116e90ed60dd81b524490e960568003194a0e94a4440ad994a000c056854f074a0ed465280050006026c056840d073a166c5f08975088e11242098a831bbd104e61d9331189510461e8853a876b3294001809b015a10348c683b50892332a206c54f0b4210541d28bfa815b000c056840b88b235b2056c54f0006001465280ad031635b21e7c015004e049a0c5d2111b72138c67c40ad8a9e000c00280ad0a620f3a056c5a117f61464001878f183a292c96f92d516e22c4410291208137188c30d861f0136153c20d841f22c602b41da844f088e15ac00285a10b36062c2988bc1076e12446219380831714640018ca50b42166c0dd81b5037e1e3c60786bb182234245438a45021a062c40d88111252054c9b5831f16da2e741bd87010f9e1eea1e7c3b71ad90ed62d08bda8137186c04d80ad8006377a04dc3b5015a026a1dac5a10b3a105c60343a589be36e2056c59d17d618dc57a409b8c3e186c2d0859d185a301c34987cd082e163a016c59d0b3e308a001cca50006026c34185a1015a00b41d28d671aaa112c99b8cf509490e960018683005a02b400285a1040e129445887db115631ca103c42f0896113c44b8043198902b60168ca50006026c2ea8005015a355410383a4815b000c3418a7d194a026c2ea80050b420e542f99337113a226c3ed88990fc622d447b84a509561834217844f01aa0ed41d28d5f1ab232c403c80ac876b17541d28d591962153c98594890c1e1adc47543a5a292104204dc5d507d2111c6f288b111661f6c44688ab235e24ac01c8c4f074a137ca3c8d7a800732942ea87f5085e0ed40018d7107d20f3c27884df1b124cdc3ed809b1116367c1d4803918bd0f3e2ea8d7107d210bc1d2888b0fb622ac6c44003876a1fd400183cf28fa1fd400183b5079e118c6ac842f0b421674206860f0816524c453440d876a1fd400183cf08d6118c6ac8ae11a1e104c4538899115635521e7c46308d610bc1e7822918f10f3e1f485a1194a17541e783a5111a22cc252867d1122238c445912b000a167420584130c1e2b8432a8d190ea616021e7c3e90baa13c46ca809b115635fa04dc5a10b3a026a001c3b50fea10bc65285d50b4216741e788bd07d2129c99b889b0fb622a444583a9000600e42068cb691570f7499b44a7996a22946bb43cf876a1fd465284a7115632941f485d5085e0e9444688b308be22b421783e90b4232942ea83a5111a22cc252867d1122238c30d80050b3a0f3c2c048ab994a1fd41da84a708be186c21780051ace35542d0859d07ba4cdc44e889b11c622d445544a788be10bc45f947d085e117c45f8cb10b4224342538d1f1161238620a8c02917f17541f484f1198a00e41d4888d116622b245eccb11ab251cc45388b3193a31b2455c4a50b0219f41e7c7530ca90ed63fa842f076a11a4232845b115622c43ed912b117a51cc1e748bd8b3e321463c48ab800a22ac65288ad09ea22f44538899079e327462b8045077a0f4447243cf8b3e313c1e78cb4917b16842ce8cbd196e313c206841300d232b468e8223195522b66628c9d192122ae0028ca5115612dc45e88bf116622a447088ad197b3274a398c78915b168462783f5115922ae2d088ab189e0fd465a9337113a226c47188b5115222b6252867d115922ae2cf88ab28e631e464e88b10fb632161e78d76915722ac45388e3116632746428c910b3a160c0c0818718ae) (q (ReplayFast.packedGroup 6 0xffc29d48ad8f6205dc0eb851700061a941cf8487018e19b43388675000636a41fe818b83162eea1fec66d09822f3c4c084a1129d062e4b58a8282ef000c35a87990f2a06d43c781770a3223940c583fd115a14c4245919b091e0e7420a841f12d629045f789270d4a2a0e47b85ce924f4b7c77d8b690ad60c349ea8713021a249c54289191a122fc4887875c915b0ff40c58003091610545dd890d28fd0ff60c588e502ee0ff4298848b115a123a1fec3fd031605dc47280030916466c2478a830b7a17344c086df0942007c4a74a83873a000c54184a50d4a153c5e78bcb91c617ac4bc4a838e86000c0e7850b0f0615921fec42f031605dc00183fd0a621b7496a848b2336123c9b08b17150617ac87c86d90d4a3bec252859928420d6c13c4a8388420e7421789790a9e129432e910f15052c5e2de85cd0db125e64bc8b1687fb10bc0c588e502ee000c48683fd083e2f2c38d88ad17ce179c32d4be78b3625e45e287bb0aaa2c5e6b384471ba922b6210841f073a000c217890d0cda3edca3f913517a625e44568b16979714ec0bb4bc59886111c6254b179baa153c2528a830cb92b86086832127212a0e6de8d7109c2112467e8041199d0ff689780ad098219b4a0683fc94fb0b0c8a849e58afa4abc3464979888a112c6b8492f8b361eec2aa8dd11ace375434183e9088e5172486c5eb076d062e0c5848a897f17ac1de80150b9d062e25f80030b3a0e740c5897f091e2f3c47bc5eb07fd062e25f88e5000616740c5947f17a1239633a848e832f065c09344bf82ee000c35a87990b3a1e3c35386a5097e2f4429d86cd0e4a2d2c8a88a5316ea0bfc6a583dd1a7112fe28c853114a630bc96a919b25be2c5c6168b75061a1c4c492919110ca4602078c59d0b3e35646af8cb101e212fc88e947282ef000c0bb848f11ca1a9445348e58f623e6a0c5c39d0bd60ef41db80150315238e1ce85e7223505de0bb848e83b3515435286a103b2144a470c39d0d4a25ac2e748bf800617ac2f386930ba222fc6b18d6d07e21a0c5e948bf800617ac2f385d1088e22fc5dd45d19ae2372c26984e51b7a153c6ea4177800619b445381770bd6179c2e884150a9e22ac1fd8bd3177622b4a3d8d70915b111ca4b41778006229c35287b1276619c433a81770b9d174600185eb098217444568d591ac635b41f8868314f922b645f88ad28ea366c341945c917f0fa41f38dc6915b44ac4458e828ba3130400185e70bd617446cf8d711b96377c1f484ed09ca229467e8dd51b06333a260c0030bce17ac05683fd9b3e10c46b84177802a05dc2178897085e19b41fd8fb682ef25ac20a848a815b10d42238d5880bb1e8c3d0913a800b05dc01440038006017420040038b4200140018bc0800b0ff402e8005015a0e7c45684c10006259445ecbcf0912123c20f81d7282d000e02e8003182d22b602e80031b8e167c5e683f30006325a455c8ab1ac60fac64448ab87e60f9c63640ad8b3e22ac0018005194a02b460a48ab80ba229a1fec05d0b4216742cf83fd1846301c453c5110a1e075c3d8848e902b1bd428746f9a4e60e122c8c10d011a32a21fec59d07fa2f4402e800314a630642948dc687fb167460c859d0b42301c96a8b1700ba167c6118dd716ea001465283fd17d6164461684a113d24ff4063848f0f62187c28a842b2132004444b82051a0a13ac68145918b421674603859f184619b48cd848925e6075c03e842b185e145430d86bb0d7e30c45a591e506c216421fec59d0b42301c2cf8c2312fe0e7c6ed86f90cba0ec41fe46f9a3de14543d886f90912062e20b85ce80bb16842ce805d0316301c407c48d09124ff43368276815b36e426f84e301591636244848b0f6216060eb8516831701740c585810912122c3d581d10ad116060c5805d091201740c583a527fa0e7c002866d0b02161c2c684c1179e26044a784a112d516362cf8c270b3e4ff41d289e70b0e12845f445818b02062c40a805d000a32942cf858d18561aec3618c13169219b424693fd271209ea2c6c39f098214c45e789830d7626122c0c53300ba1604255818a8b03001402e818b073e14cc260848927fa19b45e78965129e128c4c043a58912122c3d592a8831b15842b187ab2565062e40a8003000a32942d0859f1806062c60886bb181e14c40c683a4882347ec9c0418d8ad616842cf8c03194a20540c58c110d76303c5228531178214642088589150e04340c641838306456225bc17d24bd06360dd81b5037e0634033880e882316842cf8c03194a20540c58c110d76303c298805d000600145ed83b70b19062e2d0881500ba000c0028ca520e21d0c208858717b616042b4818b02ee16845438a45096e04346ac8ce1086e049c0208cb08b03168465280050006017440a84110b0e2f6c8388a870b02291425b810d1ab2338421b8d83196110462d09071150e167c2d08c030a32291408683a50a62303c35f8411167a0c7c1ae8b9c902b167460c85a117f60174244800500ba1fd44ba8979274613045e747f58b3e305235bcd59088a3652306c4310866359a2c6cd9b086235b22c0c05d0006001444b8043199610dc6cd44b7888a137c224843109ee44ca255d3a30911129e3a3874b0b9d1246336912e876b18cc6ea405d876a01740018ca51ba212446b6844509e22f82248c003000a) (ReplayFast.packedGroup 6 0x1e840788a53281610320ecc02d0e0605bc00b80030d6a1e642ce81b50f1e167c61181d917a2017428c871311ee24c436c8887070a1f3c5d541d9805a005c2ce839d03ba30c43e787cd1756076461641dd873a00b40ee8931110e16740da839f1bba2eaa1cfc0170b3a1f54616863515e90e7601681dd125a244400b80030d6a1e6c3ca859d0f1e0e74a0f8c2c873b1f348e78c3083bb000c35a87990f1e1c4c1f8871083b3000c35a8799036a1e3c3418c00805b005c01687a300061674617872125e505be0b780030d4a005c3d187a10b3a167c0788c2282df005c3cf87a300061a940b7856503a2123a0b7c01700061dd43cf87a3091210543ca81b50f1e167c0b781dd03b21c8429a41dd985630543d186b50faa16145d441d98b3e309c6158c150d4a16ec2e38be926fa194c31985690ba2372c6de921d09ae33f20b7c01700061a943d187a101e31604247401780060f3c1ce86a50b1a03c42ce8c19082a1084001839d0d4a17342e581dd079e03c435a81b50f1e2f840ec87b90cda121c25288a718364b7c0e381410a32128424e8b711496278c5e38531183a03a4186816f27aa1664545801705a7042c5a141d98d4e166ca2a81d906f6000461f8b7105a63a9c620439d879e03c41d2839d12ea0e7c5e78489083e173c37e8b6911c90e7e078800303ba0e942f585e72306306c1cf841517c212741ff8bc6873f000c2f385eb0ad61ad43ca81bb036a13045f085890b0e11c45458983183d0e761cf839d09550e96078948883bb03c42ce8c19074a0f3c07880030b36105430181d103ba121ca2a8b690f521bf42b2850912ea2f2c5f046038c061c3e3d5848e8c07166c00183cf0c06239420a841f073a03c438787eb0b9e17ac4bc8be08fd703c44ba470f8b36000c1e7860311ca03c44ba88e28c071a942b281cf03a61294a2a43cf81e21fd20c6c5e70ca505de49e8929276d03c61e7870302ee000c2ce859f184622f4078818d15220ed436c85eb0bce25e45f4841508d90ed635186a51ba506362cf8c2b0b3615f4623818d0cda51542c886d8831b167c615859d18461e540dd81b5184e06345f493610769063661586b5082a063435286d912fa17ac3f740f182ee167c45e8c2b0b3a308c1e7870300061ad43cc8795036a1e3c2b589010c56453c3ae86950d461a9449e8937125221bc4978a910b3210bc20a846508d615a425b81d11712487c3f5882125e2309c07884ed09c21c3c6c786030c0a2292497c6a30b8e179c2ce859f1846251c32d490182ee167c45e8c2b0b3a308c1e7870300061ad43ca81bb036a24bc2f59183184e27945f48901098127962b584150b1211c45488983810e25f695891ca925f000c45e81770b3e30ac2ce8c230d6a1e540dd81b50f1e24bc5f48589152225ee4f28a50925f000c45e83cf0e061b6435286a30ad616742cf8177184610bc2cc9379125e43e49df89e70942460c613492f8b3a167c0bb8c2300061a9435193790d4222f461583cf0e062f14497866d184e240631985350ba122f60bb859d0b3e308c3a180030f061e0445e841517d225e42f590f911c3081c45fca811ba922f69b986a503190f3e0bb859f079e29422c2c8bd07fb25044438386879f05dc609859d0b3e308c00183cf152222fc5a481110b0a30ac6848801187a0ff22c2c7530b3e05dc0018c13117e2d2408883cf1522167461189010dc21a8c35288e1128e374c336940d17d2309c31985849203000c2cf85eb0bce2404613897b1ae233f440081a91b7a13646ea497b8b3e18d457948e18b361a8c35294551ba606a461e48bf8b3e0f3c548897b12fa167461186b50f2a06d43c786d50da61b341ad8c2b179e2ea445e8941110e0c6c49c48bd8ec215e425f8be8879f167c35a8795037606d43c783cf16921b4c45e43cf8b3e0f3c5d48377021a060435a8795037606d43c782a902520ff445ec9e518550ff62cf897b12fa1674611859b0e8651b4a3587bb16e61c7417f8cdc879f04340c0859f12f625f42ce8c230f2a166c0dd81b50f1e0f3c615874328da1b4c5a48129062230f466e871d0f750f3e35a89e482ef05dc0eb80c7079e0ff42ce89e9185e22b45e8849f09462fac616866d0d2651fc22d8488915b1bd4298851487fb0f3c2ce83fd0a56294a1fec59d02ee0f3c06389e900061ad43cc859d036a06fc3c78a53115a2dd418683fc915b1ad496f940b22a20be41fe45918bce1a4a1fec061226d0f3e456817703ba166c00183fd28aa031c5b48489073a0f3c2848591150622fc45e459182ee0ff44568b69079e1424244854f083e1bf437a81dd0b36000ca2a859111c217ac1fd45918b22260c5e54c01870a4c743884bcb873a000c5e588bc9307260c29589508b23000c6e18445089a358c66085eb21f10f3e1fe8177115a2da4244841f073a1bf437a87a903ba166c0019455018e07442b2914f1802305c36c85cf1a1225ac4a7895112a60f3ca048590982f23dc0014c0180062434a3f869317cf2eec4e784a117a52da60ee81d70b361eec28b855909112a0e4b58965093e253a456c3fd097f105424443fd82ee031c0eb81d100061ad43ca81bb036a1e3c3d887ab0cea19c424385150a2e0e7c35288ad0a6212fc1fe947f177628dc4a38f7f14fe27945eb48ad8f6205dc0eb851700061a9428a81d1115a3dfc36c85eb124f)))) (q (q (ReplayFast.packedGroup 6 0xbda3b0c6f50a251d7623193028e9712545ce4711818e030421446bd961626c2147c699051d108e211912e8d6f031c248469f8d3e019403389888d3f26940308a008d0f1c0468a46538a9e502a320c74d0699189e52f89a48c1b020c31382408c071aa426645f58a9e13322f8d23101b9174625186868b9750648a8458d8b72171c37045859e2a0f4c78545838b4a4a122c0c6ab054d14be12f821683670d0415340e384b217d444440dd81ba06cc07144ff94ae29042498a44898302ec92c44bfa46e057c96744bd84524f6a25cc5b70b821b82255c215042616fc8894421847a01ec9f843238646131220fc3270dee1cc20c1c5df0305104618a8321169d1036a0592de8817181c11643fd87fa4f4c52143fd86260c7c50943cf82aa0f260f6929e874b11342258f1087470e8c224845521b10e8e849844f20f50e7e30d842a867317242de865a860311bc9aa84768383111c0e042d98c6a16b20c1c037049a060a16bc2d711fa42bc2218f2485af433c79b8437216d0a0631b86391841094e96d8afd0c7230e2103c1fb1099077637b82f283b33b8c7f682471e2107061d08b610892111479d41bf83da07bc4c941bb8c2619020dad2872631059e649804e82c703bc27186970979045e2f4932480ab0c0414086ed0e761efc35e81b510c2249449b8bfd248e1c443b0875f007613a42e981bf10e64bc48bf833b067206e40db81bb02c6059c309824905b21e74434886d0be2182c11482210382045c4018805119e14bc4ab882d0fb21a7c27f8054838314944ab81c1113a22643f181d911d507060e088c51056076625c869e83832114006823300aa199c1e441bf8d7a1cec3df8281060206d437689250e22219c11082d6836b21944378b2e831715c4955417b8ae246e440b894a815b234c464405d8fd2054a00bc37d0cee1eea002c17b0009000e00b85a1148a005c2d08003178202b4543805d17f651fc08683bd008a33941ef8c568007005c2d080ad150e000c200859f0b42300c35a8799036a06fc3c785190a622fec6078ae1148902b600b85a1038202b44558403178102b60e085a1002e1674603818b0b122f6c5fd858b00ba25c44b7859b03ba44145e08c0d0746310c05685c70e961042056c01703b246b4056820683b30764103c65b1ae1077628c81c10b42005c2ce8c07031616245ed858b182215ac02e859f1806000c35a87990f2a1e3c29886d9181e217c52285c70d461a949bc918d03b21d7449e89290e260be4186915116d9076622784471961070600b85a10b3a301c0c585890b1601742cf8c030006243444b8011038214c436c85c70d461a9421493788383005c2d0859d180e062c2c48003080224320c5c003002e16842ce8c070b3e300c4b7897100ba062c0ee8253076a407c2e786fd02e61e540dd81b50f1e081c1de8045222e36dc8fd81d922f22e0c0e08692840f25bc4b88253076a407c2e786fd07620e7c6f08515083a37141038472873f0ed429886d906c21b7a129d01f076a117402180a120e219741de86d90a6251c20eec18b00ba4c8c001818b0b42005c5ed859d180e017447083b502e625c44b781dc8317000c00b85a10b3a301c1da817300ba25c44b7818b17b625e40eec1dd0b7e1e0432d418b8316000c00b85a10b3a301c1da805d08ee0e7c5c1878104a50e7e2cf85a1002e300c4b780030b3a301c1da805d12e2407c2e786fd02e61e540dd81b50f1e081c0e0439d87fa1d7a103c3b50f0244fa0e0c62b0d6a06b46e281f30f0229145ce8c110ebe24dc4a0886f110e0cec1c2827f05f20c141798b6c8317000c00b85a10b3a301c1da8173030201743ca81bb036a07040438207085e029c57189dd031618ac23685df04920e745c191d7067a34646878877034a1ffc66b80db09e60fac4958ee90b050e762d0859d180e0ed41ac825386aa1b820c5c5a1002e000c2ce8c07076a05cc0c5820780ba168400b897112de1674603800317b625e430681dd0b7e463435b41dd894e238c2b3418b810e000c00b85a10b3a301c1da817300ba25c44b7859f180606d40e0842f203e028405485cf15c6062c2319071248a158c91c84c31706090c370802906b603345ce82531619062e6b8818b07d2377a0c5c5ef0b3e1684741888b1b121f6c1e4405d800623dc02e40f1a5621d8202ec0030bd6005c2d0947f178100b66d48be6802f03c400b805d005905be51b8a570946264a016c02d002e1e7c00186b50f2a06ec0da878f0b3e05bc95c89470eea2a44615897b182905be0c5859f02de005c3d1800317d2076461384a10796279a0ecc7d10f9a1b620c5c59f002e000c2f385eb0f1e06d40dd8795005a03c40c58be912f21dd461584c1182a07742e8418b8f3e1ad495c8415128e15ac3ba8471152230ac04389e5184e1f549498ba881e300b400b87a3097e000c00b87210a3205bc0788bef03161b643e787cd172a2fb452086070815062e00b87a301e200b4244841f000625b40b785b70bd651fc0c540f18006005c390802d02de1e8c3d081d90f9a1b642f585e7098203c44bc41dd8c722bca0ecc003002e1c84016816f0f461e840ec87750db21304078c54f01e214d20ecc02d002e000c95b81d912f2179c3b9932483b3005c01692b702de000c2f590f9040e1b643b988be805b005c01681d90b3a167c61182f90f46) (q (ReplayFast.packedGroup 6 0x7ec47b43b39f6a091c76f4387804e30f411883b3070e0d5c4b04387987a091c606824913ca009c128838904e609d41c38369130607e45fe85931e72088476d49e5804e09441c4827304ea0e1c01181f9002a02cc733864f13c90ece0fc8e33004e09441c48273004e09441c483b3070e09d261ec1f903f630ee7d99142876704e40138251071209d42e681fd0b7a07e4698833506c60db437b93cf05ee076c1d94c39803e24820abc1ed02ad30360fc8e3293cb07e41b489830b26303247bc2ef279a073c3d4834c916722cc254484b909611c2427c68706651dd637a853107811b8e0e988f6870f25540f881f903f6279471986e318720e1c053828928422aac733877506560b1ca1381ac8eeb07f40fc8774870f213c4aa81f903f60ce47338387155530e64f281f903fa1b8c7198c2586661a1c610c535080127962de801527de2592273c4e713c92136063884c90ef1f4c43b4c179b5e4d0a57ec17515f92276192889c97cf0b3490c41b381fe06ca5e2c7432755045e22d811696e711ac8ed4b698de24fb2338c0772589108e3388422965f000c63f4985800636b22e1c13904a2009c2e149818742462a4bfcf1b286d25d6a3183ca8d1b0794346496f8c4245524b5c59f24a9258e2bd8d4892bf13bca0a495b83d246e2438c305241d212e23b858908590e1e4aa884f010e029c4b589850c7221c44258883070e09c44b143878f860e1a438c027049e07fc118895b06aa2582427c027109e21c4118895490e30d644b0484f86be009c128827306b20d841af8eaf12b6009c4b0896312de0c3c62a884f232221c443e838707021e249274959818e44ba454c8a926a10e1e984838692a307a493b46e383f22dca242c6870a69009e4ac8b2f03fa07e40fd80270cde09a413681d7090a1b8c4b7896303de25443fe888307020be418182ef12bd25460fc945722f5253e86a82491ff11b8e4ac802704de253a242c959004e09bc4a78959004e19bc1368b2f12de258c24a896b0dc6121449089848dc72564597802703f219bc0fd826d04d202dc0e881c903ae25bc24a896b12c607bc4aa81fd110a21fc3ff891912a2018437180db010e2f9c78e864f130a38cc4ba856b035a0b1c19587750669254ea2683628dc725640fc81fb04da258c0f789550cde09a405b89530dc61ff44418485070e26143de929a890b1f0c24249758f864bec2d68961130625fa490c7cd2535009e0138b6912d626044ac8b2f1f99009e013898116d2253c4ac8b2f093625ba013c975004e2564135898306d2256448bc0c51825081ea1989171241009e4ba858712b20314103801f130609ac1b180a703e205cc013497592b203141358bc512ea304e0539398804f009c00a8d8692eb258c5fe8953130207a44ac80c5040e48dc442881f12fe16b44c2801f12b646e44ba4bc592b209ac5e24c0d9c622ff64bf8bfd12a5300600f8362978b18ac01185c912b22cbc2168c0108e62564062820703f203a40f88bc50b2638cc00f832a9803021c05389631302254c0f49237110a207c4bf8161031e2ff62b8897491a307b418d88d097cf07ec0c24bcb83de50025e2c1fd03f207ec0e381c90d112dd60fe81fb038a07241a687ab040d2dce1c48e3296d307e494b4b59897a3f42070c31b01c12cbe0688679040d02b6056894a961b0434604415580c205524c1c17d13051d9e33982688ecb1d9c3c48764961708c433192030d092bf614d834c90eb093c425887495c3189469048f382721f44903450386de1f1c37588f30a052a0e12c827495031c6c39087ba94bf2f5c53f857717a1286627984e120a527e63d887a30e510efe0e481d1077e43e40d648e18de617f2469cb592262234c47048c38f86230c1c143e393f20f8c1f9909a93f33a7c1ed8e8893cb13ac26a908089a3139c27284d1210926c62b8857d186126260f481e7138d260e0fe81fb0e9e0d324b4c5690ac61d0c2cc48d18f9223421d5c1ed244631221cdc5e1075504e609c839b12d125f63e8872892f7513c73649798dee0f024a0c6ef128125c63bf865a87370e6c66c496d8f9650ba0c2cf1d0309255e37b82f480bb167402e43138d7e0c4c96e405d821a0172283c4b10a0e06dc8ec43078dda0c1c389417782ee4da247ac6eb11ea252a4a3c1ed2801025e3e3831f012d25062588a8c926f18ac93b493189ae4202497c4d11edd24b61f8906c924b3f8c1238f0292031f0c1c145e58bca441a47ec08b252523de0ea87ba91d70b341b642f18dee0bc21e9d3a707a60fa4852406d806e01b494048e58f9650b2470cf9f09c2437a469c5191e8d233e29993570a2d232631a8e66917f0b9410c48bda1c213847d048aba1ba421c26f90ec914b19b4244489d8526077244cd2cd22fd221e574917301fe04ba43bc3270dee0dec17982f103b604fc9b387ba90e714c446e486d8afa2a12432c325271521863dd85590c051de63bc876d0f7514b659a852d142d213622f912e908b516c254482b8daa1cba40bd26d069246f2402c76f19451fd62a887508fdf185c30c87ba8fd71a94370434b85d20d2a3f4ca6113f2044c50c47e38daa17b23cec5b91a591e6e3d887a30e61108e06584228f331b2c36885ce883f1f4c20f47959eee139c7b943a387463cfc1d187951e511e3e223878e8f2b0e8c2238f0e8f1f10d483947758dee) (ReplayFast.packedGroup 6 0xcee2d1816b93622a4a08fc56f0ae22a6c3278a9681bf047c0b585a30b4e0cec2b88c0701be11ec28084db1b15037e3828da301be13c42348d5a8677047c0b5802f0b4a168c2608a91152612c4280847b1b4636443ab833a8a03362c19d87571af913062d38a8682d705ac6d287571b660cee27a8d1082d7136c6d9411f805e047c54585a30b4e2fec60c8541067611ec0b5433b9a9a013a189cba304d62c420b5c5a717f61c1404a8c1f0c9e306c330862b24b62e8c1a9816b06e22e120b5c16b0b4e2fec330862b0f4a166c3d9890b0f8a50a460e416b8b4a30543d287b30dd61bbc60e938716e1047e0178095183e1c14327862b0b4a166c2d185a7188a047c1ae835715162fec60c8c1518362e8c5c281610cc248dc0f487c90e7a50ac442887d10f623bc2a685011a9902560178a8b0b46025208fc02f1b462d0c08f8cb91516061c0948cea823f0ae41588ceb21fe349a06fccb9030e001a017c02f01be326440140df81be047c2b581d5039a21040d687f102d613742798d9119c635820b5c56b03aa073442081ad01be00bc382816b08c61e0499f86a714fa2d0a0b5c313023e00bc382856b03aa073442081ad014e168c60c8c1f06b22e1439e816b06750c4e2b581d5039a21040d680df005e29543a9858d19da36841248b431a2648f453e40df805e29542d1880701be15bc0ff8b4a81bf047c403802f0e0a15ac0ea81cd108206b4053808714aa037c18981ff16a10c4e1af81ff1659037e382831311221edc0f785030176130492e80df0f8e1ff44418381056a2d4448f8b4c8a07168c2d385028627168c2d3889103de0c4c281cc0718222cf41ac82b5055e2e0c44c8380862713a438287b70b4a168c2608503184630c45a58c2d0626193c2d78c2e8a0711f423d84e909ba1c143db85a50b3615040ff8b51169232f4281891f8c9e16bc5a7489183fe26f219dc9e31686307c15a82af06b20d7c5c28ba3067607bc9668380900f00bc401ca550b6b07fc5a1428d8176198431a919e823f2104688402f805e02660278221023d00be4208d11007600bc1468c99055215ac0ea81cd108206b40c08705085e22442da8469009e201c404891f1a760af4401907d0131201e15487a50b4a1ecc403489185521e942d287b3229a22544058807823a14d44cf82bd0e5516d656d8c6e805f0a342d28cf3100e2244017853319321c1421783d10b6a0e9c6ba402f805e329a679ccf319320aa40c0811d007a16d46ba4cf38b4a168c07580ef099237022dacc990e0a15ac0ea81cd108206b42d3845d1b4636cc2da8d8a993315ac0ea81cd108206b438285a50b46344427a84dd09e637046ba84c71932117423486951b160f446d18db31bd2329c1ca804d009e184423d85d30c0231e2146c28d0f4a1ecc394499f8b4a168c07584c91ac9200e34a86970d32477c694428d933e0af41ad82a9108206042d28c051b9e33cc69584f5007603b408e880310ae0ccc168828c933f21043d285a50f661cb46028dcf19e613d4027899f183932fe3968c04972f0044010812a908306942b58840965313c46b04a5596522bac52a856f0e0a15ac3db81cd03aa169c0d68087014e26b45718afb06be2b04260892115ed2ca608381a50eae2ca40038cbe965316942d18af315ea12c45754a7d9a4e06941578cea945b4e7493743fd87fa2e5c5168319165121060e681d5035a210408380068e0b29f438285a319fb33f45f54a7d94fa1c146808b951a060d8459c4d03948207b42d28be918da2f82680c7050b462fac1af8cfd97e215bc5f04cdb99fa34041588cda99fb0ae41578d3499a3171c2dd865699671e0432c47058e0a334421984391aba33f43828cd1088210cc3638cba8e0b1c146594cd199a2356c2228d8c99a333446c6844d0d8e32e263bc00f18ed33f66598cd199a2112c21f8d8c99a336842198db09967168c2d39199220233446b9845719653346228845319a129f62d18a7d15162a142b68a9294fb168c683896317c124de49b8692840f0c743038206927b0b2453e4507927e21ec49e88cb0a0d2a363778a8c99f31a446974ce99e86091c8074ce58c8e19342e74ce18b46007c36987cb0e861e1c3dd8cdd8c92194462b4cd78936306a667c6d50d9a173a665c271127533160d08642998311848ed4cbd89362d3265bca6b0aee2d2a65acf0305623bc2658c2b91ead32b63a192a099571bd439645258a4a4e82654cd1b0d2532967cc90fd1ee532262c481731911327699f8728992f2bac503851f15e5064e2bb81929927022c92e4c9182da06b2644c1f1238d321606780288d13082c3444c7f80f2010c22e80af0bd2186c757865698f334cc1e64257a322199c12b4c738f621e8c3954c6d82220c4428f813526e20e023ccc045261902b60568940827304e43cc44a78272129a002c139000905b609c816c98bf04e49c14c57827250f262ac13924c1313e09c946c989704e4a124bcf82722f3a623c13925e90a5609c8294988704e48ea4c418272482a61fc13923f530f609c91a697fb04e48ca49e5827245d24c1c139231d1d9609c91148cbb04e432e4029827200a22e7c1390b9d06c60d892710ec9209e4138b4e92ab0e1c4aa49618f3616ba178c1fd03f20c9417848b784920934768485d90ba22dc25448f781da1a6489345c5804e09440fe81f90b8a))) (q (ReplayFast.packedGroup 6 0x3496325876f1a47327c0ea4d1f8f520d0c1794d07864a333c3954c0180ae08621f7cc0106d10f66683941b07de0f6268dc0a31705346617a82f7057a0cd263fcc7f1ed9345637b832512d9344e3e585a29a2319bc128802706fa1f4462b81d49a1f14648654d0b879a0862684c1d5079a327c10c4d079e0a3c3c1f28df49a0b0b940ea4d0383ee0ccc17181cc9a0313cc3d944f78f6613dc8f842ff965a0bfc5184cf98c3233d63a485ce99e7160c37e85ce99db285c1868b2099c7338c5d14ceb8a3e279a671ca310a3e2ea266dd3570c06234a66bc13918e51d363a685ce987b30f470e814b1d6532fe7648deb029637fa65ec5ab197703f48964cb98efa07525adcec91be5201e403830d16b50d161a2819906d132be27b84f5210d13b627684ef09d24242653ce63209a0f9481b4ca19ed241842719052993f1bfc37d85ce99333aec645c2491c8d321e00285669903323c05781450b61188e31181d498ff0abc80b47238e3a1c8c0ea4c7b8c3a173a63ac021028931be1a2807f078d31a61a281cc94c30d5c8eb47e994c21fa45254c658ede1dec0ea4c618e3e1c9c0ea411d9d72047239fc65b0e7e173a62ecc570e55266e049808f133531667968ef898a33db4736814920b5311635586650cb502ae03a80aa873713dc8fa839a917f17ec45f4c3d829a051c7ce4c239c86051c7a74bdd80f210a405985bf232e16920cdc07503352f2e63f875c8b4b080c00081cd0eca16925c1c21902da1d940e6492b8bba111c422892a92e31ea43cf872a801312a445887db2256002441648b599ea12a2459c5e712e12236446847b1165216645a88588727315c1c9499d8b6202ba4cbc3c10e5e179c62b499181ce03940e640f182c21ce407847eb8bd61faa4c3c991132e262c0898986932f04340888996932326444dd810b13392dae0e881d702092cae4c1878694ab29544d64b2986da4c3c167452d8a5a2d3a56dc65d0a2d2a4600285649503129c2b04a7d81f6051252acacf09322b8a3d7c7af0acd28ae51591d6947f177c2f18faa942b2cac50a8305163d28f604f802894574bdc65049ed8c2223da4cfc5030545125e24b8c3492b7125c543491f966a2cf424b8b4c9217157c46c48eb91d63c641238ff291d709241268ee491b3188c216455d8aba1b8a44ccfbb07092256608849913dd2246253856690c31d0c0bf484188f643aa20ecc470052133c04f8005083a0212405c80b056a0aac7ae480b9eca0abc808417582f205d40144807860a0c7c5b543e187c24e9a401cc4701d11fc60f884e08fdf01840f5831b24c62f2a0b3c57d02cd170e2e182688f7f096430647bb80b2015c0e647b789262b8a3d9c7b30f6e3e5c2788f6e8f6f136426d8f768f674f947d247ad80fe07323d2c6f7270d1c5630383210e291e7621484270c4615923bcc5e7267e163435086a3000e19523abc6f50a621cc23a0cb2d06a62c92003c00719f11cb60038a808e0b001ca3346ab800e1fba354c00710c1180e00386028ccb001c3bc434b800e0d2a300c0072549108600384208b03001c2c04017800e005a2fbc007288d179600394608bb3001c65745b1800e4fda2d5c0070d51169e00394548b4b001c88145a3800e51aa2a6c0071a9d150600393808a07001c3554501800e4b4a270c00725b103f600380fc896b001c8344267800e099a207c0070e810f3600391dc8727001c61e41e1800e45f20efc007223d075600387ba839b001c0f041678f7e4eb2087c1e9287e256a04cc78111d500262d985b1081e00241e6404f8d06455a024c6a725c100be4f68bee800f00bc0b38adb000e31bc024804f26563142003cadb0132322c00382f90f4a16943d98cbf007e2b6c0038c750132322c08781d50fe2321c26992e91116225445d880b1a7e16ac6328c59058a1532027cadb03aa00bc027816680932b6c04c8049191502668f08099000e0be4280410f87a22f741e88adb000e0be43d285a50f6615046454049800e0be43d285a50f6632fa003cadb00920754017816718a2001c637804f947e31ec0278c9f03063202027c02f0cca059a003c0070092314428181d503be07340878393112a20dc4eb824718c20e240278d2504b203a413940078092001a1c9c02f02ce17941c98c7b11b2327a024cadb00923202087c4f709c2329c3f88c868093043c0248adb18f5043e01781670b46169c2fb4049805e059c99c804f0c02176425a8431021e00fc1d4888b045234943ed912b18ea11ec1e693510092038c630459b87120cca2a6c1d51685150639885208a072b6c63445018f4a1ecc39541d5855200bc0b392190132336c0ea82a9009e088469b8c5c83b71e746b44007800e31420eac0990f661e9439585010b4a077c0ed81cd03aa301429a8d428a03140415a8d108a030be43d987a50a061cac8f082f90f66140c3d285010e5a16946024503805e28f40b34501856e373a0ddc24903750bfe17f8b5e89830c541878a2a8677003c10c40df86be09f2017c099005d025666b8bfa805f02542b587ad0f4a16942d185a70f0e037c9aa8d9d00421324017833b1b8213646ba433b89b62ca2017c02f0f4a1eb42b580950f0e1c1432780df0b4e1d7454581df039a2fec57584c119ae0cea260c1df039a32ec045833b81d2278a04ac02f0676025460f433b8b4626c419d856f1535) (q (ReplayFast.packedGroup 6 0x183e1148dec89533b5c1118df6873722d4794434b84920934776428f980a13ea005ceaf04e209bc33e87a10f3e1e9c3e687d1001612a44f68e3b0696183c14788590452010c06a90d92016381c85e8a79085e10cc90b8d9b21e10a3e71d8859070e08a484980331a2e37c47d38991033235f41b6836920460aa4164833701da43dc1cd828e90b308a411290628c1f0d2c71d80d51d46392475d860f0086089c4bd8e071d2e29e42178433242e366c75b460f9d7617cc1a583951c7639fc1c385d710b203544c080791a2e37c470e8991033235f46f4836d06d2396421682a905920cdc30788f71d7d216675d82271cd90d2e07380e50696399c6ed8c68869734842df93130696399a254c00b0fa21e9c3d0827104de19f4254888d095b375412482291fe112a633e826f04e23abc3d0879f0f4e1f343e8800b111a216407380e501aa24ac2568d171c0e2f7412482291fea3d4c7fd843508f612a40ff8dc311612f766ef8bdd1915381e021845d242e46344c885c91be12f762f985d3008609240048bdd1f7100261ca8e3f1c52184421a80089c0b09242ef8ff5201a4014308847b0eb618ea445c2491ff512b633e826f04e21e843d387cd0fa2002c42c888d1256222c2564df1839e357404e80a319a9376e17183329117092496182291ff63fac0ff91af1a2e222c7a98dc390ae0cd41998cd3057a0b44806915f1fa512b66ef8ddb088e03542568e82925722344954d9583be4ed26bec19906820da2495c249125608a41128fde94730aa436e492b849225ec1138e46911b216407380e51b2a223407380e5125608a469085bf18d248ac51c492b9a4216fc7458c6924560884713488d9a4216fc03b81fb01ce039406a888d1afa183410f82291be2370c7e3892b1f8537c66e18fc8911b34842df807703f6039c07280d5111a35f60218cd518d122363068d7d044222346e1d22b18d1223694b8e25088e22326cacd210b7e4c4c719834b842a0d2c9e64d7d9cfa3a547688ea090b30f4466c804308423b2469044218842092471e8ff107ea3fba210c24908420f7c1f28ffa884350746ef400b8fa209c4137867d1d72002c21088591e4608a40c2485990b227b685582291d19216642c885d9e7e08a470248598c1a0354733833305ba0b4419a82a910ba08a486c90bd204610dc23d82c7059212a47d3885921ed21761548ea31d2e370c72c82c7059211ec70e885d1d7d216642c915e8843002c13782710f9a1f4433e8421030a09241268ee0884310841268ee288433ae419982d128421e9c12681ff1dbe10842ef860d01aa0cd466982c71b2a0da419b89ed04523c847a08ecd1de610d423d885d90ba457a4f6c3951c0637e47038deb1be217cc4f6400b84de09c43d087a70f9a1f446be8f0b00163c46112818480173c2ca10800a9e1739b411490629afb09bc13887a10f4e1f343e88d7d1e0b0614781c2251b593bee07b82c1025535f6a108efb0017002c210c33f1afa108277dcdbd049a3bc61148efe82eb05d41b44ee98b6e170436c48b59dba22d47904ee59d4608a486c4ee39e2e08a46fb4ee184523bb276fc24d1db737ec1148f289da300fc23d88449d9316e41de4eb98b0a38ee84f8e3b21560fd47464e3b87ba0f7c75d4585849a161471d8e031d130f746fb4e3b87ea0f7c78b45858b0a4e3c6fd4de5a8ca0cd24c0c9811bc921162238845235d38a671f847b1c7926064c08e7e94f311ec2548a7926a137967518e8d1cfe379474b4bdd83f211745ee4e0b886a22d26facff705723d3266ac765066522d666a847b116922367128e271c5200fc44691ae8c7718ec2544de986da0da415e8d4c9bcb11ec4228e829bbf09247204ddb849238ea6eac2491c792d8e1028b629ac7358c85383f31d19358e1ed8d628b0b093478943e78b0a0f6c1f38f049ba3375c6024dcf86f6173c64f85032799372e3808534925711ec4954dc79ffa28c26e1ce05086e3a5a6e0c8e7289536f66f9824d1cd936ce6d98db9a88649dc5eb4db3977618e45eb4db1849a37fa6d7c215042616dc9a94dada00609341248ee09b5338cc66183cd042936960a1870105260bda6d1c6450c96260c6914da18ede186432d4d9f8fa21dbc3258c611abd36760d587851ab9366e0d58d5c900f201c9a64d9583e20d542104d91856a0adc7c64d8f83d626826c6c14b029a382a6c5c12d1aad32fe64f82f296b732fc5ad4d89808a4cba3a8c6190ea1361e03f91ec9b0b0cfc15085c70fb9360e64f82f6861b0c3418c8b209aff18a42e74d5d86da35741b44d7d83e20da26bdc1f10332028c2a68b828e2f1f1438b4d778b4e1b7a3a6c34d0e921d326bac4ed1f4935ce8f58c1c9ae3042c7b44d6d8a522d0a6b4c07725fa4c4a082c2bd058e04126b3c74306d135961bc81d519eb078467a4d6387be3aca6b0c7490699353e3d48d4e98d331a42104c6f908e31bc98f80c10399357e62b87289abb0af41a64d5b88623c7a6acc7810bce355635586549a73189469c4d4f8c52327a6a6c74f2505352e3558750990306846404d498b6202ca6a1c6510c92327a69fc5c90b7a195269dc2df054531d600c8c749a730d1c11f4d378b5644b2536c08b14d934d664487508f4b1f4c3d24d338536311a697c7bb042534b60f881ac9a571ea41a182f699731dc465c4d29a6e6131a693c6450f9a) (ReplayFast.packedGroup 6 0x8bc3068bbb252e4f8c1c0887f1092093c21b84491f7e39cc1119072820b0414004816b194609bc0e58a0f1c6504160c583e70e3e0be41ff80090d1e05ac65183390fa209bc0e59421051203a48d08a0f18de31843558cd916ca34c41638047188e041443c84c30b1e11162228bba90f3146466c83ff10f24a5a5b2cd071a560d9243cd40716ca4afc49f43e787fe0024347816b1946062c13781cb28420a2407491a1141e31bc06083e7090621e462d8ca306721f4460586ab0e52333c64e4c0ba52e2e4ca2182f9070221f48c887d10f521bdc6ae8d310b8a0d5458c8b931b2e510c49b873b17012fae6d0872c888b4a5c718844d088a282a5d9c5e7170f36843914b19889a10cc2228f06951f077c09349ed9e12091c7f3493fa80e055c9f1492b86920da40b991ba82d700243b7818b0c9619140b58859989a001a0b5c38718ad047e42c811f02d5216660f8b19183120ee5f58be10ae22a1225ec4bd1bf1171642c8b091a8a2eca0c5c83b13da17141388335058e0be4004864d0c8e193c1bd862b0cfa2e1c234845b08ca1a3ca1082890d6e34b4137869120ee0da491c8955193e24ac0ea8d190b821cd41018d251a1e308496f84af151e2a545d7940503162c645d5418b8ec624fc43d8bab1746062c5394a958c560e0493b87c310fe24643af8b19152a1aec60c4a959ae62a5258cc577023e2a2a547d07717620e04442887d10f6464469a8a8f1816351458c4a8f823e4b945474d3598624aac54d4d0f8a763a1c6874d258a3237425c3c83b13da171400486470c9e0dec3158335058e2e1c2e086ff07fe33640038d0f8e6a32dc1aa874f20ee2e4c5eb8a5f24ed32de69a8368970f255441d89ed00121934323864f06f6327c5ee85cf1a322e1c05383690e92001a5c3c0090d1e0a241378691042e35942a683688b8b002432686470c9e0dec13885c5193e2f745c38cbf000e322e1a191bd06d20d941608c888b8b07e40fe85c505de0da40539420970f173c5ee8b87197d2f766259420970f41d414e836496272c4c9298b86941f085c00783e10f7527b641d89ed141e00241bd85e91b42001c5b1c7011841283e00489ed0bd2368441d837b19f60eec007801104de001c42386ff0e02085c29c852110f127b613883ff10760dec004826f070e21c46518cd91a1e002c19a82bd13da0b941718217000e003c39a8d3907c215346f48b9314be36ca4f6c6870a7226067178229043e3f2a43cc9ed1301002e651837b1c66085c007801900b20f84423854d06da0da468f800a9077002441d864f04de09c4199887908d2116c232942103960a245078e33042608542fd8c21003615342e0851706d248e42664aab8b4e1b62507c83b001221e4234942108b609c4199869104de10bc665867d01aa14ec6d487a91a7214542908c83141d21e61ff82710666332c41d902700121a44137864f0cfa03541c393e11c6636a410987a91a723abc007801900b221e45558b63014e24b44c84b6380320a24180854d0e9e0da2555c42f08be14ec507483b84e2002441d8ca3066609bc10a8e32925b0d241b4483b84e200243b787cd066609bc6d443e1a42e0a221e9c3e110760f4c83583dd211120ee41d83db125921665b18b0887cf21641f083e7048e20ec1ed8fe494673f7c1238efe91631044458830f062e28ca507cfdb208240e453c904893db08847d882471db1260680082471e6924ae64f8dcf1aca0cd41b482c71a5922d62e786fd8dfa17f2458cb4f06420c745074179810a05b40bc836890e30dec348868f0c8a349242cc3e107a60f9c1238fe8908b0de40e647b98e520b243cd47a794be38c231dc7a70f721a4a2c2c65d00860ffa256c2c91a610f0e3d083c2895314d42014421840a21c21cdc36906da002e149834c801300244f6839b001238ec005869304de4f0c3348eaf0cfa03542548585084218ec11490d9217a29e4219842f095a43c231dcea31d2e29e4219842f1d6e12b60d593e7277a399a254c39b001238ec005869304de039c072866b0cd23abc138867d070e12a411493c308421ee406a90d91cce3f3c9de813f001e00643dd8d7b242e0fbc217817d14f236d485e44a99c76035475d898100f246346da80a7014a08841f78e3502fa1692210ce490452402a004c00b0d2609bc1cd93c3095a0e6c005869304de4f0c21080e701ca19ac3dc8eaf04e219f42548fcf277a04fc00c87bb0c76174c2f9822903f21ee406a8ddf1af60fbc0be8db5001118ee33e826f04e23abc00586930cd20e6c25487b901ce4ef43dd8019001e3f3c09f81f927861084072866b0f620354645888b0492177c4228d7b242e16141f7842f08ce3fd41a0817d1c0a4014308847b279a18ec0ff82c9196d21160fc87b901aa09240188feb108a35ec23d83ef1fea05f46da460f858e34c2004c249001112a62548229278608841248e208b0b11748c644a9a786514410f8c8a87370e6c144942100161a4c3dc87ab04e209bc7338fcf277a00642a693f3030a0fbc1a682dd10b10e6e005869304de0e6c47593f300324ef42c2824d095116161268f16873709bc138800b0d260a24a1087b90f560e6c7e793bd003215349f9818507de0d3416e8f02873719f4137858501aa0e6c3068aaa873709341cd860f1162382c1148df8916308a46fd439b9e520e6c446c4351e41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d9431d800904e209bc54a832515552a562a482f9152918ee138863b066a0af416382a919a60ccc0c5853b1bae148416880091d5e4e6c8688e9d1f0e406c2f1915f00624d8a31dcabb160e18ec0c5826f04e20db41928daf00121f448c18af2961b019c503463b8c762c1e55d818b249918ee0c581f10fa209bc0048693230618ec3358a0f15e74e6c94b4abb8316002466c8ace953f2b0450385c51569150e3e8836d0592150a54acd3104af0d5412b48738aaa163a333c3d3159d095e54f8ae30cce21ca0c5c18b05f200241388335058e095c560896f101b2bec5038af915d62034531496f96ca0d542b58a9484af09c40c5833306f60cd415e896f05f20024137840110aa3abc12b81f10a6a1a1c1018a0f15820f343de838310fa464454f8d4515c5095e1ff8eaf12de2154138818b06660dec19a82bd05f22554137825701ce010c6b48df11a91095e138836910aa0f0c1378009051250841a68d19045e080c83b8ac1070221f454f825715c52a5657d8af915d62aec35d873b118525be1ff896f08ca11a40e586470bd2062c17c800912aa09c433e833506662b041638c9f16ca001c1b490770e6a1d3c54a8afa92df0ffc2f48da10d221a3c0c5827106660dec5b181d48f73116c99a418b87fe002413887d103161a4c1e188550f7214c44b78aab9582281c5798aad15d625f60f68c6c92df0ffc3e8818b0d260f0c42a87b90a621464004865f05f209c4137832515f62b045038aeb10e64f641aa8a6290e72bec5608a9f15e62ad455d87c3040a4e5a3dcc6690fa209c4137897d0f7217ac37086a706da39c40f88d21284225ba0c5c7d1001209c4315868f10e64c541b284010e3e31848bc8735031629e657d8aeb0ade2bd20c5cafb1582062c503487387fe17a4347862b05f209c413780090cfa0b1c164832510e6100428c86c70396318439a8d391b42509c5b28de920ee047c5c38ac094e741e45918f0c85330a6414e832a94e3080c00080e71322312c697493f84523a246fd48e18512072c0748d331a5d233600285628f5f074c3d7486b839e02143b2486592ae14d20c5c1ed24ed041632586450d22315c62e8769000d02fe2f386d88133179c555405d8dee1aac683400984e20174606805d03161f4400481050c9a191c62e899718ae026453c826f0c9e14cc05f836d06d20b0c43283791a9a3abc003859310d30d244348e3281332554004818b020a193c323805d0eea29e43e8864d0cfa315c62e86b5017e0db41b4809905860de46a680070b264a3c39a86b7070e47045d18a3114e62ea45868baa870f164c83b8387174628c408f8a73021a3da235bcbdd11391116734822920b90e1e2c9862b0d6e047c4618f691536043460f40bf8fa20024326864718ba315c32780a703961a3c003893f0b4e0b341aa8cb680bb25540c581050fa2017405f871f00121a3c326864f0c5614cc1c3836d06ca0cac8bc8d650b462f742e087350a2e47145b2856b08ca33646dc8b92870f062c08287d104de017405f85330e3e002434786470c9e19f4192838706d20de48bc887918c20d24757844510d3084c697800f0032039c9aa93468d6f395435b4445823e38c21c3c2c7014e07c41aa8b650396508414480e908ca31842a680c1008e32dc09e8028817f0e1c004405d8316041417c87d104de002432686470c9e1a3c4aa8c5700ba0db41b2832b262a15248bc8d650b462f7422285c119160bdc4398d5f098e080c28c83ff08ca2d9408380bf17462ec45d48bab25fe2cb205fc0bf10d207b41c0888110fa20448c88153026a300c6a28b1490d3285c5288a5325fe296a35bd27714b502fe52581ed0702220443e8811232246ac587405d801204140c589550d1e1f44137864d0c8e0b246af805d263e34e4630405d83160b244398325058e002434782f90fa20414137864d0c8e193c33e8c571abe1464a138b6506d237a483b83791aca318439a83ff08b61adc470820317662e8c5af8b0706e628c4099886917322e9c53880bf00b921a6977886b10d2233442989411a8a2e6a5d9c62b023e2e1a587cb0f1a8a2fda5c3c3811102232c93b8c3116f630ac4a08c1e96cb029c589c2891a5929e613780090c9a191c0fd931f1a72315c003493f92aa24ae3bc8c5c90f30d548bc85928b8b04cc0ab456787ce357a222c2c90ef10e1e32686470c9e0e1c1f3c2c9260e1de21c3c7d1070e357a0b5c5e7260e2e1a082c10500121b1c004818b0fa209bc1f3816b088a1cac4b886f71b5111162f3871b1b4221620b5c009020a0f9c1ff816b194631340c5871f000e368449589911d5e1d7466c813101ce09bc50782f90a32494433e80d5252e24fc7d9821f04523f0c7e38fc5086229e21f3c18b0fa209bc004868f07ce47342d18da887cf00240c5868f189a2ecc0c5800902d6328c08280e71a2e313475787d104de283c347872911ba1bdc66c832b057a1ea462682f90806494494b940727c607b41c0887d232221bc2e283e7033248546f48cdb178d0f9e3ae925118b636741a685671c62131c5e888d30ae62c4a082c009020a17a40c587d10d1e36842d1826f1b52062c00481050bd2368434781cb18c20ce6200924c820b062c08281c702d607c41b68369113a078c1ff8009194609bc10a8cd9144238cc66c8eaf04de05ac00483391bd2165422243398c56) (ReplayFast.packedGroup 6 0x9be357826e9503010c9564a7392aa33922a7c54f08b216e421580210b761332523c9550b9d043e101810e941f001c139406d872e01b228ec51d25d5025e2958096915f18244574295a78a0a524e4d3bb073525be7e08fbf086e3b524a9cc3f0bf925462bc8a9a929b15fc545479586422722272c4e5129913b64a884ed0f290e9e01e915d074d2546843908b09ea3dc22a4c9550a9125362758d749257364497c41b383660b3a473c31b14210bbe65f81f905dd10f627090b11e4e10f483c44e196321382470c4dd1a02421243cc5bf10e3006410b4869863a0c6c523480d9b8e0c6c1908bae86231ac49a7917285ff4f1462a42fb85fe0c4450b82fb14490c46182831116411fc621d90428e9f03fc0e6430386360c0c51147118fa21caa37cce5d08aa39b22bfc57b0afe307a36dc7c30df1199e3e18c6b1271160e2918be88a9b16ac5404549987e35fa27bd1f109ee48143d9454381fa180a270ca731646356a213c64b0f9a31044c1858288433a7c0a38f8887c333cc0ea43878cde3f3a138cc571abe1da40ea426f86860a8212bc081084d07163dd821682eb0274051802880bb05cc02e417186da1fc41b2412395d6281c2948ace824304840918028817b0f74747405d83a61b8c0b88d4a8017010c233819a80130b0c7eb81dc800f017400380bd00160024138814112aa330c719817517ba071449087b10cd219ac69282f322de095c9d88ee684af14ec1d783fe838b00244aa8cc31c6605d45ee826f04e205041b6836503e205c468f84e1275e1eec060916f277a18bc2a08afd07fe0ec4623417584e209bc1098fcf00b224841b6836502e21532005c00904e201740a08007017a25541378cc31c663abc0ba800b0f9a21c434983c30cd64ef49e68a0f0032039c0f893f9038a0fbc8ad829d187e17ac12b400b84de09c405e800702ea38cc661805d06da0d9400581f102e2215450785b70b7e170436d83871a420784174834c870f09bc71983c303e20024138814112aa508407482f30e2223840e2804504af3c2c56e8aad11ce4be20e2c3ff07c105d67198213042a05d400c801b0b7e17040e281f104820a8c4a9836c80bb02f400387d104e209bc00482571c66080c757805d0dee1cac2108cd90bd64d6c1c34421957a2a745518a01158e0c3c0f68d4523260e0202ec95504de01721f0cef5204e2b121c3c217277a1704654405d9c66330c3e88da91f9e08544b888550ed201746514257817a001c3ba896e80bb1f4434989210c8e1934495400780ba001c05e8271001205049dc853b22dd017602e8387000e02f41388257184245449c592df05820da4644940a84af09bc05e840100ba0e1c0038271001214d48a8938b127a050c96f82c104ae502a1c3c9550f9a1d3a12bc1411c660dec005836915ba07c40b981e1141e06b44a685bf1bce2be46e08afb15d61aec82841cb993e17f20a0c14115860c6c5044141863a0c844ff405d800e017429d81cb187202f4003800904e209bc6108ac11c66330c10982150bf6006c0a085c10a2e133412b81f11019095e10980c31a5e03a40cc93ba839702f40e5826f1c66084c10a800f0b6e225a0e5c007017a0ffc138826f0012332c8138abd153a2b4c5588421140105d67198cc3042634bc00783e0823f05b40ba405d800e02f4004840119964ee48b740078012255405e87d10c761a4c1c3862b04e219f4003837b0b461bdc355805d0e6a25c43518ca3059a32dc1aa917915f62b04531811f12a1001e4aa80bd0fa218ec349838704e209bc12b85430cce1bd4a3482cd0d9a15243238eaf03960da41bc887922f221a40034667817a25543e8863b0d260e1c12b85330a85152666185488a871f4400489550c761a4c39789970c8e2434333438798be1bcc4b64257801209c412b91c11581072e1aa80a7196e072c0ea4257817a3abc3ba87d10012255431d869304e209bc33e85430c8e193462b8c5d0d6a0b3412b836906f245e40038735070d18ee334866b199e31ca2a1c00904e202f42008eaf0eea1f44137868f04ae0da41bc85430a931b545f5454392e236a21e6d2f7099635320c5c203042a043e00083cc817b150c2a4818b0f9a0be4004895504e249f431d8d31066a21c48c18129152a14c455680bd195a043a05ecacf017a0b745794a958c7625be0048271155518ee138818b0f9a255400f896f0c760cca4b7c18b003e1f344aa8693189a25ba087cac114c62bd40878aea92df1a3c32287811b3d150e138818b0f9a25542a1833506661d3e00f863b90e21a4a2a1c9550a8634c400f87cd28b22da434986f3188115260c5827106c20cd42a4818b06c234c41bd800912aa21c43928eaf03e21f34138826f0d2619ac9e88a0f15e614c4555454983160d844aa8d310a871bdc34e8b690ed61b4461f8d1283c306644c8418b831607841388009085b2034560430180ce39520c5c1e104e200244aa863b0602062c1b683250a322a7c56743018fa20db416485430e52191c3268c5683c318ec17c800904e2078419a8ac1058e25ba0f0c00904e2062c31d8955159e07c405380e90182072c2a487d1152a146493e871f0a662a7c192836503c2482455d8b650e9e0c042168045268d1d3e6df874f22f2374c61f80070f3217b255dc589081a39c442a846519b12a7e17c8b0d153d2a5631d80a72842)) (q (ReplayFast.packedGroup 6 0x6ce03b80b2829b35e409380f50ad1052e17e851b029606cc406814d14ae2964303835d1056089475d414d86420534619835d186e18d41138eba8367052c28d82fd1c663c2c0d98a5714b220ac30382491fbe0d7454141b382963c2c71982fd036609341248b5b143601dc5418259069e08f20d9c1b302963c2c28d82c0858b18d45eb42c1a21618d43cd41b39c66052c62682fd06ba0d84541827d0e6236b20a5c51b05fa06cc160814b14ae296438586070826244a160c2c114ae2964185870b0c0e289448982c507ed244e1128ebc85830c841848b7905820fda0d9c51b0366104e3c08c9a836706cc52b851b14b2181c2098f6b1c264192209c2fd059a24921fbd151180906ce28d89550366179c1fb87811586499c51988e3204e100c58e8bd526ea181c497903b122641121fbc1b30a36326c17e83f71c6506ce719851b189a0bf449281b3082628ce32c85e908d21f845ad8247143506ce167877b0ede0d740878a8304fa286c00f8a9d048e140c1758b5b25c606cc4c849258a3630f420986590a3617a423487e1163a28cc49283f10e0e10045ea4c3d9c66146c17e83f787ee104e201852687ef0114602841307ed20ae52b863514b51e6e60f852b186d1d5e97185148e63039c0728d948a370bf439786d30eae295c52d8a4b0c6a100451b86090a36294437a87310fa628c43cd893d24ce4704831479b8e5e38cc49e84c08eaf0bf439786d319da1e6c8878c830c6a1bd467987310fa62eb418d87568f371cbc17e84010f360b3461e479b8e5e0b340a58e330e5e1b4c933882b0f360b0c8138bc70a3e2f348a884c08f3747343cd8c4d077a38cc007804500862ecc5ad87d3048e2a0c50d814b829a052c1138e1a987b30f48d14ced85fa1cbc36984011b2d1d5e20187570fa60ec47198ced07ee2a0c6bc8249143533ce5e98529183533b61ad827d19b7245c1394c83962a18d460f851f18552c7e28d8a4a832718d43e08192963b41341148e6294772a0c6d64a1f95864cfa50ac077134709749f949799fb20924827452d8562414217ec40105f914464fd80611345143e5e7895889834b8c9b242fd85fa13049dc8ce522dd130617e84c10a4e343a260c4c105fa320c0ff852c89830bf4260841114760c5c50844c185fa33b21fbd1410a1e14442fd92e285fb0bf41fb812322dd0fde1fb81ff16690fde17e8c8305fa13041fb83f32099130673583f11cc50bf617e8d0e861f1f4471991cd083e09b40c542fd85fa130420f8cdb16390bf6679879b239a0bf4187827d0fa228541e0430f8fa6107c39886f5163d0bf617e8315061e336c13e8979143d336e20f8cda99e7343c68084c11c6647346794d0f844a089c7584d019a0235b450b4d01862a0c3c71991cd146233ce3e9841f04d6062a676c52722dd33962088a09062e27ea637c7d318dd338e734875b1cd92c7e50b852306122c7a66dc31505fa2892652c0c527512c7658e8309142128562d186f5142931be3e8827c93ff1d3c152484593fe211250aca150a46285a2c1c5831775289e2088317144d2b4631184290ab6121c0e64931894226f2497cbcf091113aea008385221230ca13ad2d504f509ce13a827289d343f427584e9125d13ae87e89311949139627284ec836304340d884eb15a12b0e2e38ac296c32fdc085895a874b19bc4aa864714e6327c10685fc83832d840e083a48e971aec33344ef8942504a270c74b138d0e961d2908f089e3c32220c69323064fe221ec4e1087a31bc22044d589aa439c26b8fa889ab13542778f92999f30d44f7849b1821332e615851f14b52dbe0998b6e99871bd400f87cb286207524b1c963151532fe2498bfa849f18dc1274cb792aa1972657c437217532b62498b3c99530d1c1b24c9d800e1962645c273246609f213ac00704e9282e16f8341039925be505896e94eb1f0460f4a0b94ea282c110843720e532262a5848c98df114c722424f8126093a2a3c1610a8d068e0d1819d03990016002856898db129c2b24c6b834206640e64c5f8f62353a62ecced169d2ade206853491c30c841848ab68e9f03ec3a747b38cd617f227bc4f70f6613d44704c558dee1ca2623cf6b055e4052620c5e70d561da432a4b15962a306a188c31125bd17d66f385c70be92a862ae8542908b2a8418d89fa81ff03fc07d8845054130e6311842a944f0bf451349ff862a0c3c4ff4c278cbe37ba605c7cb0e552cce51a8b33021629ea311c61f0c45236646c8db50b452fdea018a56964f2f3c1e544419e12110483748e7969a51bc4de44c18982239c5934bed802e48ac1334beb9a260caa5edc76b160d2ece2d18d0a9757147c5a44ba78b460caa5cdc31514952e661bd86f70d552e1e22784351e3d2d963e58c5c96c70dec6914b5d841a0c0a329d1510ca64b7a2c1c58314812c8e27f831b27f52c668e08ce2962b295c28f8c26961f274c5ed849b17d92c3691c8368960f1ea43cf872895e71ec43d586b3179d2b4e26c90de86070c0c5ae83091495256e53f895b152d09c63e5827092db25b49334ac38b76195255dcbcf091d2ac62ac855108dd20860f2810d0afa2082555d1bd021d14963e38524953f350c54ec01f18c9174e49188432665013e2e9804e8a4b0c7c29245078ade141a28ec1ed0a392a562778cae8377177c0dd43078f8e0c1a457c7c9115d) (q (ReplayFast.packedGroup 6 0x17a48b5434b86963c8a62ec88b21b127ae56e87b715ed06fe0df89eb03d6271a5d6c1e518b9218e431838095df092477749eb837e28c206dc1bd01b50dee58d846c8397192c32281cb06f527464e389eb1759267e6a2894313a10de61bc899e8ae7307c2b98c1895731e742b14ab3989a3552092c19502492aa662683e080ab2acc5778af11552015455c4dc380e6034a6dfcf39045238026b4c6ff002d30a6007801b1ad127ce61489f29b7713748164db9999e1aec04a45a18d5612f22cfc59f0b42300a6d1c66f27790a5610882949ab71cec9ef4d499dd24c9c2b44a939ab62a1454d85731525346e4f1849517f533860ea85fd094d28be095930d145d30c68e08fbc963b2c7411282271d412e1e11282271d692dae1348b6b0b852c666dc8094824f04b458c8126831b4d840c687210e361aaa2bccb4316a215bc5a545779d3e08a4869456d8ada15e4618437b86f63382178c2f10aed0a363e0828c89cb1464272419781ea065a274c51909d114762258b86809f113c027431f863e147233ac0cf0915112633a86fc8477186422440c9819208ea485c081121531ee0fd8c7a82f300640bc4009864a0022683c1f11a352e0e0fc8b8298f30e5463c4ce18f9a368a538c1f914e115de37b8d0681e315dc07845a583f21692146c49b051923de2c38ce085670acc47b45c5860a1712673cd491515025604a89e286432bdc67389ac82ab0c840aa4085839e075c042486b993e21aa6dcca870afa333a6d9cecb1e7a138c7974daf811629aa6cfc9a303a928be079851692c7415c81a486b90d60bca2bac57514c5134e517896309a5322664480d09b37366c56e4d9d84c609e2455c8ab1685366e4d684a115ed2d6e5ad8b42973f170437d93cc8e1b1e845cf470ba81e5044385870d21b5365e3a7829e80a3014475482211c59356e9738d5a8f5f036454c454d8b821ebc2a64d9186f60b843554d659aca2cd26bdcd7b09ea136c7c24b0f891a2c3a6c5d257035935fe01d80371d8935f66bd90c509c63e226bdcf8d2192137486b4d759f3243b427190dc9ae73a6c11490c69227142c28489129adb0b841a181d49ad330ac2474d65969a128c4de437986f20a7a6adcbf10aea30c26a7ccf927952a6654c89e2985f30dc2b78c2e953327bc2b789e89077307454c857d186d15ee2bd883a961f122c24480cf2779124e2498b0e990b073c1a082f693d7126c5ce44ef9326291424d8a56892713bc4ee849313d530d64f784a1186912f625e81d49857032c642443d887a2eea1cfc48f01960e7a569c521130125be5bc89808feb478c34d44bd821e19ea224c76d0d5a1fd2218d29712de112421884bc810b021432e4aab8eca0bda534ca69166e15d45a04a539556085a4b1c22912c528be73d8229145d134e93f8a5289a313442694a53a106136c84a4a2fa1e6423426f90e092c73ab473b84db1d011346268896309e228ba4b1c4d115a6422a455cc2b167120ee4b1883a89cf28d403089cc89a722ac273909109a6438a056ca2514a628a40568a508af720ec2b6857b1525352e0b98562890b12141994d49953615bc549494d929a2f821e7c061079d2a8610a8d2f1f9e17ec0e781d11542145a615c56d16952c6e0808b1a97572dec5468c2a950f2a5c4d0849b150d2e7e3d487b10f6a0f8207fc0ff054528be26d907e90d321a459c493196862eac50b486992622d32241c483087918f64348b9f064228ba1d4c3a90c79218610a810f0e8a080c0008215042634bc08780190036218269aca8b0116278a2b4c4a70ad1274e4e9808b150921b64368bf09a674d042b447ada03e36fc2e746398c721b2203dc07b0f5934b600991c28c4f189c8e8499b802634da313c99b0c4d34ae28486a89a471f440038c8a8873461421c4d0f8ed61cb2082cc4d020934064aa86690cd6335a679c1a30b3118ee31d8692990302c4057801919010e763e1839c99db255431d85ae9907184c14346f98df237ca631c53b029514de3098536974b01f421543a9a2a60ea2435c1d710d5290e3a2836294271044509831714851fc62fe8d64887310e45d284510fe110e6819905f0872411a62ec1e71325289e5138c5c987b3f548194c33a06208a472e4ba5a05e10fc81442878bbe0a1c1004a4d9cde0ae47074995949a292c1908ba4931b16ac2634795931a0c6c3ca498d931a0c744ca4a2f90d228ba5eac2b70556396a270c4e117291d5e6eb875696f336ec5e34b5b969e14ac50b4b1981a6077a52cc07722cd20ae00d882a947b110c81f417b83ce05ea19dc5e908ca0eec651833a9467043c0e24099989a0262296c52d202128263ea918293fb0e3469c81d4924b3bc46f9423b847609a20a5c87902961004091491395420732470c0a514790c2e4708a09061627f245cc1a50161034633c80d08297052c43ccd0f22dd03460688268847f0964139834f047e21e411e414b82961004293430f80c2274a17ed40b059d052e17e814b07821bd437b830f16310bf60a587d112aa0bf439786cd0daa30fc18782730d260f0437986cd000e29cc2008b1d25aa305a255c259095520ae00c817f0f751e6e00788b88e6309cc13e80c504d1146e96a8276806700cc01e8e0e882706941fbcc4d05810bb60f9827c84cb0e341c58d3918c64f7413281d505da31a2160c0411b16049c07280e703bd) (ReplayFast.packedGroup 6 0x319454f8c57066506c6306807b02960b1c17c837d0c3a32942f4865118ea38d41e98c131c8a18ac94b81b1109a44443d341b197ae256c9b78bf7178e15f40d8460d8c3a329498f837d00f63914306825d02960cac19a86f718ca304c1b6437d80f6052c30e9209108e03a40fa807b22d631d46868273150609741be91d712b225fc94b437d8cb20df475748478cb201ec928943904d6052c757807b02961964a1c925104d634341bec7cb06ae354a03dc8470c1a096412e837d00f61dbc584407b8c1a0964719860d04d601ec48b837d04b2475c1e380110032211c0fd8333066a1dbc3c28a9f190e2bfa48bc60d06fa097412c88470e8a245c584cc611c65245e306826b108e3abc43ac2591c65211e3f085e90c1a096403d8d0d108e04a41638e32908f09ac12e837d16520da41a38c61124d183642386590c1a49443f085e908de211c32c8ed110e9211e93d876d86a609ca286c70d18ae14e203dc84700f60d6493d407b908e4c7c03d850d0eda09743328d131b95143642381f10c3a0d841ac83c7172e3a7a03dc847018a4c7c0f8861d1b0e0d640e683c700f6143412e8c64908f211c48b865890eb18749049434908f49440f8861d03f61964423931f24f64ea4008801906aa50d43008c908c4f00449a342318462001c7898ac484633a245bf8f190cb22ef4562862b04da2c241188f1506b629dc313887525d93a26562834f1d113c661ae8f15966207fc5624f138cb20d74744c1ff16613a062f48b030a1d347600387d31ab21caa608c35b1d01125e24b8bd695d30c245744b618a66107a3dccb61123d125e24b8c10895717a43dc407f989a482412c8d1d095609cc03f82e31d113c3678789e29bf73c346fd4f0f80c2292a786c2471c813c2607580ef225a431a70ac03100763852783c48d195909ee3e9827a90db21b44a64c2d84923f8a4dac9b50116299a603c095199e15bc54c8c07093630b2781c95f1ae9387e70f8fa89df34a1c8ab4e1f8452387a778c2ab1cb53bbe33685408887110c8594eeda6fe37aa213c955084d00d67b580351dfd3b9e80682471e812cf64de849916793b8e0e881c903593b8677c81871ec93b7e3528cba94a7197454b49538c9a254c53949638faa09b452944df89be258c83044df9dbe414c26f902e9dbf415c26d902c9d9f1b1c1ff4d5b84fa09cc33782689187356c4614c6995ba26b424a8ae297cb2f9423841d389724832092c1cf03a631a207ac0f5024939161c4814a9c5b39bc1588e4c98eb17a42014b77800e38b2585c2e50efe09ac199441d81fa1072581c61b1d9d28f66e0904f147a3be2574cb7b156a2ddc5818ae916ad0e8e11383a295d31f0439d8635044e2c2a47ac361116116761b8859c91670b0c57440c98b9e310c0644297852e2e7a03dcc7500f51dfe3d487a1021e39122cec73d0b3a23d21c2c06703da1f243048fbb0709185e235877f1166316c65186170d36453a570c259111208fc2558ae12786163468992989db33a2c112903a8d37179c39f872c873f0e7c34d433186660d74198499b9336225a76bc02f063a138239fc6190e7d3b560108011046e170a71fcff5045238fa0edc5e724264f1c39181da9da307d41394ecf8bd2116c32b4e5ba04a08a472d4ec98dee302a762c32704e53b065ee81dc9d7f09441394b7396e611ac3c28c9c9d7b1f5419a4eb9987200843014eb183aa1cb494c89e49d5b0cd47564eaf86ae0cd2756c8b1180a14d48b74ea99b16323c1524b2b8b7e16e494c8b2a9d3f1f746c381ac9d3b310c13c4e9b9976073274bc9710f0d3a363e88e729d130e3c0e64e8383ce022c8f94e81869e05fa73fc2471fbd354e19a8c5506550fa62dd85b71aa50ea634183e9075139f68bb92f7258139ee96294229cef19bc9e3411d8d3203b408e438586360e12739c72b0d261bc43798a728fdb04d429187ec9cb31ce494a4137853e0a8401081369cab001c5914d9fa58a367a11ac6130469392676082491d9d2b6e37a8ada9c8f1f0c3b14a2d86e202e4516444983aa0b8438244278892109a722c2e5042938ee3dd88be9c6b08fc4c04e2f8b7210a2160c0a70581189631282409c5b195c30d850e9c533e2c15c90da893b2ce424e8b4c96c3001c5b04e278762200a712c469251138867c582291c29381e7038aea87c31dec3b7864907c135f693385e91a7e1f843a64d7b8f224eda05ecd7b07ea02f26bdd0ad07be3af21f2cea521b60f948504be39af635f2140c28117c52fd61298bf50c6a2fca5e2cbc524ce224265dc50b19752d1e5a28b470c662cda709c35f04e5382e1ad827295ff15ec71846e38af615da2afc0810abe1b8a206c40d22a12abe9cf8aff155d381e57d857d14c538167ee824920bd37e675b822921e137de3bd8b869be340bc50c8f689bdb1df49134b878406000435584bc888b2e1c222455f8abe10aa25ec77b0ede319413084bc86230c448a84d0584c2341254bc70d0a2d0f569d28a9683b323ac27d83d503b137560038dd49bcf09440134d3d8ac21dbc93643d99a7a091c1ec4dd5a34225fa22ac4551e1e3cfc2288f3888ab1154849845321e1115622b8455211931063d4879f188137461a5818507ca23aa5e8ca7f17a62f445c98b810e7a12fa656c38904e52bd659c8cad169915d657a857515b9373e6a08b349b8f03a406282729aab)))) (q (q (ReplayFast.packedGroup 6 0x1d3a0d1cc4d034522ee6268cc2911b31346204889989a31aa311cc4d0c45216e6268bb2909b31346ac4543989a150a421cc4d18c920e66268a9c84e3313413841e1989a0782419cc4d197120766268d02903731344264809989a342a391cc4d0e451f6e6268c608f7731346974393989a0e4a3bccc4d0f751cb66268c448e0b31345c146ab989a2642354cc4d0ef11a7e62688f68ccb31343964603989a1c12300cc4d0d5517de62686a88bcb313430145d9989a19922d8cc4d0c01160662685808b5731342fb45a7989a17922a0cc4d0bb114a662685b08a4731342d54503989a169a280cc4d0a81139e626850081fb313407e440f989a103a1f8cc4d17f9077e62681de83ab31340ea41cd989a07321edcb7907b614a42918c1487b72c7c5284303989a32f2116cbc707e2336467d868f249a24846c4845b12aa1a442f48647265e003c2598b0f07b609cc12c820306060da46e287db0a062d7411643db84e609642738cd919f61f6c1ed83f507be3b62259cc4d1a110c0e66c924d19f609cc12c8749074a0c0c1e383db0fb50fc65e3931119b10f6e2598bc707e60fc41ed8e8a89671a3c13984b31242493496a8cd9177e273424a8bb489670be425980870d8e33645e489cd146a2e4427387c324ca06f492544b38a9209cc12c825110121a7c2738e8719b20fd41ef927d1b1212ac7be8f171dce425c2598ff090132f1c139825905f2080c11647fd874a0cca116c1bf1b4e295460f8939110220e411683dd0fbf24fc1238e3c8fb72bac7868dfa878f0f1c6534503989a1ea4997800f0bd24934539821919f2140c2f282f306ca14cc19285211d0d1f666268e9a8f6b339c97289b118310546279815087af0aac15a8f5f1eb20f5c7ad478f856e387a369cac915963024566469784c209ca14ac5fb052918e66268d5101a6180230ac7a919e917d64bf8007182d153e6d88eb28a97114442d41db989a076a2a4d2d504e513c622e87de82b3092463e415189e2387a092cc4d04b234e4139838b071a049451940db83ce056440d881d10221ff406d81508a7b0114020847689fb0f945f044d7a5160ffa23cc1f306550f261e48c48888726244cc89f28237116408d443f83f230fc3378b9f070d10ee2f38997187e1cb215fc6b1057d0eae7628212872f14c420043778fa248ca191cc2b0915082630a91b510860822182c33723ad08d60308a36843f04d45b742059e06257c27a84dd21bd07962768a9509ca13cc87641a788f6184463c41978a4e26020a9c2e31a5d04c69ee8548800307fc5928001145229bc0f28007171a04c4135835d160a2e3c31a81531702052c28c8531170a2e240868135032e2d5c5749328832f1f4c1bb86f70f4a0b346ac91a482a7001c5c6835d171e1f0431a800104d62c1433181f514de28a41e880670c121a1448789151072207c0cb8b5716c21f4c1bb8323127a48340e2815b0d1a2e12098cb25000228a453781e5000e2e345be8369246e1b4c3e588811022069c5c0813116ae04cc18281530a32148c6558b8882631bdc47285190636019c1c28157040604c44ab41a7800e2e34514814b0a3214c45c28b89021a04d418d83aa800328a453781e5000e2e3417c838916fa50044408867034e2c941928b5702660da411a8b81040a087c00092ef19862e22102ca2903ca001c5c6940111022044102423594522d5c09981e5000e2e34a0088811022019c102c205029d054e0a98205821a2e120d3c38905520d8a0cbc309040a08b20b1d1e50d3903ae038842f1e52112c79c80eb1e62046e2a788970022004c2fa40eb832e3b34794844b1e7201c421781631e8244640098e03034e3cd426b82251dfe087c76e80eb05520abc23c8ef281d7380c01d811b01d5069e7018225034d03ae2ef862b01d6080208dc0ef106a202408d8149028e3cd40d3cea71dfd058e0cb8ecd00763ca42258f390bbe01c4315842f0572058c271853d0a960d2c474883510662024484914526da39e20cbcf2908963ce46468e03044a3bfa076c9eb000e31a2075cb590f7e0d2a038c4430d2e10ec038843520f501c621f8697086a10bc99580431b56436c540914b22920f442dc80711f16069c9da819701e618e2038c78f1d4242740268031072e089482687b5105e20fc3ed8a591ff601c411a87d9066e03ac0768f09203a13f4153917105ba3f223dac8e91116222494b478f94b2222a21fc697086a10fc869458b8b16502a34bd0b30886112c85c81ab0886112c85c878f085e166231cc99118e1058e15c85db0d2e138c0b188c5117620dc48d863911d11e3e21a844b21721e3c005888d085e26d46cc80e719723a54112821f208a1ed47e349b5a65642fc021801f035604a47c082b9016601dc71f824914ba27ea446c435089642e421791da8887110c227888c8887110c79440c980460322092c1d102491ed63da8e3a8a5f015c297407b800e01ea4acc5bb1a9d245e3d88ad082f300440bc484d83f2341a423cd2b1a6d1e9e2f58d768a930ddc4fe43a58c9a0e9220dc5cf08361522313c037050d18364da8aa287cb32fc60d40bd817a0f921e3c3c720760f7c73543c787ba0fd472f437d9b660df470f84dd1e650df626d84f51d8d07ee26d8e16836350e48eb8627078d01ee03d8e4504e601ec1be861d1c8a183498f81fb04ba09640a581b10fc2) (ReplayFast.packedGroup 6 0x1e1421487f5004223a21d5ccad1c6508b64aa8693131212aa0dccbd7139e29fc5c98acf0f86324c0dc88fc841f2f5c53f857d178d070e4aa83ab07ce070c36586450ed210ea0e1c3e70756179c0038955041e0f048e689970de21bd430d86470162323c11684cf0b6a1b1c49783fb0bea0f4c5bc81c28b6b0f9c10783c10dea1bc40038955132e191c64783ab239a186c058822d099e4dea116c1731a65083e00383e70b6a083c13683ab0bce1b1c71983ff045a084c02b805911121d52116c0090dc1083e1f387d107561c6c30085b50bce196c5398a0f1c6608341d587d10e36180436385e70cb616d453983e71c6633641ff8955141e083c99f86171c66001c4aa8a21045a17dc2228c3309e618c67b582291c1d16d61d5871b08d71a8c42c43e787560f9c3e8871d0c021c942f389550d9630fc13843e787ce0eae36389550b6a11ac323864d07fe315c42c83ab14e61ab4316ccd909a62f1a1d5c3ab12aa16d4323864d18ae1a3c2fe43ab800e1a3c3e885b51ce6191c4aa864d18ae193c31687a5071e09b410a87bb0756170402e87548c5b191c4aa864d18ae2164327827304be18b467c922b11120da2316c27304be2554323864d18ae21643e88d5f07fe193c2e0820f0c5a24b43278d1704e6097c00383ff08d6255431681f70fb213dc116462d815202840d083f10a6517de1fb80a1024116d634787d1000e31dc2fb885b100a16d40038c770bee0eac12f80b1245622222fbc5b5000e0ffc1c4827325aa305c94b45b5800e31dc34787d10b3f25c442d8e3287470e8c59744eb8dea1c842fb8516898f1e0450f43a38452261214ac4f70001051617c8e33052a05140f883a31b8d12fe2fd896c874709ac14487ba852b07c40a284bf01d2030c06091a105f20d7c13580071c662c74297862f0b6e16fc2e092671e0a0e8c6b58acf01da0ec414a86e10f4a33921d1c3ff19b2212c1d18ac4897f05141f2c1f11b8d05160a282f91c650e1649d835b144d051617c814b013a028c05380e512aa07c490b81a5035622243bc87650cba051453e881b0f7603f42fc826b25aa2ae417d893b059e0d841aa91bd0cc90d9e7368e63089e37ca165c2cb098d0c6e42a916486271de44b142d383de4af2127c24d050d03c60f380f0840f0944000400394960b4c545400195d60c4c1c28aa100022c445258c1f0636251c31a88811106204448892d517f61984a198207183a000c1cb8c148007292c18d88af0452237c924400186ce000c1f284eb004e0c4c5758aa10f920dbc25f8b1114962a2c60a80c50636251c440887d10fe219c42485b5003e34545b892ef0dde080c134822f0002093c5f040018d3e306496a8bfb0cc223bc39e8357000112fe2758027070a14c437a869d153e2c421b3c4eb0f960c4c5758385154222bc1bf83670a621bd445d94310c5a052c19581d50c6e050c8a08be108062da458883af27ad0d9e3648aa117f619841b3802706262bac1c28aa10d92167c318863717c222bc2758ef7280221f41f287cb0f920dbc5888a8b182a031437486f3002e1cd43a288ef00021bbc25f8b71045e083413446e987fe0ebc58e89830dcf1f6c200436795420c4c01384eb07ca1f2c3e487b10f56007c5888a4b151630545a180170ce604d409c83670a3227e2364c3cb0cf22c42318c313154222bc31843e586262bac55088af06fe0f9466d8be10c6e18c677b8def0c62197c1e54631915e37bc3308bfa8c5b1f2c29886f52862052c0ea82f9184d0f960f8831306fe371c0538be1000e0f9496a8b1089d70c4c1bf8995000e2bac55088af09d6220c488888112521d4c60e89730c5a14640a58dd7066518b6189800715d62a843a9837f132a22bc27588811252220c4888c1d0c0e1f246e487170f2e1b9c37486850c6218b44bb882d123607fc36449738c0e0dfc4ca88af0f9247fc29a8dc90e2e052c3cb86eb0dce1ba419a868512e60aa4318862d230d2a8e07e84cc9543001c60d4a618052130c5484385800e306c18988af1dee0e12457c1ed14950e165258bc706265004441891115d6019c1c288af04062c445fd81ff01a22d0c03d8a611542307a530c0d114c21232550c6090c6a3aea54fc6cb0da2310c0a58bdb0e452a7666b839285bf0b7c3554a8384c209e2521ca430f0d081654182051f22387a54ac24d1c9104762f1811c819b006496280cc951f2a3c70f82af1cb52a3e1588cb084133d2c7b48f671d8608247b141fba37e387c0fd8e1895030df4123824d15012a0e1028d751c3e136c7c74a819eaa401c26e8ffe94bb1e0404c43a387463bd20a9cc4d02a510ee626843a9467313476f4a29989a319a505cc4d1ddd27fe6268a8e883b313420e49fd989a3472213cc4d084d266e626899a93f731347584617989a185a34dcc4d0d35099662682648583313416049f3989a3ae24f5cc4d1b3d0f8662683e08893313422449b5989a282a4d8cc4d1b29168662685a0897b313425e499d989a32ea4cccc4d1a0926466268d96931b31346b641c5989a07124c4cc4d1a4d25fe6268c80831b31340c64127989a049a4afcc4d19c1244e6268912927f3134550493d989a33ca423cc4d108d24e66268d0e922f31344c6490f989a2672484cc4d122d1e9e62687a691ef313451948e9989a34da472cc4d13fd20ae626882a918b313461c474f989a)) (q (ReplayFast.packedGroup 6 0x1bdc171884302e104be2b2812f0972129a15dce67049230ea151c8891a5a07dc0e685290692359c0bf427f8f6a111213cc0571b85098e39589710dee062a104c7b51c6107f61c482bd109d04e62f288e90a1204e20ecc95506ca185473841c19786211c47485e5112214242ae417b89b6137470f4149856a1e3a09cc4a703a9040e59e8b3481f717841d640d38da21b2c6218d1281930f5454240b5a2a606ea024c0b50092100205ac76b016a03243bb85a300921a9c36881fd1886107c13940c9816a1b4441187830f02012435382c324ae44348ce931b054645dc73e8761067e004c1de80c901a6236427d80fa81a7034c07dca6313e23dec36940d38d5613ea064c0b50da21e0c3c086a705860a8c00983bd263601248bb919d0ec20cfc886925709d228140648b790d560762064c7830f0202d402482c322ee1a9c8ce876126361b441518013077a44342748a05067e208c46c81d9030a273453d8a350116052472440b580920b0c05a931b06a6149c1978a0c816b012405a861705c2052a05ac0b501f61e0406488d901a6012435382c324ae1e0c265812f02720cfc08141398d4e0a9401088f107a611d44a48b7f13962edc53b8b31177205ec5da41038a420f4c27d8ace81f702d43bb86a705861dac081876d0f620a9400d80fb08920bd41c48d1882070b0c35380c51d5a07d41a988e4816b375c024c0490a761a9c0e087770f06012413c81fd04121dac29987010c2e310c5e78143000e0b0c392895725be172c0878103016a1332024c1c104121a9c16192570eee1dac0fe82630d56039417480fb270a01241398d690ece04e426b42638f06082435382c303fa09fc15288870026008413184d6853709ac1b142638f061e0413183ff08e6446213fc1c106a650843bb82090ed609fc2d187250d2e255a13fc6a70586135a05ac0b5247109e6368853a8383082413c827f0f060b0c3c080d306c61a9c15280fb019223640e0847724ae1ddc3b582f914261bdc4ab838b04cd09fe3c182c30f02034c13c86a7054a008444389db019223643bb876b03fa09fc12185b90c4227ea13fc36308ee07041c48dad14c6280c55285751ae109e613c83530f0203243c188d9038211dc10482c30eee1dac35381fd07fa1b4440285a284f30d4c19f878101921e0c46c81c108ee034c161827f0d6a0a6c3928dad088609e214dc47703820d4c19f827f088609e47578dac84f3298c5018aa5157e042c43182ba8413105c161931b06a64c5c35382a304f21e0419f829b1b5a1ddc3c1802106b20cdc73e9177221a07f436f8b2b13e217ac9108208882f0b0c98d8353262e1a9c15182790f020cfc14d8dad00420d6419b87831cfa45dc886876b0cca27c4478820885370b0c98d835305f509e635382c3233a495c3c086ab11b108b635382c30dbd032646c82c30f061a9c0fe85eb01920a9415088870026008436f911904c611ca064c5eb0d4e0b0c0fe80c9187e17ac2d786de81931a9c161878301920a6c07b801306a60cfc2f588d90ed6034c0fe822d0c2e1b7c88c89e50e3a18a420b882514c60c844228ee1209508b635383530bd607f474e40c98d4e0b0c15185eb11b21e0c3bb81fd019211cc13c8c3f045909e635383530bd607f474e87830d4e0b0c15185eb0eee1dac0fe87e4819303241618353067e17ac35392570f061ddc3b581fd0bfa23f413c8d6901a2206c2e785a30c521c643ce48fd8bd60b0c3c187770ed61a9c0fe8c3f0fcb168c5958b628bfb0d4c2fe40c986a617ac06485fd85ba0bac17488fc81930d4c2f587770ed61a9c0fe80c9125a1bfc3f285fc925b07f435385eb0b9e1dac3bb80c905860d4c3c18279187e168c59540c99ad2032246cc8d906a61ddc64548d98d4e0b0c0698d2d05491126087821684c71ddc3b585a3189e2362069c6a706be1dac1b0877706b20a941508021003604ec131888901a6185c22482eb1c65246e82782251d45098e1af835913b61a9c1b087831b16072444382a50042098c47891d70542185c1758d5a91e31a9c0fe8de31b6a17ac5e742638d4e0d841ac82a50542006c01087770ed60d7c4788cff05c211244f58d5b01a7098c0698d9c91e31a9c1b0835905420a9409d835f11e2185c34b82f491e30d643538361054a0084150813b11e2222411e8c8f0f0607f462f85eb08d908f612d823c91e31a9c1b0878310464a341ac83610f061ddc1af882311e123f635381fd0c2e0bd461f8a8291e31a9c1528021002607f45959119048625241fe8dad15b9034e33680d291df0bac2fd821900361602457c731087609ca424c955187d20b688c80132681209617d8dac84eb0f2c13a482390461dac36586d11c26206c391814a90471dac36586d10cca384c40dc251004e310a402cc430fcb30fc13c473d83a21e0c0d647178eee1dac3148aa887470e8c51646f187461f92374c3a311e11b5e1d188248d9f0e8c41146c9874623ba30bc7770ed607522fbc6cf0dae2f3a2dacaa7154913b64d68acf09462bda133c26711ed13963bc8218899f305c3278db68563418415890128877266419941e589ca13b40f281511f310fee5e38be1093e278a1f3c4ab07fd0f06347876f0c96186c4aa88431552315c1fd83c125aa32b41f343fb8c96255430d884318ae1dbc5548c2087cf14e40a543c18c96255430d876f1552) (q (ReplayFast.packedGroup 6 0x210c45f800f08020eea3e0c5e926450e4e13e8659160609dc24683930712124c715478f80ee4fd22e1c02100ee170a3b9c57f12a225323b4cf3b048e401a296c6d30a591d7637987b28d4f374c3cd8a908b631f2c66e81d48acb04a4411858c890f04a40f885b087cf17ac3538848878319bc335866d10e24fe2158d1190fd600449fc937a84eb1b4c158405b84ea391402d800702960b2464587cd0fa21b7213ac00709e201e46ab8cc103ca0f4c5e3405b96e6118c99d805b179609d434883c107ce3364243846304ea1a441e083e7094b070c29d427597960ffc5e5805b26762dcc66c8275090f07945e3427588c619643b78cd10eba2d545b98275090e12940e781c70fb21592252c75d090e1dec5aa846300f2222405880e712121294299427584ea0f2c1af80b0847b186c32d823d0cad081e10382728ecf111c731451da77a1a4a078c7c101e10bfe37b82fe82eb14740ba8f3a8e67346c5f0470f805a229460b470d8cde19b49c646e388ce296231cc3510b9517864f885e08c432abc8e445ff9f9e123a191c489064603dc57945c9950e043427745bd85861a9c02486e08b6b0e241c98e32897b17242de8656803b003c00e801b27ce200a1c9c7cf03f20e4c13581f506be1dbc5c38861089223dc6a193e705110e4e1c484bd072619242da439387260e242dac49316390e4e13b826103f21f3c32883930b9e260c25983890f9e09dc130852302960d7c3c28353071620ac71b8b03124d12f62fd85bf09790cfe3b4833e833f17fc310868f080216d43d4819e8c430ffc2f493c7242610042dac7db0a69067e2da83ff008a17a42558955058e04a45cb86210d1e1a444528389033e16c41b2863904be1fc2310cab3072209f22ffc3ff0bfe3b3c02285e912aa1884323870d058e28ba310c3ff008a17a425589550fc20214456819b15661c043104671871239c2310c2c70e6517fe8f383fe8b6b0e2464e8cdb10510236046808f14c50eb60948631075a2cca2a0d3ff16ed14fe4f88433825218c21cbcdf1143236ea0cac195033e0732176ca951c92091c7aa42cb889e03aa0f0cbe10d762fc20bac51d195d03265818f49091101d604e8765111100160ba80c9008644640d28199034207840d58389000a01d404e86c712ea09cc12880270eca197466a832b05961c7c393836106aa4c8c00089eb23762f8c5f682bb01d901d60ba926b008603240f081d70342446499180750b7626741c481b312fe0e5c19941b3a5be17fa0bac0c9008606940d081e103ae4c8c88c85b90b7616f403a8355059e1f743a782a7027e05d40eb835b059e0ba46ad413b83aa0d0c2a040c981621ab400286e3000a25d407380e5000e010c35680c909fe4464387857b136213f40fd810d01ff08a47d04075836606940d98005264616e48c285bd0b761b1c3568043033206840f081d70fb2122c03a80ff05da04ec87a82b91f4504ee0f08149027603b4310824905724022176c199034207840eb87d9230a10cc17681fb065f08a41d5413b8fba01dc338813b13460d443b28a8f0fb60cba1d5c17b21ce13d47c942ed889646141d58bdf17b216d429f847b05da428a2dac44b15ae09246fa44338b6a1d9c2198f8305724302219c53f08662f7a2dac17b0b6903fe99185b701fd16d687484f51f2903fe455878e80eb07848c28be3075601d46478773115616d203ac1e103ae0684003809d00021d9412880ff1a82384c03a41b3a64616ec36386ad000a010c0d9870f0252485c05892150d5625d43f28be30ee629a42bb47e5800e15ec0768af509fe032408586208e1f4c8c2dd82cb099a142c63881010d551ab6002932c880f3a6423d8e8e875746a41038d2085db08a47424075966e2cec5a28b47080e2d02002c075035600120cdc3910fad02ce5f08c350c66306a002c0b1008601d40cd80750086452490a80e701ca16f48a587d9000a1de4014807912d1001603a80e7229603943ec8043036645242de905927ce00143d58269075501d603a817300864c8c36385bb0b7a02cc27880af18ee2334922807310aa0bb43ec40b382e60394073809d0fb2374c3878ab880eb010ca2280b101664f9c72580e501ce01d464388cd0d5a1f623cecabb15711e3e718922b088916d6858894f0b691dce6a08d3b125507860f081a1121d1db66f582291d991d9e87282291d551d861248c828e3b2fac19a46df96da4bbc60146d3856e3bc2314c68f0d2225541ff864d0762191c50786d30c5233c44148369057a3b545b592c50daf2d8c68883328da70ffc22d846516191a5e58687b48c53245c29188b48c433d441248fa28a57025429592d689e3010c278461586e60dbc1b88b528bfb20ac10c44c19bae13021d9c8b7076506d60da8c7c867f1dcc0ea42a5960612ac22d823d8d220f0209dc33f0fba01dc6c285c7047a0a9492b88e5002604ec3558cc485070a0c23d88a9113517860948e1e8bb3316c96345a38e3a185c36586d1188515d610a87bb102e062a1dec14914990eb61d683bd13e9157629a814a85f73b2417d44e9826a4dda26bc4d705f2208c764835f06c20bea26bc35f11e911d694e86d6888715644f9441798ae17621fec6510c922a721eac6730cee09440138c7319ae179c73b43bd821a044c50843ad821a04445334359a012091c79e42e1821e48aa0b8c3350656) (ReplayFast.packedGroup 6 0x76c3e5946912e2150430d9373079a001c32c8cd1097a15042dc8b770b6a05e40ed89710f0a1f2ca34861b1a52135c10384df0d8e479c589454182f2001c32c84bd03b64d7c9ff8a9c83b7001c6688541000e19640ed81790f0a14d41b0876f107214243fa8561079b15ec22241db800e19640ed80010b6a3afa0edc0070cb205e43c2853526be38cc2da8df711621c04284821909be003c99e417987121c343b7877b00f6001c0bc801f115e001c1e68cd10e1a05e441c801f0e7a314c3c2876f03b61f6c37a8c750cae186c6948205040d0f3638681791072007c3b783cd066613264aa85b0879b1c3400f807b000e0b9439841798e7a314c38687850ede1dec0ed807b066a0cac1b1871d18aa1bdc57e8531079a132437f865104e625544cc817910351bfe0ed80071e921bfa39ec70d03b6001c38c873d06c21dec3b783351aa61f6c7a483fe8e7b0d7c386471986be336a386c0070cb21c34389c38919b51c36767800700f60a241c493ff24263572382c0070bd21b1c581846505122f120edc78103b505fe0bf86aa83b7001c16481da8dff3afc14a4675844e089470142b781ee4b42156c195025104f654782b70559032e4aa85e9160612342458489019224bc06587b10f460ec447689550cea00a409e872b0ab91bee3b9886c870f0a0437d425384a60e1a37dcaed05022bc43198ad6835f40640d792408dd30ebc3d985ce8dc7010c3c780ab06991b1603b89ea87af0f5c81346ad92521ba218dc82306351a8600585c11ab91a6e199814a8d1b00141ff465b83de273a31dc76904920934775462392aa1f440e1863a8c3b097c3bc870489a313446c482048acb159494c45fb88ce1ab22dac0070b6913a628f84e88baf072439e45cd8f4223ba0acc5df02b1054e0e7815280ff187403f426584b209922afc6230abd15362e6854c8b8700442e145c180861b8a2ddc5eb0e3113360eb84cc8b3f001c386441b92aa106a093c79b024d05e62e089588047008c0bc43a98bae0ea22c5cd3d0ac515d658b8d488aa31f2c74b43e18ca20f82181c913060515362dd854c89fb075c51944cd838e2672175c36d05d60da222ac6910d1e0c0c291825f12a50de6348868f0a46133422a88e885d70d0c167413b86f20bac09d44f998e63a3226cc415161d132e31882b920c90ab670f8e5b055a2a3a235c6a108d512ce2598fa11eea13647c944b3a54e13cc45e448792aa179c651865b0d36332222ac5510a1221621e0c3891b590ee63698cb4876f21842ba438797ea2b7a075cf3f01d61152198d01925221a3214cc2991ac10ac608a8ea884f70cb41ff41e1963a04bc19683a104f60f0c42a82b10f4619ac3378e3308920e1c00793cd2232225c2dd80070cbe19b433786bd0406267c42888c707820e1c399802f10aa146429a8ab725be12bc19881e109f215ac922886c866319bc3d188550892016400d83c3000e1b142c593850aa607dc13342b1865a1a4c3ea8549065a09ec09786930faa00140038ed71c6609cc12c8dad01d90a9e02289fe84f704bc20090c310f104be097814a832306146d6814705d904be0028b1d025e0cb47198955032217ac88c86cd001e004c479827b28422c9c15382591e0a03b2153c213113a22cc0ee427b8a36124a0c8c9551c662c741968c7312e216bc0c8849318524b5413d885a83230cb463985af1c66001458e83cb032216dc29780e903ea395451d80ec83230cb463985af163a064409783cb09fa25c47198531000a225c908800f059e216c26587cb0fa60f9472a859910da328210dc5bf0c4615a2097c191163a052c0028531054e0a2410d82b107964ff49df87b10f4631cc2f59119105a004400a88c5189e166409742b1800e2bd427f84fd02220c54318421b800a508402292111c9e354424385b703ba031410d8e32854f2c744aa82b109260a9c022921d24221e6463989710b72123c24492190d4e2e92153cb1d05622f84520886902220a9c31842b18322052c298832d07861f4447d85af10aa1c446809119105a0ac400884410ac233f422242a7963a290418a886883230cc44868c73000a48a419683b7077216e42dd800f0022004c5dd84b30fa20ce40c8892b16710646167819115ba0a4c1534339867217d2153c2431ba1064616782a70322374456e44b398e6167a1c9cf31045237f219cc3cb00590cc6486872e863f2b7c56c8ad7063e2afa196c3310726001c4aa86910d1e17a46d0823d10b21b9410b84b30672146400288a51c660be41c481cb18d200bc2708b590f8e0e0c44089290e2617ec0f041cb865a1bec37f8c9f0396364463d8e708bf70d844e944b38726255492682170bd2368434784010fb638ca10bc5e91b4212cc09285e91b4221642fd86910d1e479c44b800f117e085c404885b04da0bac52e82cf1ce112ce348868f0bd219149a584b286630e4c4aa868f0bd22c743e086451b4232b44c48d1106611f0658e83930d221a3c2f4865b0c320ce43ed8389195a10ec94b473f871237a21ddcc77117e4a5a18fc31f14050e4e6aa85e912aa196466893c107263a042da82730e6209443e08dc703e22a141dd84ff1caa17a49e0935f0cb2479c44b8001001e043410c863105ca210a1ddc3930cb225546688e810b6a17a49e08d550e624d7c39f83bb163a1f6c58588428777052c2f493c10cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x25543378691076211a42328647033e18ac2f48197080214645d18aeb0f52371417c8d4b02ae01fc0d6811f00ba082c28181711532292c08cc061023106b628c8ba305f206b40f1927d070205c44408a991496204403092491829055e28c87a912aa0be43748e3116b21abc54c8a4b1b06036408cc21f02ad0266028840100a20ffc2f4838904621a44323819702320e943a487470131046602883ff0a3218ac00e85e9071208c4348845b08d211943278647033e065c39a87a9091a19bc4aa82f9023202644af8d4b037e080c257861503821e2c0f28381110221fc465891917561d7c3b184f504e22a344e283cf144909c64f383cf14a107965af86ef175107060e08b5f199a2ea20e0c381110221f443f88cb10ce24645d586df1c8e1f0c1ce86c909ea11f423f8f788133007402883890462193c1b282c907fe11940cf84690d2219bc48b8099036307ec1be80d9135904661aa834908f206b204cc05107fe08c43278465033e11a41c4801d06ca0b240fd837d01b22a6408c8098832f19bc4aa86d682e302645d189e303de118a04cc1fb06fa091c114900480c715c404589e880a318840b8805108be116c118864d0c8e2554031853b0a1a1c943e8868f10b218b442385591b01018e0b882310c9e014422d83d3178e117c326864712aa1a443478567032e02643df81e509a203e415f85e50ab20b1c33840519e0e08c4347869102e21934323864f003a0be4315805117ae018c03f81b1071209cc6d381bf03822664192873525961d2c5e341c185f22f5c6d387c3037e25541998c571a221cd41ce89370d6a1ca428c8bc709ea28dc1e789ce83630e2465683651a62263410681d880c7018c29d819680c700740b882310c9e01445eb868f0d22193432389550386315c42c873500c60ca41398da7037e24dc2b582c703820d1c0d841c18ad609a40e881c9035a37a452f406382e208c4327864d12aa0e2465683651a6232a40314051846205c432686470c9e25540288389195a0d9469883351a220d1c031c343236e33e2028c01d02e208c4327889514aa1a3c348864d0c8e255431580630c160f741fa92cb0386315c19488591b4e06fc39a839d126e1ad42b5872900a201fc3ef405196b214cc237934700a21bf40e04063803a05c4118864f112a1a3c348864d0c8e0e244aa82f91b4e06fc1b787c31202220443e881100c612644c980670fda3a5444c89e708fa080c15e8aa90d0e395c39a89c505aa1b22031c95505f229144ee80670fda2264601820305920af455481fd0d0e2c1c5b6851900c508c61c4801d04f905c600e802d0d2200740b88ca3249a00b42fa8271046214cc1e9896e8463007401685f5249a05c462d8ca304e2255416f823111c623740cb42318bb20f4c4c082310a4e070c21842df803a00b42fa924d02e20fec336848726ae282c783844310e6134a138c66d0a5e123a0b8c01d005a17d433689550c8a192c0b8851904e2149a0b8c01d005a17d4336817105be109c1ecc53313010b7e1cf8b0e82e3192c32287cd12aa1d0c42c8b630a02315c34d898106be0e3c1368860823301fc718401d85be0e2403d800702320074053809d03e2028c0cc935f04e61874398401d82322dcc00b8cfb071201ec003801d158637a41b682c9058e039c1c4827301ca09445518294803b046416f838900f6001c3bd876f01ce16c400e865682330b7c00b838900f6001c1448dc70e6207240f88171057a04642f483d90ef61dbc2d893530cad0f666be83688233005c1c482df000e0be431583d919b204645e983cb0cc22f021f2c1e500010b7e00b838900f61eac16f83e507de09cc81582610512357414c881b0ca217d494b43e587120f9416fc00707120b7c05380a30cb212f4072807506c20caa16fcb73002e33ec00387a30f6221341c483ef05be09cc1288261190a0cac00f82c715864d3c14a42df87120fbc3d5807b1aba0d3400f82df06550f6617c83ff071218849b78bf703da09cc06285f518260e0443f891900f60a241ec877b0ede19442d883ef0532206a2d8c27304a2009c2d888ae8caf1cc442d88ae87b30ffc9b78ed30c56125c6f48d5d0f861cd43b183d914bd18861c485488c3719fc877460393660c244c54541975a363a08ccbd302322e4a20bc35f04fa0c6e4aa831b082e19bc709431b92aa0c6c3478540882f4e4c3258645082d17fe09489870c61178634684008373083c0dc45d9891a09ca02bc21300ae17fa2dcc571169516d631085e08b3f08a48324561985a419a0b5c2c90f0205ac2ec45418c96191462b8842826704cc37844eb864e34c20edc1db0c05135e1aa8d30890716e42e3861b125d0f3628085330a7613ac4b8429f885e120a0edc29f0b3e26420bcc24d15dd005e0bc8007002e34fc93381db07fe11942348705079a336c13f43cd85120f347194463983e16b460c401788c6255426b87cb03b619243288179000e33745b28a9d111a005c13944d782f227f42da87b10795118e2a081db09ae07d42da91a108c64ff22a0c71903b5135e0bc84d70295137e1d88d9328e1135e0bc853503b6135c60683e089af1dbc3c2853503b601ec3d883ef07fe116c234923928420a2428b834d27d6076c49387052815076e0ed800719650f360fa826b0389081e17f853483b705e40a58007097a19640bc878519a2) (ReplayFast.packedGroup 6 0x2ffc12a41e5963a4a5c163825f03ca0b8c15641e58c1e2c720e1c0770385076686d82291d49054e2ef820080d32c7400e8e15039609440d8929704b2076477285df0c26388412481e504d6085c114821f040224cc4178edb107e248c119806902a5087e15482af06560b7480e4217803a085c15482af06560b74728421784b209441008d47105e20fc49182331d2201a6034845d25aa38bc99141e59c2a388494b825903b2007477282490bbe0984128821f03ca3a942f582170402351c41784f1107e248c748421f9c2a388400e8ee5252e09640ec82510452087c15482af203a0e2413e83771c520fa4964421f8492177c1008933105e3b6c41f84f11246054a10bc2a9055e394416e822d04de1c8a0f2c2b91d4639046a38249081213c474841d99ff608a472041cb995a2c720e1ca1504e618941c881d4838319940a541bd859a1aa20dcc2c717f106c673a822920f506b60d6844f089a417a0d6cf0108963bf20b3d065045239ba09ccd7b02cd03be15a82ab1ec101b63c086a8809b0014026832d003a067c58e806d086e39841138e9480db17a411e404da3ce00741128631045200142f48e33033e3b642659065009a178c09c905501de049411e8e7f00da411209cc005003a067c19685e9112e04e40098b1d06f2113482e41398bd2225c00a80130cb24d7c7a4877b0271067e33a892483371cbc385852d169d065e2c68997143d064e3198a5682f7010c05741779b1a308a0b8ca5b00c227ba0b5d3e9021a04445354157952e14d2085d2d711ce2a1c277810b063218c208cc3970c61043e99385351992294a070c8d30001024e8b08200811f09f403fc07f16220384575407f811e2a2c03f8c1b0232307c087815f0e76024a08cc35d00fd043e1a78b8481c3023c69a8a8b00fe278c525854118360d7460f81930c6a3064070828d24762fea070c0b10df6166432c8f3a80ff023c0948a4b15162d0c085838900fd023e04789ab06b607fc4dd408f86b62d0c5258b9b00c213ac731808f04ed026633194488127278c8d98aea811f4b5404a408582521fa4318407f973618c202ec7890f261a2a028c01d0295011e4f2833e80471c9c0cd401d8462008c94b8023003a0214047864d0c8e1a3c3488955071232b40238d5f1a4a0cca023c503074a12b200ec04700461a44347810f0a3201fc047864f00ba007417c838924fa014475280931bf6281c4d68afb0eb22b0407081bd24c9024e656825f071200740e18ddb05450146028806700c2273a028ca3700ca264a023c0230d221a3c087873500fe080c047864f085e017400e83ff095611a41c48cad24fa09440498dfb1e1a008c00e808f0c9e0ffc2558153037e22940cf851900ba011c347869105f218ac5f1817b0a4613341d28099023201844f78051138d046608c8a5a82a708a48594119946229445128a450f8625ac24085a881272bac50389ad15f601842b78e410ba63a42047c0230d1e1a440479297021e024c0a983fe8127008c348868f011e4a5c087807f00ba024c29c81c30232054e2f48da0823333645dd8acf1bf627b411484531e51043e0ea87db0efe09b421d409380464a5c02e809304da043c91582e319460ccc3a1831b0af5043e3d4808f008e1a3c34885170a76070c926844319b210f2049c023011e4a5c34882730a760e3c193893e811f008c34792970802021404982730efe0e3c42c81530a2a023a049c023010a1a4494b8401008e1a3c00e826d25aa024c0ea810f0876266440483bb0982003c00c858328be0a7a049c023010a4a5c200868f0f52023c6eb875706560ccca2c8ca2811f14840b58b06810b4804866405d808e008c2bb40519f5a199c3e184f50791011e347894500464a5c047805d0386008c3c2869112aa01fc04986f510b21804028804702321cb422f8085152e4d9466c8ab104761c940ab84d70b2504663c285b70c9a14bc915893c8127008c047805d0f0a1a4400e81190b6e16442f4852f245633640ab821504da024a0abc32505ba373a08cc08f00fe01743c28691023221640ab8327064a0b7413991b703b1055e25685330e510466011801d0d221ea417286f30efe0b8419d852f04da3364049c1a30371023e02e87850d220ffc25585e908ca014439686190dea023a02ec7850d22166c02e83ff095617a423280510e5a1864380808f93364dea02ed31100464a5c00e859b0f0a2554171838916e632b4023825f0416068c08f881c80a317a490d4023995a007402883ff0462008c02e800525aa03b408c827b07fe255410b8b590126023c4d04119803a008c1c4805107fe017496a80ed0e66001428c827b04621a4433785e912aa0be43158da1042e07543ed8b590dca072c017808f02ee0d844f7405d88020142011c2310c9e01441ff8465033e116c23486910cde0e2400e862b00ba18a41b4836d00fe097c91c82c900461ed408c891702e206c457541198c8e0ffc234845b07622554042809909bd0176118864f00a20ffc232819f0c8e11a4348866f071217a44aa8dc5032e1ea402e80990a26148ca3840998cde14c42d387fc80bb007402883ff0bd20e2411886910c8e065c3d4866f12aa0be404c8ba30802146402e84af08aa148c0f183a50702220446581570232278454689c282af29245468a2280bb08c4327801d00a20ffc22d83890132)) (q (ReplayFast.packedGroup 6 0x11e023805187fe0022026c009005a100402683fe80130144252800919b2033400e8e3300da033c23780f50faa026c323864f0c9a255433692d5091e015c20a81d7019103d666c827325aa026e05b8007003a29fc04d8a54819f001c05b80cd08be2294036800919b229fc52a8007003a026e0cf808b139d01b600e80091c663364066864f00da162404d81f306a20674189406d819a00740048e330c8e19344aa846f0a1a1a3c42c80cf121601b4136835b03e61eec31c853280db033400380b7003a0024237868f019e193c14689550c8e193428688590e6a18ac0df8da7073a1ad403640cf891e075c77188cf01f20f3204dc64f016e001c315856b08be16244528dcd051a369c39c865b24ed0026066864d003a085c04d85bd0011033605b85f5019a328c336848f0392074496a81c504e9033605b85f50cda001c387839f12aa120c32587cd0e8614340ea40c9803a2d8c17786af1a3e1d4205bc01d163901b6016801d042e052a016c02d07fd018e1d08068805b193c2558007074201a400e86c7033e007400d86c7016e00b42f4889700da13e40318c1d1c6604940648aeb0196265418b835b1685032605b802d003a23e422280631a6a381a031c0b7003601b42f4802d112e007427c88a500c6303c61b80cd016e00b447c801b003a17a444b806d09f2018c22286c7273e20ec00e8e33024a1114348868f06b62be46178baf04e6032c2a683a50789018e05b801b00da007445286c700c6033c719812501921aec35f8ae513be2cfc065808b063a2a241ad8ba081934a8c06c80c91351033e00e819e80c70074363819f016e01b400e86c71c66049406686bb019e03d4384806315f503d6745847b1d29033e06c89af044a032a066c407044a059a064c0cb04563b9a036c5e90b7a06f4004402d8bd200741d8804500da16f401640b78036011e00e864f0f0200b6026814a8037011c00d802d099e116c91740478a36011c3d587a30f62007471982610b41011e00d87810036011c324801d12aa17a45b283e11841011e0648492803717a49e38117091217a490993c712aa0c8400d8c9b0cca16f405b80088037045c2f492130cb21194066924508d21f8432a93c712aa006c8978423019e3b8c09080451c9e011a00dc62b012a333c60383590d86239c1ad8355037e274493b85ad0035033632c84650bd2484c9e38117019a1ed495a8b18819b1964232801d0889032e031819f045239fa031cdf3048e38e2023c0090f32011c4aa804500c617a400e8051009a116c19188e70c8e13e405fcb9701e9011e00480171b110026031801d00120b3c0368047020a02fc10f819b093a2cd205fc06d08b6007405f8047020a00241678063074201a49fe891e817f01b4023810519f61d4c00e8009059e018c2f48955017e032c23286491aca2d946bf8b4f18b21834066860521a6436c80e8f8b09ea061c08e40cd937e29b457b40cb808e493205fc04700da037c32780be808f011c03680090c9e0134200406d80da007400482cf00c6052c003804d003a13e42348b1d033e26f406c92a316a24e7c5a140bf800e007400482cf00c60cb410f819b166a127c4de406d822e007400482cf00c617a41d08d3f1586011c036850f123e01a2036c047003a00241678063074235940344047803a002416780630742005c28d88e700d1006e39d8b8a80131e04004801d193617a444693c703810026004801712aa17a400e868f00a2011c2558487032e0ec43ba868f0d22140c2438a730eba080c332873508ca191c24486a90d8e14644aa86b50bd20074315812510d601b425793410036084c13681bf017e0e745188b5f138e2e745d48c3100c216a458e847b1cc102fe5d88b7b14b605c42e2406d8d8e0074222819f017e381c0368a9b011627ba05fcd4b06aa46f2036c73512aa1ed470384b7119a158c69a80cd02b615f453789f714ca26842a08fad0745011e00e8f2b0c8a011a004c0bf01961a3c3488a5d26221e040369279001e09d4332873509561ad41d081e304da002410941e38d1e12243488007003a18ac507825f00d2369c222828d073a078c0f481ef06062a646a589a0851b22545eb4275803a38ca05fc78101961a44347850312aa00744868647132e02fa082c01d0c9e087c0a540cb8bd200743c0888d278e070464d4063803a018c09e82a9020a131a031c1050552131c1548799245a04142f483a1003a09d4028804d0136116c234801700d2032c1dc858b0642025460380df00c62a1a082c9550552007434786910522140c1468105267d0a46369801d000e14b4148864f003a04f423483b9245a0aa43cc845b0b1609d429687af1c590a4600e813d245a09d419688b9089a0ee2146c6910d1e0aa43d3427ba5aa015a0d3c699034d05ae1b1877104e226d44cc93c8800705ac0014271846e27aa118c599046109be1628ace84ab050c18881cc847b332c60f423b86a60d5c38e4233849a06140928fd084631bec718421f921a013210bc4f90a75079600e8376837306cc19941978bd21b642358c9a81eb294c29a40b7859a00743c081970db901a603481b1163a0b1c6988b1d252e0b8c58e929703ca00740dc82c70f320e24101804501ea0cd46b98c53035206547098577016e14bc2db85f90b5e09dc5149211097211cc0ec840509b6000460d829114ea) (q (ReplayFast.packedGroup 6 0xdb41398c0b0ed6034a018ce3300e201ec00b804d000e00c40cd8b03161e032c769403180e2005c81383ad006201c40fc8017009a001c25f811104e602141ea83fd0671044600384bf04d60e3410a8b9905e102160388047204e00c40fc8017029614641b486b7009a001c13d8bf712b6125c9b793d9178d01c604281531c6601341149063031a01c48138c33088e47f4154853e80e302140a98229006238cc0928fdf031a298c0a5807104e60e34131853f059a051a038ca6302a608a4831804d04a223040cf8e4b0bf601c408884450ba615c4000418d82a604940c840859c66001c57b8085047e06444bd4031806238ca0a9c1e9009900c6026800718c6005c092818d15ee07a400b8a63009a00c41148fdf20c60a8c1548153106a1fcc48e819f07ee051a0c8c2291fbe0924831418d831a09841288c63002e0494782897b03f2052c29a83f7000218c400b83ff0bc2119c22e8043013e0ebc222865d09ea167c38b8156831b318c00b81251e0a039c4bd81f9029609cc1ff838d0bc2119c021809f075e308453882c1088a18c40c6835d1e16043c2cf875b09ea307a0c6c311076d051e0ed8630806b013408880351cda418c7f08283207900d602680d50d063bfc81d8035108104468228683208d02ce59383cb0daa31ca034c04d11d60f7c0c24011828e00442cc401596b2113c733401182e6051c4869119002a00440c680050bd60e842c7937d03221c6c39085310e4a20b410d80b30d9a33b41ad8243125e28f45918068816724340c88531105a1c94390814726fa163c0c9817322320054008818d000a17ac90e83a10dc2383425c85030ad2384414f93bf016621a403440b3901603bc16580b3022208a4776419382e6051c88c80150022063400285eb121a48740c887210a621c94416858f26fa0ab43708e0d0972140c2b48e11053e4efc50b880b186a064c077c0ef18fd0ab638d87210bd62434298882d028e4df488c80150b1e086c3928011031a0e843668ced048624bc27f8068848710a45e781bc8323051c36e85eb0db21a8c6649327223200449bd842925aa382a0b9ca41042e051c36e859906aa332488c8011031a001490e82ad0486064456e4147828e085c0b982bf028e0ab69ac82178e4a04ba0b9c5eb243a00142de8dc522320054008818d264e1b74664935906aa0d6c54b82ef063e090c52088071b59051e0a3935d02e5051e10b8725028e0ab44fb4217842e1bec88c80150022063400285eb264e33247748175085631b40e78156842f1bec2bb41738bd648740028dc51dc6446400a8011121a055c298882d02e606b42224147831a446400a8011000a17ac486921d028e1bec7718dc502ae14c441681ad02e705cc1da879c835b15b42b941578bd64c9c6648156831b00240c64147842e06b4210844f1f46051c75b42bf8b321bec22242ad855a15fc09742ad8b3211120d6c1ad20950a7e3e88440849f113c127403f807e111c1d4429180122152098c29f00920e24098835d06a6172c3b588770ab904c600483c307120d7c3e6826d053e1dac1a9835d048e2554004840f03aa04c43358cd7052105e60bc8ce8853f0d7414f42a399ca14fa14fce4504da32b41af800906a6091c3e683c302621cac29a85cb0523289c6d6853e84eb00249c942478f9a002491980090f9a001c42a8e13048e1d542248e32848f1f3400492331959087e28f91aa842f3b2c77e81471c01084e2be939483d339b40f1c6831cd5076e503810d15d504ce1b9813283b30f6c1ec41cb809a17842fa40ad815a292a0e4c04d000e1ee20e1c2bd227907060ad86aa809b013403483a107fd01360268cc700d101360e081cb04d6070c0269297045209644458abd1402234433092d5158d07060e58b1d003a070494b8259033a2b3a0e0c1c11d41070e58e801d1dc905ae3e5816b14850706304804c837b21cc33241b18966089c08c404d800e2bdc58e801d009a06741148c5c833b377c7514075814601d200dc0090035066e00b8cfa832f09643bf81c2816b02d449a41718faa0d440ed4167801225820acc7a3017504763e880ba822f2b0457c8aeb15f6377444089290d760c1c55a410580120f0a07dc49101d503d600485ae81d717d402b40cf8fa2026e0048057230617d2036c0092305015e04d80570012013462e405780ae00240e5866f27260ddc128809b019e03ac0368ffa81d7026c00490d90cfa056447f8905120e20fc449883700d2448c07d89d71472436a067c00901364364038800901364364003856b08ae114407584f1036103363e680bb800e0024645405780ae2c741368cac80af09cc02b80870136002400390d306ee48cc3de8af9158226b418e82d301762b8c660848c8137026c00481cb24661ef402b808704da001c1148227158226b42f883828137072c03680cd0136092400481cb06ee015c13682211f5e097c11388891bb625e2066c09b049200240e5866f2726015c1368229019a0d1472040cd8012072c337939304da2154113806d1aba25e2064c955190e49143aa409b801248fa02bcb1d00ae01b612c929680af0024337939300a22b9c57c8afb15d61aec9ac81d880a300241bb404d824a4a5a023c0090cb100b6139825d059200b43b5871c805b0b24139825d19521c8c9ac4009808e014402685e70d1e0024016848719dd) (ReplayFast.packedGroup 6 0x17c03386ab05c60b9c39885c313d6475c6f640678096005c0168035066a007c1ab805f0e8609cc12882c9058e0ccc01192170086019c172899910660a5458d92b70395019e0e78017066a09cc128801f05920b1c15e8333003a001c68c873103fa47942a984850112000202fc02301ce485402f852902fd017e01682730046005c01a833305c632240e5404b802e00b401a83330046012c2ca8a9300be010c90b8e3105c61aaa025c02d06d2001c01a87d7002e0ccc025802280bf00b401a8017066a0b24163827304a2249c1f24035805a008c00b801d01ce03941398955006a0cac37b836d0b4605aa01ac017064a00b4139825112aa008c07280e7057a0b1c164803504f6072c03a80a5013e119c72580690f9638941ab869f17b620ac2fe88e10bde03f456d805f03f6000202fc519009a019c1e88001065e02b4051805f0452177c81090f32152069c85c4067809a001c018806717ed01a60118017064a00d403a827b0396119c04f80a5005a09cc130819705920b1c15e825112aa039407383691bd20cdc03487db06921d24355877909ca197420e85ef000207ec11487b50146177c810900521e642a47d08613072a0aca034c02300ea072c2338017003a013400384010062125c6b180bd1d0e1d6c1f14035804600d47258017059200b400e806900ee170473d86971c6101a60168023006a005c00387310f56007c6f486a1041100d600b82c9057a00b4139802301ca039c00e800700d617b4393871f0d8a1cc406887ab003e206c01a8de90d6614c42d54035802e0074026800705763b4a016c26b00f5008e00b838900460b24016836c804701d400b8085006a0b1c1c4802d051200740038cad06d2094404e80230e3e09c46ae8de925aa1eac03485310f6a00042c989170c7607ec53181db01fd027604e8017005a0a241c48035160e35740928031002e00740268e6713020fcc1198122813b005c0168389051200d45838d5d024a08c400b8cad006a0e246e3802d06d22dd41448b071aba08e411b81252842137c4c08017003a001c11e8b151192325a01ac035024a0272051c017003a37e204ec017071200b400e8de9085a1ed42c9863a806b021401a8017010a0e2415e8c24810b005c01691f880d7100c1e98030805b005c0358125195a00b414d808503fa14d4048cc0513010216016801707120fbc03591d7024a021441986f503b200b4035801707120fbc8eb8125010a1dc43734089802e007402680071c6a399c58a868309a902161448017003a489c2398afe80d7005c656802d053603141c483ef0ea609a4042833305ca20cc00b8cad058e0b2412883cb0002005c00e806b0c760bb427a817880d743ec00b801d009a001c06a8af70f6e2be45038a630c0e04347a98fa71d9a28fc0354085802e32b4016838907de0a6c16482c704a200743e592d500d222ec200871f0fb620cc3a18001122e07ec5408a0714c608a408683ab01fd01a600b801d009a001c01880691da500b61448017003a1d14016835304e6371c7578b75284608ec1ab87b10cf2097413086770ce60a642e7869d002e00740268007191a490c04283af03920bb47694085802e0074026923501d900b63a28289002e01241a68353005901ee656801680eb33641ff8031800e00c45e9402784a2009c07280a517ba1aac08f83450d11012e6f4817d00ee27ac17386aa8063001c02680311da6005c1c4804d006217d40258071000e256c17c936f17ee07b4a008885103e22044088965178e043410f8bcd00ea021c052809f031219740e04075978e01340038bf70bea01c44ad810d002e0e244b2801d18a60bb411781250386005c1c480070d0e0ccc195869f06ae2f42038c713002d012e0188017009a0e242fa8cdb0062001c026801707124dbc3e482f917ee07b4a00888510fe09bc4418911178219843428bc7092e259c48c881f1102219c408895b041e04349ec82130662208466f86db0a4e021c0488089036e05745c086c10d861ae43c887372842053c025891f113a0b6c5b34035802e07f429c8ad28063188400bc14b002e07c40188035098a01c407480a3013a081a038c4c503ae219201ac031002e05140f8804d000e01c40e881d7018e031406180c1038a18bc1e385b70b7e0bbc03a8dc706be0d6c9338dad15ee03b456787b710960ec415b83bf006901d605381ca80e307e4018801703e201d40744031802e07c4719827b0062304c0e580e88063074406287ba802f00c400b8071140e0c2455a407180e2005c018807b04d6211468a8e33041a0da4092889d0526073c1cd86410f3e0bc203dc071002e38cc0fc827303ea1f4c3d2807b01660dac065942105d20212065c1dd1a3e0d0447b40b3809a0a5c05982c31d8203b2038c0171c6607e4018814b02820c2c672835d03ea14ec1ff85351c0e103496f8445098617ec7138598802f052c03880cb002e14ea065c0311c6604940654071806238cc003812500e230c40fa826b071a218410a9267019708941138c9880e338cc09281f90296001c0388d1501960da4139889d052608340e7942118961d3432c80050fc5032e09281f90f4a044416180851e0901c637b8e33024a07e4003807103ea0e343d2884d1e0a01ec1b5808505d20d0c1a08266810b21dc0ee87ab18960f2c0e5407b8ed6012443b40718dee)))) (q (q (ReplayFast.packedGroup 6 0xcc72e804501360aa47278204813737cc01b80331cba006c6de8e6d1cde176c01c8183040207a4730883108b2240c0f0812f17c218fc35d8bf280df01bc0198e5d011b119c002814a80df37cc3188e6f007200cc72e801b1cda0ef40c18e6108b2046c73284e317c100e60198e5d003639b421a836703b63982019c033016e39b2019c3a10072104c1d0862b006625ec01fc1251c4500ce0198039807238ca019ce5d006618c42ee8e23007e39a422884f300de152c44782a9055e240c72681251c7231f433e807500ee097c0e8838b0e9d00fe72e803f011a39ba01fce231cba030c7318e6b0c5600fc570897a807f2b8410e803e811b1d9c9904039807239ac3418e62807318ac37c8df31b7a397401c81251c7100e601c85dd036a14dc3b081810552044c219406d816e1f541368057011a085c036851d0cd203b42f0801904820e24782408d8faa026a045c0b702c50196113855112e231cc264405d80f6023476d403d81ae07d40668103007a29ac3e580db016e089c0fa8a430ad641dc0348b2d01164624442838105f20bea01ec0cd01ae2cd406680d70262053c1a9810303ea1464113875314d601a45928b4d03ce022c0af80650c12174474180dd0c6e041c3fd87f70ff21ffc451886f103224541fc818f00ba00f40a880b50679040e0668aac81b7053c0368102819b05ec1ae80cc81af035c1ae816a81af14c428c816b06fe0d7c098807f03ee2ab4034822f14d605f404580031692285c3a080db026a0dc40af80d708e907de0b580b7071207e40fb8aac83f3089c2a841f782d6089c1af83890f4a08c46d781f903ed08c63b882270f963b6c0538e2507fd08be05b82270f9615ac3c387430b7229aa114cb4316422d2c4a08b48844f08a40a58389044d08a61148938844f089c03b42298d961b4440d884900e905ae3e5816a844f1b2c368884904e9084e0048212844b0024220417782ee286a0d6c1ad19f9087e004859681830024060421b8f62173210bc0090d25071e0e384fc842b02dc8d841b5849606d2109c0b3083508165ea8e2c83cb1f4475e417b86ba01da05bc17b016d07461c681c2816f002405b80a300360ffa0e1c261027506e60048ac283274b54051417b801207420b5c0bb00ed02b637a80ac81f70dd405c86ce809303641148f3480470024504854880231f540dc400ba232003c00887530bd6001490e87830ed61ddc0bd8023089e09345f080fb150a002c11486830c7e08844838837149e0aa4089819326ce3822005c00b1d6a061c70d400b849a113c06c800a804705ec00887830092487400d816b01b208a47d390f12046061c011416b82f600443c1801b243a3adc70e844d17c205ac26e8eaa804711341578a8506c2008a0bdc0050036217400280110f0605ec2258dbe82f700140088783243a1db46df8be1000a13741c9816b97c2085c88c8013002216ec9a0850905920d8430b81e10386081207dc011243a175c0b5919b01d900761c4807b003a0294656866f03ca0cd419983550786082444482e30286069c2e191d702f612a407d420983ae097c68c415792aa055a000c0010dc5006e000801a82df00040b740c980020322103c0010519081600085c8817f255405f410b8002042a0fdc0010a2105ee000817a80ff000403f41f98002180a047c001011d043e4aa810e83ef00042ff40df8002037a0fac001082d07c64aa86a683db000496541db800213c20ecc0010a550746000851a8397000418741c9800209e2081c001020507164aa8a60838725542fb41c18002322a0dfc00118dd06ee00084ec8243255409041b78002369a0d9c001180d069e0008d5a833700049fa419392aa27ea0c8c9551555063600082b0831300046dc417f800206fa0bec001175905b60008732824f0004093416b8002366a0a9c0011a35053e0008d64828f000454c4145800233aa0a0c00110d1048e00084ee823f000469641118002274a086c9550f5904064aa892e81ff000435e402f800200ba07ec0010ea903a6000879481cf000466740e58002124a070c00111cd03560008a86812b000404a40d380021382068c9550b09032e0008d56818f000440e40c580022952055c0010155030e0008cc08183255447940bd80020c82059c955094d02c64aa816c815f000464740ad92aa3782053c00123b5029600084ba814700046db409f80024b5a04ec95507e1024e0008642811325543b24085800202ba03dc001016101de000827c80eb000413b4071800207da035c001138101a600089bc805325540144067800226b202fc00113b10136000898e806b00044d240318002273a016c0011371009e00089e2804700044db401f8002264a00bc00113a9002e00089a6800f33546f38272800300040f8804d000e00c400594411ba9001e003800b80e20002003c5e1000207c407480c500f5000600b802d006a0ccc19a8023057a001c000802704e500060118007013e029400b802d006a0cd416482bd06660074139895504a22f74355801f00164794555820b11c20404000801705920b1c0d98204803f008c01a8017005a0cd4199800712aa2f74355827304a203940738357003e0b2416382bd00be1df43b885871332150c24280e080bf005c00e837b0529012e12480930375001e00b802d006a0cd40258357003e0ccc011800704e6) (q (ReplayFast.packedGroup 6 0x21d46d6401d80220a4400a82730faa36a200cc011052200543e880511b51004600a8007001600441d7801900a203d427c80c107ce2e7a00cc291002a052c00a8007001600441d783b10a6a131496f840d0b12043495d84c3042200a200ac389002a0b24005927508010056148801502b200ba00ac11d0666001c004800b0002005429a814306aa0d840828011075e0b1c6f2827304be049410681a3021a00640c282ed02f218ec27a8f0f028d006617c8ac115f22bac57d8a790d76230a00ac0150012000402b821f0d3600744c0812509f60124033401591be002a008c3ff0017002c008400f8032082c122400b8016166c007800b0a76149c74382350061003e007800b002a14ec00ec2d10552001c2178001001219f42a7805b1bfe3acc00e80370ec20a4c8eb8e42803b001c2178001001219f42a7805b1bfe3acc7299159006e0a1c3b0882f0b66390c42b8305051500560058526801f003c008c00b18c5003e892800b823a0e243e8811d04da38cc1318009001649e4007851c8017052c719811d04da1f44003800100120a4423b84710a66194c0c540078022002c293800680231f44010400b91be001e0058389002a0cd415e8cd322520ccc00e80070002002402b810505ae229401087cd0022054c29a84850a16049465680ed04120bb40bc893d09ea013a010c00900160e240e04015803a002c17c87d1007e033c011853100ae0a4407a805102a6197c07f80150406062c010832701a605fc6b7838110fa46446a2802d009a25f402f403f800e0074004800105ad00760358a410396002c004801d1a460cd200ec00b007e0c945ca8a4105f200245f7852517d207f456e823f003900fe01f800a80d70e24005405b8002002433e8eb31bfe3a4c3088626809f000400481748017002c0368e328017002c0f083ff009d002e0118057000e000400483ed1b82016c02b8167020a002c388405b81d2125431e404f800e38cc58780ea800f008c003403b80fa020406340158002002400a4007800e03b402b402f866a1f445d38334800f015c0008009000e020c8eb87bf044a38cc5ac8e67089e07941aa8110800f008c00080091e0a0024000834b030a0e2465680bb00a21f3411183b304be001c39f935900ae00240008cad00a200bc1c4834b007605e429a816d007e44a40a182ed034613d431d40078012000465681850696088c1d9825f071202ec3e68291084a095c2df8d5d2456068c0d6863a800300043e8804f017500060008389000201cc037806b000e0f4c201819705c60a440828057048e021c656820911121cfc05d8d5d14be1ef402d815b092206dc9498a7e80e7000403580070806013c19a81fd15a501be2cd800080d7001c1ff800107120a44139866f0a0100863e883250315001e000804300d6001c027806f00420012037c40100d6013c0008007008649ac010c0a1020a00a401f80bb04e6082c09f87d11a31001e1c4811d0042010c199800711120414104827280d7010c0498001033602ac039804f0176069c3e880c6809f0e24000403f823a0cca000c14b00021f4412380510522085c311866b142a00fc71983ff0a5e062c299840d04aa0e2c0d089c8807f00043e8821718e60f9c2f5843f1c650006000803f0356069463183ff0002052c123804303b600141d780a118420414148810f196e145c92282fc807f052c29d83ff048e00fc1b2930104e600040a581db000a48e40508c21020a0a4406885171112502c12d8e70807f0004123800904da0d6c1a881f3034a4c4c01f801b0aba18e40b886dd027a07ec5a7804f0ac21aec5a1403f86b6052c1c286390a69000601f806b048e0004216403f81fa038c7194001848e0fdc037806b0116002400082eb07fe01ec0cd803f25761ed47024001848e01ac1b4836d01160b0c148800107fd022e0358273011638cc12c805702960fdc0378631003601ec28c8247001202342308445012e13640628c3d07d6083a04bc30114bd0236217848d08da06dc0f68207018a15ac4808c3d1102221443f83eb06da24a440f891914fe00c41549453027201840ae83a68117091c02181db007e0a44064827e80d703f4004806a80df03f4004880d00d71f54136851d1c65013e50e806100d500760c2801d0035012e113808a807f119c03d403b82f21c1c27d4039889e3be448e403395f2298c5608aeb012e281a009c0a3002633dc20040138066004c1668b968067028c201803310f1004e71980a301ca02dc16681290aca004c96891691095004e2b28d51002603dc07c80f307fe17ac05f82ef044e12e410c4033812a011407285190246147c0ec91cd0066205458a889f028900ce40093051af2162495d80ac8037398c01f804f1be6006c2098630803700cc72e801b12f639b471c8613007200ec02585eb1cd61a0c14382af15ee39341f380f50459012e01d81070066397400d8e6d0bbe38e403780391cde0ef4671804a809f00cc72e801b1cda177c71c806f1cd200e401b804f0c62061c0f181b4809f00dc0198e5d003625ec7368e390c2639ac341804f049e23fc154883f0f32474c7328e5f066e0e642f987e70d2a0a1408a8e4c80df00cc72e806f00721e0c0468e6108b205cc0a5408d8066397403785eb0b7a39340468631265637cc00d8e6d055e060a046cbe700df00cc72e808d00de) (ReplayFast.packedGroup 6 0xb41af81f30056007c36e80510dba12e40cc8003005e45cc35281c70fb2077415a8c0105563d7c1108f44805f06ac00281b0805b00ac0018149000a06ac015801f000604f48b984f703320d7c0f9802d015e011c0c68be1228e171c21c402d814202a400f835f000600ac09e81ab000a45cc27b8631005a0224444802f0063097c004402f800600ac09e801f06be06ac002917309ee18c40168051098a1572016c05100060a8409b805503720ae42b0402b97f20d6c1fb401f803e0d441fb401f869e0d4c01580b700220d4400f86b5003a000c08f8005010e38cc092800903a203bc6a683d7004a2b54566803500be03c4531402b802200141ff401f86a20d3c001801d0012047c1c6813d038638ca008c01d0295003e01d805b02ee05241248c50801b004400f84a1001e0032013c003192a03ba007ca07000e0d6c0ff8002801b10bc02e4003955a003c001802716a2003431a80b71d45009e01382f9005600f40a5402b804e104450b4027803a006c006c06900c2285a001c027101e000c5a7802d004e00bc034849b0946106420a803911aa235c46d88cb10a600340158003169e01a4251849b005a00bc0138419082a00e446d88d51196235c429800d25aa375c5808099164100ae498841f045100365a5895d004e00c428c853104522d2450b8051064e04d427481eb09621e5c02192d51602250c07d82030212014c0b4816505fe2284015800c8073009c017841516961014016803100062d3c01c803d0a622d445a480510af2396201cc003169e00b4013802f082a2d2c202837f007215e4013802f082a2d2c2028003169e00b41bf803916a21ce42a28057168500e602587410ad61e32016c063110a00b443d803914d6000c5a7804f165a009c0178405082a2d2c0d7857116a2151c01e8056805b01a40018b4f142e2cb40138031005a2d2449881350fdd018e01c8a6b246e2cb201cc0270072176202bc4af0962229c5a440439692285c4988504807301a4013802f082a2d2c59681ef155a01345a8857905b100b645681d70915000e0348003005e009c91d80088007009c96a8b010cc60dd45a587c50e062d0c01c8b2d142e2d6c001835f16a21ce4016830d16421bb435693b6805b2d0c3818039165a000c1af8b51273e00b45ad8a171bae1c040a1840d156e0be417b820300c21c5441e840a80071c0c0168b5b142e009c96a8b0101722d2c53581e702c2000c0218dd70e02050c2068ab705f20bdc101806102aa204c2054043861a04cc59040398072009a016c027005a00e61bf8548805b2cb45a48b4b016e1f143818b43096200b49cf8b510f9e0d7c1a98a6b164a15c42ce865f0cfe1a0448b90e4805b2d0c3818827165a2d243758b4b0f8a00b41af8b510a0e47dc31a8aac805b2d0c381882716921bac5a587c514d615c40168b510e82252c2ce88d50d024d12016c5710dd61f1438187530a0e1b742c991f71bb2186a00ac26100290016031802d000a119c01c800707120d741af806517f2015a01cc01d0071004e1ae835b0026008a01cc02d000e00140118467007202840098444807338cc002846703b6066c0f9804304c2097c22280391a9649143cf83028087066c0f9804303321de2021c1c9033607cc02180b1013a0d6c2d28535071a074a016d2d5001100965eb863500bd004e012857d00590006000801280cf00040c9405f80022f4a02dc00102dd015e000810a80a3000403f404f8002023a026c00101bd01260008386807f0004129403b800206ea01cc001036500de0008280806700040c440318002053a017c001028100b600080e6804f0004070402580020352011c0010129008600080bc803b000405240198002028a00bc001013d0056000867a8023000452b400f80022d32005c001002d00260008074800f01dc000c0010f9a04c405d400180020e24003800b00021f5410b86690cd609b414883ff075e291c719843f0316368c1f386b1052e4b7c14e800f09f20052000c00b07fe001c00583af023a004400c859308b200042ba81cf10be04149ac82f302ae1a6a000c011003200040048593003a049439f401d823a0ccc242868701210026008800700160064000836d0b2611641d88291029a0b3a000c00700160ec477d8011003a0af4594811d003215ac0008009101a36b4019401d80220db200cc273003a001c000800b001211cc1d7802300a24c9c515800b000e0ebc00e805107620a4400c92bb021e100200cc051000200240088018803b002c00383b105220044011801d00420094038880d024e35e4153801b03e2096c3da80570002002433e905d1dfa417c8308fdd0baa00e2012c01d00420044038800b000e0ec4082801100460ccc096812728760a9c12f81908043002c00383b10022008c0288071024d007608e880d003a14d4200800a803b002c200801d000e0004005800908e60ebc1d88105002201c40138335004212143d98da5004a2adc8eb82128043002c00383b1003a0044038802725be00040048473052200ec092802100331ed400c4027a5be050c0038001001211cc148810505ea103495d80218ab61de40e2401d80ae0004199801b0c62067c222859f01b213d401340198c7610b200ac0110002002429a828f0b6900460038015001200040088019003a19bc1368921101a05fc0a58519022e))) (q (ReplayFast.packedGroup 4 0x984005803d08c2001c22e80010f7e3174006811f002612cc1c68846801b0be4006814a80274b54011400f85f200361ad802e800302dc000800b083200c4007819500b20032007c00b000210642098007071600c40ef841502520d3c1ae882b0052011410a400d8352139c090853d025500063df8001016e006457380790195000605b8007001a0004009800b0f7e00ac23b8ae7001e00ac1c680390006010c07b86d28027187c2fc8014801f1efc0158389071a0e2c0d4817906ba164c01985570aaa005c3bc8c7310b50036000800b0f7e0a941d8845908ba18ec01c8ae71df61b4c0018013000d000600587bf001a0a9422e800115cd00360058007016e00ac5f38476801700440168007001e02dc3df8389007e02bc03d81db0056007c061835b009a22cc001802f004e311c00d8c3d1c0a00d4228800d00c2002a016c0071c8a001c0df800f044e002412f8261016e1efc38d81bd0abe0e2c0e681c7005a00e431d86fb06b6000c18a800c805b1c9411380b7015e01ec0ed802b003e22cc1ad8003005e03bc08c8036801f0074003803f00f2021402081db00f602dc3df835b000600b44958403001d010e01c800302761b4a01fc0b7007b1efc01dcf1100730f04003402581860ffc0808019004a246a01ac607007d00360068a40805f) (q (ReplayFast.packedGroup 3 0xe2471980b7024a00ec00580050022104c003801f0712099405b8001015e01ec05388b306be0d6c00780030c6230f470280ef09e60122000c00b000e0e3405b8389003e00440028001001a2f943c1836b001209842818cd9004a0ffc36a853a800b0074002814a801b02dc236400b800e0024092802b003e098412f801d071a0e2c005821b03aa1d3c0e1858105d212d40cc820d0a52066c60880b3016e17b2005c2cf027a000a000c0b7000200f400580090f7e067422e801280030034000401387fe019a000c7bf007a002c00a800908c21174000801d0c6230f470284f30025005600e8978801b08ac17c814b0012) (ReplayFast.packedGroup 0 0x740048b1d00024b540104001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h48 h68 h76 h82 h84 h86 h88 h94 h99 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R Z7480 u116 116),(R u1 Z3 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4942 u76 76) u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),Z5823,(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2657 20),(R Z6727 u68 68),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3616,Z7755,(R u65 Z238 65)⟩,⟨Z1236,Z5157,Z1236,Z1236⟩,⟨Z1989,(R (R Z6004 u68 68) u104 104),Z1989,Z1989⟩,⟨Z2865,(R Z6847 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R Z5427 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2203,Z6168,Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z6980,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z671,(R (R Z4710 u48 48) u112 112),Z671,Z671⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5668 u48 48) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2369 u48 48),(R Z6588 u99 99),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u94 Z3221 94),(R Z7149 u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7627 u116 116),(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4981 u76 76),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1912,(R Z5851 u106 106),Z1912,Z1912⟩,⟨(R u113 Z2739 113),(R Z6764 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z282,Z3651,(R (R Z7781 u99 99) u104 104),Z282⟩,⟨Z1283,(R Z5329 u86 86),Z1283,Z1283⟩,⟨Z2046,(R Z6025 u68 68),Z2046,Z2046⟩,⟨(R u113 Z2940 113),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z491,Z3849,Z491,Z491⟩,⟨(R u20 Z1414 20),(R (R Z5517 u48 48) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2250,(R Z6340 u116 116),Z2250,Z2250⟩,⟨Z3109,(R Z7013 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4764 u48 48) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6624,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7167 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,Z7662,(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5025 u48 48) u76 76) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1933,Z5907,Z1933,Z1933⟩,⟨Z2778,(R (R Z6786 u68 68) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z328 79),Z3703,Z7817,(R u79 Z328 79)⟩,⟨(R u94 Z1320 94),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2121,Z6083,Z2121,Z2121⟩,⟨Z2982,Z6886,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z556 79),Z3879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1479 94),(R Z5567 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2303,Z6472,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R Z7035 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4825,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1774,(R (R Z5764 u48 48) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2531 113),Z6672,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z7355 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3563,Z7684,(R u20 Z158 20)⟩,⟨(R u88 Z1162 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1959,(R Z5972 u68 68),Z1959,Z1959⟩,⟨(R u63 Z2814 63),(R Z6821 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3745,(R Z7837 u116 116),(R Z378 u24 24)⟩,⟨Z1371,(R Z5389 u86 86),Z1371,Z1371⟩,⟨Z2145,Z6131,Z2145,Z2145⟩,⟨(R Z3016 u106 106),Z6934,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4498 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1545 94),Z5606,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R Z3200 u30 30),Z7105,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4883 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1826,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1826,Z1826⟩,⟨(R u49 Z2549 49),(R Z6704 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z7432,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7485,(R u1 Z8 1)⟩,⟨Z936,(R (R Z4950 u76 76) u86 86),Z936,Z936⟩,⟨Z1880,Z5829,Z1880,Z1880⟩,⟨(R u20 Z2666 20),(R Z6732 u68 68),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z255,Z3620,(R Z7760 u116 116),Z255⟩,⟨Z1254,Z5171,Z1254,Z1254⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6011 u68 68),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R Z2883 u24 24),(R (R Z6852 u68 68) u99 99),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,⟨(R u20 Z1402 20),Z5464,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2218,(R Z6284 u116 116),Z2218,Z2218⟩,⟨Z3086,(R Z6994 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4735 u76 76) u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5694 u48 48) u112 112),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2383,(R Z6595 u99 99),Z2383,Z2383⟩,⟨(R u63 Z3232 63),(R Z7154 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7644,(R u65 Z34 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1920,(R (R Z5858 u48 48) u112 112),Z1920,Z1920⟩,⟨Z2750,(R Z6771 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z291,Z3665,(R (R Z7791 u99 99) u116 116),Z291⟩,⟨Z1288,(R (R Z5333 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2053,Z6031,Z2053,Z2053⟩,⟨(R u113 Z2952 113),(R (R Z6871 u68 68) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3860,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1433,Z5533,Z1433,Z1433⟩,⟨Z2257,Z6428,Z2257,Z2257⟩,⟨(R Z3118 u116 116),(R (R Z7019 u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4791 u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1735,(R (R Z5739 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2509 49),(R Z6640 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z7171 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z7668 u104 104),Z88⟩,⟨(R u18 Z1083 18),(R (R Z5036 u76 76) u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1937,(R Z5942 u116 116),Z1937,Z1937⟩,⟨Z2787,(R Z6791 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z340 79),Z3718,(R Z7822 u104 104),(R u79 Z340 79)⟩,⟨(R u94 Z1327 94),(R (R Z5375 u86 86) u106 106),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2131 u106 106),(R Z6090 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,Z6896,Z2990,Z2990⟩⟩,⟨⟨Z580,Z3883,Z580,Z580⟩,⟨(R u94 Z1483 94),(R (R Z5573 u48 48) u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2318,(R Z6482 u116 116),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z7065 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,(R Z5773 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2536 113),(R Z6680 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R Z7380 u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z194,Z3577,(R (R Z7734 u99 99) u104 104),Z194⟩,⟨Z1181,(R Z5108 u106 106),Z1181,Z1181⟩,⟨Z1969,(R Z5984 u68 68),Z1969,Z1969⟩,⟨(R u127 Z2834 127),(R Z6825 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3763,Z7842,(R (R Z401 u68 68) u104 104)⟩,⟨Z1381,(R (R Z5398 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2149,Z6139,Z2149,Z2149⟩,⟨(R u63 Z3023 63),Z6941,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4576 u48 48) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5621 u48 48) u112 112),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2347,Z6556,Z2347,Z2347⟩,⟨Z3208,Z7114,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4894 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1830,(R (R Z5803 u48 48) u112 112),Z1830,Z1830⟩,⟨(R u113 Z2573 113),Z6712,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z7448,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7571 u104 104),(R u65 Z20 65)⟩,⟨Z963,(R Z4969 u76 76),Z963,Z963⟩,⟨Z1896,(R (R Z5834 u48 48) u112 112),Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R (R Z6739 u68 68) u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z264,Z3637,Z7765,Z264⟩,⟨(R Z1261 u17 17),(R (R Z5179 u48 48) u112 112),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2031,(R Z6015 u68 68),Z2031,Z2031⟩,⟨(R u88 Z2900 88),(R (R Z6856 u68 68) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨Z1406,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1406,Z1406⟩,⟨(R Z2237 u99 99),Z6312,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3093,Z6999,Z3093,Z3093⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4744 u76 76) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u88 Z1650 88),(R Z5710 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6608,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3491,(R Z7649 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1025,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1025,Z1025⟩,⟨Z1925,(R (R Z5865 u48 48) u112 112),Z1925,Z1925⟩,⟨Z2766,(R Z6775 u68 68),Z2766,Z2766⟩⟩,⟨⟨(R Z297 u86 86),Z3689,(R Z7799 u104 104),(R Z297 u86 86)⟩,⟨(R u18 Z1297 18),(R Z5342 u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2084,Z6063,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),Z5542,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2276,(R Z6440 u116 116),Z2276,Z2276⟩,⟨(R Z3122 u116 116),(R Z7024 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4809 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1751,(R (R Z5749 u48 48) u112 112),Z1751,Z1751⟩,⟨(R u49 Z2515 49),(R Z6648 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z7302,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3539,(R Z7672 u104 104),(R u1 Z101 1)⟩,⟨Z1129,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1129,Z1129⟩,⟨Z1941,(R Z5956 u68 68),Z1941,Z1941⟩,⟨Z2796,(R (R Z6811 u68 68) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z346 79),Z3733,(R Z7826 u104 104),(R u79 Z346 79)⟩,⟨Z1341,(R Z5379 u86 86),Z1341,Z1341⟩,⟨Z2137,Z6096,Z2137,Z2137⟩,⟨Z3002,Z6917,Z3002,Z3002⟩⟩,⟨⟨Z587,(R (R (R Z4106 u48 48) u76 76) u112 112),Z587,Z587⟩,⟨(R u94 Z1529 94),(R (R Z5583 u48 48) u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2327,Z6490,Z2327,Z2327⟩,⟨Z3175,Z7078,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4868,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R (R Z5779 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2541,(R Z6691 u116 116),Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R Z7396 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3591,Z7744,(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),Z5142,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1973 u104 104),(R (R Z5994 u68 68) u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6839 u68 68) u99 99),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3771,(R Z7849 u116 116),(R u1 Z426 1)⟩,⟨Z1389,(R (R Z5402 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2153,Z6148,Z2153,Z2153⟩,⟨(R u127 Z3045 127),Z6959,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4636 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2355,Z6563,Z2355,Z2355⟩,⟨(R u94 Z3213 94),Z7132,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4905 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1835,(R (R Z5813 u48 48) u112 112),Z1835,Z1835⟩,⟨(R u49 Z2595 49),(R Z6718 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3376,(R (R Z7458 u99 99) u116 116),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7604 u99 99),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z4976 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1901,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1901,Z1901⟩,⟨(R u113 Z2731 113),(R Z6744 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z272,Z3644,(R (R Z7777 u99 99) u104 104),Z272⟩,⟨Z1268,(R (R Z5188 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2037,(R (R Z6020 u68 68) u116 116),Z2037,Z2037⟩,⟨(R u49 Z2921 49),(R Z6862 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z482,Z3841,Z482,Z482⟩,⟨Z1410,Z5502,Z1410,Z1410⟩,⟨Z2242,Z6335,Z2242,Z2242⟩,⟨Z3097,(R Z7007 u99 99),Z3097,Z3097⟩⟩,⟨⟨(R u94 Z705 94),Z4757,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5726,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6618 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3242 63),Z7163,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,(R Z7655 u99 99),(R u1 Z42 1)⟩,⟨Z1064,(R Z5018 u76 76),Z1064,Z1064⟩,⟨Z1929,Z5872,Z1929,Z1929⟩,⟨Z2773,(R Z6781 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u15 Z308 15),Z3696,(R Z7812 u116 116),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R (R Z5356 u86 86) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2105,Z6072,Z2105,Z2105⟩,⟨Z2971,(R Z6880 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z531 15),Z3874,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1469 u30 30),(R (R Z5555 u48 48) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6459 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3127 63),(R Z7031 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4818,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1760 u106 106),Z5756,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2526 113),(R Z6663 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z7338,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R Z7679 u116 116),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1955,(R Z5960 u68 68),Z1955,Z1955⟩,⟨(R Z2803 u86 86),(R Z6816 u68 68),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z366,Z3739,(R (R Z7830 u104 104) u116 116),Z366⟩,⟨Z1364,(R Z5384 u86 86),Z1364,Z1364⟩,⟨Z2141,Z6112,Z2141,Z2141⟩,⟨(R Z3012 u106 106),Z6927,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z591,(R (R Z4354 u48 48) u112 112),Z591,Z591⟩,⟨(R u94 Z1536 94),Z5598,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2338,Z6539,Z2338,Z2338⟩,⟨Z3189,Z7097,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z752 79),Z4877,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,(R Z5789 u106 106),Z1822,Z1822⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6697,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3317,(R Z7427 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3596,(R Z7750 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5149,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1977,(R Z5999 u68 68),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z6843 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1394,Z1394⟩,⟨Z2157,(R Z6159 u116 116),Z2157,Z2157⟩,⟨(R u127 Z3056 127),(R Z6975 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5648 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2365,(R (R Z6574 u99 99) u104 104),Z2365,Z2365⟩,⟨Z3217,(R Z7137 u99 99),Z3217,Z3217⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4918 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1844,(R Z5818 u106 106),Z1844,Z1844⟩,⟨(R u113 Z2633 113),(R Z6723 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z7470 u104 104),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7481,(R u1 Z4 1)⟩,⟨Z917,(R (R Z4943 u76 76) u86 86),Z917,Z917⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5824 u48 48) u112 112),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2658,(R (R Z6728 u68 68) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z239 65),Z3617,(R Z7756 u116 116),(R u65 Z239 65)⟩,⟨Z1239,(R Z5158 u106 106),Z1239,Z1239⟩,⟨Z1993,(R Z6006 u68 68),Z1993,Z1993⟩,⟨Z2871,(R (R (R Z6849 u68 68) u99 99) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z3813,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1399 20),(R (R Z5439 u48 48) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2210,Z6255,Z2210,Z2210⟩,⟨Z3071,Z6981,Z3071,Z3071⟩⟩,⟨⟨Z676,(R (R Z4714 u48 48) u112 112),Z676,Z676⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5683 u48 48) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2370 u48 48),(R (R Z6590 u99 99) u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u94 Z3222 94),Z7150,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7630 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R (R Z4984 u76 76) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1913,(R (R Z5853 u48 48) u112 112),Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R Z6767 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z3654,(R (R Z7784 u99 99) u116 116),Z284⟩,⟨Z1285,(R Z5330 u86 86),Z1285,Z1285⟩,⟨Z2049,(R Z6026 u68 68),Z2049,Z2049⟩,⟨(R u113 Z2943 113),(R (R Z6867 u68 68) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,⟨Z1421,Z5519,Z1421,Z1421⟩,⟨Z2251,Z6343,Z2251,Z2251⟩,⟨Z3110,Z7014,Z3110,Z3110⟩⟩,⟨⟨(R u94 Z713 94),(R Z4785 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1723,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7168,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,Z7663,(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R Z5027 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1934,Z5915,Z1934,Z1934⟩,⟨Z2779,(R Z6788 u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u79 Z331 79),Z3704,(R Z7818 u104 104),(R u79 Z331 79)⟩,⟨(R u94 Z1321 94),(R Z5371 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2122,Z6084,Z2122,Z2122⟩,⟨Z2984,Z6889,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z557 79),Z3880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1480 94),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2312,Z6474,Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z7036,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4831 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,Z5765,Z1782,Z1782⟩,⟨(R u113 Z2532 113),Z6675,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),(R Z7359 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z159,Z3564,(R Z7685 u116 116),Z159⟩,⟨(R u88 Z1165 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1960,(R Z5978 u68 68),Z1960,Z1960⟩,⟨(R u63 Z2815 63),(R (R Z6822 u68 68) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3746,Z7839,(R Z379 u24 24)⟩,⟨Z1375,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1375,Z1375⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨(R Z3017 u106 106),Z6936,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4538 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5608,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2343,Z6551,Z2343,Z2343⟩,⟨(R Z3201 u30 30),Z7110,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z758,(R (R (R Z4885 u48 48) u106 106) u112 112),Z758,Z758⟩,⟨Z1827,(R Z5799 u106 106),Z1827,Z1827⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6706 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3324,Z7433,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7486 u116 116),(R u1 Z9 1)⟩,⟨Z960,(R (R (R Z4962 u48 48) u76 76) u112 112),Z960,Z960⟩,⟨Z1892,Z5831,Z1892,Z1892⟩,⟨(R u20 Z2667 20),(R Z6733 u68 68),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z261,Z3632,Z7762,Z261⟩,⟨(R Z1257 u17 17),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z6012 u68 68),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R Z2884 u24 24),(R (R (R Z6853 u68 68) u99 99) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z471,Z3826,Z471,Z471⟩,⟨(R u20 Z1403 20),(R (R Z5477 u48 48) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2219,Z6287,Z2219,Z2219⟩,⟨Z3087,Z6996,Z3087,Z3087⟩⟩,⟨⟨Z693,(R Z4737 u76 76),Z693,Z693⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5698 u48 48) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2384,(R Z6600 u99 99),Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R (R Z7155 u104 104) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7645 u104 104),Z35⟩,⟨(R u20 Z990 20),(R Z5002 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1922,(R (R Z5859 u48 48) u112 112),Z1922,Z1922⟩,⟨Z2753,(R (R Z6772 u68 68) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u86 86),Z3666,(R (R Z7794 u99 99) u116 116),(R Z294 u86 86)⟩,⟨(R u18 Z1290 18),(R Z5335 u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2055 u48 48),Z6039,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u113 Z2953 113),(R Z6872 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3861,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5536,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2258,Z6432,Z2258,Z2258⟩,⟨(R Z3119 u116 116),(R Z7020 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4792 u86 86) u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1736,(R (R Z5743 u48 48) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2510 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7172,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7669 u104 104),(R u1 Z91 1)⟩,⟨Z1086,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z1086,Z1086⟩,⟨Z1938,Z5947,Z1938,Z1938⟩,⟨Z2790,(R Z6792 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z341 79),Z3719,(R Z7823 u104 104),(R u79 Z341 79)⟩,⟨Z1330,(R Z5376 u86 86),Z1330,Z1330⟩,⟨(R Z2133 u106 106),(R Z6091 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6897,Z2992,Z2992⟩⟩,⟨⟨Z581,Z3885,Z581,Z581⟩,⟨Z1490,(R (R Z5577 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2319,(R Z6483 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7070,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4859,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z5774,Z1787,Z1787⟩,⟨(R u113 Z2537 113),Z6683,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z7389 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3578,(R Z7736 u99 99),(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),(R (R Z5111 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1970,(R Z5990 u68 68),Z1970,Z1970⟩,⟨(R u127 Z2837 127),(R (R Z6826 u68 68) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3765,(R Z7843 u116 116),Z406⟩,⟨Z1382,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1382,Z1382⟩,⟨Z2150,Z6140,Z2150,Z2150⟩,⟨(R u63 Z3024 63),Z6942,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4606 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5623,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2348,(R Z6558 u116 116),Z2348,Z2348⟩,⟨(R u94 Z3210 94),(R Z7115 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4898 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1831,(R (R Z5807 u48 48) u112 112),Z1831,Z1831⟩,⟨(R u113 Z2575 113),(R Z6713 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3345,(R Z7450 u116 116),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,Z7574,(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z4970 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z5838 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R Z6740 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z267,Z3639,(R Z7766 u116 116),Z267⟩,⟨Z1262,(R (R Z5183 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2033,(R Z6016 u68 68),Z2033,Z2033⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6858 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1407,(R Z5493 u106 106),Z1407,Z1407⟩,⟨Z2238,Z6320,Z2238,Z2238⟩,⟨Z3094,(R (R Z7002 u99 99) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5713 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6612,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7160 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z7650,(R u1 Z39 1)⟩,⟨(R Z1046 u17 17),(R Z5010 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1926,(R (R Z5869 u48 48) u112 112),Z1926,Z1926⟩,⟨Z2767,(R (R Z6776 u68 68) u116 116),Z2767,Z2767⟩⟩,⟨⟨(R Z298 u86 86),Z3690,(R (R Z7800 u104 104) u116 116),(R Z298 u86 86)⟩,⟨Z1298,(R (R Z5345 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2095,Z6064,Z2095,Z2095⟩,⟨Z2961,(R Z6876 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z3866,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5544 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6446,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3123 u116 116),Z7026,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z728 15),Z4813,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1754,Z5753,Z1754,Z1754⟩,⟨(R u49 Z2518 49),(R Z6652 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7304 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z7674,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1942,(R Z5957 u68 68),Z1942,Z1942⟩,⟨Z2800,(R Z6813 u68 68),Z2800,Z2800⟩⟩,⟨⟨Z349,Z3735,(R (R Z7827 u104 104) u116 116),Z349⟩,⟨Z1343,(R Z5380 u86 86),Z1343,Z1343⟩,⟨Z2138,Z6100,Z2138,Z2138⟩,⟨Z3004,Z6920,Z3004,Z3004⟩⟩,⟨⟨Z588,(R (R Z4174 u48 48) u112 112),Z588,Z588⟩,⟨(R u94 Z1530 94),Z5587,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2328,Z6492,Z2328,Z2328⟩,⟨Z3177,(R Z7079 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4872 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1819,(R (R Z5783 u48 48) u112 112),Z1819,Z1819⟩,⟨(R u49 Z2542 49),(R Z6692 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7420 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3593,(R Z7745 u116 116),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5144 u48 48) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z1974 u104 104),(R (R Z5995 u68 68) u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6840 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R Z7850 u116 116),(R u65 Z434 65)⟩,⟨Z1390,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1390,Z1390⟩,⟨Z2154,Z6152,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R Z6968 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4651 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5639 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2356,Z6564,Z2356,Z2356⟩,⟨Z3214,Z7133,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z787 79),(R Z4910 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1836,Z5814,Z1836,Z1836⟩,⟨(R u49 Z2597 49),(R Z6719 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7459 u99 99),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z7613 u104 104),(R u65 Z25 65)⟩,⟨Z969,(R Z4977 u76 76),Z969,Z969⟩,⟨Z1905,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1905,Z1905⟩,⟨(R u113 Z2732 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z273,Z3645,(R (R Z7778 u99 99) u104 104),Z273⟩,⟨Z1273,(R (R Z5189 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2040,(R Z6022 u68 68),Z2040,Z2040⟩,⟨(R u49 Z2930 49),(R (R Z6863 u68 68) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z483,Z3842,Z483,Z483⟩,⟨(R u20 Z1411 20),Z5510,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2244,Z6336,Z2244,Z2244⟩,⟨Z3100,(R Z7009 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z706,Z4758,Z706,Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5727,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,(R Z6619 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z7164 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3512,(R (R Z7657 u99 99) u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1065,(R Z5019 u76 76),Z1065,Z1065⟩,⟨Z1930,Z5879,Z1930,Z1930⟩,⟨Z2774,(R Z6783 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z309 15),Z3697,Z7813,(R u15 Z309 15)⟩,⟨(R Z1311 u30 30),(R (R (R Z5359 u48 48) u86 86) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2107,(R Z6076 u104 104),Z2107,Z2107⟩,⟨Z2977,(R (R Z6881 u68 68) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z3875,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u30 30),(R Z5559 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6460 u99 99),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),Z7032,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4819 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1761,(R (R Z5757 u48 48) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2527 113),(R Z6664 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z7340 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3559,Z7680,(R (R Z139 u68 68) u99 99)⟩,⟨(R u88 Z1158 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1956,(R Z5966 u68 68),Z1956,Z1956⟩,⟨(R Z2804 u86 86),(R Z6817 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3741,(R (R Z7831 u104 104) u116 116),(R Z374 u24 24)⟩,⟨Z1366,(R Z5385 u86 86),Z1366,Z1366⟩,⟨Z2142,Z6120,Z2142,Z2142⟩,⟨Z3013,Z6928,Z3013,Z3013⟩⟩,⟨⟨Z618,(R (R Z4406 u48 48) u112 112),Z618,Z618⟩,⟨(R u94 Z1538 94),Z5599,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2339,Z6540,Z2339,Z2339⟩,⟨Z3194,(R Z7098 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),Z4878,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1823,(R (R Z5792 u48 48) u112 112),Z1823,Z1823⟩,⟨(R u49 Z2546 49),Z6700,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7429,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3613,(R (R Z7751 u104 104) u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5150 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1978,(R Z6000 u68 68),Z1978,Z1978⟩,⟨Z2855,(R Z6844 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1395,Z1395⟩,⟨Z2158,(R Z6160 u116 116),Z2158,Z2158⟩,⟨(R u127 Z3057 127),Z6977,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4678 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5649 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2366,(R Z6579 u99 99),Z2366,Z2366⟩,⟨(R u94 Z3218 94),(R Z7140 u99 99),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4938 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z5819 u48 48) u106 106) u112 112),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),(R (R Z6724 u68 68) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,(R (R Z7471 u104 104) u116 116),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R Z7483 u116 116),(R u1 Z5 1)⟩,⟨(R u20 Z922 20),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,Z5825,Z1871,Z1871⟩,⟨Z2664,(R Z6729 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z244,Z3618,Z7758,Z244⟩,⟨Z1242,(R (R Z5161 u48 48) u112 112),Z1242,Z1242⟩,⟨Z2001,(R Z6007 u68 68),Z2001,Z2001⟩,⟨(R Z2881 u24 24),(R (R Z6850 u68 68) u99 99),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z455,Z3816,Z455,Z455⟩,⟨Z1400,(R (R Z5450 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2211,Z6275,Z2211,Z2211⟩,⟨Z3073,(R Z6992 u99 99),Z3073,Z3073⟩⟩,⟨⟨Z682,(R (R Z4718 u48 48) u112 112),Z682,Z682⟩,⟨(R Z1629 u30 30),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2372 u48 48),(R (R Z6591 u99 99) u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u94 Z3223 94),(R Z7152 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7631 u116 116),(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z984 18) 20),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1918,Z5854,Z1918,Z1918⟩,⟨(R u113 Z2744 113),(R Z6769 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z286,Z3661,(R (R Z7788 u99 99) u116 116),Z286⟩,⟨Z1286,(R Z5331 u86 86),Z1286,Z1286⟩,⟨(R Z2051 u48 48),(R Z6027 u68 68),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u113 Z2946 113),(R (R Z6868 u68 68) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3858,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1424,(R (R Z5528 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2252,Z6344,Z2252,Z2252⟩,⟨Z3113,(R Z7017 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u94 Z714 94),(R Z4789 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1733,(R Z5736 u106 106),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6632 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7169,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R Z7664 u116 116),(R u65 Z70 65)⟩,⟨Z1075,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1075,Z1075⟩,⟨Z1935,Z5922,Z1935,Z1935⟩,⟨Z2781,(R Z6789 u68 68),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3706,(R Z7819 u104 104),(R u79 Z334 79)⟩,⟨Z1324,(R Z5373 u86 86),Z1324,Z1324⟩,⟨Z2125,Z6087,Z2125,Z2125⟩,⟨Z2986,(R Z6894 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R Z562 u76 76),Z3881,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1481 94),(R Z5569 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2316,Z6476,Z2316,Z2316⟩,⟨(R u127 Z3154 127),Z7055,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4834 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,(R Z5768 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2533 113),Z6676,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R (R Z7367 u99 99) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3572,(R Z7686 u116 116),(R u20 Z160 20)⟩,⟨Z1167,(R (R Z5098 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1967,(R Z5980 u68 68),Z1967,Z1967⟩,⟨(R u63 Z2824 63),(R Z6823 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3749,(R Z7840 u116 116),(R u88 Z382 88)⟩,⟨Z1376,(R Z5396 u86 86),Z1376,Z1376⟩,⟨Z2147,(R Z6135 u99 99),Z2147,Z2147⟩,⟨Z3018,(R Z6937 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4574 u48 48) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5611,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2344,Z6552,Z2344,Z2344⟩,⟨(R Z3202 u30 30),(R Z7111 u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z759 15),Z4889,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,(R Z5801 u106 106),Z1828,Z1828⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6707 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3325,(R Z7444 u99 99),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3432,(R Z7487 u116 116),(R (R u1 Z18 1) u17 17)⟩,⟨Z961,(R Z4966 u76 76),Z961,Z961⟩,⟨Z1893,(R (R Z5832 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2668,(R Z6735 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z262,Z3633,(R Z7763 u116 116),Z262⟩,⟨(R Z1259 u17 17),(R Z5175 u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2027 u104 104),(R Z6013 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u24 24),(R (R Z6854 u68 68) u99 99),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z472,Z3827,Z472,Z472⟩,⟨Z1404,(R (R Z5484 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2225,Z6292,Z2225,Z2225⟩,⟨Z3091,Z6997,Z3091,Z3091⟩⟩,⟨⟨(R Z694 u30 30),(R Z4740 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5702 u48 48) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2394,(R Z6604 u104 104),Z2394,Z2394⟩,⟨(R u63 Z3234 63),(R Z7157 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,Z7646,(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5003 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1923,(R (R Z5863 u48 48) u112 112),Z1923,Z1923⟩,⟨Z2757,(R Z6773 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z295,Z3668,(R (R Z7795 u99 99) u116 116),Z295⟩,⟨Z1291,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1291,Z1291⟩,⟨(R Z2056 u48 48),Z6043,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u113 Z2955 113),(R Z6873 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3862,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1442 u84 84),(R (R Z5538 u48 48) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2262,(R Z6438 u116 116),Z2262,Z2262⟩,⟨Z3120,(R Z7021 u104 104),Z3120,Z3120⟩⟩,⟨⟨Z719,(R (R (R Z4795 u48 48) u86 86) u112 112),Z719,Z719⟩,⟨Z1737,(R (R Z5747 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2511 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7295,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R (R Z7670 u104 104) u116 116),(R u1 Z92 1)⟩,⟨(R u18 Z1095 18),(R (R Z5040 u76 76) u106 106),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1939,(R Z5954 u68 68),Z1939,Z1939⟩,⟨Z2791,(R Z6806 u68 68),Z2791,Z2791⟩⟩,⟨⟨(R u79 Z343 79),Z3722,(R (R Z7824 u104 104) u116 116),(R u79 Z343 79)⟩,⟨(R u94 Z1333 94),(R Z5377 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2134 u106 106),(R Z6092 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2995,(R Z6898 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z585,Z3886,Z585,Z585⟩,⟨Z1499,(R (R Z5581 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2321,(R Z6484 u116 116),Z2321,Z2321⟩,⟨(R u127 Z3165 127),Z7074,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4861 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R (R Z5775 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2538 113),Z6684,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z7392 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3579,(R (R Z7738 u99 99) u116 116),(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),Z5112,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z1971 u104 104),(R Z5991 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6827 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,Z7845,(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5400 u86 86) u106 106),Z1387,Z1387⟩,⟨Z2151,(R Z6144 u104 104),Z2151,Z2151⟩,⟨(R u63 Z3025 63),(R Z6943 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4608 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5628 u48 48) u112 112),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2353,(R Z6559 u116 116),Z2353,Z2353⟩,⟨Z3211,Z7116,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4899 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1832,(R (R Z5811 u48 48) u112 112),Z1832,Z1832⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6715 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R Z7575 u116 116),(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R Z4973 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1899,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1899,Z1899⟩,⟨(R u49 Z2719 49),(R (R Z6741 u68 68) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z269,Z3641,(R Z7767 u116 116),Z269⟩,⟨Z1264,Z5185,Z1264,Z1264⟩,⟨Z2034,(R (R Z6018 u68 68) u116 116),Z2034,Z2034⟩,⟨Z2912,(R (R Z6860 u68 68) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z480,Z3831,Z480,Z480⟩,⟨(R u20 Z1408 20),(R (R Z5495 u48 48) u112 112),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2240 u99 99),(R Z6324 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3095,(R Z7004 u99 99),Z3095,Z3095⟩⟩,⟨⟨(R u94 Z703 94),(R Z4749 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2398 u112 112),Z6615,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3239 63),Z7161,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7651,(R u1 Z40 1)⟩,⟨(R Z1048 u17 17),(R (R Z5014 u76 76) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1927,(R (R Z5870 u48 48) u112 112),Z1927,Z1927⟩,⟨Z2768,(R Z6777 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R Z299 u86 86),Z3691,(R Z7801 u104 104),(R Z299 u86 86)⟩,⟨(R u18 Z1302 18),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2096,(R Z6067 u99 99),Z2096,Z2096⟩,⟨Z2965,(R (R Z6878 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z3868,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5547 u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6448,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3124,(R Z7028 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z730 15),Z4816,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1757,(R Z5754 u106 106),Z1757,Z1757⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6656,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3259 127),Z7305,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z113,Z3542,(R Z7675 u116 116),Z113⟩,⟨(R Z1154 u24 24),(R Z5050 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1943,(R Z5958 u68 68),Z1943,Z1943⟩,⟨(R Z2801 u86 86),(R Z6814 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3737,(R Z7828 u104 104),Z353⟩,⟨Z1356,(R Z5381 u86 86),Z1356,Z1356⟩,⟨Z2139,Z6108,Z2139,Z2139⟩,⟨Z3006,Z6922,Z3006,Z3006⟩⟩,⟨⟨Z589,(R (R (R Z4298 u48 48) u86 86) u112 112),Z589,Z589⟩,⟨(R u94 Z1532 94),Z5589,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2329,(R Z6535 u99 99),Z2329,Z2329⟩,⟨Z3182,Z7080,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z750 79),Z4873,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1820,(R (R Z5784 u48 48) u112 112),Z1820,Z1820⟩,⟨(R u49 Z2543 49),Z6695,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),Z7424,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3594,Z7746,(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5146,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1975,(R (R Z5996 u68 68) u99 99),Z1975,Z1975⟩,⟨(R u127 Z2849 127),(R (R Z6841 u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,Z7851,(R u65 Z437 65)⟩,⟨Z1392,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1392,Z1392⟩,⟨Z2155,Z6155,Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6972,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5643 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2357,Z6568,Z2357,Z2357⟩,⟨Z3215,(R Z7134 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z792 79),(R Z4911 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1837,Z5816,Z1837,Z1837⟩,⟨(R u49 Z2598 49),(R Z6721 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7465 u116 116),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R (R Z7615 u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4978 u76 76),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1906,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1906,Z1906⟩,⟨(R u113 Z2733 113),(R Z6746 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3647,(R (R (R Z7779 u99 99) u104 104) u116 116),Z275⟩,⟨Z1274,(R Z5317 u86 86),Z1274,Z1274⟩,⟨Z2042,(R Z6023 u68 68),Z2042,Z2042⟩,⟨(R u49 Z2932 49),(R (R Z6864 u68 68) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z3847,Z484,Z484⟩,⟨(R u20 Z1412 20),Z5511,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2245,(R Z6338 u116 116),Z2245,Z2245⟩,⟨Z3101,Z7011,Z3101,Z3101⟩⟩,⟨⟨(R u94 Z707 94),(R Z4761 u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5728 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6620 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7165,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R Z7658 u99 99),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R (R Z5022 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,Z5883,Z1931,Z1931⟩,⟨Z2776,(R (R Z6784 u68 68) u99 99),Z2776,Z2776⟩⟩,⟨⟨(R u15 Z317 15),Z3699,(R Z7815 u116 116),(R u15 Z317 15)⟩,⟨(R u94 Z1315 94),(R Z5363 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2108,Z6079,Z2108,Z2108⟩,⟨Z2978,(R (R Z6882 u68 68) u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z3876,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1471 u30 30),(R (R Z5562 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,Z6464,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7033,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4822 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1762 u106 106),Z5760,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2529 113),Z6667,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z7341,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z146,Z3560,(R Z7682 u116 116),Z146⟩,⟨(R u88 Z1159 88),(R Z5074 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1957,(R Z5968 u68 68),Z1957,Z1957⟩,⟨(R Z2805 u86 86),(R Z6819 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z376 u24 24),Z3742,Z7833,(R Z376 u24 24)⟩,⟨Z1369,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1369,Z1369⟩,⟨Z2143,Z6123,Z2143,Z2143⟩,⟨(R Z3014 u106 106),(R Z6929 u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4407 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1539 94),(R Z5601 u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2340,(R Z6544 u104 104),Z2340,Z2340⟩,⟨Z3198,(R Z7100 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4879 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1824,(R Z5796 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2547 49),(R Z6702 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3614,(R Z7752 u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1980,(R (R Z6002 u68 68) u104 104),Z1980,Z1980⟩,⟨Z2859,(R (R Z6845 u68 68) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1396 20),(R Z5415 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6978,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4680 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5659 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2367,(R Z6580 u99 99),Z2367,Z2367⟩,⟨(R u94 Z3219 94),(R (R Z7142 u99 99) u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4939 u76 76) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R Z5820 u106 106),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6725 u68 68),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3395,(R Z7472 u104 104),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7484,(R u1 Z7 1)⟩,⟨(R u20 Z924 20),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1873,(R (R Z5828 u48 48) u112 112),Z1873,Z1873⟩,⟨(R u20 Z2665 20),(R Z6730 u68 68),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z247,Z3619,Z7759,Z247⟩,⟨Z1251,(R (R Z5168 u48 48) u112 112),Z1251,Z1251⟩,⟨Z2019,(R Z6008 u68 68),Z2019,Z2019⟩,⟨(R Z2882 u24 24),(R (R Z6851 u68 68) u99 99),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1401,(R (R Z5460 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2212,(R Z6282 u116 116),Z2212,Z2212⟩,⟨Z3085,Z6993,Z3085,Z3085⟩⟩,⟨⟨Z689,(R Z4733 u76 76),Z689,Z689⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5692 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2382,(R (R Z6592 u99 99) u116 116),Z2382,Z2382⟩,⟨Z3224,(R Z7153 u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R Z7643 u99 99),(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4989 u76 76),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1919,(R (R Z5857 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u113 Z2745 113),(R (R Z6770 u68 68) u99 99),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z288,Z3663,(R Z7789 u99 99),Z288⟩,⟨Z1287,(R Z5332 u86 86),Z1287,Z1287⟩,⟨(R Z2052 u48 48),(R Z6028 u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u113 Z2947 113),(R Z6870 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3859,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1427,Z5532,Z1427,Z1427⟩,⟨Z2256,Z6420,Z2256,Z2256⟩,⟨Z3116,(R Z7018 u104 104),Z3116,Z3116⟩⟩,⟨⟨Z715,(R Z4790 u86 86),Z715,Z715⟩,⟨Z1734,Z5738,Z1734,Z1734⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6636 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7170 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3527,Z7665,(R (R Z87 u68 68) u82 82)⟩,⟨(R u18 Z1082 18),(R Z5034 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1936,Z5939,Z1936,Z1936⟩,⟨Z2782,(R (R Z6790 u68 68) u116 116),Z2782,Z2782⟩⟩,⟨⟨(R u79 Z335 79),Z3710,(R (R Z7820 u104 104) u116 116),(R u79 Z335 79)⟩,⟨(R u94 Z1326 94),(R Z5374 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2130 u106 106),Z6088,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2989,Z6895,Z2989,Z2989⟩⟩,⟨⟨Z579,Z3882,Z579,Z579⟩,⟨(R u94 Z1482 94),(R Z5571 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2317,Z6480,Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z7058,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4855 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1785,Z1785⟩,⟨(R u113 Z2534 113),(R Z6679 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R Z7374 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3575,Z7687,(R u20 Z161 20)⟩,⟨Z1174,Z5105,Z1174,Z1174⟩,⟨Z1968,(R Z5982 u68 68),Z1968,Z1968⟩,⟨(R u63 Z2826 63),(R Z6824 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3756,(R Z7841 u116 116),(R u88 Z393 88)⟩,⟨Z1377,(R (R Z5397 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2148,(R Z6136 u99 99),Z2148,Z2148⟩,⟨(R u63 Z3019 63),(R Z6939 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4575 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1549 94),(R (R Z5613 u48 48) u112 112),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2345,Z6555,Z2345,Z2345⟩,⟨(R Z3203 u30 30),Z7112,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4890 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1829,Z5802,Z1829,Z1829⟩,⟨(R u113 Z2572 113),(R Z6708 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z7446 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,Z7488,(R u65 Z19 65)⟩,⟨Z962,(R Z4968 u76 76),Z962,Z962⟩,⟨Z1894,(R (R Z5833 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2700,(R Z6736 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z263,Z3635,Z7764,Z263⟩,⟨(R Z1260 u17 17),(R Z5177 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z6014 u68 68),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z6855 u68 68) u99 99),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z474,Z3828,Z474,Z474⟩,⟨(R u20 Z1405 20),(R Z5488 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2236 u99 99),Z6311,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3092,(R Z6998 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R Z695 u30 30),(R Z4743 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u88 Z1649 88),(R (R Z5704 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6607,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3235 63),Z7158,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7648,(R u1 Z37 1)⟩,⟨Z1023,(R Z5004 u76 76),Z1023,Z1023⟩,⟨Z1924,(R (R Z5864 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2762,(R Z6774 u68 68),Z2762,Z2762⟩⟩,⟨⟨(R Z296 u86 86),Z3686,(R Z7798 u104 104),(R Z296 u86 86)⟩,⟨(R u18 Z1296 18),(R Z5339 u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6874 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3863,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),Z5540,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2264 u48 48),(R Z6439 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3121 u116 116),Z7023,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4798 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1750,(R (R Z5748 u48 48) u112 112),Z1750,Z1750⟩,⟨(R u49 Z2514 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z7300 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R Z7671 u104 104),(R u1 Z100 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5041 u76 76) u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1940,(R Z5955 u68 68),Z1940,Z1940⟩,⟨Z2793,(R Z6810 u68 68),Z2793,Z2793⟩⟩,⟨⟨(R u79 Z344 79),Z3726,(R Z7825 u104 104),(R u79 Z344 79)⟩,⟨(R Z1338 u82 82),(R (R (R Z5378 u48 48) u86 86) u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2135,Z6095,Z2135,Z2135⟩,⟨Z2998,Z6899,Z2998,Z2998⟩⟩,⟨⟨Z586,(R (R Z4034 u48 48) u112 112),Z586,Z586⟩,⟨(R u94 Z1527 94),(R (R Z5582 u48 48) u112 112),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2326,Z6488,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z7077,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4864 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5776,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6688,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),(R Z7395 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3589,(R Z7741 u104 104),(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R (R Z5134 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1972 u104 104),(R Z5992 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6828 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3769,(R Z7846 u116 116),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z5401 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2152,Z6147,Z2152,Z2152⟩,⟨(R u63 Z3037 63),Z6945,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4634 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5632 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2354,(R Z6560 u116 116),Z2354,Z2354⟩,⟨(R u94 Z3212 94),Z7131,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4900 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,(R (R Z5812 u48 48) u112 112),Z1834,Z1834⟩,⟨Z2594,(R Z6716 u68 68),Z2594,Z2594⟩,⟨Z3375,(R (R Z7454 u99 99) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z7576,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4975 u48 48) u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R Z5840 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2727 113),(R Z6742 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z270,Z3642,(R (R Z7773 u99 99) u116 116),Z270⟩,⟨Z1265,(R (R Z5187 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2036,(R (R Z6019 u68 68) u116 116),Z2036,Z2036⟩,⟨(R u49 Z2920 49),(R Z6861 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,Z3832,Z481,Z481⟩,⟨(R u20 Z1409 20),(R (R Z5499 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2241 u99 99),Z6328,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3096,(R (R Z7006 u99 99) u116 116),Z3096,Z3096⟩⟩,⟨⟨Z704,Z4754,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2399 u106 106),Z6616,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3496,(R (R Z7653 u99 99) u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1063,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1063,Z1063⟩,⟨Z1928,(R (R Z5871 u48 48) u112 112),Z1928,Z1928⟩,⟨Z2769,(R Z6778 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z300,Z3694,Z7810,Z300⟩,⟨(R u18 Z1303 18),(R Z5350 u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2104,Z6071,Z2104,Z2104⟩,⟨Z2968,(R Z6879 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z530 15),Z3873,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1447,(R Z5552 u106 106),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u106 106),Z6456,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3126 63),Z7029,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4817,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1759 u106 106),Z5755,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2525 113),Z6660,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z7336 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7677,(R u65 Z126 65)⟩,⟨Z1155,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1155,Z1155⟩,⟨Z1944,(R Z5959 u68 68),Z1944,Z1944⟩,⟨(R Z2802 u86 86),(R (R Z6815 u68 68) u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z360,Z3738,(R Z7829 u104 104),Z360⟩,⟨Z1363,(R (R Z5383 u86 86) u106 106),Z1363,Z1363⟩,⟨Z2140,Z6111,Z2140,Z2140⟩,⟨Z3009,(R Z6923 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z590,(R (R (R Z4299 u48 48) u86 86) u112 112),Z590,Z590⟩,⟨(R u94 Z1533 94),(R (R Z5594 u48 48) u112 112),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2330,(R Z6536 u99 99),Z2330,Z2330⟩,⟨Z3188,Z7095,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z751 79),(R Z4876 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R (R Z5785 u48 48) u112 112),Z1821,Z1821⟩,⟨(R u49 Z2544 49),Z6696,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u112 112),Z7426,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3595,(R Z7749 u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5148,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z1976 u104 104),(R Z5998 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6842 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3793,(R Z7852 u116 116),(R u65 Z440 65)⟩,⟨Z1393,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1393,Z1393⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6974,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5647 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2358,(R Z6571 u99 99),Z2358,Z2358⟩,⟨(R u94 Z3216 94),Z7136,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1838,(R Z5817 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2610 49),(R (R Z6722 u68 68) u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,Z7467,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7617 u104 104),(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4980 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1911,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6747 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z277,Z3649,(R (R Z7780 u99 99) u104 104),Z277⟩,⟨Z1282,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1282,Z1282⟩,⟨Z2043,(R Z6024 u68 68),Z2043,Z2043⟩,⟨Z2935,(R (R Z6865 u68 68) u104 104),Z2935,Z2935⟩⟩,⟨⟨Z485,Z3848,Z485,Z485⟩,⟨Z1413,Z5515,Z1413,Z1413⟩,⟨Z2246,(R Z6339 u116 116),Z2246,Z2246⟩,⟨Z3107,Z7012,Z3107,Z3107⟩⟩,⟨⟨(R u94 Z709 94),Z4763,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6623,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7166,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3517,(R Z7660 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1071 u86 86),(R Z5024 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1932,Z5903,Z1932,Z1932⟩,⟨Z2777,(R Z6785 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u15 Z320 15),Z3701,(R Z7816 u116 116),(R u15 Z320 15)⟩,⟨Z1317,(R Z5364 u86 86),Z1317,Z1317⟩,⟨Z2109,Z6080,Z2109,Z2109⟩,⟨Z2981,(R Z6883 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),Z3878,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1478 94),Z5565,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2300,(R Z6468 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z7034 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4823,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1763 u106 106),(R Z5761 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7354,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3561,Z7683,(R u20 Z149 20)⟩,⟨(R u88 Z1161 88),(R Z5078 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1958,(R Z5970 u68 68),Z1958,Z1958⟩,⟨Z2806,(R (R Z6820 u68 68) u99 99),Z2806,Z2806⟩⟩,⟨⟨(R Z377 u24 24),Z3743,Z7836,(R Z377 u24 24)⟩,⟨Z1370,(R Z5388 u86 86),Z1370,Z1370⟩,⟨Z2144,Z6124,Z2144,Z2144⟩,⟨(R Z3015 u106 106),Z6930,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4454 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1542 94),(R (R Z5604 u48 48) u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2341,Z6547,Z2341,Z2341⟩,⟨(R Z3199 u30 30),(R Z7104 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z755 79),Z4882,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1825,(R Z5797 u106 106),Z1825,Z1825⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6703 u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3320,(R Z7431 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3615,Z7754,(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5153 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1983,(R (R Z6003 u68 68) u104 104),Z1983,Z1983⟩,⟨Z2862,(R Z6846 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z449 65),Z3810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R Z5417 u86 86),Z1397,Z1397⟩,⟨Z2191,Z6164,Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R Z6979 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z669,(R (R Z4694 u48 48) u112 112),Z669,Z669⟩,⟨Z1606,Z5663,Z1606,Z1606⟩,⟨Z2368,(R Z6587 u99 99),Z2368,Z2368⟩,⟨Z3220,(R Z7144 u99 99),Z3220,Z3220⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R (R Z4941 u76 76) u86 86),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R Z5822 u106 106),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2656 20),(R Z6726 u68 68),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3397,Z7477,Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
